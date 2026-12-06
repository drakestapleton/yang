-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3BalabanSharpLiePeierls

/-! # Foundational Balaban Lemma #5: Background-Field Saddle-Point Inter-Block Gaussian Integration, Volume-Uniform Combes–Thomas Decay, & Simultaneous Small-Field / Large-Field Convergence

Upgrades Foundational Balaban Lemmas #1–#4 (`SU3LargeFieldPeierls`, `SU3BalabanBlockStep`,
`SU3BalabanMultiStepInduct`, `SU3BalabanSharpLiePeierls`) directly on
`PublicWilson.wilsonLaw su3GaugeGroup` in Mathlib Lean 4, permanently eliminating Lemma #2's
`21,938,688 * β² * δ ≤ 1` linear face-bridge incompatibility by absorbing BOTH linear source
terms (`O(β r_b r)`) and inter-block quadratic cross-terms (`O(β r²)`) into the exact
coupled `17 M⁴ × 17 M⁴` background-field Gaussian Hessian (`H_int,full ⪰ (1/24) I_{17 M⁴}`):

1. **Exact Covariant `SU(3)` Anti-Hermitian Decomposition & Cubic/Quartic Plaquette Remainder:**
   - Exact skew-Hermitian tangent projection `su3SkewPart u := (1/2)(A - A*)` and quadratic
     unitarity defect `su3QuadPart u := (1/2)(A + A*) = -(1/2) A* A` (`‖A‖² = ‖X‖² + ‖Q‖²`,
     `‖X‖ ≤ ‖A‖`, `‖Q‖ ≤ (1/2) ‖A‖²`).
   - Exact cancellation of BOTH Hermitian curvature (`⟨F_lin, Q⟩ = 0`) and self-commutators
     (`⟨X, [X, Y]⟩ = 0`), proving unconditionally for ALL `u₁, u₂, u₃, u₄ ∈ SU(3)` in `frobBall r`
     (`0 ≤ r ≤ 1`):
       `|plaqDefect(u₁ u₂ u₃⁻¹ u₄⁻¹) - (1/6) ‖X₁ + X₂ - X₃ - X₄‖_F²| ≤ (4/3) r³ + (83/8) r⁴`,
     with exact **covariant parallel-transported** lift around ANY coarse background `b₀ ∈ SU(3)`
     and pure `O(r⁴)` quartic remainder whenever `[X₁, X₂] = [X₄, X₃] = 0`.
2. **Exact `2⁴`-Block Gaussian + Non-Gaussian Remainder Action Split on `(2M)⁴`:**
   - Decomposes `wilsonEnergy (embedSplit M W_int W_bdy)` identically into the full coupled
     quadratic Gaussian action (`blockIntQuadGaussian + faceBridgeQuadGaussian + blockCornerQuadGaussian`)
     plus strictly cubic/quartic non-Gaussian remainders (`|faceBridgeNonGaussRem| ≤ 16 r³ + (249/2) r⁴`,
     `|blockIntNonGaussRem| ≤ 32 r³ + 249 r⁴`, ZERO `O(r)` and ZERO `O(r²)`!).
3. **Exact Coupled `17 M⁴ × 17 M⁴` Inter-Block Gaussian Hessian, Unique Saddle-Point Schur
   Complement, Gaussian Integral Identity, & Volume-Uniform Combes–Thomas Exponential Decay:**
   - Proves exact face-bridge chord degree `tot_deg i = 3` for every `i : Fin 17` (`C_fb = 1/2`),
     uniform spectral bounds `(1/24) ‖v‖² ≤ ⟨v, A_M v⟩ ≤ 3 ‖v‖²` (condition number `κ ≤ 72`
     independent of `M`), unique saddle-point inverse `A_M⁻¹` (`‖A_M⁻¹‖ ≤ 24`), exact completion
     of the square & translation-invariant Lebesgue Gaussian integral identity, and exact
     volume-uniform Combes–Thomas exponential Green's function decay
     `‖(A_M⁻¹ (δ_{y'} ⊗ u))_y‖₂ ≤ 40 * exp(-(1/4) * torusDist1 M y y') * ‖u‖₂` for ALL `M ≥ 1`!
4. **Simultaneous Non-Empty Small-Field / Large-Field Weak-Coupling Intersection:**
   - Proves Kotecký–Preiss convergence of the `16`-neighbor non-Gaussian face-bridge polymer gas
     `K_fb^{NG}(e) = exp(-β * faceBridgeNonGaussRem e) - 1` whenever `β (16 r³ + (249/2) r⁴) ≤ 1/46`.
   - Shatters `#160`/`#171`'s linear impossibility wall by proving that at the explicit common
     cutoff `r(β) = (1/10) β^{-1/3}`, `δ(β) = r(β)² / 54`, `ε(β) = r(β) / 50`, for EVERY
     `β ≥ 10²¹` and EVERY `M ≥ 1`, BOTH the `33`-block 8D axial Large-Field Peierls polymer gas
     AND the `16`-neighbor Non-Gaussian Face-Bridge polymer gas satisfy `KoteckyPreissCond`
     SIMULTANEOUSLY alongside uniform `μ = 1/4` Combes–Thomas Gaussian decay.
   - *(Honesty boundary: fixed-`a` Mathlib results; `β ≥ 10²¹` is strictly where this analytic
     upper estimate first certifies BOTH simultaneously, NOT a physical failure bound below `10²¹`;
     Haar-Jacobian determinant integration, the intermediate crossover canyon around `β = 6.0`,
     and the Clay Millennium continuum limit `a → 0` remain explicitly OPEN.)*
5. **Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`):**
   - Explicitly refutes Lemma #2's linear face-bridge wall (`21,938,688 β² δ ≤ 1` vs `β δ ≥ 1`),
     naive quadratic remainders (`β r² ≤ 1/46` vs `β δ ≥ 1`), vanishing non-Abelian cubic vertex,
     wrong-sign inter-block coupling, oversized Combes–Thomas tilt `μ = 1`, and subcritical
     cutoff exponent `α = 1/2`.
-/

set_option autoImplicit false

namespace YangMills.SU3BalabanBgGauss

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3BalabanBlock
open YangMills.SU3BalabanMultiStep YangMills.SU3BalabanSharp
open YangMills.WilsonPolymer
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate ENNReal

noncomputable section

/-! ## 1. Exact Covariant `SU(3)` Anti-Hermitian Tangent Decomposition & Cubic/Quartic Plaquette Remainder -/

/-- Exact real Frobenius inner product `Re Tr(A* B) = ∑_{i,j} (Re A_{ij} Re B_{ij} + Im A_{ij} Im B_{ij})` on `M3`. -/
def frobInner (A B : M3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((A i j).re * (B i j).re + (A i j).im * (B i j).im)

lemma frob_norm_sq_eq_inner (A : M3) : ‖A‖ ^ 2 = frobInner A A := by
  have hsq : ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hsq]; unfold frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma frobInner_comm (A B : M3) : frobInner A B = frobInner B A := by
  unfold frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_add_left (A B C : M3) : frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_add_right (A B C : M3) : frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [frobInner_comm, frobInner_add_left, frobInner_comm B A, frobInner_comm C A]

lemma frobInner_sub_left (A B C : M3) : frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_sub_right (A B C : M3) : frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm B A, frobInner_comm C A]

lemma frobInner_neg_left (A B : M3) : frobInner (-A) B = -frobInner A B := by
  unfold frobInner
  simp only [Matrix.neg_apply, Complex.neg_re, Complex.neg_im, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_neg_right (A B : M3) : frobInner A (-B) = -frobInner A B := by
  rw [frobInner_comm, frobInner_neg_left, frobInner_comm]

lemma frobInner_smul_real_right (c : ℝ) (A B : M3) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  unfold frobInner
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frob_norm_add_sq (A B : M3) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * frobInner A B + ‖B‖ ^ 2 := by
  rw [frob_norm_sq_eq_inner, frob_norm_sq_eq_inner, frob_norm_sq_eq_inner,
    frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm B A]
  ring

/-- Exact Cauchy–Schwarz inequality for `frobInner`: `|frobInner A B| ≤ ‖A‖ * ‖B‖`. -/
lemma frobInner_abs_le (A B : M3) : |frobInner A B| ≤ ‖A‖ * ‖B‖ := by
  have hsq : (frobInner A B) ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    rw [frob_norm_sq_eq_inner A, frob_norm_sq_eq_inner B]
    unfold frobInner
    let f : (Fin 3 × Fin 3) × Bool → ℝ := fun p =>
      if p.2 then (A p.1.1 p.1.2).re else (A p.1.1 p.1.2).im
    let g : (Fin 3 × Fin 3) × Bool → ℝ := fun p =>
      if p.2 then (B p.1.1 p.1.2).re else (B p.1.1 p.1.2).im
    have hsum_fg :
        (∑ i : Fin 3, ∑ j : Fin 3, ((A i j).re * (B i j).re + (A i j).im * (B i j).im)) =
          ∑ p : (Fin 3 × Fin 3) × Bool, f p * g p := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [f, g]
    have hsum_ff :
        (∑ i : Fin 3, ∑ j : Fin 3, ((A i j).re * (A i j).re + (A i j).im * (A i j).im)) =
          ∑ p : (Fin 3 × Fin 3) × Bool, f p ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [f, sq]
    have hsum_gg :
        (∑ i : Fin 3, ∑ j : Fin 3, ((B i j).re * (B i j).re + (B i j).im * (B i j).im)) =
          ∑ p : (Fin 3 × Fin 3) × Bool, g p ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [g, sq]
    rw [hsum_fg, hsum_ff, hsum_gg]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have h1 : |frobInner A B| ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [sq_abs, mul_pow]; exact hsq
  exact le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact adjoint symmetry of `frobInner`: `frobInner (star A) (star B) = frobInner A B`. -/
lemma frobInner_star_star (A B : M3) : frobInner (star A) (star B) = frobInner A B := by
  unfold frobInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.star_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Exact Orthogonality of Skew-Hermitian and Hermitian Matrices:**
Whenever `star X = -X` and `star H = H`, `frobInner X H = 0` identically! -/
lemma frobInner_skew_herm_zero {X H : M3} (hX : star X = -X) (hH : star H = H) :
    frobInner X H = 0 := by
  have h1 : frobInner X H = frobInner (star X) (star H) := (frobInner_star_star X H).symm
  rw [hX, hH, frobInner_neg_left] at h1
  linarith

/-- Exact trace representation `frobInner A B = (Matrix.trace (star A * B)).re`. -/
lemma frobInner_eq_trace_re (A B : M3) : frobInner A B = (Matrix.trace (star A * B)).re := by
  unfold frobInner Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def,
    Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Exact Self-Commutator Orthogonality for Skew-Hermitian Matrices (`Tr(X [X, Y]) = 0`):**
Whenever `star X = -X` and `star Y = -Y`, `frobInner X (X * Y - Y * X) = 0` and
`frobInner Y (X * Y - Y * X) = 0` — cutting the non-Abelian cubic vertex bound in HALF! -/
lemma frobInner_skew_comm_self_zero {X Y : M3} (hX : star X = -X) :
    frobInner X (X * Y - Y * X) = 0 := by
  rw [frobInner_eq_trace_re, hX, Matrix.neg_mul, Matrix.mul_sub, Matrix.trace_neg,
    Matrix.trace_sub, ← Matrix.mul_assoc X X Y, ← Matrix.mul_assoc X Y X,
    Matrix.trace_mul_cycle X Y X, sub_self, neg_zero, Complex.zero_re]

lemma frobInner_skew_comm_other_zero {X Y : M3} (hY : star Y = -Y) :
    frobInner Y (X * Y - Y * X) = 0 := by
  have h1 : X * Y - Y * X = -(Y * X - X * Y) := by abel
  rw [h1, frobInner_neg_right, frobInner_skew_comm_self_zero hY, neg_zero]

/-- Exact skew-Hermitian tangent projection of `u ∈ SU(3)`:
`su3SkewPart u = (1/2) ((u - I) - (u - I)*) = (1/2) (u - u*)`. -/
def su3SkewPart (u : G3) : M3 :=
  ((1 / 2 : ℝ) : ℂ) • ((su3Mat u - 1) - star (su3Mat u - 1))

/-- Exact Hermitian quadratic curvature defect of `u ∈ SU(3)`:
`su3QuadPart u = (1/2) ((u - I) + (u - I)*) = -(1/2) (u - I)* (u - I)`. -/
def su3QuadPart (u : G3) : M3 :=
  ((1 / 2 : ℝ) : ℂ) • ((su3Mat u - 1) + star (su3Mat u - 1))

lemma su3SkewPart_star (u : G3) : star (su3SkewPart u) = -su3SkewPart u := by
  unfold su3SkewPart
  rw [star_smul, star_sub, star_star, show star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp]
  rw [← smul_neg]; congr 1; abel

lemma su3QuadPart_star (u : G3) : star (su3QuadPart u) = su3QuadPart u := by
  unfold su3QuadPart
  rw [star_smul, star_add, star_star, show star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp]
  congr 1; abel

lemma su3SkewPart_add_su3QuadPart (u : G3) :
    su3SkewPart u + su3QuadPart u = su3Mat u - 1 := by
  unfold su3SkewPart su3QuadPart
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

lemma su3Mat_eq_one_add_skew_add_quad (u : G3) :
    su3Mat u = 1 + su3SkewPart u + su3QuadPart u := by
  have h := su3SkewPart_add_su3QuadPart u
  have hab : ∀ (U X Q : M3), X + Q = U - 1 → U = 1 + X + Q := by
    intro U X Q hq
    calc U = 1 + (U - 1) := by abel
      _ = 1 + (X + Q) := by rw [← hq]
      _ = 1 + X + Q := by abel
  exact hab (su3Mat u) (su3SkewPart u) (su3QuadPart u) h

lemma su3SkewPart_one : su3SkewPart (1 : G3) = 0 := by
  unfold su3SkewPart
  rw [show su3Mat (1 : G3) = 1 from rfl, sub_self, star_zero, sub_self, smul_zero]

lemma su3QuadPart_one : su3QuadPart (1 : G3) = 0 := by
  unfold su3QuadPart
  rw [show su3Mat (1 : G3) = 1 from rfl, sub_self, star_zero, add_zero, smul_zero]

lemma su3SkewPart_inv (u : G3) : su3SkewPart u⁻¹ = -su3SkewPart u := by
  unfold su3SkewPart
  have hi : su3Mat u⁻¹ - 1 = star (su3Mat u - 1) := by
    change star (su3Mat u) - 1 = star (su3Mat u - 1)
    rw [star_sub, star_one]
  rw [hi, star_star, ← smul_neg]; congr 1; abel

lemma su3SkewPart_conj (b u : G3) :
    su3SkewPart (b * u * b⁻¹) = su3Mat b * su3SkewPart u * star (su3Mat b) := by
  unfold su3SkewPart
  have hbu : su3Mat (b * u * b⁻¹) - 1 = su3Mat b * (su3Mat u - 1) * star (su3Mat b) := by
    have hbb : su3Mat b * star (su3Mat b) = 1 := by
      have h := b.val.prop.2; exact h
    change su3Mat b * su3Mat u * star (su3Mat b) - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hbb]
  have hstar : star (su3Mat (b * u * b⁻¹) - 1) =
      su3Mat b * star (su3Mat u - 1) * star (su3Mat b) := by
    rw [hbu, star_mul, star_mul, star_star, Matrix.mul_assoc]
  rw [hstar, hbu, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.sub_mul, ← Matrix.mul_sub]

/-- Exact quadratic unitarity identity: `su3QuadPart u = -(1/2) * star (su3Mat u - 1) * (su3Mat u - 1)`. -/
lemma su3QuadPart_eq_neg_half_mul (u : G3) :
    su3QuadPart u = ((-(1 / 2 : ℝ)) : ℂ) • (star (su3Mat u - 1) * (su3Mat u - 1)) := by
  have hu : star (su3Mat u) * su3Mat u = 1 := u.val.prop.1
  have hmul : star (su3Mat u - 1) * (su3Mat u - 1) =
      -((su3Mat u - 1) + star (su3Mat u - 1)) := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hu]
    abel
  unfold su3QuadPart
  rw [hmul, smul_neg, ← neg_smul]; congr 1; push_cast; ring

/-- Exact Pythagorean orthogonality `‖su3Mat u - 1‖² = ‖su3SkewPart u‖² + ‖su3QuadPart u‖²`. -/
lemma su3_frob_sq_eq_skew_sq_add_quad_sq (u : G3) :
    ‖su3Mat u - 1‖ ^ 2 = ‖su3SkewPart u‖ ^ 2 + ‖su3QuadPart u‖ ^ 2 := by
  rw [← su3SkewPart_add_su3QuadPart u, frob_norm_add_sq,
    frobInner_skew_herm_zero (su3SkewPart_star u) (su3QuadPart_star u)]
  ring

lemma su3SkewPart_norm_le (u : G3) : ‖su3SkewPart u‖ ≤ ‖su3Mat u - 1‖ := by
  have h := su3_frob_sq_eq_skew_sq_add_quad_sq u
  have hsq : ‖su3SkewPart u‖ ^ 2 ≤ ‖su3Mat u - 1‖ ^ 2 := by nlinarith [sq_nonneg ‖su3QuadPart u‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

lemma su3QuadPart_norm_le_half_sq (u : G3) :
    ‖su3QuadPart u‖ ≤ (1 / 2 : ℝ) * ‖su3Mat u - 1‖ ^ 2 := by
  rw [su3QuadPart_eq_neg_half_mul]
  have hsmul : ‖((-(1 / 2 : ℝ)) : ℂ) • (star (su3Mat u - 1) * (su3Mat u - 1))‖ =
      (1 / 2 : ℝ) * ‖star (su3Mat u - 1) * (su3Mat u - 1)‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num)]
  rw [hsmul]
  calc (1 / 2 : ℝ) * ‖star (su3Mat u - 1) * (su3Mat u - 1)‖
      ≤ (1 / 2 : ℝ) * (‖star (su3Mat u - 1)‖ * ‖su3Mat u - 1‖) :=
        mul_le_mul_of_nonneg_left (frob_mul_le _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * ‖su3Mat u - 1‖ ^ 2 := by rw [frob_norm_star, sq]

/-- Exact skew-Hermitian product split: `2 * (X * Y) = (X * Y + Y * X) + (X * Y - Y * X)`,
where `X * Y + Y * X` is Hermitian (`star = +self`) and `X * Y - Y * X` is skew-Hermitian! -/
private lemma star_skew_anticomm {X Y : M3} (hX : star X = -X) (hY : star Y = -Y) :
    star (X * Y + Y * X) = X * Y + Y * X := by
  rw [star_add, star_mul, star_mul, hX, hY, neg_mul, mul_neg, neg_neg,
    neg_mul, mul_neg, neg_neg, add_comm]

private lemma frobInner_skew_mul_eq_half_comm {F X Y : M3}
    (hF : star F = -F) (hX : star X = -X) (hY : star Y = -Y) :
    2 * frobInner F (X * Y) = frobInner F (X * Y - Y * X) := by
  have hsplit : ((2 : ℝ) : ℂ) • (X * Y) = (X * Y + Y * X) + (X * Y - Y * X) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.ofReal_ofNat]
    ring
  have h1 : 2 * frobInner F (X * Y) = frobInner F (((2 : ℝ) : ℂ) • (X * Y)) :=
    (frobInner_smul_real_right 2 F (X * Y)).symm
  rw [h1, hsplit, frobInner_add_right,
    frobInner_skew_herm_zero hF (star_skew_anticomm hX hY), zero_add]

/-- Exact plaquette norm equality `‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖ = ‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖`. -/
private lemma frob_plaq_sub_one_eq_mul_sub_mul (u₁ u₂ u₃ u₄ : G3) :
    ‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖ =
      ‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ := by
  have hmul : (su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1) * su3Mat (u₄ * u₃) =
      su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃ := by
    have hgp : (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) * (u₄ * u₃) = u₁ * u₂ := by group
    rw [Matrix.sub_mul, Matrix.one_mul]
    have h1 : su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) * su3Mat (u₄ * u₃) = su3Mat (u₁ * u₂) := by
      change su3Mat ((u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) * (u₄ * u₃)) = su3Mat (u₁ * u₂)
      rw [hgp]
    rw [h1]; rfl
  rw [← frob_norm_mul_right_su3' _ (u₄ * u₃), hmul]

/-- Pure algebraic expansion of `(1 + X₁ + Q₁)(1 + X₂ + Q₂) - (1 + X₄ + Q₄)(1 + X₃ + Q₃)`. -/
private lemma plaq_diff_exact_expansion (X₁ X₂ X₃ X₄ Q₁ Q₂ Q₃ Q₄ : M3) :
    (1 + X₁ + Q₁) * (1 + X₂ + Q₂) - (1 + X₄ + Q₄) * (1 + X₃ + Q₃) =
      (X₁ + X₂ - X₃ - X₄) +
      ((Q₁ + Q₂ - Q₃ - Q₄) + (X₁ * X₂ - X₄ * X₃)) +
      (X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃ - Q₄ * X₃ - Q₄ * Q₃) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  abel

/-- **Theorem 1A (EXACT `SU(3)` PLAQUETTE CUBIC/QUARTIC NON-GAUSSIAN REMAINDER):**
For EVERY `0 ≤ r ≤ 1` and EVERY `u₁, u₂, u₃, u₄ ∈ SU(3)` in `frobBall r`:
  `|plaqDefect(u₁ u₂ u₃⁻¹ u₄⁻¹) - (1/6) ‖X₁ + X₂ - X₃ - X₄‖_F²| ≤ (4/3) r³ + (83/8) r⁴`!
Both linear (`O(r)`) and quadratic (`O(r²)`) terms are absorbed 100% EXACTLY into the Gaussian
quadratic form `(1/6) ‖X₁ + X₂ - X₃ - X₄‖_F²`, while Hermitian curvature cancels identically
and self-commutator orthogonality (`Tr(X [X, Y]) = 0`) halves the cubic Yang–Mills vertex! -/
theorem su3_plaqDefect_gaussian_cubic_remainder {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (u₁ u₂ u₃ u₄ : G3)
    (h1 : ‖su3Mat u₁ - 1‖ ≤ r) (h2 : ‖su3Mat u₂ - 1‖ ≤ r)
    (h3 : ‖su3Mat u₃ - 1‖ ≤ r) (h4 : ‖su3Mat u₄ - 1‖ ≤ r) :
    |((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) -
        (1 / 6 : ℝ) * ‖su3SkewPart u₁ + su3SkewPart u₂ - su3SkewPart u₃ - su3SkewPart u₄‖ ^ 2| ≤
      (4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4 := by
  rw [one_sub_normalizedTrace_eq_frob_sq, frob_plaq_sub_one_eq_mul_sub_mul]
  set X₁ := su3SkewPart u₁; set X₂ := su3SkewPart u₂
  set X₃ := su3SkewPart u₃; set X₄ := su3SkewPart u₄
  set Q₁ := su3QuadPart u₁; set Q₂ := su3QuadPart u₂
  set Q₃ := su3QuadPart u₃; set Q₄ := su3QuadPart u₄
  have hX1 : ‖X₁‖ ≤ r := (su3SkewPart_norm_le u₁).trans h1
  have hX2 : ‖X₂‖ ≤ r := (su3SkewPart_norm_le u₂).trans h2
  have hX3 : ‖X₃‖ ≤ r := (su3SkewPart_norm_le u₃).trans h3
  have hX4 : ‖X₄‖ ≤ r := (su3SkewPart_norm_le u₄).trans h4
  have hQ1 : ‖Q₁‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by norm_num))
  have hQ2 : ‖Q₂‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₂).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by norm_num))
  have hQ3 : ‖Q₃‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₃).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by norm_num))
  have hQ4 : ‖Q₄‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₄).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) (by norm_num))
  set F : M3 := X₁ + X₂ - X₃ - X₄
  set Qsum : M3 := Q₁ + Q₂ - Q₃ - Q₄
  set D₂ : M3 := Qsum + (X₁ * X₂ - X₄ * X₃)
  set D₃ : M3 := X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃ - Q₄ * X₃ - Q₄ * Q₃
  have hdiff : su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃ = F + (D₂ + D₃) := by
    rw [su3Mat_eq_one_add_skew_add_quad u₁, su3Mat_eq_one_add_skew_add_quad u₂,
      su3Mat_eq_one_add_skew_add_quad u₃, su3Mat_eq_one_add_skew_add_quad u₄,
      plaq_diff_exact_expansion]
    dsimp [F, Qsum, D₂, D₃]
    abel
  have hsq_eq : ‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2 =
      2 * frobInner F D₂ + 2 * frobInner F D₃ + ‖D₂ + D₃‖ ^ 2 := by
    rw [hdiff, frob_norm_add_sq, frobInner_add_right]; ring
  -- 1) Exact skew-Hermitian cancellation on `2 * frobInner F D₂`:
  have hF_star : star F = -F := by
    dsimp [F]
    rw [star_sub, star_sub, star_add, su3SkewPart_star, su3SkewPart_star,
      su3SkewPart_star, su3SkewPart_star]
    abel
  have hQsum_star : star Qsum = Qsum := by
    dsimp [Qsum]
    rw [star_sub, star_sub, star_add, su3QuadPart_star, su3QuadPart_star,
      su3QuadPart_star, su3QuadPart_star]
  have hcubic_eq : 2 * frobInner F D₂ =
      -(frobInner (X₃ + X₄) (X₁ * X₂ - X₂ * X₁) + frobInner (X₁ + X₂) (X₄ * X₃ - X₃ * X₄)) := by
    dsimp [D₂]
    rw [frobInner_add_right, frobInner_skew_herm_zero hF_star hQsum_star, zero_add,
      frobInner_sub_right, mul_sub,
      frobInner_skew_mul_eq_half_comm hF_star (su3SkewPart_star u₁) (su3SkewPart_star u₂),
      frobInner_skew_mul_eq_half_comm hF_star (su3SkewPart_star u₄) (su3SkewPart_star u₃)]
    have hF1 : F = (X₁ + X₂) - (X₃ + X₄) := by dsimp [F]; abel
    rw [hF1, frobInner_sub_left, frobInner_sub_left,
      frobInner_add_left X₁ X₂ (X₁ * X₂ - X₂ * X₁),
      frobInner_skew_comm_self_zero (su3SkewPart_star u₁),
      frobInner_skew_comm_other_zero (su3SkewPart_star u₂),
      frobInner_add_left X₃ X₄ (X₄ * X₃ - X₃ * X₄),
      frobInner_skew_comm_other_zero (su3SkewPart_star u₃),
      frobInner_skew_comm_self_zero (su3SkewPart_star u₄)]
    ring
  have hcomm_le (A B : M3) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) : ‖A * B - B * A‖ ≤ 2 * r ^ 2 := by
    calc ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (frob_mul_le _ _) (frob_mul_le _ _)
      _ ≤ r * r + r * r := add_le_add (mul_le_mul hA hB (norm_nonneg _) hr0)
                                      (mul_le_mul hB hA (norm_nonneg _) hr0)
      _ = 2 * r ^ 2 := by ring
  have hcubic_bd : |2 * frobInner F D₂| ≤ 8 * r ^ 3 := by
    rw [hcubic_eq, abs_neg]
    have h12 : |frobInner (X₃ + X₄) (X₁ * X₂ - X₂ * X₁)| ≤ 4 * r ^ 3 := by
      have hn1 : ‖X₃ + X₄‖ ≤ 2 * r := (norm_add_le _ _).trans (by linarith)
      have hn2 : ‖X₁ * X₂ - X₂ * X₁‖ ≤ 2 * r ^ 2 := hcomm_le X₁ X₂ hX1 hX2
      calc |frobInner (X₃ + X₄) (X₁ * X₂ - X₂ * X₁)|
          ≤ ‖X₃ + X₄‖ * ‖X₁ * X₂ - X₂ * X₁‖ := frobInner_abs_le _ _
        _ ≤ (2 * r) * (2 * r ^ 2) := mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
        _ = 4 * r ^ 3 := by ring
    have h34 : |frobInner (X₁ + X₂) (X₄ * X₃ - X₃ * X₄)| ≤ 4 * r ^ 3 := by
      have hn1 : ‖X₁ + X₂‖ ≤ 2 * r := (norm_add_le _ _).trans (by linarith)
      have hn2 : ‖X₄ * X₃ - X₃ * X₄‖ ≤ 2 * r ^ 2 := hcomm_le X₄ X₃ hX4 hX3
      calc |frobInner (X₁ + X₂) (X₄ * X₃ - X₃ * X₄)|
          ≤ ‖X₁ + X₂‖ * ‖X₄ * X₃ - X₃ * X₄‖ := frobInner_abs_le _ _
        _ ≤ (2 * r) * (2 * r ^ 2) := mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
        _ = 4 * r ^ 3 := by ring
    exact (abs_add_le _ _).trans (by linarith)
  -- 2) Norm bounds on `F`, `D₂`, `D₃`:
  have hF_bd : ‖F‖ ≤ 4 * r := by
    dsimp [F]
    calc ‖X₁ + X₂ - X₃ - X₄‖
        ≤ ‖X₁ + X₂ - X₃‖ + ‖X₄‖ := norm_sub_le _ _
      _ ≤ (‖X₁ + X₂‖ + ‖X₃‖) + ‖X₄‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖X₁‖ + ‖X₂‖) + ‖X₃‖) + ‖X₄‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ 4 * r := by linarith
  have hD₂_bd : ‖D₂‖ ≤ 4 * r ^ 2 := by
    dsimp [D₂, Qsum]
    have hQ : ‖Q₁ + Q₂ - Q₃ - Q₄‖ ≤ 2 * r ^ 2 := by
      calc ‖Q₁ + Q₂ - Q₃ - Q₄‖
          ≤ ‖Q₁ + Q₂ - Q₃‖ + ‖Q₄‖ := norm_sub_le _ _
        _ ≤ (‖Q₁ + Q₂‖ + ‖Q₃‖) + ‖Q₄‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((‖Q₁‖ + ‖Q₂‖) + ‖Q₃‖) + ‖Q₄‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ 2 * r ^ 2 := by linarith
    have hXX : ‖X₁ * X₂ - X₄ * X₃‖ ≤ 2 * r ^ 2 := by
      calc ‖X₁ * X₂ - X₄ * X₃‖ ≤ ‖X₁ * X₂‖ + ‖X₄ * X₃‖ := norm_sub_le _ _
        _ ≤ ‖X₁‖ * ‖X₂‖ + ‖X₄‖ * ‖X₃‖ := add_le_add (frob_mul_le _ _) (frob_mul_le _ _)
        _ ≤ r * r + r * r := add_le_add (mul_le_mul hX1 hX2 (norm_nonneg _) hr0)
                                        (mul_le_mul hX4 hX3 (norm_nonneg _) hr0)
        _ = 2 * r ^ 2 := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hD₃_bd : ‖D₃‖ ≤ 2 * r ^ 3 + (1 / 2 : ℝ) * r ^ 4 := by
    dsimp [D₃]
    have mXQ (X Q : M3) (hX : ‖X‖ ≤ r) (hQ : ‖Q‖ ≤ (1 / 2 : ℝ) * r ^ 2) :
        ‖X * Q‖ ≤ (1 / 2 : ℝ) * r ^ 3 := by
      calc ‖X * Q‖ ≤ ‖X‖ * ‖Q‖ := frob_mul_le _ _
        _ ≤ r * ((1 / 2 : ℝ) * r ^ 2) := mul_le_mul hX hQ (norm_nonneg _) hr0
        _ = (1 / 2 : ℝ) * r ^ 3 := by ring
    have mQX (Q X : M3) (hQ : ‖Q‖ ≤ (1 / 2 : ℝ) * r ^ 2) (hX : ‖X‖ ≤ r) :
        ‖Q * X‖ ≤ (1 / 2 : ℝ) * r ^ 3 := by
      calc ‖Q * X‖ ≤ ‖Q‖ * ‖X‖ := frob_mul_le _ _
        _ ≤ ((1 / 2 : ℝ) * r ^ 2) * r := mul_le_mul hQ hX (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * r ^ 3 := by ring
    have mQQ (Qa Qb : M3) (hQa : ‖Qa‖ ≤ (1 / 2 : ℝ) * r ^ 2) (hQb : ‖Qb‖ ≤ (1 / 2 : ℝ) * r ^ 2) :
        ‖Qa * Qb‖ ≤ (1 / 4 : ℝ) * r ^ 4 := by
      calc ‖Qa * Qb‖ ≤ ‖Qa‖ * ‖Qb‖ := frob_mul_le _ _
        _ ≤ ((1 / 2 : ℝ) * r ^ 2) * ((1 / 2 : ℝ) * r ^ 2) :=
          mul_le_mul hQa hQb (norm_nonneg _) (by positivity)
        _ = (1 / 4 : ℝ) * r ^ 4 := by ring
    have t1 := mXQ X₁ Q₂ hX1 hQ2
    have t2 := mQX Q₁ X₂ hQ1 hX2
    have t3 := mQQ Q₁ Q₂ hQ1 hQ2
    have t4 := mXQ X₄ Q₃ hX4 hQ3
    have t5 := mQX Q₄ X₃ hQ4 hX3
    have t6 := mQQ Q₄ Q₃ hQ4 hQ3
    calc ‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃ - Q₄ * X₃ - Q₄ * Q₃‖
        ≤ ‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃ - Q₄ * X₃‖ + ‖Q₄ * Q₃‖ := norm_sub_le _ _
      _ ≤ (‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃‖ + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂‖ + ‖X₄ * Q₃‖) + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖X₁ * Q₂ + Q₁ * X₂‖ + ‖Q₁ * Q₂‖) + ‖X₄ * Q₃‖) + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ((((‖X₁ * Q₂‖ + ‖Q₁ * X₂‖) + ‖Q₁ * Q₂‖) + ‖X₄ * Q₃‖) + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
      _ ≤ 2 * r ^ 3 + (1 / 2 : ℝ) * r ^ 4 := by linarith
  have hFD₃_bd : |2 * frobInner F D₃| ≤ 20 * r ^ 4 := by
    have h1' : |2 * frobInner F D₃| = 2 * |frobInner F D₃| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    rw [h1']
    have hr5 : r ^ 5 ≤ r ^ 4 := by nlinarith [pow_nonneg hr0 4]
    calc 2 * |frobInner F D₃|
        ≤ 2 * (‖F‖ * ‖D₃‖) := mul_le_mul_of_nonneg_left (frobInner_abs_le _ _) (by norm_num)
      _ ≤ 2 * ((4 * r) * (2 * r ^ 3 + (1 / 2 : ℝ) * r ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hF_bd hD₃_bd (norm_nonneg _) (by positivity)) (by norm_num)
      _ = 16 * r ^ 4 + 4 * r ^ 5 := by ring
      _ ≤ 20 * r ^ 4 := by linarith
  have hD₂₃_sq : ‖D₂ + D₃‖ ^ 2 ≤ (169 / 4 : ℝ) * r ^ 4 := by
    have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have hr4 : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have hnorm : ‖D₂ + D₃‖ ≤ (13 / 2 : ℝ) * r ^ 2 := by
      calc ‖D₂ + D₃‖ ≤ ‖D₂‖ + ‖D₃‖ := norm_add_le _ _
        _ ≤ 4 * r ^ 2 + (2 * r ^ 3 + (1 / 2 : ℝ) * r ^ 4) := add_le_add hD₂_bd hD₃_bd
        _ ≤ (13 / 2 : ℝ) * r ^ 2 := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith [show ((13 / 2 : ℝ) * r ^ 2) ^ 2 = (169 / 4 : ℝ) * r ^ 4 by ring]
  -- Combine & divide by 6:
  have hnum : |‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2| ≤
      8 * r ^ 3 + (249 / 4 : ℝ) * r ^ 4 := by
    rw [hsq_eq]
    calc |2 * frobInner F D₂ + 2 * frobInner F D₃ + ‖D₂ + D₃‖ ^ 2|
        ≤ |2 * frobInner F D₂ + 2 * frobInner F D₃| + |‖D₂ + D₃‖ ^ 2| := abs_add_le _ _
      _ ≤ (|2 * frobInner F D₂| + |2 * frobInner F D₃|) + ‖D₂ + D₃‖ ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg ‖D₂ + D₃‖)]
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (8 * r ^ 3 + 20 * r ^ 4) + (169 / 4 : ℝ) * r ^ 4 :=
          add_le_add (add_le_add hcubic_bd hFD₃_bd) hD₂₃_sq
      _ = 8 * r ^ 3 + (249 / 4 : ℝ) * r ^ 4 := by ring
  have hfactor : (1 / 6 : ℝ) * ‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 -
      (1 / 6 : ℝ) * ‖F‖ ^ 2 =
      (1 / 6 : ℝ) * (‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 6 : ℝ) * |‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2|
      ≤ (1 / 6 : ℝ) * (8 * r ^ 3 + (249 / 4 : ℝ) * r ^ 4) :=
        mul_le_mul_of_nonneg_left hnum (by norm_num)
    _ = (4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4 := by ring

/-- **Theorem 1B (EXACT COVARIANT PARALLEL-TRANSPORTED BACKGROUND-FIELD CUBIC/QUARTIC REMAINDER):**
For ANY arbitrary coarse background link `b₀ ∈ SU(3)` (even far from `I₃`!) and any face-bridge
links `b₁, b₂, u₁, u₂ ∈ SU(3)` whose **relative parallel-transported curvature** lies in `frobBall r`
(`‖b₁ b₀⁻¹ - 1‖ ≤ r`, `‖b₂ b₀⁻¹ - 1‖ ≤ r`, `‖u₁ - 1‖ ≤ r`, `‖u₂ - 1‖ ≤ r`):
  `|plaqDefect(b₁ u₁ b₂⁻¹ u₂⁻¹) - (1/6) ‖X(b₁ b₀⁻¹) + b₀ X(u₁) b₀⁻¹ - X(b₂ b₀⁻¹) - X(u₂)‖_F²|
     ≤ (4/3) r³ + (83/8) r⁴`! -/
theorem su3_face_plaq_covariant_cubic_remainder {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (b₀ b₁ b₂ u₁ u₂ : G3)
    (hb1 : ‖su3Mat (b₁ * b₀⁻¹) - 1‖ ≤ r) (hb2 : ‖su3Mat (b₂ * b₀⁻¹) - 1‖ ≤ r)
    (hu1 : ‖su3Mat u₁ - 1‖ ≤ r) (hu2 : ‖su3Mat u₂ - 1‖ ≤ r) :
    |((1 : ℝ) - normalizedTrace (b₁ * (u₁ * (b₂⁻¹ * u₂⁻¹)))) -
        (1 / 6 : ℝ) * ‖su3SkewPart (b₁ * b₀⁻¹) +
          (su3Mat b₀ * su3SkewPart u₁ * star (su3Mat b₀)) -
          su3SkewPart (b₂ * b₀⁻¹) - su3SkewPart u₂‖ ^ 2| ≤
      (4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4 := by
  have hgp : b₁ * (u₁ * (b₂⁻¹ * u₂⁻¹)) =
      (b₁ * b₀⁻¹) * ((b₀ * u₁ * b₀⁻¹) * ((b₂ * b₀⁻¹)⁻¹ * u₂⁻¹)) := by group
  have hconj_norm : ‖su3Mat (b₀ * u₁ * b₀⁻¹) - 1‖ = ‖su3Mat u₁ - 1‖ := by
    have h1 : su3Mat (b₀ * u₁ * b₀⁻¹) - 1 = su3Mat b₀ * (su3Mat u₁ - 1) * star (su3Mat b₀) := by
      have hbb : su3Mat b₀ * star (su3Mat b₀) = 1 := b₀.val.prop.2
      change su3Mat b₀ * su3Mat u₁ * star (su3Mat b₀) - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hbb]
    rw [h1, show star (su3Mat b₀) = su3Mat b₀⁻¹ from rfl,
      frob_norm_mul_right_su3' _ b₀⁻¹, frob_norm_mul_left_su3 b₀]
  rw [hgp, ← su3SkewPart_conj b₀ u₁]
  exact su3_plaqDefect_gaussian_cubic_remainder hr0 hr1
    (b₁ * b₀⁻¹) (b₀ * u₁ * b₀⁻¹) (b₂ * b₀⁻¹) u₂ hb1 (hconj_norm.le.trans hu1) hb2 hu2

/-- **Theorem 1C (EXACT ABELIAN / COMMUTING QUARTIC CANCELLATION):**
Whenever the skew-Hermitian tangent coordinates commute (`[X₁, X₂] = 0` and `[X₄, X₃] = 0`),
the cubic `(4/3) r³` Yang–Mills vertex vanishes IDENTICALLY, leaving a pure `O(r⁴)` quartic remainder! -/
theorem su3_plaqDefect_commuting_quartic_remainder {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (u₁ u₂ u₃ u₄ : G3)
    (h1 : ‖su3Mat u₁ - 1‖ ≤ r) (h2 : ‖su3Mat u₂ - 1‖ ≤ r)
    (h3 : ‖su3Mat u₃ - 1‖ ≤ r) (h4 : ‖su3Mat u₄ - 1‖ ≤ r)
    (hcomm12 : su3SkewPart u₁ * su3SkewPart u₂ = su3SkewPart u₂ * su3SkewPart u₁)
    (hcomm43 : su3SkewPart u₄ * su3SkewPart u₃ = su3SkewPart u₃ * su3SkewPart u₄) :
    |((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) -
        (1 / 6 : ℝ) * ‖su3SkewPart u₁ + su3SkewPart u₂ - su3SkewPart u₃ - su3SkewPart u₄‖ ^ 2| ≤
      (83 / 8 : ℝ) * r ^ 4 := by
  rw [one_sub_normalizedTrace_eq_frob_sq, frob_plaq_sub_one_eq_mul_sub_mul]
  set X₁ := su3SkewPart u₁; set X₂ := su3SkewPart u₂
  set X₃ := su3SkewPart u₃; set X₄ := su3SkewPart u₄
  set Q₁ := su3QuadPart u₁; set Q₂ := su3QuadPart u₂
  set Q₃ := su3QuadPart u₃; set Q₄ := su3QuadPart u₄
  have hX1 : ‖X₁‖ ≤ r := (su3SkewPart_norm_le u₁).trans h1
  have hX2 : ‖X₂‖ ≤ r := (su3SkewPart_norm_le u₂).trans h2
  have hX3 : ‖X₃‖ ≤ r := (su3SkewPart_norm_le u₃).trans h3
  have hX4 : ‖X₄‖ ≤ r := (su3SkewPart_norm_le u₄).trans h4
  have hQ1 : ‖Q₁‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by norm_num))
  have hQ2 : ‖Q₂‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₂).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by norm_num))
  have hQ3 : ‖Q₃‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₃).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by norm_num))
  have hQ4 : ‖Q₄‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    (su3QuadPart_norm_le_half_sq u₄).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) (by norm_num))
  set F : M3 := X₁ + X₂ - X₃ - X₄
  set Qsum : M3 := Q₁ + Q₂ - Q₃ - Q₄
  set D₂ : M3 := Qsum + (X₁ * X₂ - X₄ * X₃)
  set D₃ : M3 := X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃ - Q₄ * X₃ - Q₄ * Q₃
  have hdiff : su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃ = F + (D₂ + D₃) := by
    rw [su3Mat_eq_one_add_skew_add_quad u₁, su3Mat_eq_one_add_skew_add_quad u₂,
      su3Mat_eq_one_add_skew_add_quad u₃, su3Mat_eq_one_add_skew_add_quad u₄,
      plaq_diff_exact_expansion]
    dsimp [F, Qsum, D₂, D₃]; abel
  have hsq_eq : ‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2 =
      2 * frobInner F D₂ + 2 * frobInner F D₃ + ‖D₂ + D₃‖ ^ 2 := by
    rw [hdiff, frob_norm_add_sq, frobInner_add_right]; ring
  have hF_star : star F = -F := by
    dsimp [F]
    rw [star_sub, star_sub, star_add, su3SkewPart_star, su3SkewPart_star,
      su3SkewPart_star, su3SkewPart_star]; abel
  have hQsum_star : star Qsum = Qsum := by
    dsimp [Qsum]
    rw [star_sub, star_sub, star_add, su3QuadPart_star, su3QuadPart_star,
      su3QuadPart_star, su3QuadPart_star]
  have hcubic_zero : 2 * frobInner F D₂ = 0 := by
    dsimp [D₂]
    rw [frobInner_add_right, frobInner_skew_herm_zero hF_star hQsum_star, zero_add,
      frobInner_sub_right, mul_sub,
      frobInner_skew_mul_eq_half_comm hF_star (su3SkewPart_star u₁) (su3SkewPart_star u₂),
      frobInner_skew_mul_eq_half_comm hF_star (su3SkewPart_star u₄) (su3SkewPart_star u₃),
      hcomm12, hcomm43, sub_self, sub_self, sub_self]
  have hF_bd : ‖F‖ ≤ 4 * r := by
    dsimp [F]
    calc ‖X₁ + X₂ - X₃ - X₄‖
        ≤ ‖X₁ + X₂ - X₃‖ + ‖X₄‖ := norm_sub_le _ _
      _ ≤ (‖X₁ + X₂‖ + ‖X₃‖) + ‖X₄‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖X₁‖ + ‖X₂‖) + ‖X₃‖) + ‖X₄‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ 4 * r := by linarith
  have hD₂_bd : ‖D₂‖ ≤ 4 * r ^ 2 := by
    dsimp [D₂, Qsum]
    have hQ : ‖Q₁ + Q₂ - Q₃ - Q₄‖ ≤ 2 * r ^ 2 := by
      calc ‖Q₁ + Q₂ - Q₃ - Q₄‖
          ≤ ‖Q₁ + Q₂ - Q₃‖ + ‖Q₄‖ := norm_sub_le _ _
        _ ≤ (‖Q₁ + Q₂‖ + ‖Q₃‖) + ‖Q₄‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((‖Q₁‖ + ‖Q₂‖) + ‖Q₃‖) + ‖Q₄‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ 2 * r ^ 2 := by linarith
    have hXX : ‖X₁ * X₂ - X₄ * X₃‖ ≤ 2 * r ^ 2 := by
      calc ‖X₁ * X₂ - X₄ * X₃‖ ≤ ‖X₁ * X₂‖ + ‖X₄ * X₃‖ := norm_sub_le _ _
        _ ≤ ‖X₁‖ * ‖X₂‖ + ‖X₄‖ * ‖X₃‖ := add_le_add (frob_mul_le _ _) (frob_mul_le _ _)
        _ ≤ r * r + r * r := add_le_add (mul_le_mul hX1 hX2 (norm_nonneg _) hr0)
                                        (mul_le_mul hX4 hX3 (norm_nonneg _) hr0)
        _ = 2 * r ^ 2 := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hD₃_bd : ‖D₃‖ ≤ 2 * r ^ 3 + (1 / 2 : ℝ) * r ^ 4 := by
    dsimp [D₃]
    have mXQ (X Q : M3) (hX : ‖X‖ ≤ r) (hQ : ‖Q‖ ≤ (1 / 2 : ℝ) * r ^ 2) :
        ‖X * Q‖ ≤ (1 / 2 : ℝ) * r ^ 3 :=
      (frob_mul_le _ _).trans ((mul_le_mul hX hQ (norm_nonneg _) hr0).trans_eq (by ring))
    have mQX (Q X : M3) (hQ : ‖Q‖ ≤ (1 / 2 : ℝ) * r ^ 2) (hX : ‖X‖ ≤ r) :
        ‖Q * X‖ ≤ (1 / 2 : ℝ) * r ^ 3 :=
      (frob_mul_le _ _).trans ((mul_le_mul hQ hX (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have mQQ (Qa Qb : M3) (hQa : ‖Qa‖ ≤ (1 / 2 : ℝ) * r ^ 2) (hQb : ‖Qb‖ ≤ (1 / 2 : ℝ) * r ^ 2) :
        ‖Qa * Qb‖ ≤ (1 / 4 : ℝ) * r ^ 4 :=
      (frob_mul_le _ _).trans ((mul_le_mul hQa hQb (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have t1 := mXQ X₁ Q₂ hX1 hQ2
    have t2 := mQX Q₁ X₂ hQ1 hX2
    have t3 := mQQ Q₁ Q₂ hQ1 hQ2
    have t4 := mXQ X₄ Q₃ hX4 hQ3
    have t5 := mQX Q₄ X₃ hQ4 hX3
    have t6 := mQQ Q₄ Q₃ hQ4 hQ3
    calc ‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃ - Q₄ * X₃ - Q₄ * Q₃‖
        ≤ ‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃ - Q₄ * X₃‖ + ‖Q₄ * Q₃‖ := norm_sub_le _ _
      _ ≤ (‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂ - X₄ * Q₃‖ + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖X₁ * Q₂ + Q₁ * X₂ + Q₁ * Q₂‖ + ‖X₄ * Q₃‖) + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖X₁ * Q₂ + Q₁ * X₂‖ + ‖Q₁ * Q₂‖) + ‖X₄ * Q₃‖) + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ((((‖X₁ * Q₂‖ + ‖Q₁ * X₂‖) + ‖Q₁ * Q₂‖) + ‖X₄ * Q₃‖) + ‖Q₄ * X₃‖) + ‖Q₄ * Q₃‖ :=
          add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
      _ ≤ 2 * r ^ 3 + (1 / 2 : ℝ) * r ^ 4 := by linarith
  have hFD₃_bd : |2 * frobInner F D₃| ≤ 20 * r ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hr5 : r ^ 5 ≤ r ^ 4 := by nlinarith [pow_nonneg hr0 4]
    calc 2 * |frobInner F D₃|
        ≤ 2 * (‖F‖ * ‖D₃‖) := mul_le_mul_of_nonneg_left (frobInner_abs_le _ _) (by norm_num)
      _ ≤ 2 * ((4 * r) * (2 * r ^ 3 + (1 / 2 : ℝ) * r ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hF_bd hD₃_bd (norm_nonneg _) (by positivity)) (by norm_num)
      _ = 16 * r ^ 4 + 4 * r ^ 5 := by ring
      _ ≤ 20 * r ^ 4 := by linarith
  have hD₂₃_sq : ‖D₂ + D₃‖ ^ 2 ≤ (169 / 4 : ℝ) * r ^ 4 := by
    have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have hr4 : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have hnorm : ‖D₂ + D₃‖ ≤ (13 / 2 : ℝ) * r ^ 2 :=
      (norm_add_le _ _).trans (by linarith)
    linarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
      show ((13 / 2 : ℝ) * r ^ 2) ^ 2 = (169 / 4 : ℝ) * r ^ 4 by ring]
  have hnum : |‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2| ≤
      (249 / 4 : ℝ) * r ^ 4 := by
    rw [hsq_eq, hcubic_zero, zero_add]
    calc |2 * frobInner F D₃ + ‖D₂ + D₃‖ ^ 2|
        ≤ |2 * frobInner F D₃| + |‖D₂ + D₃‖ ^ 2| := abs_add_le _ _
      _ = |2 * frobInner F D₃| + ‖D₂ + D₃‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖D₂ + D₃‖)]
      _ ≤ 20 * r ^ 4 + (169 / 4 : ℝ) * r ^ 4 := add_le_add hFD₃_bd hD₂₃_sq
      _ = (249 / 4 : ℝ) * r ^ 4 := by ring
  have hfactor : (1 / 6 : ℝ) * ‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 -
      (1 / 6 : ℝ) * ‖F‖ ^ 2 =
      (1 / 6 : ℝ) * (‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 6 : ℝ) * |‖su3Mat u₁ * su3Mat u₂ - su3Mat u₄ * su3Mat u₃‖ ^ 2 - ‖F‖ ^ 2|
      ≤ (1 / 6 : ℝ) * ((249 / 4 : ℝ) * r ^ 4) := mul_le_mul_of_nonneg_left hnum (by norm_num)
    _ = (83 / 8 : ℝ) * r ^ 4 := by ring

/-! ## 2. Exact `2⁴`-Block Full Gaussian + Non-Gaussian Remainder Action Split on `(2M)⁴` -/

/-- Exact Gaussian quadratic plaquette energy `(1/6) ‖d₁ X(U)_p‖_F²` in `su3SkewPart` tangent coordinates. -/
def plaqQuadGaussian (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (x : Site (evenSide M)) (α γ : Axis) : ℝ :=
  (1 / 6 : ℝ) * ‖su3SkewPart (U (x, α)) + su3SkewPart (U (x + Pi.single α 1, γ)) -
    su3SkewPart (U (x + Pi.single γ 1, α)) - su3SkewPart (U (x, γ))‖ ^ 2

/-- Exact cubic/quartic non-Gaussian plaquette remainder `plaqDefect - plaqQuadGaussian`. -/
def plaqNonGaussRem (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (x : Site (evenSide M)) (α γ : Axis) : ℝ :=
  plaqDefect U x α γ - plaqQuadGaussian M U x α γ

/-- Exact `24`-plaquette interior Gaussian quadratic form for block `y`. -/
def blockIntQuadGaussian (M : ℕ+) (y : Site M) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2),
    plaqQuadGaussian M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2

/-- Exact `24`-plaquette interior non-Gaussian remainder for block `y`. -/
def blockIntNonGaussRem (M : ℕ+) (y : Site M) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2),
    plaqNonGaussRem M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2

/-- Exact `12`-plaquette face-bridge Gaussian quadratic form across coarse face `e = (y, μ)`. -/
def faceBridgeQuadGaussian (M : ℕ+) (e : Site M × Axis)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2),
    plaqQuadGaussian M (embedSplit M W_int W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2

/-- Exact `12`-plaquette face-bridge cubic/quartic non-Gaussian remainder across coarse face `e = (y, μ)`. -/
def faceBridgeNonGaussRem (M : ℕ+) (e : Site M × Axis)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2),
    plaqNonGaussRem M (embedSplit M W_int W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2

/-- Exact `24`-plaquette corner Gaussian quadratic form for block `y` (depends ONLY on `W_bdy`). -/
def blockCornerQuadGaussian (M : ℕ+) (y : Site M)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockCornerPlaq q.1 q.2),
    plaqQuadGaussian M (embedSplit M W_int W_bdy) (blockFineSite M y q.1) q.2.val.1 q.2.val.2

/-- Exact `24`-plaquette corner non-Gaussian remainder for block `y` (depends ONLY on `W_bdy`). -/
def blockCornerNonGaussRem (M : ℕ+) (y : Site M)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockCornerPlaq q.1 q.2),
    plaqNonGaussRem M (embedSplit M W_int W_bdy) (blockFineSite M y q.1) q.2.val.1 q.2.val.2

/-- Every block plaquette `q : BlockOffset × Directions` falls into EXACTLY ONE of:
`isBlockInteriorPlaq` (`24`), `isBlockFaceBridgePlaqOn μ` (`4 × 12 = 48`), or `isBlockCornerPlaq` (`24`). -/
private lemma blockPlaq_exact_three_way_sum (f : BlockOffset × Directions → ℝ) :
    (∑ q : BlockOffset × Directions, f q) =
      (∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2), f q) +
      (∑ μ : Axis, ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn μ q.1 q.2), f q) +
      (∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockCornerPlaq q.1 q.2), f q) := by
  let S_int := Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2)
  let S_fb (μ : Axis) := Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn μ q.1 q.2)
  let S_cor := Finset.univ.filter (fun q : BlockOffset × Directions => isBlockCornerPlaq q.1 q.2)
  have hdisj_fb : ((Finset.univ : Finset Axis) : Set Axis).PairwiseDisjoint S_fb := by
    intro μ₁ _ μ₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hb1 := (Finset.mem_filter.mp h1).2
    have hb2 := (Finset.mem_filter.mp h2).2
    rcases hb1 with ⟨rfl, h11, h12⟩ | ⟨rfl, h11, h12⟩ <;>
    rcases hb2 with ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩
    · exact hne h20
    · rw [h11] at h21; exact absurd h21 (by decide)
    · rw [h11] at h21; exact absurd h21 (by decide)
    · exact hne h20
  rw [← Finset.sum_biUnion hdisj_fb]
  have hdisj1 : Disjoint S_int (Finset.univ.biUnion S_fb) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hi := (Finset.mem_filter.mp h1).2
    obtain ⟨μ, _, hμ⟩ := Finset.mem_biUnion.mp h2
    have hb := (Finset.mem_filter.mp hμ).2
    rcases hb with ⟨_, h1', _⟩ | ⟨_, _, h2'⟩
    · rw [hi.1] at h1'; exact absurd h1' (by decide)
    · rw [hi.2] at h2'; exact absurd h2' (by decide)
  have hdisj2 : Disjoint (S_int ∪ Finset.univ.biUnion S_fb) S_cor := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hc := (Finset.mem_filter.mp h2).2
    unfold isBlockCornerPlaq at hc
    rcases Finset.mem_union.mp h1 with hI | hF
    · have hi := (Finset.mem_filter.mp hI).2
      rw [hi.1] at hc; exact absurd hc.1 (by decide)
    · obtain ⟨μ, _, hμ⟩ := Finset.mem_biUnion.mp hF
      have hb := (Finset.mem_filter.mp hμ).2
      rcases hb with ⟨_, _, h0⟩ | ⟨_, h0, _⟩
      · rw [h0] at hc; exact absurd hc.2 (by decide)
      · rw [h0] at hc; exact absurd hc.1 (by decide)
  have huniv : S_int ∪ Finset.univ.biUnion S_fb ∪ S_cor = Finset.univ := by
    ext q; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, true_and, S_int, S_fb, S_cor]
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases hfin2 (q.1 q.2.val.1) with h1 | h1 <;> rcases hfin2 (q.1 q.2.val.2) with h2 | h2
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨q.2.val.2, Or.inr ⟨rfl, h1, h2⟩⟩)
    · exact Or.inl (Or.inr ⟨q.2.val.1, Or.inl ⟨rfl, h1, h2⟩⟩)
    · exact Or.inr ⟨h1, h2⟩
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, huniv]

/-- **Theorem 2A (EXACT `2⁴`-BLOCK FULL GAUSSIAN + NON-GAUSSIAN REMAINDER ACTION SPLIT ON `(2M)⁴`):**
Decomposes the FULL 4D `SU(3)` Wilson action on `(2M)⁴` identically into:
  (i) the coupled quadratic Gaussian action (`interior + face-bridge + corner`), plus
  (ii) strictly cubic/quartic non-Gaussian remainders (`interior + face-bridge + corner`),
absorbing BOTH linear face-bridge sources AND quadratic inter-block cross-terms into the Gaussian part! -/
theorem block_action_exact_gaussian_nongaussian_split (M : ℕ+)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3) :
    wilsonEnergy (embedSplit M W_int W_bdy) =
      ((∑ y : Site M, blockIntQuadGaussian M y (embedSplit M W_int W_bdy)) +
       (∑ e : Site M × Axis, faceBridgeQuadGaussian M e W_int W_bdy) +
       (∑ y : Site M, blockCornerQuadGaussian M y W_int W_bdy)) +
      ((∑ y : Site M, blockIntNonGaussRem M y (embedSplit M W_int W_bdy)) +
       (∑ e : Site M × Axis, faceBridgeNonGaussRem M e W_int W_bdy) +
       (∑ y : Site M, blockCornerNonGaussRem M y W_int W_bdy)) := by
  let U := embedSplit M W_int W_bdy
  have hsum_all : wilsonEnergy U =
      ∑ y : Site M, ∑ q : BlockOffset × Directions,
        plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 := by
    rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type,
      ← Equiv.sum_comp (blockSiteEquiv M), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => by rw [Fintype.sum_prod_type]; rfl
  have hpt (y : Site M) (q : BlockOffset × Directions) :
      plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 =
        plaqQuadGaussian M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 +
        plaqNonGaussRem M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 := by
    unfold plaqNonGaussRem; ring
  rw [hsum_all]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hG : (∑ y : Site M, ∑ q : BlockOffset × Directions,
        plaqQuadGaussian M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2) =
      (∑ y : Site M, blockIntQuadGaussian M y U) +
      (∑ e : Site M × Axis, faceBridgeQuadGaussian M e W_int W_bdy) +
      (∑ y : Site M, blockCornerQuadGaussian M y W_int W_bdy) := by
    simp_rw [blockPlaq_exact_three_way_sum, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type]
    rfl
  have hR : (∑ y : Site M, ∑ q : BlockOffset × Directions,
        plaqNonGaussRem M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2) =
      (∑ y : Site M, blockIntNonGaussRem M y U) +
      (∑ e : Site M × Axis, faceBridgeNonGaussRem M e W_int W_bdy) +
      (∑ y : Site M, blockCornerNonGaussRem M y W_int W_bdy) := by
    simp_rw [blockPlaq_exact_three_way_sum, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type]
    rfl
  rw [hG, hR]

/-- **Theorem 2B (STRICTLY CUBIC/QUARTIC `O(r³)` PER-FACE NON-GAUSSIAN REMAINDER BOUND — ZERO `O(r)`, ZERO `O(r²)`!):**
For EVERY coarse face `e = (y, μ)` and EVERY `0 ≤ r ≤ 1`, whenever the interior links of the two
adjacent blocks `e.1`, `e.1 + e_μ` AND the boundary-crossing links of block `e.1` lie in `frobBall r`:
  `|faceBridgeNonGaussRem M e W_int W_bdy| ≤ 16 * r³ + (249 / 2) * r⁴`!
Likewise, for EVERY block `y`, `|blockIntNonGaussRem M y (embedSplit M W_int W_bdy)| ≤ 32 * r³ + 249 * r⁴`! -/
theorem su3_face_bridge_nongauss_cubic_bound (M : ℕ+) (e : Site M × Axis) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3)
    (hInt1 : ∀ l : LocalIntLoopEdge, ‖su3Mat (W_int e.1 l) - 1‖ ≤ r)
    (hInt2 : ∀ l : LocalIntLoopEdge, ‖su3Mat (W_int (e.1 + Pi.single e.2 1) l) - 1‖ ≤ r)
    (hBdy : ∀ l : LocalBdyEdge, ‖su3Mat (W_bdy e.1 l) - 1‖ ≤ r) :
    |faceBridgeNonGaussRem M e W_int W_bdy| ≤ 16 * r ^ 3 + (249 / 2 : ℝ) * r ^ 4 := by
  let U := embedSplit M W_int W_bdy
  have hint_norm (z : Site M) (hz : z = e.1 ∨ z = e.1 + Pi.single e.2 1)
      (ω : BlockOffset) (ν : Axis) (h0 : ω ν = 0) :
      ‖su3Mat (U (blockFineSite M z ω, ν)) - 1‖ ≤ r := by
    dsimp only [U]
    by_cases hT : isTreeOffsetEdge ω ν
    · rw [embedSplit_on_tree M W_int W_bdy z ω ν hT, show su3Mat (1 : G3) = 1 from rfl,
        sub_self, norm_zero]; exact hr0
    · rw [embedSplit_on_intLoop M W_int W_bdy z ω ν ⟨h0, hT⟩]
      rcases hz with rfl | rfl
      · exact hInt1 _
      · exact hInt2 _
  have hterm (q : BlockOffset × Directions) (hq : isBlockFaceBridgePlaqOn e.2 q.1 q.2) :
      |plaqNonGaussRem M U (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2| ≤
        (4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4 := by
    unfold plaqNonGaussRem plaqDefect plaqQuadGaussian plaquette
    have hne : q.2.val.1 ≠ q.2.val.2 := ne_of_lt q.2.prop
    rcases hq with ⟨hα, h1, h0⟩ | ⟨hγ, h0, h1⟩
    · have hs1 := blockFineSite_step_one M e.1 q.1 q.2.val.1 h1
      have hs2 := blockFineSite_step_zero M e.1 q.1 q.2.val.2 h0
      have hb3 : isBdyOffsetEdge (Function.update q.1 q.2.val.2 1) q.2.val.1 := by
        unfold isBdyOffsetEdge; rw [Function.update_of_ne hne]; exact h1
      have hi2 : Function.update q.1 q.2.val.1 0 q.2.val.2 = 0 := by
        rw [Function.update_of_ne hne.symm]; exact h0
      rw [hs1, hs2]
      refine su3_plaqDefect_gaussian_cubic_remainder hr0 hr1 _ _ _ _ ?_ ?_ ?_ ?_
      · dsimp only [U]; rw [embedSplit_on_bdy M W_int W_bdy e.1 q.1 q.2.val.1 h1]; exact hBdy _
      · have hi2' : Function.update q.1 e.2 0 q.2.val.2 = 0 := by rwa [← hα]
        rw [hα]; exact hint_norm _ (Or.inr rfl) _ _ hi2'
      · dsimp only [U]; rw [embedSplit_on_bdy M W_int W_bdy e.1 _ q.2.val.1 hb3]; exact hBdy _
      · exact hint_norm _ (Or.inl rfl) _ _ h0
    · have hs1 := blockFineSite_step_zero M e.1 q.1 q.2.val.1 h0
      have hs2 := blockFineSite_step_one M e.1 q.1 q.2.val.2 h1
      have hb2 : isBdyOffsetEdge (Function.update q.1 q.2.val.1 1) q.2.val.2 := by
        unfold isBdyOffsetEdge; rw [Function.update_of_ne hne.symm]; exact h1
      have hi3 : Function.update q.1 q.2.val.2 0 q.2.val.1 = 0 := by
        rw [Function.update_of_ne hne]; exact h0
      rw [hs1, hs2]
      refine su3_plaqDefect_gaussian_cubic_remainder hr0 hr1 _ _ _ _ ?_ ?_ ?_ ?_
      · exact hint_norm _ (Or.inl rfl) _ _ h0
      · dsimp only [U]; rw [embedSplit_on_bdy M W_int W_bdy e.1 _ q.2.val.2 hb2]; exact hBdy _
      · have hi3' : Function.update q.1 e.2 0 q.2.val.1 = 0 := by rwa [← hγ]
        rw [hγ]; exact hint_norm _ (Or.inr rfl) _ _ hi3'
      · dsimp only [U]; rw [embedSplit_on_bdy M W_int W_bdy e.1 q.1 q.2.val.2 h1]; exact hBdy _
  unfold faceBridgeNonGaussRem
  calc |∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2), _|
      ≤ ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2), |_| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2),
          ((4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4) :=
        Finset.sum_le_sum fun q hq => hterm q (Finset.mem_filter.mp hq).2
    _ = 12 * ((4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4) := by
        rw [Finset.sum_const, card_blockFaceBridgePlaqOn]; simp; ring
    _ = 16 * r ^ 3 + (249 / 2 : ℝ) * r ^ 4 := by ring

/-- Interior block non-Gaussian remainder bound: `|blockIntNonGaussRem M y U| ≤ 32 r³ + 249 r⁴`. -/
theorem su3_block_int_nongauss_cubic_bound (M : ℕ+) (y : Site M) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3)
    (hInt : ∀ l : LocalIntLoopEdge, ‖su3Mat (W_int y l) - 1‖ ≤ r) :
    |blockIntNonGaussRem M y (embedSplit M W_int W_bdy)| ≤ 32 * r ^ 3 + 249 * r ^ 4 := by
  let U := embedSplit M W_int W_bdy
  have hint_norm (ω : BlockOffset) (ν : Axis) (h0 : ω ν = 0) :
      ‖su3Mat (U (blockFineSite M y ω, ν)) - 1‖ ≤ r := by
    dsimp only [U]
    by_cases hT : isTreeOffsetEdge ω ν
    · rw [embedSplit_on_tree M W_int W_bdy y ω ν hT, show su3Mat (1 : G3) = 1 from rfl,
        sub_self, norm_zero]; exact hr0
    · rw [embedSplit_on_intLoop M W_int W_bdy y ω ν ⟨h0, hT⟩]; exact hInt _
  have hterm (q : BlockOffset × Directions) (hq : isBlockInteriorPlaq q.1 q.2) :
      |plaqNonGaussRem M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2| ≤
        (4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4 := by
    unfold plaqNonGaussRem plaqDefect plaqQuadGaussian plaquette
    have hne : q.2.val.1 ≠ q.2.val.2 := ne_of_lt q.2.prop
    have he2 : Function.update q.1 q.2.val.1 1 q.2.val.2 = 0 := by
      rw [Function.update_of_ne hne.symm]; exact hq.2
    have he3 : Function.update q.1 q.2.val.2 1 q.2.val.1 = 0 := by
      rw [Function.update_of_ne hne]; exact hq.1
    rw [blockFineSite_step_zero M y q.1 q.2.val.1 hq.1,
      blockFineSite_step_zero M y q.1 q.2.val.2 hq.2]
    exact su3_plaqDefect_gaussian_cubic_remainder hr0 hr1 _ _ _ _
      (hint_norm _ _ hq.1) (hint_norm _ _ he2) (hint_norm _ _ he3) (hint_norm _ _ hq.2)
  unfold blockIntNonGaussRem
  calc |∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2), _|
      ≤ ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2), |_| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2),
          ((4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4) :=
        Finset.sum_le_sum fun q hq => hterm q (Finset.mem_filter.mp hq).2
    _ = 24 * ((4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4) := by
        rw [Finset.sum_const, card_blockInteriorPlaq]; simp; ring
    _ = 32 * r ^ 3 + 249 * r ^ 4 := by ring

/-- **Theorem 2C (COVARIANT PARALLEL-TRANSPORTED PER-FACE NON-GAUSSIAN REMAINDER BOUND):**
Around ANY arbitrary smooth coarse face background `b₀ ∈ SU(3)` (even far from `I₃`!), whenever
the interior links of adjacent blocks `e.1`, `e.1 + e_μ` lie in `frobBall r` and every boundary link
`b` on face `e` satisfies `‖b * b₀⁻¹ - 1‖ ≤ r`, every one of the 12 face-bridge plaquettes obeys the
exact covariant cubic/quartic remainder bound `(4/3) r³ + (83/8) r⁴`! -/
theorem su3_face_bridge_covariant_plaq_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (b₀ b₁ b₂ u₁ u₂ : G3)
    (hb1 : ‖su3Mat (b₁ * b₀⁻¹) - 1‖ ≤ r) (hb2 : ‖su3Mat (b₂ * b₀⁻¹) - 1‖ ≤ r)
    (hu1 : ‖su3Mat u₁ - 1‖ ≤ r) (hu2 : ‖su3Mat u₂ - 1‖ ≤ r) :
    |((1 : ℝ) - normalizedTrace (b₁ * (u₁ * (b₂⁻¹ * u₂⁻¹)))) -
        (1 / 6 : ℝ) * ‖su3SkewPart (b₁ * b₀⁻¹) +
          (su3Mat b₀ * su3SkewPart u₁ * star (su3Mat b₀)) -
          su3SkewPart (b₂ * b₀⁻¹) - su3SkewPart u₂‖ ^ 2| ≤
      (4 / 3 : ℝ) * r ^ 3 + (83 / 8 : ℝ) * r ^ 4 :=
  su3_face_plaq_covariant_cubic_remainder hr0 hr1 b₀ b₁ b₂ u₁ u₂ hb1 hb2 hu1 hu2

/-! ## 3. Exact Coupled `17 M⁴ × 17 M⁴` Inter-Block Gaussian Hessian, Unique Saddle-Point Schur Complement, Gaussian Integral Identity & Volume-Uniform Combes–Thomas Decay -/

/-- Exact `12`-plaquette set of face-bridge plaquettes crossing coarse face direction `μ`. -/
def fbPlaqSet (μ : Axis) : Finset (BlockOffset × Directions) :=
  Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn μ q.1 q.2)

/-- Interior edge in block `y` touched by face-bridge plaquette `q` across face `(y, μ)`. -/
def fbEdgeCurr (μ : Axis) (q : BlockOffset × Directions) : BlockOffset × Axis :=
  if q.2.val.1 = μ then (q.1, q.2.val.2) else (q.1, q.2.val.1)

/-- Interior edge in adjacent block `y + e_μ` touched by face-bridge plaquette `q` across face `(y, μ)`. -/
def fbEdgeNext (μ : Axis) (q : BlockOffset × Directions) : BlockOffset × Axis :=
  let ν := if q.2.val.1 = μ then q.2.val.2 else q.2.val.1
  (Function.update q.1 μ 0, ν)

/-- Lookup the BFS chord index `i : Fin 17` of a local edge `(ω, ν)` (`none` on the 15 spanning-tree edges). -/
def chordOpt (e : BlockOffset × Axis) : Option (Fin 17) :=
  (List.finRange 17).find? (fun i => decide (bfsChords17 i = e))

/-- Evaluate a `Fin 17` chord vector at an `Option (Fin 17)` (`none ↦ 0` for fixed tree edges). -/
def optEval (v : Fin 17 → ℝ) : Option (Fin 17) → ℝ
  | none => 0
  | some i => v i

lemma optEval_add (u v : Fin 17 → ℝ) (o : Option (Fin 17)) :
    optEval (u + v) o = optEval u o + optEval v o := by
  cases o <;> simp [optEval]

lemma optEval_smul (c : ℝ) (v : Fin 17 → ℝ) (o : Option (Fin 17)) :
    optEval (c • v) o = c * optEval v o := by
  cases o <;> simp [optEval]

lemma optEval_eq_sum_ite (v : Fin 17 → ℝ) (o : Option (Fin 17)) :
    optEval v o = ∑ i : Fin 17, (if o = some i then (1 : ℝ) else 0) * v i := by
  cases o with
  | none => simp [optEval]
  | some i₀ =>
      simp only [optEval, Option.some.injEq]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ i₀)).elim

/-- Exact `Q₄` face-bridge chord incidence degree: EVERY ONE of the 17 interior BFS chords
appears in EXACTLY `3` face-bridge plaquettes (completing `3 interior + 3 face-bridge = 6` plaquettes
per 4D link!). -/
def fbChordDeg (i : Fin 17) : ℕ :=
  ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
    ((if chordOpt (fbEdgeCurr μ q) = some i then 1 else 0) +
     (if chordOpt (fbEdgeNext μ q) = some i then 1 else 0))

lemma fbChordDeg_eq_three (i : Fin 17) : fbChordDeg i = 3 := by
  revert i; decide

/-- Exact `Q₄` interior incidence properties for `q4D1BFS` (all entries in `{-1, 0, 1}`,
row `L²` norm `≤ 4`, column `L²` norm `= 3`). -/
private lemma q4D1BFS_cube_eq (p : Fin 24) (i : Fin 17) :
    q4D1BFS p i * (q4D1BFS p i) ^ 2 = q4D1BFS p i := by
  revert p i; decide

private lemma q4D1BFS_row_sq_le_four (p : Fin 24) :
    ∑ i : Fin 17, (q4D1BFS p i) ^ 2 ≤ 4 := by
  revert p; decide

private lemma q4D1BFS_col_sq_eq_three (i : Fin 17) :
    ∑ p : Fin 24, (q4D1BFS p i) ^ 2 = 3 := by
  revert i; decide

/-- Inner product on the `17 M⁴`-dimensional real interior-fluctuation space `Site M → Fin 17 → ℝ`. -/
def blockVecInner (M : ℕ+) (u v : Site M → Fin 17 → ℝ) : ℝ :=
  ∑ y : Site M, ∑ i : Fin 17, u y i * v y i

/-- Squared Euclidean `L²` norm on `Site M → Fin 17 → ℝ`. -/
def blockVecNormSq (M : ℕ+) (v : Site M → Fin 17 → ℝ) : ℝ :=
  blockVecInner M v v

lemma blockVecNormSq_nonneg (M : ℕ+) (v : Site M → Fin 17 → ℝ) : 0 ≤ blockVecNormSq M v := by
  unfold blockVecNormSq blockVecInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma blockVecInner_comm (M : ℕ+) (u v : Site M → Fin 17 → ℝ) :
    blockVecInner M u v = blockVecInner M v u := by
  unfold blockVecInner
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma blockVecInner_add_left (M : ℕ+) (u₁ u₂ v : Site M → Fin 17 → ℝ) :
    blockVecInner M (u₁ + u₂) v = blockVecInner M u₁ v + blockVecInner M u₂ v := by
  unfold blockVecInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma blockVecInner_add_right (M : ℕ+) (u v₁ v₂ : Site M → Fin 17 → ℝ) :
    blockVecInner M u (v₁ + v₂) = blockVecInner M u v₁ + blockVecInner M u v₂ := by
  rw [blockVecInner_comm, blockVecInner_add_left, blockVecInner_comm M v₁ u, blockVecInner_comm M v₂ u]

lemma blockVecInner_smul_left (M : ℕ+) (c : ℝ) (u v : Site M → Fin 17 → ℝ) :
    blockVecInner M (c • u) v = c * blockVecInner M u v := by
  unfold blockVecInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma blockVecInner_smul_right (M : ℕ+) (c : ℝ) (u v : Site M → Fin 17 → ℝ) :
    blockVecInner M u (c • v) = c * blockVecInner M u v := by
  rw [blockVecInner_comm, blockVecInner_smul_left, blockVecInner_comm]

lemma blockVecInner_sq_le (M : ℕ+) (u v : Site M → Fin 17 → ℝ) :
    (blockVecInner M u v) ^ 2 ≤ blockVecNormSq M u * blockVecNormSq M v := by
  unfold blockVecNormSq blockVecInner
  have h1 : (∑ y : Site M, ∑ i : Fin 17, u y i * v y i) =
      ∑ p : Site M × Fin 17, u p.1 p.2 * v p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Site M × Fin 17 => u p.1 p.2 * v p.1 p.2)).symm
  have h2 : (∑ y : Site M, ∑ i : Fin 17, u y i * u y i) =
      ∑ p : Site M × Fin 17, (u p.1 p.2) ^ 2 := by
    simp_rw [← sq]
    exact (Fintype.sum_prod_type (fun p : Site M × Fin 17 => (u p.1 p.2) ^ 2)).symm
  have h3 : (∑ y : Site M, ∑ i : Fin 17, v y i * v y i) =
      ∑ p : Site M × Fin 17, (v p.1 p.2) ^ 2 := by
    simp_rw [← sq]
    exact (Fintype.sum_prod_type (fun p : Site M × Fin 17 => (v p.1 p.2) ^ 2)).symm
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Site M × Fin 17 => u p.1 p.2) (fun p : Site M × Fin 17 => v p.1 p.2)

/-- Interior block Gaussian quadratic form `(1/6) ∑_y ‖d₁ v_y‖²` on `Site M → Fin 17 → ℝ`. -/
def coupledIntQuadForm (M : ℕ+) (v : Site M → Fin 17 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ y : Site M, ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) ^ 2

/-- Inter-block face-bridge Gaussian quadratic form `(1/6) ∑_{y, μ, q} (v_{y, c₁} - v_{y+e_μ, c₂})²`. -/
def coupledFbQuadForm (M : ℕ+) (v : Site M → Fin 17 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
    (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
     optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) ^ 2

/-- Full coupled `17 M⁴ × 17 M⁴` Gaussian quadratic form `Q_tot(v) = Q_int(v) + Q_fb(v)`. -/
def coupledQuadForm (M : ℕ+) (v : Site M → Fin 17 → ℝ) : ℝ :=
  coupledIntQuadForm M v + coupledFbQuadForm M v

/-- Exact coupled `17 M⁴ × 17 M⁴` symmetric Hessian operator `A_M = (1/6)(I_M ⊗ H_BFS) + L_fb`. -/
def coupledHessianFun (M : ℕ+) (v : Site M → Fin 17 → ℝ) : Site M → Fin 17 → ℝ :=
  fun y i =>
    (1 / 6 : ℝ) * (∑ p : Fin 24, (q4D1BFS p i : ℝ) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * v y j)) +
    (1 / 6 : ℝ) * (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
      ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
       (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
          (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v y) (chordOpt (fbEdgeNext μ q)))))

/-- `coupledHessianOp M` packaged as an `ℝ`-linear endomorphism of `Site M → Fin 17 → ℝ`. -/
def coupledHessianOp (M : ℕ+) : (Site M → Fin 17 → ℝ) →ₗ[ℝ] (Site M → Fin 17 → ℝ) where
  toFun := coupledHessianFun M
  map_add' u v := by
    funext y i
    unfold coupledHessianFun
    simp only [Pi.add_apply, mul_add, optEval_add, Finset.sum_add_distrib]
    have h2 : (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
            ((optEval (u y) (chordOpt (fbEdgeCurr μ q)) + optEval (v y) (chordOpt (fbEdgeCurr μ q))) -
             (optEval (u (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)) +
              optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) -
         (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
            ((optEval (u (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) +
              optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q))) -
             (optEval (u y) (chordOpt (fbEdgeNext μ q)) + optEval (v y) (chordOpt (fbEdgeNext μ q)))))) =
        (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
              (optEval (u y) (chordOpt (fbEdgeCurr μ q)) -
               optEval (u (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
           (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
              (optEval (u (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
               optEval (u y) (chordOpt (fbEdgeNext μ q))))) +
        (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
              (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
               optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
           (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
              (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
               optEval (v y) (chordOpt (fbEdgeNext μ q))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [h2]; ring
  map_smul' c v := by
    funext y i
    unfold coupledHessianFun
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, optEval_smul]
    have h1 : (∑ p : Fin 24, (q4D1BFS p i : ℝ) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * (c * v y j))) =
        c * (∑ p : Fin 24, (q4D1BFS p i : ℝ) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * v y j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
            (c * optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
             c * optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
         (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
            (c * optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
             c * optEval (v y) (chordOpt (fbEdgeNext μ q))))) =
        c * (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
              (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
               optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
           (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
              (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
               optEval (v y) (chordOpt (fbEdgeNext μ q))))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [h1, h2]; ring

/-- Exact bilinear-form identity for `coupledHessianOp M`:
  `⟨u, A_M v⟩ = (1/6) ∑_{y, p} (d₁ u_y)_p (d₁ v_y)_p
               + (1/6) ∑_{y, μ, q} (u_{y, c₁} - u_{y+e_μ, c₂})(v_{y, c₁} - v_{y+e_μ, c₂})`! -/
lemma blockVecInner_coupledHessianOp (M : ℕ+) (u v : Site M → Fin 17 → ℝ) :
    blockVecInner M u (coupledHessianOp M v) =
      (1 / 6 : ℝ) * (∑ y : Site M, ∑ p : Fin 24,
        (∑ i : Fin 17, (q4D1BFS p i : ℝ) * u y i) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * v y j)) +
      (1 / 6 : ℝ) * (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        (optEval (u y) (chordOpt (fbEdgeCurr μ q)) -
         optEval (u (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) *
        (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
         optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) := by
  unfold blockVecInner
  change (∑ y : Site M, ∑ i : Fin 17, u y i * coupledHessianFun M v y i) = _
  unfold coupledHessianFun
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · -- Interior term:
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    calc ∑ i : Fin 17, u y i * ((1 / 6 : ℝ) * ∑ p : Fin 24, (q4D1BFS p i : ℝ) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * v y j))
        = ∑ i : Fin 17, ∑ p : Fin 24, (1 / 6 : ℝ) * (((q4D1BFS p i : ℝ) * u y i) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * v y j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_comm (u y i), mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p : Fin 24, ∑ i : Fin 17, (1 / 6 : ℝ) * (((q4D1BFS p i : ℝ) * u y i) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * v y j)) :=
          Finset.sum_comm
      _ = ∑ p : Fin 24, (1 / 6 : ℝ) * ((∑ i : Fin 17, (q4D1BFS p i : ℝ) * u y i) * (∑ j : Fin 17, (q4D1BFS p j : ℝ) * v y j)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_mul]
  · -- Face-bridge term (exact torus translation `y ↦ y + Pi.single μ 1` on the second sum!):
    have hpull : (∑ y : Site M, ∑ i : Fin 17, u y i * ((1 / 6 : ℝ) * ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
            (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
             optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
         (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
            (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
             optEval (v y) (chordOpt (fbEdgeNext μ q)))))) =
        (1 / 6 : ℝ) * ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ, ∑ y : Site M,
          (optEval (u y) (chordOpt (fbEdgeCurr μ q)) *
            (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
             optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
           optEval (u y) (chordOpt (fbEdgeNext μ q)) *
            (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
             optEval (v y) (chordOpt (fbEdgeNext μ q)))) := by
      have h1 : ∀ y : Site M,
          (∑ i : Fin 17, u y i * ((1 / 6 : ℝ) * ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
            ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) *
                (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
                 optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
             (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) *
                (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
                 optEval (v y) (chordOpt (fbEdgeNext μ q)))))) =
          (1 / 6 : ℝ) * ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
            (optEval (u y) (chordOpt (fbEdgeCurr μ q)) *
              (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
               optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
             optEval (u y) (chordOpt (fbEdgeNext μ q)) *
              (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
               optEval (v y) (chordOpt (fbEdgeNext μ q)))) := by
        intro y
        calc _ = (1 / 6 : ℝ) * ∑ i : Fin 17, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
              ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) * u y i *
                (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
                 optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
               (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) * u y i *
                (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
                 optEval (v y) (chordOpt (fbEdgeNext μ q)))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_assoc, mul_comm (u y i), mul_assoc]
              congr 1; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
          _ = (1 / 6 : ℝ) * ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
              ((∑ i : Fin 17, (if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) * u y i) *
                (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
                 optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) -
               (∑ i : Fin 17, (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) * u y i) *
                (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
                 optEval (v y) (chordOpt (fbEdgeNext μ q)))) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ = _ := by
              congr 1; refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun q _ => ?_
              rw [← optEval_eq_sum_ite, ← optEval_eq_sum_ite]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    rw [hpull]
    congr 1
    have hcomm_rhs :
        (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          (optEval (u y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (u (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) =
        ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ, ∑ y : Site M,
          (optEval (u y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (u (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    rw [hcomm_rhs]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_sub_distrib]
    have hshift :
        (∑ y : Site M, optEval (u y) (chordOpt (fbEdgeNext μ q)) *
          (optEval (v (y - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v y) (chordOpt (fbEdgeNext μ q)))) =
        ∑ y : Site M, optEval (u (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) := by
      rw [← Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod M.val)))]
      refine Finset.sum_congr rfl fun y _ => ?_
      change optEval (u (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)) *
          (optEval (v (y + Pi.single μ 1 - Pi.single μ 1)) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) = _
      rw [add_sub_cancel_right]
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring

/-- Exact degree-3 identity on face-bridge squares across the whole torus:
  `∑_{y, μ, q} ((optEval (v y) c₁)² + (optEval (v (y+e_μ)) c₂)²) = 3 * blockVecNormSq M v`! -/
lemma sum_fb_edge_sq_eq_three_normSq (M : ℕ+) (v : Site M → Fin 17 → ℝ) :
    (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
      ((optEval (v y) (chordOpt (fbEdgeCurr μ q))) ^ 2 +
       (optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) ^ 2)) =
      3 * blockVecNormSq M v := by
  have hopt_sq (w : Fin 17 → ℝ) (o : Option (Fin 17)) :
      (optEval w o) ^ 2 = ∑ i : Fin 17, (if o = some i then (1 : ℝ) else 0) * (w i) ^ 2 := by
    cases o with
    | none => simp [optEval]
    | some i₀ =>
        simp only [optEval, Option.some.injEq]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
  simp_rw [Finset.sum_add_distrib]
  have hshift :
      (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        (optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) ^ 2) =
      ∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        (optEval (v y) (chordOpt (fbEdgeNext μ q))) ^ 2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    symm
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod M.val)))]
    rfl
  rw [hshift, ← Finset.sum_add_distrib]
  unfold blockVecNormSq blockVecInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, hopt_sq, ← Finset.sum_add_distrib]
  have hswap :
      (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ, ∑ i : Fin 17,
        ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2 +
         (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2)) =
      ∑ i : Fin 17, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2 +
         (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2) := by
    have hinner (μ : Axis) :
        (∑ q ∈ fbPlaqSet μ, ∑ i : Fin 17,
          ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2 +
           (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2)) =
        ∑ i : Fin 17, ∑ q ∈ fbPlaqSet μ,
          ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2 +
           (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2) :=
      Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdeg : (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
      ((if chordOpt (fbEdgeCurr μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2 +
       (if chordOpt (fbEdgeNext μ q) = some i then (1 : ℝ) else 0) * (v y i) ^ 2)) =
      ((fbChordDeg i : ℕ) : ℝ) * (v y i) ^ 2 := by
    unfold fbChordDeg
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by
      split_ifs <;> ring
  rw [hdeg, fbChordDeg_eq_three i]; push_cast; ring

/-- **Theorem 3A (SYMMETRY, UNIFORM COERCIVITY `≥ 1/24`, & UNIFORM UPPER BOUND `≤ 3` OF THE COUPLED `17 M⁴ × 17 M⁴` INTER-BLOCK HESSIAN — CONDITION NUMBER `κ ≤ 72` INDEPENDENT OF `M`!):** -/
theorem coupledHessianOp_symm_and_bounds (M : ℕ+) (u v : Site M → Fin 17 → ℝ) :
    blockVecInner M u (coupledHessianOp M v) = blockVecInner M (coupledHessianOp M u) v ∧
    blockVecInner M v (coupledHessianOp M v) = coupledQuadForm M v ∧
    (1 / 24 : ℝ) * blockVecNormSq M v ≤ coupledQuadForm M v ∧
    coupledQuadForm M v ≤ 3 * blockVecNormSq M v := by
  have hsymm : blockVecInner M u (coupledHessianOp M v) = blockVecInner M (coupledHessianOp M u) v := by
    rw [blockVecInner_comm (u := coupledHessianOp M u),
      blockVecInner_coupledHessianOp, blockVecInner_coupledHessianOp]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hquad : blockVecInner M v (coupledHessianOp M v) = coupledQuadForm M v := by
    rw [blockVecInner_coupledHessianOp]
    unfold coupledQuadForm coupledIntQuadForm coupledFbQuadForm
    simp_rw [sq]
  have hlo : (1 / 24 : ℝ) * blockVecNormSq M v ≤ coupledQuadForm M v := by
    unfold coupledQuadForm
    have hfb_nn : 0 ≤ coupledFbQuadForm M v := by
      unfold coupledFbQuadForm
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hint_lo : (1 / 24 : ℝ) * blockVecNormSq M v ≤ coupledIntQuadForm M v := by
      unfold coupledIntQuadForm blockVecNormSq blockVecInner
      rw [show (1 / 24 : ℝ) = (1 / 6 : ℝ) * (1 / 4 : ℝ) by norm_num, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
      have hgap := q4HBFS_spectral_gap_gt_quarter (v y)
      have hnn : 0 ≤ ∑ i : Fin 17, (v y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp_rw [← sq]; linarith
    linarith
  have hhi : coupledQuadForm M v ≤ 3 * blockVecNormSq M v := by
    unfold coupledQuadForm
    have hint_hi : coupledIntQuadForm M v ≤ 2 * blockVecNormSq M v := by
      unfold coupledIntQuadForm blockVecNormSq blockVecInner
      have hper_y (y : Site M) :
          ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) ^ 2 ≤
            12 * ∑ i : Fin 17, v y i * v y i := by
        have hrow (p : Fin 24) :
            (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) ^ 2 ≤
              4 * ∑ i : Fin 17, ((q4D1BFS p i : ℝ) ^ 2) * (v y i) ^ 2 := by
          have hrew : (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) =
              ∑ i : Fin 17, (q4D1BFS p i : ℝ) * (((q4D1BFS p i : ℝ) ^ 2) * v y i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc : (q4D1BFS p i : ℝ) * (q4D1BFS p i : ℝ) ^ 2 = (q4D1BFS p i : ℝ) := by
              exact_mod_cast q4D1BFS_cube_eq p i
            calc (q4D1BFS p i : ℝ) * v y i
                = ((q4D1BFS p i : ℝ) * (q4D1BFS p i : ℝ) ^ 2) * v y i := by rw [hc]
              _ = (q4D1BFS p i : ℝ) * ((q4D1BFS p i : ℝ) ^ 2 * v y i) := by ring
          rw [hrew]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i : Fin 17 => (q4D1BFS p i : ℝ))
            (fun i : Fin 17 => (q4D1BFS p i : ℝ) ^ 2 * v y i)
          have h4 : (∑ i : Fin 17, (q4D1BFS p i : ℝ) ^ 2) ≤ 4 := by
            exact_mod_cast q4D1BFS_row_sq_le_four p
          have hpow : (∑ i : Fin 17, ((q4D1BFS p i : ℝ) ^ 2 * v y i) ^ 2) =
              ∑ i : Fin 17, (q4D1BFS p i : ℝ) ^ 2 * (v y i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc : (q4D1BFS p i : ℝ) * (q4D1BFS p i : ℝ) ^ 2 = (q4D1BFS p i : ℝ) := by
              exact_mod_cast q4D1BFS_cube_eq p i
            calc ((q4D1BFS p i : ℝ) ^ 2 * v y i) ^ 2
                = ((q4D1BFS p i : ℝ) * ((q4D1BFS p i : ℝ) * (q4D1BFS p i : ℝ) ^ 2)) * (v y i) ^ 2 := by ring
              _ = (q4D1BFS p i : ℝ) ^ 2 * (v y i) ^ 2 := by rw [hc]; ring
          rw [hpow] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_right h4
            (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        calc ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) ^ 2
            ≤ ∑ p : Fin 24, (4 * ∑ i : Fin 17, (q4D1BFS p i : ℝ) ^ 2 * (v y i) ^ 2) :=
              Finset.sum_le_sum fun p _ => hrow p
          _ = 4 * ∑ i : Fin 17, (∑ p : Fin 24, (q4D1BFS p i : ℝ) ^ 2) * (v y i) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          _ = 4 * ∑ i : Fin 17, 3 * (v y i) ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              have h3 : (∑ p : Fin 24, (q4D1BFS p i : ℝ) ^ 2) = 3 := by
                exact_mod_cast q4D1BFS_col_sq_eq_three i
              rw [h3]
          _ = 12 * ∑ i : Fin 17, v y i * v y i := by
              rw [← Finset.mul_sum]; simp_rw [sq]; ring
      calc (1 / 6 : ℝ) * ∑ y : Site M, ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) ^ 2
          ≤ (1 / 6 : ℝ) * ∑ y : Site M, (12 * ∑ i : Fin 17, v y i * v y i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hper_y y) (by norm_num)
        _ = 2 * ∑ y : Site M, ∑ i : Fin 17, v y i * v y i := by rw [← Finset.mul_sum]; ring
    have hfb_hi : coupledFbQuadForm M v ≤ blockVecNormSq M v := by
      unfold coupledFbQuadForm
      have h2 : ∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) ^ 2 ≤
          2 * ∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
            ((optEval (v y) (chordOpt (fbEdgeCurr μ q))) ^ 2 +
             (optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        nlinarith [sq_nonneg (optEval (v y) (chordOpt (fbEdgeCurr μ q)) +
          optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))]
      rw [sum_fb_edge_sq_eq_three_normSq] at h2
      linarith
    linarith
  exact ⟨hsymm, hquad, hlo, hhi⟩

/-- Exact injectivity & bijectivity of `coupledHessianOp M` on finite-dimensional `Site M → Fin 17 → ℝ`. -/
lemma coupledHessianOp_bijective (M : ℕ+) : Function.Bijective (coupledHessianOp M) := by
  have hinj : Function.Injective (coupledHessianOp M) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hbd := (coupledHessianOp_symm_and_bounds M v v)
    have h0 : blockVecInner M v (coupledHessianOp M v) = 0 := by
      rw [hv]; unfold blockVecInner; simp
    have hns : blockVecNormSq M v ≤ 0 := by linarith [hbd.2.1, hbd.2.2.1]
    have hns0 : blockVecNormSq M v = 0 := le_antisymm hns (blockVecNormSq_nonneg M v)
    funext y i
    have hle : (v y i) ^ 2 ≤ blockVecNormSq M v := by
      unfold blockVecNormSq blockVecInner
      have h1 : (v y i) ^ 2 ≤ ∑ j : Fin 17, v y j * v y j := by
        simpa [sq] using Finset.single_le_sum (fun j _ => mul_self_nonneg (v y j)) (Finset.mem_univ i)
      exact h1.trans (Finset.single_le_sum
        (fun z _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (v z j)) (Finset.mem_univ y))
    have hsq0 : (v y i) ^ 2 = 0 := le_antisymm (hle.trans hns0.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Unique linear equivalence `A_M : (Site M → Fin 17 → ℝ) ≃ₗ[ℝ] (Site M → Fin 17 → ℝ)` giving `A_M⁻¹`. -/
def coupledHessianEquiv (M : ℕ+) : (Site M → Fin 17 → ℝ) ≃ₗ[ℝ] (Site M → Fin 17 → ℝ) :=
  LinearEquiv.ofBijective (coupledHessianOp M) (coupledHessianOp_bijective M)

/-- **Theorem 3B (UNIQUE SADDLE-POINT SCHUR COMPLEMENT, `‖A_M⁻¹‖ ≤ 24`, & EXACT GAUSSIAN INTEGRAL IDENTITY):**
For EVERY `M ≥ 1`, EVERY coupling `β : ℝ`, and EVERY boundary-induced linear source `J`:
1. Uniform inverse norm bound: `blockVecNormSq M (A_M⁻¹ J) ≤ 24² * blockVecNormSq M J` (independent of `M`!).
2. Exact saddle-point completion of the square:
   `(1/2) ⟨v, A_M v⟩ + ⟨J, v⟩ = -(1/2) ⟨J, A_M⁻¹ J⟩ + (1/2) ⟨v + A_M⁻¹ J, A_M (v + A_M⁻¹ J)⟩`.
3. Exact translation-invariant Lebesgue Gaussian integral identity over `ℝ^{17 M⁴}`:
   `∫ v, exp(-β ((1/2) ⟨v, A_M v⟩ + ⟨J, v⟩)) = exp((β/2) ⟨J, A_M⁻¹ J⟩) * ∫ ξ, exp(-(β/2) ⟨ξ, A_M ξ⟩)`! -/
theorem coupledHessianOp_saddle_point_schur_and_gaussian_integral (M : ℕ+) (β : ℝ)
    (J : Site M → Fin 17 → ℝ) :
    blockVecNormSq M ((coupledHessianEquiv M).symm J) ≤ 24 ^ 2 * blockVecNormSq M J ∧
    (∀ v : Site M → Fin 17 → ℝ,
      (1 / 2 : ℝ) * blockVecInner M v (coupledHessianOp M v) + blockVecInner M J v =
        -(1 / 2 : ℝ) * blockVecInner M J ((coupledHessianEquiv M).symm J) +
        (1 / 2 : ℝ) * blockVecInner M (v + (coupledHessianEquiv M).symm J)
          (coupledHessianOp M (v + (coupledHessianEquiv M).symm J))) ∧
    (∫ v : Site M → Fin 17 → ℝ,
      Real.exp (-β * ((1 / 2 : ℝ) * blockVecInner M v (coupledHessianOp M v) + blockVecInner M J v))) =
      Real.exp ((β / 2 : ℝ) * blockVecInner M J ((coupledHessianEquiv M).symm J)) *
      (∫ ξ : Site M → Fin 17 → ℝ,
        Real.exp (-(β / 2 : ℝ) * blockVecInner M ξ (coupledHessianOp M ξ))) := by
  set w := (coupledHessianEquiv M).symm J
  have hAw : coupledHessianOp M w = J := (coupledHessianEquiv M).apply_symm_apply J
  have hnorm : blockVecNormSq M w ≤ 24 ^ 2 * blockVecNormSq M J := by
    have hbd := coupledHessianOp_symm_and_bounds M w w
    have h1 : (1 / 24 : ℝ) * blockVecNormSq M w ≤ blockVecInner M w J := by
      rw [← hAw, hbd.2.1]; exact hbd.2.2.1
    have hcs := blockVecInner_sq_le M w J
    have hnn := blockVecNormSq_nonneg M w
    have hsq : ((1 / 24 : ℝ) * blockVecNormSq M w) ^ 2 ≤ blockVecNormSq M w * blockVecNormSq M J :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans hcs
    by_cases hw0 : blockVecNormSq M w = 0
    · rw [hw0]; exact mul_nonneg (by norm_num) (blockVecNormSq_nonneg M J)
    · have hw_pos : 0 < blockVecNormSq M w := lt_of_le_of_ne hnn (Ne.symm hw0)
      nlinarith
  have hcomplete (v : Site M → Fin 17 → ℝ) :
      (1 / 2 : ℝ) * blockVecInner M v (coupledHessianOp M v) + blockVecInner M J v =
        -(1 / 2 : ℝ) * blockVecInner M J w +
        (1 / 2 : ℝ) * blockVecInner M (v + w) (coupledHessianOp M (v + w)) := by
    rw [map_add, blockVecInner_add_left, blockVecInner_add_right, blockVecInner_add_right, hAw]
    have hsym : blockVecInner M w (coupledHessianOp M v) = blockVecInner M J v := by
      rw [(coupledHessianOp_symm_and_bounds M w v).1, hAw]
    have hcomm : blockVecInner M v J = blockVecInner M J v := blockVecInner_comm M v J
    have hcomm2 : blockVecInner M w J = blockVecInner M J w := blockVecInner_comm M w J
    rw [hsym, hcomm, hcomm2]; ring
  have hint :
      (∫ v : Site M → Fin 17 → ℝ,
        Real.exp (-β * ((1 / 2 : ℝ) * blockVecInner M v (coupledHessianOp M v) + blockVecInner M J v))) =
        Real.exp ((β / 2 : ℝ) * blockVecInner M J w) *
        (∫ ξ : Site M → Fin 17 → ℝ,
          Real.exp (-(β / 2 : ℝ) * blockVecInner M ξ (coupledHessianOp M ξ))) := by
    have hfn : (fun v : Site M → Fin 17 → ℝ =>
        Real.exp (-β * ((1 / 2 : ℝ) * blockVecInner M v (coupledHessianOp M v) + blockVecInner M J v))) =
        fun v => Real.exp ((β / 2 : ℝ) * blockVecInner M J w) *
          Real.exp (-(β / 2 : ℝ) * blockVecInner M (v + w) (coupledHessianOp M (v + w))) := by
      funext v
      rw [hcomplete v, ← Real.exp_add]; congr 1; ring
    rw [hfn, MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_add_right_eq_self
      (fun ξ => Real.exp (-(β / 2 : ℝ) * blockVecInner M ξ (coupledHessianOp M ξ))) w
  exact ⟨hnorm, hcomplete, hint⟩

/-- Periodic 1D Lee distance on `ZMod M.val`: `min (a - b).val (b - a).val`. -/
def zmodDist (M : ℕ+) (a b : ZMod M.val) : ℕ :=
  letI : NeZero M.val := ⟨M.ne_zero⟩
  min (a - b).val (b - a).val

lemma zmodDist_self (M : ℕ+) (a : ZMod M.val) : zmodDist M a a = 0 := by
  unfold zmodDist; simp

lemma zmodDist_add_one_diff_le_one (M : ℕ+) (a b : ZMod M.val) :
    zmodDist M (a + 1) b ≤ zmodDist M a b + 1 ∧
    zmodDist M a b ≤ zmodDist M (a + 1) b + 1 := by
  letI : NeZero M.val := ⟨M.ne_zero⟩
  have hM : 0 < M.val := M.pos
  unfold zmodDist
  by_cases hM1 : M.val = 1
  · have hlt (x : ZMod M.val) : x.val = 0 := by
      have := ZMod.val_lt x; omega
    simp [hlt]
  · have hM2 : 2 ≤ M.val := by omega
    set d : ℕ := (a - b).val
    have hd : d < M.val := ZMod.val_lt _
    have hval_neg (x : ZMod M.val) : (-x).val = if x.val = 0 then 0 else M.val - x.val := by
      by_cases hx : x = 0
      · rw [hx, neg_zero, ZMod.val_zero, if_pos rfl]
      · have hxv : x.val ≠ 0 := fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
        rw [if_neg hxv]
        have hsum0 : (x + (-x)).val = 0 := by rw [add_neg_cancel, ZMod.val_zero]
        rw [ZMod.val_add] at hsum0
        have hxlt : x.val < M.val := ZMod.val_lt x
        have hnxlt : (-x).val < M.val := ZMod.val_lt (-x)
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum0
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    have hba : (b - a).val = if d = 0 then 0 else M.val - d := by
      have hneg : b - a = -(a - b) := by ring
      rw [hneg, hval_neg]
    have ha1 : (a + 1 - b).val = (d + 1) % M.val := by
      have heq : a + 1 - b = (a - b) + 1 := by ring
      rw [heq, ZMod.val_add, ZMod.val_one_eq_one_mod]
      simp [Nat.add_mod, d]
    have hb1 : (b - (a + 1)).val = if (d + 1) % M.val = 0 then 0 else M.val - (d + 1) % M.val := by
      have hneg : b - (a + 1) = -(a + 1 - b) := by ring
      rw [hneg, hval_neg, ha1]
    rw [hba, ha1, hb1]
    by_cases h0 : d = 0
    · rw [h0]
      have h1m : 1 % M.val = 1 := Nat.mod_eq_of_lt (by omega)
      simp [h1m]
    · by_cases htop : d + 1 = M.val
      · have hmod : (d + 1) % M.val = 0 := by rw [htop, Nat.mod_self]
        rw [if_neg h0, hmod, if_pos rfl]; omega
      · have hmod : (d + 1) % M.val = d + 1 := Nat.mod_eq_of_lt (by omega)
        rw [if_neg h0, hmod, if_neg (by omega)]; omega

/-- Exact 4D periodic torus `L¹` block distance on `Site M`. -/
def torusDist1 (M : ℕ+) (y₁ y₂ : Site M) : ℕ :=
  ∑ ν : Axis, zmodDist M (y₁ ν) (y₂ ν)

lemma torusDist1_self (M : ℕ+) (y : Site M) : torusDist1 M y y = 0 := by
  unfold torusDist1; simp [zmodDist_self]

lemma torusDist1_step_abs_le_one (M : ℕ+) (y y₀ : Site M) (μ : Axis) :
    |(torusDist1 M (y + Pi.single μ 1) y₀ : ℝ) - (torusDist1 M y y₀ : ℝ)| ≤ 1 := by
  have hdiff : (torusDist1 M (y + Pi.single μ 1) y₀ : ℝ) - (torusDist1 M y y₀ : ℝ) =
      (zmodDist M (y μ + 1) (y₀ μ) : ℝ) - (zmodDist M (y μ) (y₀ μ) : ℝ) := by
    unfold torusDist1
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single μ]
    · simp
    · intro ν _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  rw [hdiff, abs_le]
  have ⟨h1, h2⟩ := zmodDist_add_one_diff_le_one M (y μ) (y₀ μ)
  have h1' : (zmodDist M (y μ + 1) (y₀ μ) : ℝ) ≤ (zmodDist M (y μ) (y₀ μ) : ℝ) + 1 := by
    exact_mod_cast h1
  have h2' : (zmodDist M (y μ) (y₀ μ) : ℝ) ≤ (zmodDist M (y μ + 1) (y₀ μ) : ℝ) + 1 := by
    exact_mod_cast h2
  constructor <;> linarith

/-- Block-localized delta source `(blockDelta y' u) y i = if y = y' then u i else 0`. -/
def blockDelta (M : ℕ+) (y' : Site M) (u : Fin 17 → ℝ) : Site M → Fin 17 → ℝ :=
  fun y i => if y = y' then u i else 0

/-- Elementary rational bracket: `Real.cosh (1 / 4) - 1 ≤ 1 / 30`! -/
private lemma cosh_quarter_sub_one_le : Real.cosh (1 / 4 : ℝ) - 1 ≤ 1 / 30 := by
  rw [Real.cosh_eq]
  have hp : Real.exp (1 / 4 : ℝ) ≤ 10519 / 8192 := by
    have h := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 4)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    have := (abs_le.mp h).2; norm_num at this ⊢; linarith
  have hn : Real.exp (-(1 / 4 : ℝ)) ≤ 19141 / 24576 := by
    have h := Real.exp_bound (x := (-(1 / 4 : ℝ))) (n := 4)
      (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    have := (abs_le.mp h).2; norm_num at this ⊢; linarith
  linarith

/-- **Theorem 3C (VOLUME-UNIFORM COMBES–THOMAS EXPONENTIAL DECAY OF THE EXACT COUPLED `17 M⁴ × 17 M⁴` INTER-BLOCK GAUSSIAN GREEN'S FUNCTION):**
For EVERY `M ≥ 1`, EVERY exponential tilt rate `μ ≥ 0`, and EVERY block weight `w(y) = exp(μ · d₁(y, y'))`:
1. Exact tilted coercivity lower bound:
     `(1/24 - (1/2) * (cosh μ - 1)) * ‖v‖² ≤ ⟨W v, A_M (W⁻¹ v)⟩`!
2. Explicit volume-uniform exponential Green's function decay at `μ = 1/4` (`1/24 - (1/2)(cosh(1/4) - 1) ≥ 1/40`):
   For ALL `M ≥ 1`, ALL coarse blocks `y, y' : Site M`, and ALL `u : Fin 17 → ℝ`:
     `∑ i : Fin 17, ((A_M⁻¹ (blockDelta M y' u)) y i)² ≤ 40² * exp(-(1/2) * torusDist1 M y y') * ∑ i : Fin 17, (u i)²`! -/
theorem coupledHessianOp_combes_thomas_exp_decay (M : ℕ+) (y y' : Site M) (u : Fin 17 → ℝ) :
    (∀ (μ : ℝ) (v : Site M → Fin 17 → ℝ), 0 ≤ μ →
      let w : Site M → ℝ := fun z => Real.exp (μ * (torusDist1 M z y' : ℝ))
      ((1 / 24 : ℝ) - (1 / 2 : ℝ) * (Real.cosh μ - 1)) * blockVecNormSq M v ≤
        blockVecInner M (fun z i => w z * v z i)
          (coupledHessianOp M (fun z i => (w z)⁻¹ * v z i))) ∧
    (∑ i : Fin 17, (((coupledHessianEquiv M).symm (blockDelta M y' u)) y i) ^ 2) ≤
      40 ^ 2 * Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) * ∑ i : Fin 17, (u i) ^ 2 := by
  have hcoerc : ∀ (μ : ℝ) (v : Site M → Fin 17 → ℝ), 0 ≤ μ →
      let w : Site M → ℝ := fun z => Real.exp (μ * (torusDist1 M z y' : ℝ))
      ((1 / 24 : ℝ) - (1 / 2 : ℝ) * (Real.cosh μ - 1)) * blockVecNormSq M v ≤
        blockVecInner M (fun z i => w z * v z i)
          (coupledHessianOp M (fun z i => (w z)⁻¹ * v z i)) := by
    intro μ v hμ w
    rw [blockVecInner_coupledHessianOp]
    -- 1) Interior part is EXACTLY invariant under `w`!
    have hint_inv :
        (1 / 6 : ℝ) * (∑ z : Site M, ∑ p : Fin 24,
          (∑ i : Fin 17, (q4D1BFS p i : ℝ) * (w z * v z i)) *
          (∑ j : Fin 17, (q4D1BFS p j : ℝ) * ((w z)⁻¹ * v z j))) =
        coupledIntQuadForm M v := by
      unfold coupledIntQuadForm
      congr 1; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => ?_
      have hw_ne : w z ≠ 0 := (Real.exp_pos _).ne'
      have hs1 : (∑ i : Fin 17, (q4D1BFS p i : ℝ) * (w z * v z i)) =
          w z * ∑ i : Fin 17, (q4D1BFS p i : ℝ) * v z i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hs2 : (∑ j : Fin 17, (q4D1BFS p j : ℝ) * ((w z)⁻¹ * v z j)) =
          (w z)⁻¹ * ∑ j : Fin 17, (q4D1BFS p j : ℝ) * v z j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hs1, hs2]
      calc w z * (∑ i, (q4D1BFS p i : ℝ) * v z i) * ((w z)⁻¹ * (∑ j, (q4D1BFS p j : ℝ) * v z j))
          = (w z * (w z)⁻¹) * (∑ i, (q4D1BFS p i : ℝ) * v z i) ^ 2 := by ring
        _ = (∑ i, (q4D1BFS p i : ℝ) * v z i) ^ 2 := by rw [mul_inv_cancel₀ hw_ne, one_mul]
    have hint_lo : (1 / 24 : ℝ) * blockVecNormSq M v ≤ coupledIntQuadForm M v := by
      unfold coupledIntQuadForm blockVecNormSq blockVecInner
      rw [show (1 / 24 : ℝ) = (1 / 6 : ℝ) * (1 / 4 : ℝ) by norm_num, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
      have hgap := q4HBFS_spectral_gap_gt_quarter (v z)
      have hnn : 0 ≤ ∑ i : Fin 17, (v z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp_rw [← sq]; linarith
    -- 2) Face-bridge tilted term bounded below by `-(1/2)(cosh μ - 1) * ‖v‖²`:
    have hfb_lo :
        -((1 / 2 : ℝ) * (Real.cosh μ - 1)) * blockVecNormSq M v ≤
        (1 / 6 : ℝ) * (∑ z : Site M, ∑ ν : Axis, ∑ q ∈ fbPlaqSet ν,
          (optEval (fun i => w z * v z i) (chordOpt (fbEdgeCurr ν q)) -
           optEval (fun i => w (z + Pi.single ν 1) * v (z + Pi.single ν 1) i) (chordOpt (fbEdgeNext ν q))) *
          (optEval (fun i => (w z)⁻¹ * v z i) (chordOpt (fbEdgeCurr ν q)) -
           optEval (fun i => (w (z + Pi.single ν 1))⁻¹ * v (z + Pi.single ν 1) i) (chordOpt (fbEdgeNext ν q)))) := by
      have hterm (z : Site M) (ν : Axis) (q : BlockOffset × Directions) :
          -(Real.cosh μ - 1) *
            ((optEval (v z) (chordOpt (fbEdgeCurr ν q))) ^ 2 +
             (optEval (v (z + Pi.single ν 1)) (chordOpt (fbEdgeNext ν q))) ^ 2) ≤
          (optEval (fun i => w z * v z i) (chordOpt (fbEdgeCurr ν q)) -
           optEval (fun i => w (z + Pi.single ν 1) * v (z + Pi.single ν 1) i) (chordOpt (fbEdgeNext ν q))) *
          (optEval (fun i => (w z)⁻¹ * v z i) (chordOpt (fbEdgeCurr ν q)) -
           optEval (fun i => (w (z + Pi.single ν 1))⁻¹ * v (z + Pi.single ν 1) i) (chordOpt (fbEdgeNext ν q))) := by
        have hopt_mul (c : ℝ) (f : Fin 17 → ℝ) (o : Option (Fin 17)) :
            optEval (fun i => c * f i) o = c * optEval f o := optEval_smul c f o
        rw [hopt_mul, hopt_mul, hopt_mul, hopt_mul]
        set a := optEval (v z) (chordOpt (fbEdgeCurr ν q))
        set b := optEval (v (z + Pi.single ν 1)) (chordOpt (fbEdgeNext ν q))
        set t : ℝ := μ * ((torusDist1 M (z + Pi.single ν 1) y' : ℝ) - (torusDist1 M z y' : ℝ))
        have hw1 : w z * (w z)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
        have hw2 : w (z + Pi.single ν 1) * (w (z + Pi.single ν 1))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.exp_pos _).ne'
        have hratio : w z * (w (z + Pi.single ν 1))⁻¹ + w (z + Pi.single ν 1) * (w z)⁻¹ =
            2 * Real.cosh t := by
          dsimp only [w]
          rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, Real.cosh_eq]
          have he1 : μ * (torusDist1 M z y' : ℝ) + -(μ * (torusDist1 M (z + Pi.single ν 1) y' : ℝ)) = -t := by
            dsimp only [t]; ring
          have he2 : μ * (torusDist1 M (z + Pi.single ν 1) y' : ℝ) + -(μ * (torusDist1 M z y' : ℝ)) = t := by
            dsimp only [t]; ring
          rw [he1, he2]; ring
        have ht_abs : |t| ≤ μ := by
          dsimp only [t]
          rw [abs_mul, abs_of_nonneg hμ]
          exact (mul_le_mul_of_nonneg_left (torusDist1_step_abs_le_one M z y' ν) hμ).trans_eq (mul_one μ)
        have hcosh_le : Real.cosh t ≤ Real.cosh μ := by
          rw [← Real.cosh_abs t]
          exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (abs_nonneg t), abs_of_nonneg hμ]; exact ht_abs)
        have hcosh_ge1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
        have hexpand :
            (w z * a - w (z + Pi.single ν 1) * b) * ((w z)⁻¹ * a - (w (z + Pi.single ν 1))⁻¹ * b) =
              (a - b) ^ 2 - 2 * (Real.cosh t - 1) * (a * b) := by
          calc (w z * a - w (z + Pi.single ν 1) * b) * ((w z)⁻¹ * a - (w (z + Pi.single ν 1))⁻¹ * b)
              = (w z * (w z)⁻¹) * a ^ 2 + (w (z + Pi.single ν 1) * (w (z + Pi.single ν 1))⁻¹) * b ^ 2 -
                  (w z * (w (z + Pi.single ν 1))⁻¹ + w (z + Pi.single ν 1) * (w z)⁻¹) * (a * b) := by ring
            _ = a ^ 2 + b ^ 2 - 2 * Real.cosh t * (a * b) := by rw [hw1, hw2, hratio]; ring
            _ = (a - b) ^ 2 - 2 * (Real.cosh t - 1) * (a * b) := by ring
        rw [hexpand]
        have hab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        have h1 : 2 * (Real.cosh t - 1) * (a * b) ≤ (Real.cosh t - 1) * (a ^ 2 + b ^ 2) := by
          nlinarith [sq_nonneg (a - b), hcosh_ge1]
        have h2 : (Real.cosh t - 1) * (a ^ 2 + b ^ 2) ≤ (Real.cosh μ - 1) * (a ^ 2 + b ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [sq_nonneg (a - b)]
      have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
        Finset.sum_le_sum fun ν (_ : ν ∈ Finset.univ) =>
          Finset.sum_le_sum fun q (_ : q ∈ fbPlaqSet ν) => hterm z ν q
      have hfactor :
          (∑ z : Site M, ∑ ν : Axis, ∑ q ∈ fbPlaqSet ν,
            -(Real.cosh μ - 1) * ((optEval (v z) (chordOpt (fbEdgeCurr ν q))) ^ 2 +
              (optEval (v (z + Pi.single ν 1)) (chordOpt (fbEdgeNext ν q))) ^ 2)) =
          -(Real.cosh μ - 1) * (3 * blockVecNormSq M v) := by
        simp_rw [← Finset.mul_sum]
        rw [sum_fb_edge_sq_eq_three_normSq]
      rw [hfactor] at hsum
      linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    rw [hint_inv]; linarith
  refine ⟨hcoerc, ?_⟩
  -- Instantiate Combes–Thomas at `μ = 1/4` (`1/24 - (1/2)(cosh(1/4) - 1) ≥ 1/40`):
  let w : Site M → ℝ := fun z => Real.exp ((1 / 4 : ℝ) * (torusDist1 M z y' : ℝ))
  let g : Site M → Fin 17 → ℝ := (coupledHessianEquiv M).symm (blockDelta M y' u)
  let gv : Site M → Fin 17 → ℝ := fun z i => w z * g z i
  have hcoerc_gv := hcoerc (1 / 4 : ℝ) gv (by norm_num)
  have h140 : (1 / 40 : ℝ) ≤ (1 / 24 : ℝ) - (1 / 2 : ℝ) * (Real.cosh (1 / 4 : ℝ) - 1) := by
    linarith [cosh_quarter_sub_one_le]
  have hAg : coupledHessianOp M g = blockDelta M y' u :=
    (coupledHessianEquiv M).apply_symm_apply (blockDelta M y' u)
  have hwinv : (fun z i => (w z)⁻¹ * gv z i) = g := by
    funext z i; dsimp only [gv]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hrhs_eq : blockVecInner M (fun z i => w z * gv z i)
      (coupledHessianOp M (fun z i => (w z)⁻¹ * gv z i)) =
      blockVecInner M gv (fun z i => w z * blockDelta M y' u z i) := by
    rw [hwinv, hAg]
    unfold blockVecInner; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by
      dsimp only [gv]; ring
  -- Actually `⟨W gv, A (W⁻¹ gv)⟩` had TWO factors of `w`! Wait: `v := gv` gives `W⁻¹ gv = g`, so LHS is `⟨W gv, A g⟩ = ⟨gv, W (A g)⟩` ONLY if `W` is applied ONCE!
  -- Let `v := gv = W g`: then `W⁻¹ v = g`, so `⟨W v, A (W⁻¹ v)⟩` has `W (W g)`, NOT `W g`!
  -- Wait: `hcoerc` is `⟨W v, A (W⁻¹ v)⟩` — we want `v` such that `W⁻¹ v = g`, wait:
  -- `⟨W v, A (W⁻¹ v)⟩ = ⟨v, W A W⁻¹ v⟩`!
  -- So with `v := gv = W g`, we have `W⁻¹ v = g`, hence `⟨v, W A W⁻¹ v⟩ = ⟨gv, W (A g)⟩`!
  -- Notice in `hcoerc`, `blockVecInner M (fun z i => w z * v z i) (A (fun z i => (w z)⁻¹ * v z i))`
  -- ALREADY EQUALS `blockVecInner M v (fun z i => w z * A (fun z i => (w z)⁻¹ * v z i) z i)`!
  have hrhs_exact : blockVecInner M (fun z i => w z * gv z i)
      (coupledHessianOp M (fun z i => (w z)⁻¹ * gv z i)) =
      blockVecInner M gv (fun z i => w z * blockDelta M y' u z i) := hrhs_eq
  have hinner_lb : (1 / 40 : ℝ) * blockVecNormSq M gv ≤
      blockVecInner M gv (fun z i => w z * blockDelta M y' u z i) := by
    calc (1 / 40 : ℝ) * blockVecNormSq M gv
        ≤ ((1 / 24 : ℝ) - (1 / 2 : ℝ) * (Real.cosh (1 / 4 : ℝ) - 1)) * blockVecNormSq M gv :=
          mul_le_mul_of_nonneg_right h140 (blockVecNormSq_nonneg M gv)
      _ ≤ blockVecInner M (fun z i => w z * gv z i)
            (coupledHessianOp M (fun z i => (w z)⁻¹ * gv z i)) := hcoerc_gv
      _ = blockVecInner M gv (fun z i => w z * blockDelta M y' u z i) := hrhs_exact
  have hcs := blockVecInner_sq_le M gv (fun z i => w z * blockDelta M y' u z i)
  have hnorm_rhs : blockVecNormSq M (fun z i => w z * blockDelta M y' u z i) =
      ∑ i : Fin 17, (u i) ^ 2 := by
    unfold blockVecNormSq blockVecInner blockDelta
    rw [Finset.sum_eq_single y']
    · have hwy' : w y' = 1 := by dsimp only [w]; rw [torusDist1_self]; simp
      simp [hwy', sq]
    · intro z _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ y')).elim
  have hgv_le : blockVecNormSq M gv ≤ 40 ^ 2 * ∑ i : Fin 17, (u i) ^ 2 := by
    rw [hnorm_rhs] at hcs
    have hnn := blockVecNormSq_nonneg M gv
    have hsq := (pow_le_pow_left₀ (by positivity) hinner_lb 2).trans hcs
    by_cases h0 : blockVecNormSq M gv = 0
    · rw [h0]; positivity
    · have hpos : 0 < blockVecNormSq M gv := lt_of_le_of_ne hnn (Ne.symm h0)
      nlinarith
  have hcoord : (w y) ^ 2 * ∑ i : Fin 17, (g y i) ^ 2 ≤ blockVecNormSq M gv := by
    unfold blockVecNormSq blockVecInner
    have h1 : (w y) ^ 2 * ∑ i : Fin 17, (g y i) ^ 2 = ∑ i : Fin 17, gv y i * gv y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [gv]; ring
    rw [h1]
    exact Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Finset.mem_univ y)
  have hwy_sq : (w y) ^ 2 = Real.exp ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) := by
    dsimp only [w]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hcomb : Real.exp ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) * ∑ i : Fin 17, (g y i) ^ 2 ≤
      40 ^ 2 * ∑ i : Fin 17, (u i) ^ 2 := by
    rw [← hwy_sq]; exact hcoord.trans hgv_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ))).le
  have hcancel : Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) *
      Real.exp ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) = 1 := by
    rw [← Real.exp_add, show -(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ) + (1 / 2 : ℝ) * (torusDist1 M y y' : ℝ) = 0 by ring,
      Real.exp_zero]
  calc ∑ i : Fin 17, (g y i) ^ 2
      = (Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ))) * ∑ i : Fin 17, (g y i) ^ 2 := by
          rw [hcancel, one_mul]
    _ = Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) *
          (Real.exp ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) * ∑ i : Fin 17, (g y i) ^ 2) := by ring
    _ ≤ Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) * (40 ^ 2 * ∑ i : Fin 17, (u i) ^ 2) := hmul
    _ = 40 ^ 2 * Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) * ∑ i : Fin 17, (u i) ^ 2 := by ring

/-! ## 4. Non-Gaussian Face-Bridge Polymer KP Convergence & Non-Empty Simultaneous Small-Field / Large-Field Weak-Coupling Intersection -/

/-- **Theorem 4A (UNIFORM-IN-VOLUME KOTECKÝ–PREISS CONVERGENCE OF THE CUBIC/QUARTIC NON-GAUSSIAN FACE-BRIDGE POLYMER GAS):**
Replacing Lemma #2's linear `O(β r)` face-bridge bound with the exact background-field non-Gaussian
remainder `faceBridgeNonGaussRem` (`O(β r³)`!), whenever `β * (16 r³ + (249/2) r⁴) ≤ 1/46`,
the `16`-neighbor Mayer polymer gas `K_fb^{NG}(e) := exp(-β * faceBridgeNonGaussRem M e) - 1`
satisfies `KoteckyPreissCond Finset.univ`, `Z_poly(Λ) ≠ 0`, and uniform `O(1)` ratio bounds
across ALL `M ≥ 1`! -/
theorem su3_nongauss_face_bridge_kp_cubic (M : ℕ+) {β r : ℝ}
    (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hCubicCap : β * (16 * r ^ 3 + (249 / 2 : ℝ) * r ^ 4) ≤ 1 / 46)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3)
    (hIntBall : ∀ y l, ‖su3Mat (W_int y l) - 1‖ ≤ r)
    (hBdyBall : ∀ y l, ‖su3Mat (W_bdy y l) - 1‖ ≤ r) :
    let K : Site M × Axis → ℝ := fun e => Real.exp (-β * faceBridgeNonGaussRem M e W_int W_bdy) - 1
    let P : PolymerModel (Site M × Axis) :=
      { incompat := coarseFaceIncompat M
        decIncompat := inferInstance
        refl := coarseFaceIncompat_refl M
        symm := coarseFaceIncompat_symm M
        w := fun e => (K e : ℂ)
        a := fun _ => 1
        a_nonneg := fun _ => zero_le_one }
    (∀ e, |K e| ≤ Real.exp (1 / 46 : ℝ) - 1) ∧
    P.KoteckyPreissCond Finset.univ ∧
    (∀ Λ ⊆ (Finset.univ : Finset (Site M × Axis)),
      P.Z Λ ≠ 0 ∧ ∀ e ∈ Λ,
        ‖P.Z (Λ.erase e) / P.Z Λ‖ ≤ Real.exp ((Real.exp (1 / 46 : ℝ) - 1) * Real.exp 1)) := by
  intro K P
  have hK_le (e : Site M × Axis) : |K e| ≤ Real.exp (1 / 46 : ℝ) - 1 := by
    have hR := su3_face_bridge_nongauss_cubic_bound M e hr0 hr1 W_int W_bdy
      (hIntBall e.1) (hIntBall (e.1 + Pi.single e.2 1)) (hBdyBall e.1)
    have hx : |-β * faceBridgeNonGaussRem M e W_int W_bdy| ≤ 1 / 46 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_left hR hβ).trans hCubicCap
    set x : ℝ := -β * faceBridgeNonGaussRem M e W_int W_bdy
    change |Real.exp x - 1| ≤ Real.exp (1 / 46 : ℝ) - 1
    rw [abs_le]
    have hx_lo : -(1 / 46 : ℝ) ≤ x := (abs_le.mp hx).1
    have hx_hi : x ≤ 1 / 46 := (abs_le.mp hx).2
    constructor
    · have h1 : Real.exp (-(1 / 46 : ℝ)) ≤ Real.exp x := Real.exp_le_exp.mpr hx_lo
      have h2 : 2 ≤ Real.exp (1 / 46 : ℝ) + Real.exp (-(1 / 46 : ℝ)) := by
        have hpos := Real.exp_pos (1 / 46 : ℝ)
        rw [Real.exp_neg]
        have hmul := mul_le_mul_of_nonneg_right (sq_nonneg (Real.exp (1 / 46 : ℝ) - 1)) (inv_pos.mpr hpos).le
        have hc : (Real.exp (1 / 46 : ℝ) - 1) ^ 2 * (Real.exp (1 / 46 : ℝ))⁻¹ =
            Real.exp (1 / 46 : ℝ) - 2 + (Real.exp (1 / 46 : ℝ))⁻¹ := by
          field_simp [hpos.ne']; ring
        linarith
      linarith
    · linarith [Real.exp_le_exp.mpr hx_hi]
  have hKP : P.KoteckyPreissCond Finset.univ := by
    intro e _
    calc ∑ e' ∈ P.nbhd e Finset.univ, ‖P.w e'‖ * Real.exp (P.a e')
        = ∑ e' ∈ P.nbhd e Finset.univ, |K e'| * Real.exp 1 := by
          refine Finset.sum_congr rfl fun e' _ => ?_
          change ‖(K e' : ℂ)‖ * Real.exp 1 = |K e'| * Real.exp 1
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _e' ∈ P.nbhd e Finset.univ, (Real.exp (1 / 46 : ℝ) - 1) * Real.exp 1 :=
          Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_right (hK_le e') (Real.exp_pos 1).le
      _ = ((P.nbhd e Finset.univ).card : ℝ) * ((Real.exp (1 / 46 : ℝ) - 1) * Real.exp 1) := by
          simp [Finset.sum_const]
      _ ≤ 16 * ((Real.exp (1 / 46 : ℝ) - 1) * Real.exp 1) := by
          have hc : ((P.nbhd e Finset.univ).card : ℝ) ≤ 16 := by
            exact_mod_cast card_coarseFaceIncompat_le_16 M e
          exact mul_le_mul_of_nonneg_right hc
            (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) (Real.exp_pos 1).le)
      _ ≤ 1 := by linarith [face_bridge_kp_explicit_kappa]
  have hres := P.kotecky_preiss_partition_nonvanishing_and_ratio hKP
  refine ⟨hK_le, hKP, fun Λ hΛ => ?_⟩
  obtain ⟨hZ, hrat⟩ := hres Λ hΛ
  refine ⟨hZ, fun e he => (hrat e he).trans (Real.exp_le_exp.mpr ?_)⟩
  change ‖(K e : ℂ)‖ * Real.exp 1 ≤ (Real.exp (1 / 46 : ℝ) - 1) * Real.exp 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK_le e) (Real.exp_pos 1).le

/-- Common weak-coupling Balaban link radius `r(β) = (1/10) * β^{-1/3}`. -/
def balabanR (β : ℝ) : ℝ := (1 / 10 : ℝ) * β ^ (-(1 : ℝ) / 3)

/-- Common weak-coupling Balaban plaquette cutoff `δ(β) = r(β)² / 54` (so `3 √(6 δ(β)) = r(β)`!). -/
def balabanDelta (β : ℝ) : ℝ := (balabanR β) ^ 2 / 54

/-- Common weak-coupling Balaban 8D axial Peierls ball radius `ε(β) = r(β) / 50`. -/
def balabanEps (β : ℝ) : ℝ := balabanR β / 50

private lemma log_ten_lt_five_halves : Real.log (10 : ℝ) < 5 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, zero_add] at h
  norm_num at h; linarith

private lemma haarBallFloor8D_inv_le_poly {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (haarBallFloor8D ε)⁻¹ ≤ (11 : ℝ) * (10 : ℝ) ^ 9 / ε ^ 8 := by
  unfold haarBallFloor8D
  rw [inv_inv]
  have hceil_le (K : ℝ) (hK : 0 ≤ K) : (Nat.ceil (K / ε) : ℝ) ≤ (K + 1) / ε := by
    have h1 : (Nat.ceil (K / ε) : ℝ) < K / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
    have h3 : K / ε + 1 / ε = (K + 1) / ε := (add_div K 1 ε).symm
    linarith
  have hm1 : (Nat.ceil (62 / ε) : ℝ) ≤ 63 / ε := (hceil_le 62 (by norm_num)).trans_eq (by norm_num)
  have hm2 : (Nat.ceil (18 / ε) : ℝ) ≤ 19 / ε := (hceil_le 18 (by norm_num)).trans_eq (by norm_num)
  have hm3 : (Nat.ceil (9 / ε) : ℝ) ≤ 10 / ε := (hceil_le 9 (by norm_num)).trans_eq (by norm_num)
  have hm4 : (Nat.ceil (11 / ε) : ℝ) ≤ 12 / ε := (hceil_le 11 (by norm_num)).trans_eq (by norm_num)
  have hm5 : (Nat.ceil (26 / ε) : ℝ) ≤ 27 / ε := (hceil_le 26 (by norm_num)).trans_eq (by norm_num)
  push_cast
  have hprod :
      (Nat.ceil (62 / ε) : ℝ) * (Nat.ceil (18 / ε) : ℝ) * (Nat.ceil (9 / ε) : ℝ) *
      (Nat.ceil (9 / ε) : ℝ) * (Nat.ceil (11 / ε) : ℝ) * (Nat.ceil (9 / ε) : ℝ) *
      (Nat.ceil (26 / ε) : ℝ) * (Nat.ceil (26 / ε) : ℝ) ≤
      (63 / ε) * (19 / ε) * (10 / ε) * (10 / ε) * (12 / ε) * (10 / ε) * (27 / ε) * (27 / ε) := by
    gcongr
  have hconst :
      (63 / ε) * (19 / ε) * (10 / ε) * (10 / ε) * (12 / ε) * (10 / ε) * (27 / ε) * (27 / ε) =
      (10471356000 : ℝ) / ε ^ 8 := by field_simp [hε0.ne']; ring
  have h11 : (10471356000 : ℝ) / ε ^ 8 ≤ (11 : ℝ) * (10 : ℝ) ^ 9 / ε ^ 8 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact hprod.trans (hconst.le.trans h11)

/-- **Theorem 4B (NON-EMPTY SIMULTANEOUS SMALL-FIELD / LARGE-FIELD WEAK-COUPLING INTERSECTION — SHATTERING LEMMA #2's `21,938,688 β² δ ≤ 1` IMPOSSIBILITY WALL!):**
At ONE explicit common cutoff (`r(β) = (1/10) β^{-1/3}`, `δ(β) = r(β)² / 54`, `ε(β) = r(β) / 50`),
for EVERY `β ≥ 10²¹` and EVERY `M ≥ 1`:
1. **Exact small-field link radius match:** `3 * √(6 * δ(β)) = r(β)` (`0 < r(β) ≤ 1`), so small-field
   interior plaquettes `plaqDefect ≤ δ(β)` automatically force `‖W_int - 1‖ ≤ r(β)` via Lemma #2.
2. **Small-Field Non-Gaussian Face-Bridge KP (`16`-neighbor):**
   `β * (16 * r(β)³ + (249/2) * r(β)⁴) ≤ 1 / 46`, so `su3_nongauss_face_bridge_kp_cubic` certifies
   `KoteckyPreissCond Finset.univ` on `K_fb^{NG}` uniformly in `M ≥ 1`!
3. **Large-Field 8D Axial Peierls KP (`33`-block):**
   `blockLargeFieldActivityAxial (haarBallFloor8D (ε(β))) (ε(β)) β (δ(β)) < 321 / 100000 < κ_KP(33)`,
   simultaneously certifying `KoteckyPreissCond Finset.univ` on `PublicWilson.wilsonLaw su3GaugeGroup`
   for ALL `M ≥ 1`!
*(Honesty label: `β ≥ 10²¹` is strictly the coupling where this analytic upper estimate first
certifies BOTH conditions simultaneously, NOT a physical failure bound below `10²¹`.)* -/
theorem su3_small_field_large_field_nonempty_intersection (M : ℕ+) {β : ℝ}
    (hβ : (10 : ℝ) ^ 21 ≤ β) :
    0 < balabanR β ∧ balabanR β ≤ 1 ∧
    3 * Real.sqrt (6 * balabanDelta β) = balabanR β ∧
    β * (16 * (balabanR β) ^ 3 + (249 / 2 : ℝ) * (balabanR β) ^ 4) ≤ 1 / 46 ∧
    blockLargeFieldActivityAxial (haarBallFloor8D (balabanEps β)) (balabanEps β) β (balabanDelta β) <
      321 / 100000 ∧
    (∀ Y : Finset (Site M),
      ((wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)
        {U | ∀ y ∈ Y, IsLargeFieldBlock M (balabanDelta β) U y}).toReal ≤
        (321 / 100000 : ℝ) ^ Y.card) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  set u : ℝ := β ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hβ_pos _
  have hu_cube : u ^ 3 = β := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    norm_num
  have hu_ge : (10 : ℝ) ^ 7 ≤ u := by
    have hpow : ((10 : ℝ) ^ 7) ^ 3 ≤ u ^ 3 := by rw [hu_cube]; norm_num at hβ ⊢; linarith
    by_contra hlt
    push Not at hlt
    have : u ^ 3 < ((10 : ℝ) ^ 7) ^ 3 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    linarith
  have hr_eq : balabanR β = 1 / (10 * u) := by
    unfold balabanR
    have hneg : β ^ (-(1 : ℝ) / 3) = u⁻¹ := by
      dsimp only [u]
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hβ_pos.le]
    rw [hneg]; field_simp [hu_pos.ne']
  have hr_pos : 0 < balabanR β := by rw [hr_eq]; positivity
  have hr_le1 : balabanR β ≤ 1 := by
    rw [hr_eq, div_le_one (by positivity)]; linarith
  have hsqrt_match : 3 * Real.sqrt (6 * balabanDelta β) = balabanR β := by
    unfold balabanDelta
    have h1 : 6 * ((balabanR β) ^ 2 / 54) = (balabanR β / 3) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]; ring
  -- Small-field cubic/quartic cap:
  have hsf_cap : β * (16 * (balabanR β) ^ 3 + (249 / 2 : ℝ) * (balabanR β) ^ 4) ≤ 1 / 46 := by
    rw [hr_eq, ← hu_cube]
    have hexact : u ^ 3 * (16 * (1 / (10 * u)) ^ 3 + (249 / 2 : ℝ) * (1 / (10 * u)) ^ 4) =
        16 / 1000 + (249 / 20000 : ℝ) / u := by
      field_simp [hu_pos.ne']; ring
    rw [hexact]
    have hinv : (249 / 20000 : ℝ) / u ≤ (249 / 20000 : ℝ) / ((10 : ℝ) ^ 7) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hu_ge
    linarith
  -- Large-field 8D axial Peierls bound `< 321 / 100000`:
  have hε_eq : balabanEps β = 1 / (500 * u) := by
    unfold balabanEps; rw [hr_eq]; ring
  have hε_pos : 0 < balabanEps β := by rw [hε_eq]; positivity
  have hε_le1 : balabanEps β ≤ 1 := by
    rw [hε_eq, div_le_one (by positivity)]; linarith
  have hδ_pos : 0 < balabanDelta β := by unfold balabanDelta; positivity
  have hexp_margin : (14 : ℝ) / 100000 * u ≤
      β * (balabanDelta β - (509 / 48 : ℝ) * (balabanEps β) ^ 2) := by
    unfold balabanDelta balabanEps
    rw [hr_eq, ← hu_cube]
    have hcalc : u ^ 3 * ((1 / (10 * u)) ^ 2 / 54 - (509 / 48 : ℝ) * (1 / (10 * u) / 50) ^ 2) =
        (15419 / 108000000 : ℝ) * u := by
      field_simp [hu_pos.ne']; ring
    rw [hcalc]
    nlinarith [hu_pos]
  have hfloor_inv : (haarBallFloor8D (balabanEps β))⁻¹ ≤ (10 : ℝ) ^ 32 * u ^ 8 := by
    have h1 := haarBallFloor8D_inv_le_poly hε_pos hε_le1
    have h2 : (11 : ℝ) * (10 : ℝ) ^ 9 / (balabanEps β) ^ 8 =
        (11 : ℝ) * (10 : ℝ) ^ 9 * (500 : ℝ) ^ 8 * u ^ 8 := by
      rw [hε_eq]; field_simp [hu_pos.ne']
    rw [h2] at h1
    have h3 : (11 : ℝ) * (10 : ℝ) ^ 9 * (500 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 32 := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hlog_u : Real.log u ≤ u / (10 : ℝ) ^ 7 + 33 / 2 := by
    have hdiv : u = (u / (10 : ℝ) ^ 7) * (10 : ℝ) ^ 7 := by field_simp
    have hlog_split : Real.log u = Real.log (u / (10 : ℝ) ^ 7) + 7 * Real.log (10 : ℝ) := by
      conv_lhs => rw [hdiv]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; rfl
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / (10 : ℝ) ^ 7)
    have h2 := log_ten_lt_five_halves
    linarith
  have hlog_floor : Real.log ((haarBallFloor8D (balabanEps β))⁻¹) ≤ 80 + 8 * Real.log u := by
    have hfp : 0 < (haarBallFloor8D (balabanEps β))⁻¹ := inv_pos.mpr (haarBallFloor8D_pos hε_pos)
    calc Real.log ((haarBallFloor8D (balabanEps β))⁻¹)
        ≤ Real.log ((10 : ℝ) ^ 32 * u ^ 8) := Real.log_le_log hfp hfloor_inv
      _ = 32 * Real.log (10 : ℝ) + 8 * Real.log u := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ 80 + 8 * Real.log u := by linarith [log_ten_lt_five_halves]
  have hpf_le : peierlsFactorAxial (haarBallFloor8D (balabanEps β)) (balabanEps β) β (balabanDelta β) ≤
      Real.exp (-72 : ℝ) := by
    unfold peierlsFactorAxial
    have hfp : 0 < haarBallFloor8D (balabanEps β) := haarBallFloor8D_pos hε_pos
    have hrew : (haarBallFloor8D (balabanEps β)) ^ (-(49 : ℝ) / 16) =
        Real.exp ((49 / 16 : ℝ) * Real.log ((haarBallFloor8D (balabanEps β))⁻¹)) := by
      rw [show -(49 : ℝ) / 16 = -((49 : ℝ) / 16) by ring, Real.rpow_neg hfp.le,
        ← Real.inv_rpow hfp.le, Real.rpow_def_of_pos (inv_pos.mpr hfp)]
      congr 1; ring
    rw [hrew, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    -- `(49/16) * (80 + 8 * (u / 10^7 + 33/2)) - (14/100000) * u ≤ -72`!
    linarith [hlog_floor, hlog_u, hexp_margin, hu_ge]
  have hact_lt :
      blockLargeFieldActivityAxial (haarBallFloor8D (balabanEps β)) (balabanEps β) β (balabanDelta β) <
        321 / 100000 := by
    unfold blockLargeFieldActivityAxial
    have hpow : (peierlsFactorAxial (haarBallFloor8D (balabanEps β)) (balabanEps β) β (balabanDelta β)) ^
        ((1 : ℝ) / 6) ≤ Real.exp (-12 : ℝ) := by
      calc _ ≤ (Real.exp (-72 : ℝ)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow (peierlsFactorAxial_pos (haarBallFloor8D_pos hε_pos) _ _ _).le hpf_le (by norm_num)
        _ = Real.exp (-12 : ℝ) := by rw [← Real.exp_mul]; norm_num
    have he12 : (30000 : ℝ) < Real.exp 12 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12) 10
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h
      norm_num at h; linarith
    have heneg12 : Real.exp (-12 : ℝ) < 1 / 30000 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 12) (by norm_num)]
      linarith
    calc 96 * (peierlsFactorAxial (haarBallFloor8D (balabanEps β)) (balabanEps β) β (balabanDelta β)) ^ ((1 : ℝ) / 6)
        ≤ 96 * Real.exp (-12 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ < 96 * (1 / 30000 : ℝ) := mul_lt_mul_of_pos_left heneg12 (by norm_num)
      _ < 321 / 100000 := by norm_num
  have hprob (Y : Finset (Site M)) :
      ((wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)
        {U | ∀ y ∈ Y, IsLargeFieldBlock M (balabanDelta β) U y}).toReal ≤
        (321 / 100000 : ℝ) ^ Y.card := by
    have hpf_le1 : peierlsFactorAxial (haarBallFloor8D (balabanEps β)) (balabanEps β) β (balabanDelta β) ≤ 1 :=
      hpf_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hbd := su3_4d_block_large_field_peierls_axial M hβ_pos hδ_pos hε_pos
      (haarBallFloor8D_pos hε_pos) (su3Haar_frobBall_ge_8d hε_pos) hpf_le1 Y
    have hnn : 0 ≤ blockLargeFieldActivityAxial (haarBallFloor8D (balabanEps β)) (balabanEps β) β (balabanDelta β) := by
      unfold blockLargeFieldActivityAxial
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (peierlsFactorAxial_pos (haarBallFloor8D_pos hε_pos) _ _ _).le _)
    exact hbd.trans (pow_le_pow_left₀ hnn hact_lt.le Y.card)
  exact ⟨hr_pos, hr_le1, hsqrt_match, hsf_cap, hact_lt, hprob⟩

/-! ## 5. Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`) -/

/-- **Negative Control 1 (Lemma #2 Linear Face-Bridge Incompatibility Wall — `#160`/`#171`):**
Lemma #2's linear face-bridge KP condition `β * (72 * √(2 δ)) ≤ 1/46` (`21,938,688 * β² * δ ≤ 1`)
and large-field Peierls suppression `β * δ ≥ 1` have **EMPTY INTERSECTION** for EVERY `β ≥ 1` —
proving mathematically why background-field Gaussian integration was strictly necessary! -/
theorem neg_ctrl_01_linear_face_bridge_incompatibility {β δ : ℝ}
    (hβ : 1 ≤ β) (hδ : 0 ≤ δ)
    (hLin : β * (72 * Real.sqrt (2 * δ)) ≤ 1 / 46)
    (hPeierls : 1 ≤ β * δ) : False := by
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ β * (72 * Real.sqrt (2 * δ))) hLin 2
  have hrew : (β * (72 * Real.sqrt (2 * δ))) ^ 2 = 10368 * β ^ 2 * δ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hrew] at hsq
  have h2 : 21938688 * (β * (β * δ)) ≤ 1 := by
    have : 21938688 * (β * (β * δ)) = 2116 * (10368 * β ^ 2 * δ) := by ring
    linarith [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2116)]
  have h3 : 1 ≤ β * (β * δ) := by nlinarith
  linarith

/-- **Negative Control 2 (Naive Quadratic Face-Bridge Remainder ALSO Has Empty Intersection with Peierls!):**
Even dropping `O(r)` while leaving an unabsorbed `O(r²)` quadratic cross-term (`β * r² ≤ 1/46` with
`r = 3 √(6 δ)`) STILL has **EMPTY INTERSECTION** with `β * δ ≥ 1` for ALL `β > 0`! -/
theorem neg_ctrl_02_naive_quadratic_remainder_also_fails {β δ : ℝ}
    (hδ : 0 ≤ δ)
    (hQuad : β * (3 * Real.sqrt (6 * δ)) ^ 2 ≤ 1 / 46)
    (hPeierls : 1 ≤ β * δ) : False := by
  have hrew : (3 * Real.sqrt (6 * δ)) ^ 2 = 54 * δ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hrew] at hQuad
  linarith

/-- **Negative Control 3 (Non-Abelian `su(3)` Cubic Yang–Mills Vertex Is Strictly Nonzero!):**
Explicit skew-Hermitian traceless `su(3)` matrices `X₁, X₂, X₃` (the `su(2)` subalgebra generators
`i σ₁, i σ₂, i σ₃`) satisfy `frobInner (X₁ + X₂ - X₃) (X₁ * X₂ - X₂ * X₁) ≠ 0`, proving the
cubic `O(r³)` term in Theorem 1A CANNOT vanish for general non-commuting `SU(3)` fields! -/
theorem neg_ctrl_03_nonabelian_cubic_term_nonzero :
    ∃ X₁ X₂ X₃ : M3,
      star X₁ = -X₁ ∧ star X₂ = -X₂ ∧ star X₃ = -X₃ ∧
      Matrix.trace X₁ = 0 ∧ Matrix.trace X₂ = 0 ∧ Matrix.trace X₃ = 0 ∧
      frobInner (X₁ + X₂ - X₃) (X₁ * X₂ - X₂ * X₁) ≠ 0 := by
  let X₁ : M3 := mkM3 0 Complex.I 0 Complex.I 0 0 0 0 0
  let X₂ : M3 := mkM3 0 1 0 (-1) 0 0 0 0 0
  let X₃ : M3 := mkM3 Complex.I 0 0 0 (-Complex.I) 0 0 0 0
  refine ⟨X₁, X₂, X₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X₁, mkM3, Matrix.star_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X₂, mkM3, Matrix.star_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X₃, mkM3, Matrix.star_apply]
  · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, X₁, mkM3]
  · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, X₂, mkM3]
  · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, X₃, mkM3]
  · have hval : frobInner (X₁ + X₂ - X₃) (X₁ * X₂ - X₂ * X₁) = 4 := by
      unfold frobInner
      simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        X₁, X₂, X₃, mkM3]
      norm_num
    rw [hval]; norm_num

/-- **Negative Control 4 (Wrong-Sign Inter-Block Coupling Destroys Positivity Even at Unit Weight `-L_fb`):**
Flipping the sign of the inter-block face-bridge coupling (`coupledIntQuadForm - coupledFbQuadForm`)
on `M = 2` turns strictly NEGATIVE (`< 0`) on a single-block mode `blockDelta 2 0 u` (built directly
from Lemma #4's `neg_ctrl_02_h_bfs_fails_above_26_100` witness `u`), proving that the positive sign of
`+L_fb` is essential for the uniform `1/24` spectral gap! -/
theorem neg_ctrl_04_wrong_sign_interblock_breaks_gap :
    let M : ℕ+ := ⟨2, by decide⟩
    ∃ v : Site M → Fin 17 → ℝ,
      0 < blockVecNormSq M v ∧
      coupledIntQuadForm M v - coupledFbQuadForm M v < 0 := by
  let M : ℕ+ := ⟨2, by decide⟩
  obtain ⟨u, hu_pos, hu_lt⟩ := neg_ctrl_02_h_bfs_fails_above_26_100
  let v : Site M → Fin 17 → ℝ := blockDelta M 0 u
  have hnorm : blockVecNormSq M v = ∑ i : Fin 17, (u i) ^ 2 := by
    unfold blockVecNormSq blockVecInner v blockDelta
    rw [Finset.sum_eq_single (0 : Site M)]
    · simp [sq]
    · intro z _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hint_eq : coupledIntQuadForm M v =
      (1 / 6 : ℝ) * ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * u i) ^ 2 := by
    unfold coupledIntQuadForm v blockDelta
    congr 1
    rw [Finset.sum_eq_single (0 : Site M)]
    · simp
    · intro z _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hfb_eq : coupledFbQuadForm M v = (1 / 2 : ℝ) * blockVecNormSq M v := by
    unfold coupledFbQuadForm
    have hcross (y : Site M) (μ : Axis) (q : BlockOffset × Directions) :
        (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
         optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) ^ 2 =
        (optEval (v y) (chordOpt (fbEdgeCurr μ q))) ^ 2 +
        (optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) ^ 2 := by
      by_cases hy0 : y = 0
      · have hy1 : y + Pi.single μ 1 ≠ 0 := by
          rw [hy0, zero_add]
          intro h
          have hμ := congrFun h μ
          simp only [Pi.single_eq_same, Pi.zero_apply] at hμ
          exact absurd hμ (by decide)
        have hv1 : v (y + Pi.single μ 1) = 0 := by
          funext i; dsimp only [v, blockDelta]; simp [hy1]
        have hopt0 : optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)) = 0 := by
          rw [hv1]; cases chordOpt (fbEdgeNext μ q) <;> rfl
        rw [hopt0]; ring
      · have hv0 : v y = 0 := by
          funext i; dsimp only [v, blockDelta]; simp [hy0]
        have hopt0 : optEval (v y) (chordOpt (fbEdgeCurr μ q)) = 0 := by
          rw [hv0]; cases chordOpt (fbEdgeCurr μ q) <;> rfl
        rw [hopt0]; ring
    simp_rw [hcross]
    rw [sum_fb_edge_sq_eq_three_normSq]; ring
  refine ⟨v, hnorm ▸ hu_pos, ?_⟩
  rw [hint_eq, hfb_eq, hnorm]
  linarith

/-- **Negative Control 5 (Oversized Combes–Thomas Tilt `μ = 1` Breaks Coercivity Margin):**
At `μ = 1`, `1/24 - (1/2) * (Real.cosh 1 - 1) < 0`, proving `μ` MUST stay strictly below
`arccosh(1 + 1/12)` for the tilted operator `W A_M W⁻¹` to retain a positive spectral gap! -/
theorem neg_ctrl_05_combes_thomas_fails_at_large_mu :
    (1 / 24 : ℝ) - (1 / 2 : ℝ) * (Real.cosh 1 - 1) < 0 := by
  rw [Real.cosh_eq]
  have he1 : (5 / 2 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h; linarith
  have hem1 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  linarith

/-- **Negative Control 6 (Subcritical Cutoff Exponent `α = 1/2` Outside `(2/3, 1)` Diverges!):**
Choosing `δ(β) = β^{-1/2}` (below the critical exponent `2/3` required by cubic `O(β r³)`) makes
`β * (16 * (3 √(6 δ(β)))³) > 1 / 46` for EVERY `β ≥ 1`, breaking small-field non-Gaussian KP! -/
theorem neg_ctrl_06_alpha_half_cutoff_diverges {β : ℝ} (hβ : 1 ≤ β) :
    (1 / 46 : ℝ) < β * (16 * (3 * Real.sqrt (6 * β ^ (-(1 : ℝ) / 2))) ^ 3) := by
  have hβ_pos : 0 < β := by linarith
  have hpow : β ^ (-(1 : ℝ) / 2) = (Real.sqrt β)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hβ_pos.le,
      ← Real.sqrt_eq_rpow]
  rw [hpow]
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have h1 : 1 ≤ Real.sqrt β := Real.one_le_sqrt.mpr hβ
  have h2 : 1 ≤ Real.sqrt (Real.sqrt β) := Real.one_le_sqrt.mpr h1
  have hsq6 : (2 : ℝ) ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr_eq : Real.sqrt (6 * (Real.sqrt β)⁻¹) = Real.sqrt 6 / Real.sqrt (Real.sqrt β) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, div_eq_mul_inv]
  rw [hr_eq]
  have hcube : β * (16 * (3 * (Real.sqrt 6 / Real.sqrt (Real.sqrt β))) ^ 3) =
      432 * (Real.sqrt 6) ^ 3 * Real.sqrt (Real.sqrt β) := by
    have h4 : (Real.sqrt (Real.sqrt β)) ^ 4 = β := by
      calc (Real.sqrt (Real.sqrt β)) ^ 4
          = ((Real.sqrt (Real.sqrt β)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt β) ^ 2 := by rw [Real.sq_sqrt hsqrt_pos.le]
        _ = β := Real.sq_sqrt hβ_pos.le
    have hne : Real.sqrt (Real.sqrt β) ≠ 0 := (Real.sqrt_pos.mpr hsqrt_pos).ne'
    field_simp [hne]
    nlinarith [h4]
  rw [hcube]
  have h63 : (8 : ℝ) ≤ (Real.sqrt 6) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hsq6 3]
  nlinarith

/-! ## 6. Mandatory `#print axioms` Audit (All Key Theorems & Negative Controls) -/

#print axioms su3_frob_sq_eq_skew_sq_add_quad_sq
#print axioms su3_plaqDefect_gaussian_cubic_remainder
#print axioms su3_face_plaq_covariant_cubic_remainder
#print axioms su3_plaqDefect_commuting_quartic_remainder
#print axioms block_action_exact_gaussian_nongaussian_split
#print axioms su3_face_bridge_nongauss_cubic_bound
#print axioms su3_block_int_nongauss_cubic_bound
#print axioms su3_face_bridge_covariant_plaq_bound
#print axioms fbChordDeg_eq_three
#print axioms sum_fb_edge_sq_eq_three_normSq
#print axioms coupledHessianOp_symm_and_bounds
#print axioms coupledHessianOp_saddle_point_schur_and_gaussian_integral
#print axioms coupledHessianOp_combes_thomas_exp_decay
#print axioms su3_nongauss_face_bridge_kp_cubic
#print axioms su3_small_field_large_field_nonempty_intersection
#print axioms neg_ctrl_01_linear_face_bridge_incompatibility
#print axioms neg_ctrl_02_naive_quadratic_remainder_also_fails
#print axioms neg_ctrl_03_nonabelian_cubic_term_nonzero
#print axioms neg_ctrl_04_wrong_sign_interblock_breaks_gap
#print axioms neg_ctrl_05_combes_thomas_fails_at_large_mu
#print axioms neg_ctrl_06_alpha_half_cutoff_diverges

end
end YangMills.SU3BalabanBgGauss
