-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3BalabanBackgroundGaussian
import SU3CasimirW1TightGap
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Foundational Balaban Lemma #8: Exact `SU(3)` Exponential-Map Haar Jacobian, Damped Coupled Hessian, Per-Block 17-Link Factorization, & Volume-Uniform Coupled Gaussian Tail Truncation

Closes the Haar-Jacobian determinant integration & small-field Gaussian-tail truncation
boundary explicitly left open in Foundational Balaban Lemma #5 (`SU3BalabanBackgroundGaussian`)
directly on `su3LieAlgebra`, `su3Exp`, and the coupled `17 M⁴ × 17 M⁴` inter-block Gaussian
Hessian `coupledHessianOp M` in Mathlib Lean 4 (with `0 sorry`, `0 native_decide`, and
strictly standard core axioms):

1. **Exact `su(3)` Adjoint Geometry, Killing Form `Tr(ad_X²) = -6 ‖X‖_F²`, Spectral Diagonalization,
   & Sharp Böttcher–Wenzel Commutator Bound:**
   - Proves the exact Frobenius-orthonormal Gell-Mann expansion
     `Y = ∑ a : Fin 8, frobInner (gellMannE a) Y • gellMannE a` for every `Y ∈ su3LieAlgebra`.
   - Proves skew-symmetry of `ad_X(Y) = [X, Y]`, the exact Killing-form identities
     `∑ a : Fin 8, ‖su3Ad X (gellMannE a)‖² = 6 * ‖X‖²` and
     `∑ a : Fin 8, frobInner (gellMannE a) (su3Ad X (su3Ad X (gellMannE a))) = -6 * ‖X‖²`
     directly from `gellMannE_casimir` and `gellMannE_sum_mul_mul`.
   - Proves unitary spectral diagonalization `X = Q * diag(i θ) * Q*` (`θ₀ + θ₁ + θ₂ = 0`,
     `‖X‖² = ∑ θ_j²`), the exact `A₂` root power-sum identities
     `∑_{j<k} (θ_j - θ_k)² = 3 ‖X‖²` and `∑_{j<k} (θ_j - θ_k)⁴ = (9 / 2) ‖X‖⁴`,
     and the sharp `su(3)` Böttcher–Wenzel bound `‖[X, Y]‖_F ≤ √2 * ‖X‖_F * ‖Y‖_F`.

2. **Exact `SU(3)` Left-Translated Exponential Differential `d exp_X = ∫₀¹ Ad_{exp(-s X)} ds`
   & First-Principles `8 × 8` Determinant = Weyl Root Product `su3HaarJacobian`:**
   - Defines the exact Duhamel differential matrix `su3DExpMat X hX : Matrix (Fin 8) (Fin 8) ℝ`
     with entries `∫ s in (0:ℝ)..1, frobInner (E_a) (exp(-s X) E_b exp(s X))`.
   - Proves unitary-conjugation invariance (`su3DExpMat X hX = O_Q * su3DExpMat D hD * O_Qᵀ`
     with `O_Qᵀ O_Q = I₈`), computes the exact `2 + 2 + 2 + 1 + 1` block-diagonal matrix for
     `D = diag(i θ)`, and proves **from first principles** (NOT as a heuristic assumption):
       `(su3DExpMat X hX).det = ∏_{j<k} (sin((θ_j - θ_k)/2) / ((θ_j - θ_k)/2))² = su3HaarJacobian θ`.
   - Proves the exact two-sided quadratic + quartic bounds for all `X ∈ su3LieAlgebra`:
     * Globally: `0 ≤ (su3DExpMat X hX).det ≤ 1`, and strictly positive inside the conjugate
       locus `‖X‖ < √2 * π`;
     * On the small-field ball `‖X‖ ≤ 1`:
       `exp(-(1 / 4) ‖X‖² - (3 / 176) ‖X‖⁴) ≤ (su3DExpMat X hX).det ≤ exp(-(1 / 4) ‖X‖²)`
       and equivalently
       `-(1 / 4) ‖X‖² - (3 / 176) ‖X‖⁴ ≤ log (su3DExpMat X hX).det ≤ -(1 / 4) ‖X‖²`.

3. **Haar-Damped Coupled Hessian `H_M(β) = β A_M + (1/2) I_{17 M⁴}`, Volume-Uniform Combes–Thomas
   Decay, Per-Block 17-Link Factorization, & Volume-Uniform `136 M⁴`-Dimensional Coupled
   Gaussian Tail Truncation:**
   - Absorbs the strictly negative leading `-(1 / 4) ‖X‖²` Haar-Jacobian term directly into
     Lemma #5's coupled Hessian, proving that `H_M(β) := β A_M + (1 / 2) I` strictly improves
     the spectral gap from `β / 24` to `β / 24 + 1 / 2` (staying strictly positive definite even
     at `β = 0`), preserves exact saddle-point Schur complement / MGF Gaussian integration, and
     strengthens volume-uniform Combes–Thomas exponential decay (`μ = 1 / 4`) to
     `(1 / (β / 40 + 1 / 2))² * exp(-(1 / 2) * torusDist1 M y y')` for EVERY `M ≥ 1`, `β ≥ 0`.
   - Factors the 17 interior links of each `2⁴` block into the quadratic damping factor times
     `1 + K_jac`, proving the volume- and `β`-independent quartic polymer bound
     `|K_jac| ≤ (51 / 176) * r⁴` on `‖X_i‖ ≤ r ≤ 1`.
   - Proves **directly on the `136 M⁴`-dimensional Lebesgue integral** (`Fin 8 → Site M → Fin 17 → ℝ`)
     via exact coupled-Hessian Cramér–Chernoff MGF bounds that the single-link and single-block
     small-field tail probabilities under the FULL coupled Gaussian `exp(-(1/2) ∑_a ⟨ξ_a, H_M(β) ξ_a⟩)`
     satisfy the **100% volume-uniform** bounds (`M`-independent!):
     * Single link: `≤ 16 * exp(-(β / 384 + 1 / 32) * r²)`;
     * Single `2⁴` block (17 links): `≤ 272 * exp(-(β / 384 + 1 / 32) * r²)`.
   - Wires directly into Lemma #5's `su3_small_field_large_field_nonempty_intersection` at the
     exact common cutoff `r(β) = (1/10) β^{-1/3}` for ALL `β ≥ 10²¹` and ALL `M ≥ 1`:
     quartic Haar-Jacobian activity `< 10^{-30}`, combined small-field non-Gaussian + quartic
     Haar-Jacobian bound `≤ 1 / 46` (inside the 16-neighbor KP ball), volume-uniform single-block
     coupled-Gaussian tail `< 1 / 10000`, improved Combes–Thomas decay, and simultaneous 8D axial
     Large-Field Peierls KP convergence (`< 321 / 100000`).
   - *(Honesty boundary: fixed-`a` Mathlib results; `β ≥ 10²¹` is strictly where this analytic
     upper estimate first certifies all bounds simultaneously, NOT a physical failure bound
     below `10²¹`; multi-step irrelevant-polymer reblocking contraction, the intermediate
     crossover canyon around `β = 6.0`, and the Clay Millennium continuum limit `a → 0` remain
     explicitly OPEN.)*

4. **Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`):**
   - Conjugate-locus singularity `θ = (π, -π, 0)` gives `det(d exp_X) = 0`;
   - `u(3) \ su(3)` central generator `i I₃` breaks `∑ ‖ad_X E_a‖² = 6 ‖X‖²` (`0 ≠ 18`);
   - Böttcher–Wenzel constant `√2` is exact/sharp at `(E₆, E₀)` (`‖[E₆, E₀]‖² = 2 ‖E₆‖² ‖E₀‖²`);
   - Wrong-sign `+(1/4) ‖X‖²` Jacobian exceeds `1` for every `X ≠ 0`;
   - Unfactored monolithic `17 M⁴`-link Jacobian ratio `exp((51/176) M⁴ r⁴)` diverges as `M → ∞`;
   - Critical cutoff `r(β) = c β^{-1/2}` fails weak-coupling Gaussian tail decay (`β r² = c² = O(1)`).
-/

set_option autoImplicit false

namespace YangMills.SU3BalabanHaarJac

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3BalabanBlock
open YangMills.SU3BalabanMultiStep YangMills.SU3BalabanSharp
open YangMills.SU3BalabanBgGauss YangMills.SU3W1Gap YangMills.SU3W1TightGap
open YangMills.WilsonPolymer
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate ENNReal

noncomputable section

/-! ## 1. Exact `su(3)` Orthonormal Expansion, Adjoint Killing Form, Spectral Diagonalization, & Sharp Böttcher–Wenzel Bound -/

/-- Exact identity `frobInner A B = (star A * B).trace.re` on `M3`. -/
lemma frobInner_eq_trace_re (A B : M3) : frobInner A B = (star A * B).trace.re := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Real-scalar linearity on the right in `frobInner`. -/
lemma frobInner_real_smul_right (c : ℝ) (A B : M3) :
    frobInner A (c • B) = c * frobInner A B := by
  change frobInner A ((c : ℂ) • B) = c * frobInner A B
  exact frobInner_smul_real_right c A B

/-- Real-scalar linearity on the left in `frobInner`. -/
lemma frobInner_real_smul_left (c : ℝ) (A B : M3) :
    frobInner (c • A) B = c * frobInner A B := by
  rw [frobInner_comm, frobInner_real_smul_right, frobInner_comm]

/-- Finite-sum linearity on the right in `frobInner`. -/
lemma frobInner_sum_right {ι : Type*} (s : Finset ι) (A : M3) (f : ι → M3) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [frobInner]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, frobInner_add_right, ih, Finset.sum_insert ha]

/-- Finite-sum linearity on the left in `frobInner`. -/
lemma frobInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → M3) (B : M3) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  rw [frobInner_comm, frobInner_sum_right]
  exact Finset.sum_congr rfl fun _ _ => frobInner_comm _ _

/-- Unitary conjugation preserves `frobInner`. -/
lemma frobInner_conj_unitary (Q : Matrix.unitaryGroup (Fin 3) ℂ) (A B : M3) :
    frobInner (Q.1 * A * star Q.1) (Q.1 * B * star Q.1) = frobInner A B := by
  rw [frobInner_eq_trace_re, frobInner_eq_trace_re]
  have hQ1 : star Q.1 * Q.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ2 : Q.1 * star Q.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q.2
  have hprod : star (Q.1 * A * star Q.1) * (Q.1 * B * star Q.1) = Q.1 * (star A * B) * star Q.1 := by
    simp only [star_mul, star_star, Matrix.mul_assoc]
    calc Q.1 * (star A * (star Q.1 * (Q.1 * (B * star Q.1))))
        = Q.1 * (star A * ((star Q.1 * Q.1) * (B * star Q.1))) := by noncomm_ring
      _ = Q.1 * (star A * (B * star Q.1)) := by rw [hQ1, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul]

/-- Unitary conjugation preserves Frobenius norm squared. -/
lemma frob_norm_sq_conj_unitary (Q : Matrix.unitaryGroup (Fin 3) ℂ) (A : M3) :
    ‖Q.1 * A * star Q.1‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frob_norm_sq_eq_inner, frob_norm_sq_eq_inner, frobInner_conj_unitary]

/-- Unitary conjugation preserves Frobenius norm. -/
lemma frob_norm_conj_unitary (Q : Matrix.unitaryGroup (Fin 3) ℂ) (A : M3) :
    ‖Q.1 * A * star Q.1‖ = ‖A‖ := by
  have hsq := frob_norm_sq_conj_unitary Q A
  nlinarith [norm_nonneg (Q.1 * A * star Q.1), norm_nonneg A]

/-- Unitary conjugation maps `su3LieAlgebra` into `su3LieAlgebra`. -/
lemma conj_unitary_mem_su3 (Q : Matrix.unitaryGroup (Fin 3) ℂ) {X : M3} (hX : X ∈ su3LieAlgebra) :
    Q.1 * X * star Q.1 ∈ su3LieAlgebra := by
  have hQ1 : star Q.1 * Q.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  constructor
  · simp only [star_mul, star_star, hX.1, Matrix.mul_neg, Matrix.neg_mul]
    noncomm_ring
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul, hX.2]

/-- Orthonormality of `gellMannE` expressed in `frobInner`. -/
lemma frobInner_gellMannE (a b : Fin 8) :
    frobInner (gellMannE a) (gellMannE b) = if a = b then 1 else 0 := by
  rw [frobInner_eq_trace_re, gellMannE_orthonormal]

/-- **Exact Orthonormal Basis Expansion in `su(3)`:**
Every `Y ∈ su3LieAlgebra` expands identically in the 8 Frobenius-orthonormal Gell-Mann generators
`Y = ∑ a : Fin 8, frobInner (gellMannE a) Y • gellMannE a`, with Parseval identity
`∑ a : Fin 8, (frobInner (gellMannE a) Y)² = ‖Y‖²`. -/
theorem su3_gellMannE_expansion {Y : M3} (hY : Y ∈ su3LieAlgebra) :
    (∑ a : Fin 8, (frobInner (gellMannE a) Y) ^ 2) = ‖Y‖ ^ 2 ∧
    Y = ∑ a : Fin 8, (frobInner (gellMannE a) Y) • gellMannE a := by
  have hparseval : (∑ a : Fin 8, (frobInner (gellMannE a) Y) ^ 2) = ‖Y‖ ^ 2 := by
    have htr_real (a : Fin 8) : ((gellMannE a * Y).trace).im = 0 := by
      have hst : conj (gellMannE a * Y).trace = (gellMannE a * Y).trace := by
        have h1 : conj (gellMannE a * Y).trace = (star (gellMannE a * Y)).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
        rw [h1, star_mul, hY.1, (gellMannE_mem_su3 a).1, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.trace_mul_comm]
      have him := congrArg Complex.im hst
      simp only [Complex.conj_im] at him
      linarith
    have hinner_eq (a : Fin 8) : frobInner (gellMannE a) Y = -(gellMannE a * Y).trace.re := by
      rw [frobInner_eq_trace_re, (gellMannE_mem_su3 a).1, Matrix.neg_mul, Matrix.trace_neg,
        Complex.neg_re]
    have hsq_eq (a : Fin 8) :
        (frobInner (gellMannE a) Y) ^ 2 = ((gellMannE a * Y).trace * (gellMannE a * Y).trace).re := by
      rw [hinner_eq a, Complex.mul_re, htr_real a]; ring
    simp_rw [hsq_eq]
    rw [← Complex.re_sum, gellMannE_sum_trace_mul_sq Y Y, hY.2, mul_zero, add_zero,
      frob_norm_sq_eq_inner, frobInner_eq_trace_re, hY.1, Matrix.neg_mul, Matrix.trace_neg]
  have hdiff_zero : ‖Y - ∑ a : Fin 8, (frobInner (gellMannE a) Y) • gellMannE a‖ ^ 2 = 0 := by
    set S : M3 := ∑ a : Fin 8, (frobInner (gellMannE a) Y) • gellMannE a
    have hSY : frobInner S Y = ∑ a : Fin 8, (frobInner (gellMannE a) Y) ^ 2 := by
      dsimp only [S]
      rw [frobInner_sum_left]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frobInner_real_smul_left, sq]
    have hSS : ‖S‖ ^ 2 = ∑ a : Fin 8, (frobInner (gellMannE a) Y) ^ 2 :=
      gellMannE_lincomb_norm_sq (fun a => frobInner (gellMannE a) Y)
    rw [frob_norm_sq_eq_inner, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      ← frob_norm_sq_eq_inner Y, ← frob_norm_sq_eq_inner S, frobInner_comm Y S, hSY, hSS, hparseval]
    ring
  have hnorm0 : ‖Y - ∑ a : Fin 8, (frobInner (gellMannE a) Y) • gellMannE a‖ = 0 := by
    nlinarith [norm_nonneg (Y - ∑ a : Fin 8, (frobInner (gellMannE a) Y) • gellMannE a)]
  exact ⟨hparseval, sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩

/-- Adjoint Lie bracket `ad_X(Y) = [X, Y] = X Y - Y X` on `M3`. -/
def su3Ad (X Y : M3) : M3 := X * Y - Y * X

/-- Closure of `su3LieAlgebra` under `su3Ad`. -/
lemma su3Ad_mem_su3 {X Y : M3} (hX : X ∈ su3LieAlgebra) (hY : Y ∈ su3LieAlgebra) :
    su3Ad X Y ∈ su3LieAlgebra := by
  constructor
  · unfold su3Ad
    rw [star_sub, star_mul, star_mul, hX.1, hY.1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub]
  · unfold su3Ad
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

/-- Exact skew-symmetry of `su3Ad X` with respect to `frobInner` for every `X ∈ su3LieAlgebra`. -/
lemma frobInner_su3Ad_skew {X : M3} (hX : X ∈ su3LieAlgebra) (Y Z : M3) :
    frobInner (su3Ad X Y) Z = -frobInner Y (su3Ad X Z) := by
  rw [frobInner_eq_trace_re, frobInner_eq_trace_re]
  unfold su3Ad
  rw [star_sub, star_mul, star_mul, hX.1, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm X (star Y * Z),
    Matrix.mul_assoc (star Y) Z X]
  simp only [Complex.sub_re, Complex.neg_re]
  ring

/-- **Theorem 1A (EXACT `su(3)` ADJOINT KILLING FORM `Tr(ad_X²) = -6 ‖X‖_F²`):**
For EVERY `X ∈ su3LieAlgebra`:
1. Exact Frobenius Hilbert–Schmidt norm of `ad_X`:
   `∑ a : Fin 8, ‖[X, E_a]‖_F² = 6 * ‖X‖_F²`.
2. Exact Killing trace of `ad_X²`:
   `∑ a : Fin 8, ⟨E_a, [X, [X, E_a]]⟩_F = -6 * ‖X‖_F²`. -/
theorem su3Ad_killing_form {X : M3} (hX : X ∈ su3LieAlgebra) :
    (∑ a : Fin 8, ‖su3Ad X (gellMannE a)‖ ^ 2) = 6 * ‖X‖ ^ 2 ∧
    (∑ a : Fin 8, frobInner (gellMannE a) (su3Ad X (su3Ad X (gellMannE a)))) = -6 * ‖X‖ ^ 2 := by
  have hnorm_sum : (∑ a : Fin 8, ‖su3Ad X (gellMannE a)‖ ^ 2) = 6 * ‖X‖ ^ 2 := by
    have hterm (a : Fin 8) :
        ‖su3Ad X (gellMannE a)‖ ^ 2 =
          (2 * (X * X * (gellMannE a * gellMannE a)).trace -
           2 * (X * (gellMannE a * X * gellMannE a)).trace).re := by
      have had_mem : su3Ad X (gellMannE a) ∈ su3LieAlgebra := su3Ad_mem_su3 hX (gellMannE_mem_su3 a)
      rw [frob_norm_sq_eq_inner, frobInner_eq_trace_re, had_mem.1]
      unfold su3Ad
      have hexp :
          -(X * gellMannE a - gellMannE a * X) * (X * gellMannE a - gellMannE a * X) =
            X * gellMannE a * gellMannE a * X + gellMannE a * X * X * gellMannE a -
            X * gellMannE a * X * gellMannE a - gellMannE a * X * gellMannE a * X := by
        noncomm_ring
      rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
      have ht1 : (X * gellMannE a * gellMannE a * X).trace =
          (X * X * (gellMannE a * gellMannE a)).trace := by
        rw [Matrix.trace_mul_comm (X * gellMannE a * gellMannE a) X]
        congr 1; noncomm_ring
      have ht2 : (gellMannE a * X * X * gellMannE a).trace =
          (X * X * (gellMannE a * gellMannE a)).trace := by
        rw [Matrix.trace_mul_comm (gellMannE a * X * X) (gellMannE a)]
        have hre : gellMannE a * (gellMannE a * X * X) = (gellMannE a * gellMannE a) * (X * X) := by
          noncomm_ring
        rw [hre, Matrix.trace_mul_comm]
      have ht3 : (X * gellMannE a * X * gellMannE a).trace =
          (X * (gellMannE a * X * gellMannE a)).trace := by
        congr 1; noncomm_ring
      have ht4 : (gellMannE a * X * gellMannE a * X).trace =
          (X * (gellMannE a * X * gellMannE a)).trace := by
        rw [Matrix.trace_mul_comm (gellMannE a * X * gellMannE a) X]
      rw [ht1, ht2, ht3, ht4]
      congr 1; ring
    simp_rw [hterm]
    rw [← Complex.re_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Matrix.trace_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      gellMannE_casimir, gellMannE_sum_mul_mul X, hX.2, neg_zero, zero_smul, zero_add]
    have hX2 : ‖X‖ ^ 2 = -(X * X).trace.re := by
      rw [frob_norm_sq_eq_inner, frobInner_eq_trace_re, hX.1, Matrix.neg_mul, Matrix.trace_neg,
        Complex.neg_re]
    simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_neg,
      Matrix.trace_smul, smul_eq_mul]
    rw [hX2]
    have hsimp :
        (2 * -((8 / 3 : ℂ) * (X * X).trace) - 2 * ((1 / 3 : ℂ) * (X * X).trace)) =
          (-6 : ℂ) * (X * X).trace := by ring
    rw [hsimp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have htrace_sum :
      (∑ a : Fin 8, frobInner (gellMannE a) (su3Ad X (su3Ad X (gellMannE a)))) = -6 * ‖X‖ ^ 2 := by
    have hneg (a : Fin 8) :
        frobInner (gellMannE a) (su3Ad X (su3Ad X (gellMannE a))) =
          -‖su3Ad X (gellMannE a)‖ ^ 2 := by
      have hsk := frobInner_su3Ad_skew hX (gellMannE a) (su3Ad X (gellMannE a))
      rw [frob_norm_sq_eq_inner]
      linarith
    simp_rw [hneg, Finset.sum_neg_distrib, hnorm_sum]
    ring
  exact ⟨hnorm_sum, htrace_sum⟩

/-- **Theorem 1B (EXACT UNITARY SPECTRAL DIAGONALIZATION OF `su(3)`):**
Every `X ∈ su3LieAlgebra` admits a unitary matrix `Q ∈ U(3)` and real eigenvalues
`θ : Fin 3 → ℝ` such that:
1. `θ 0 + θ 1 + θ 2 = 0` (tracelessness);
2. `‖X‖_F² = (θ 0)² + (θ 1)² + (θ 2)²`;
3. `X = Q * diag(i θ₀, i θ₁, i θ₂) * Q*`. -/
theorem su3LieAlgebra_unitary_diag {X : M3} (hX : X ∈ su3LieAlgebra) :
    ∃ (Q : Matrix.unitaryGroup (Fin 3) ℂ) (θ : Fin 3 → ℝ),
      θ 0 + θ 1 + θ 2 = 0 ∧
      ‖X‖ ^ 2 = (θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2 ∧
      X = Q.1 * Matrix.diagonal (fun j => Complex.I * (θ j : ℂ)) * star Q.1 := by
  let H : M3 := (-Complex.I) • X
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    dsimp only [H]
    rw [star_smul, hX.1]
    have hstarI : star (-Complex.I) = Complex.I := by simp
    rw [hstarI, smul_neg, ← neg_smul]
  let Q : Matrix.unitaryGroup (Fin 3) ℂ := hH.eigenvectorUnitary
  let θ : Fin 3 → ℝ := hH.eigenvalues
  have hH_spec : H = Q.1 * Matrix.diagonal (fun j => (θ j : ℂ)) * star Q.1 := by
    have h := hH.spectral_theorem
    simpa [Q, θ, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
  have hX_eq : X = Q.1 * Matrix.diagonal (fun j => Complex.I * (θ j : ℂ)) * star Q.1 := by
    have hIX : X = Complex.I • H := by
      dsimp only [H]; rw [smul_smul]; simp
    rw [hIX, hH_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hQ1 : star Q.1 * Q.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  have htr : θ 0 + θ 1 + θ 2 = 0 := by
    have h0 : X.trace = 0 := hX.2
    rw [hX_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul,
      Matrix.trace_diagonal, Fin.sum_univ_three] at h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    linarith
  have hnorm : ‖X‖ ^ 2 = (θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2 := by
    rw [hX_eq, frob_norm_sq_conj_unitary, frob_norm_sq_eq_inner, frobInner_eq_trace_re]
    have hst : star (Matrix.diagonal (fun j => Complex.I * (θ j : ℂ))) =
        Matrix.diagonal (fun j => -(Complex.I * (θ j : ℂ))) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.star_apply]
      · simp [Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
    rw [hst, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp only [Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact ⟨Q, θ, htr, hnorm, hX_eq⟩

/-- **Exact `A₂` Positive-Root Power-Sum Identities & Sharp Root Bound:**
For any traceless real triple `θ 0 + θ 1 + θ 2 = 0` with `S = (θ 0)² + (θ 1)² + (θ 2)²`:
1. `(θ 0 - θ 1)² + (θ 0 - θ 2)² + (θ 1 - θ 2)² = 3 * S`;
2. `(θ 0 - θ 1)⁴ + (θ 0 - θ 2)⁴ + (θ 1 - θ 2)⁴ = (9 / 2) * S²`;
3. For every pair `j, k : Fin 3`, `(θ j - θ k)² ≤ 2 * S` (sharp at `θ = (1, -1, 0)`). -/
lemma su3_root_power_sums {θ : Fin 3 → ℝ} (htr : θ 0 + θ 1 + θ 2 = 0) :
    let S := (θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2
    ((θ 0 - θ 1) ^ 2 + (θ 0 - θ 2) ^ 2 + (θ 1 - θ 2) ^ 2 = 3 * S) ∧
    ((θ 0 - θ 1) ^ 4 + (θ 0 - θ 2) ^ 4 + (θ 1 - θ 2) ^ 4 = (9 / 2 : ℝ) * S ^ 2) ∧
    (∀ j k : Fin 3, (θ j - θ k) ^ 2 ≤ 2 * S) := by
  intro S
  have h2 : θ 2 = -(θ 0 + θ 1) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [S]; rw [h2]; ring
  · dsimp only [S]; rw [h2]; ring
  · intro j k
    fin_cases j <;> fin_cases k <;>
      dsimp only [S, Fin.isValue] <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] <;>
      rw [h2] <;>
      nlinarith [sq_nonneg (θ 0 + θ 1), sq_nonneg (θ 0 - θ 1),
        sq_nonneg (2 * θ 0 + θ 1), sq_nonneg (θ 0 + 2 * θ 1)]

/-- **Theorem 1C (SHARP `su(3)` BÖTTCHER–WENZEL COMMUTATOR BOUND `‖[X, Y]‖_F ≤ √2 ‖X‖_F ‖Y‖_F`):**
For ALL `X ∈ su3LieAlgebra` and ALL `Y : M3`, `‖[X, Y]‖_F² ≤ 2 * ‖X‖_F² * ‖Y‖_F²` and
`‖[X, Y]‖_F ≤ √2 * ‖X‖_F * ‖Y‖_F`. (Sharpness is witnessed in `neg_ctrl_03` at `(E₆, E₀)`!) -/
theorem su3_bottcher_wenzel {X : M3} (hX : X ∈ su3LieAlgebra) (Y : M3) :
    ‖su3Ad X Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 ∧
    ‖su3Ad X Y‖ ≤ Real.sqrt 2 * ‖X‖ * ‖Y‖ := by
  obtain ⟨Q, θ, htr, hnormX, hX_eq⟩ := su3LieAlgebra_unitary_diag hX
  let D : M3 := Matrix.diagonal (fun j => Complex.I * (θ j : ℂ))
  let Z : M3 := star Q.1 * Y * Q.1
  have hQ1 : star Q.1 * Q.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ2 : Q.1 * star Q.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q.2
  have hY_eq : Y = Q.1 * Z * star Q.1 := by
    dsimp only [Z]
    calc Y = 1 * Y * 1 := by simp
      _ = (Q.1 * star Q.1) * Y * (Q.1 * star Q.1) := by rw [hQ2]
      _ = Q.1 * (star Q.1 * Y * Q.1) * star Q.1 := by noncomm_ring
  have hcomm_conj : su3Ad X Y = Q.1 * su3Ad D Z * star Q.1 := by
    unfold su3Ad
    rw [hX_eq, hY_eq]
    calc Q.1 * D * star Q.1 * (Q.1 * Z * star Q.1) - Q.1 * Z * star Q.1 * (Q.1 * D * star Q.1)
        = Q.1 * D * (star Q.1 * Q.1) * Z * star Q.1 -
          Q.1 * Z * (star Q.1 * Q.1) * D * star Q.1 := by noncomm_ring
      _ = Q.1 * (D * Z - Z * D) * star Q.1 := by rw [hQ1, Matrix.mul_one]; noncomm_ring
  have hnormZ : ‖Z‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [hY_eq, frob_norm_sq_conj_unitary]
  have hsq : ‖su3Ad X Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
    rw [hcomm_conj, frob_norm_sq_conj_unitary, ← hnormZ, hnormX]
    have hnorm_sum (A : M3) : ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ 2 := by
      rw [frob_norm_sq_eq_inner]; unfold frobInner
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hnorm_sum (su3Ad D Z), hnorm_sum Z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hentry : su3Ad D Z i j = Complex.I * (((θ i - θ j : ℝ) : ℂ)) * Z i j := by
      unfold su3Ad; dsimp only [D]
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
      ring
    rw [hentry, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hroot := (su3_root_power_sums htr).2.2 i j
    exact mul_le_mul_of_nonneg_right hroot (sq_nonneg _)
  have hlin : ‖su3Ad X Y‖ ≤ Real.sqrt 2 * ‖X‖ * ‖Y‖ := by
    have hsq2 : ‖su3Ad X Y‖ ^ 2 ≤ (Real.sqrt 2 * ‖X‖ * ‖Y‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      exact hsq
    have hrhs_nn : 0 ≤ Real.sqrt 2 * ‖X‖ * ‖Y‖ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg X)) (norm_nonneg Y)
    nlinarith [norm_nonneg (su3Ad X Y), hrhs_nn]
  exact ⟨hsq, hlin⟩

/-! ## 2. Exact `SU(3)` Left-Translated Exponential Differential `d exp_X = ∫₀¹ Ad_{exp(-s X)} ds`, Exact `8 × 8` Determinant = Weyl Root Product, & Two-Sided Log-Jacobian Bounds -/

/-- Exact `sinc₁(α) = ∫₀¹ cos(s α) ds = sin(α) / α` (continuous at `0` with value `1`). -/
def sinc1 (α : ℝ) : ℝ := if α = 0 then 1 else Real.sin α / α

/-- Exact `cosc₁(α) = ∫₀¹ sin(s α) ds = (1 - cos α) / α` (continuous at `0` with value `0`). -/
def cosc1 (α : ℝ) : ℝ := if α = 0 then 0 else (1 - Real.cos α) / α

/-- Single positive-root Weyl Jacobian factor `(sin(α/2) / (α/2))²` (`1` at `α = 0`). -/
def su3JacFactor (α : ℝ) : ℝ := if α = 0 then 1 else (Real.sin (α / 2) / (α / 2)) ^ 2

/-- Exact `SU(3)` exponential-map Weyl root-product Haar Jacobian density on eigenvalues `θ : Fin 3 → ℝ`. -/
def su3HaarJacobian (θ : Fin 3 → ℝ) : ℝ :=
  su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2)

lemma sinc1_sq_add_cosc1_sq (α : ℝ) : sinc1 α ^ 2 + cosc1 α ^ 2 = su3JacFactor α := by
  unfold sinc1 cosc1 su3JacFactor
  by_cases hα : α = 0
  · simp [hα]
  · simp only [hα, ↓reduceIte]
    have hhalf : α / 2 ≠ 0 := div_ne_zero hα (by norm_num)
    have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h := Real.cos_two_mul' (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (α / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq α
    field_simp [hα, hhalf]
    nlinarith [hcos, hsc]

lemma integral_cos_mul_zero_one (α : ℝ) :
    ∫ s in (0 : ℝ)..1, Real.cos (s * α) = sinc1 α := by
  unfold sinc1
  by_cases hα : α = 0
  · simp [hα]
  · simp only [hα, ↓reduceIte]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Real.sin (t * α) / α) (Real.cos (s * α)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => t * α) α s := by
        simpa using (hasDerivAt_id s).mul_const α
      have h2 := (Real.hasDerivAt_sin (s * α)).comp s h1
      have h3 := h2.div_const α
      simpa [mul_div_cancel_right₀ _ hα] using h3
    have hint : IntervalIntegrable (fun s : ℝ => Real.cos (s * α)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp

lemma integral_sin_mul_zero_one (α : ℝ) :
    ∫ s in (0 : ℝ)..1, Real.sin (s * α) = cosc1 α := by
  unfold cosc1
  by_cases hα : α = 0
  · simp [hα]
  · simp only [hα, ↓reduceIte]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -Real.cos (t * α) / α) (Real.sin (s * α)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => t * α) α s := by
        simpa using (hasDerivAt_id s).mul_const α
      have h2 := (Real.hasDerivAt_cos (s * α)).comp s h1
      have h3 := (h2.neg).div_const α
      simpa [mul_div_cancel_right₀ _ hα] using h3
    have hint : IntervalIntegrable (fun s : ℝ => Real.sin (s * α)) volume 0 1 :=
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring

/-- Exact left-translated Duhamel exponential-differential integrand `⟨E_a, exp(-s X) E_b exp(s X)⟩_F`. -/
def su3DExpIntegrand (X : M3) (hX : X ∈ su3LieAlgebra) (a b : Fin 8) (s : ℝ) : ℝ :=
  frobInner (gellMannE a)
    (su3Mat (su3Exp X hX (-s)) * gellMannE b * su3Mat (su3Exp X hX s))

/-- Exact `8 × 8` matrix of the left-translated differential `d exp_X = ∫₀¹ Ad_{exp(-s X)} ds`
in the orthonormal Gell-Mann basis `gellMannE` of `su(3)`. -/
def su3DExpMat (X : M3) (hX : X ∈ su3LieAlgebra) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun a b => ∫ s in (0 : ℝ)..1, su3DExpIntegrand X hX a b s

/-- Unitary conjugation law for `su3Exp`: `exp(s (Q D Q*)) = Q * exp(s D) * Q*`. -/
lemma su3Mat_su3Exp_conj_unitary (Q : Matrix.unitaryGroup (Fin 3) ℂ) {D : M3}
    (hD : D ∈ su3LieAlgebra) (s : ℝ) :
    su3Mat (su3Exp (Q.1 * D * star Q.1) (conj_unitary_mem_su3 Q hD) s) =
      Q.1 * su3Mat (su3Exp D hD s) * star Q.1 := by
  simp only [su3Mat_su3Exp]
  let uQ : M3ˣ :=
    ⟨Q.1, star Q.1, Matrix.mem_unitaryGroup_iff.mp Q.2, Matrix.mem_unitaryGroup_iff'.mp Q.2⟩
  have hsmul : s • (Q.1 * D * star Q.1) = (uQ : M3) * (s • D) * (↑uQ⁻¹ : M3) := by
    change (s : ℂ) • (Q.1 * D * star Q.1) = Q.1 * ((s : ℂ) • D) * star Q.1
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul]
  exact NormedSpace.exp_units_conj uQ (s • D)

/-- Diagonal evaluation of `su3Exp` on `D = diag(i θ)`. -/
lemma su3Mat_su3Exp_diag (θ : Fin 3 → ℝ) (htr : θ 0 + θ 1 + θ 2 = 0) (s : ℝ) :
    let D : M3 := Matrix.diagonal (fun j => Complex.I * (θ j : ℂ))
    have hD : D ∈ su3LieAlgebra := by
      constructor
      · ext i j
        by_cases hij : i = j
        · subst hij; simp [D, Matrix.star_apply]
        · simp [D, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
      · simp only [D, Matrix.trace_diagonal, Fin.sum_univ_three]
        have h : (θ 0 : ℂ) + (θ 1 : ℂ) + (θ 2 : ℂ) = 0 := by exact_mod_cast htr
        linear_combination Complex.I * h
    su3Mat (su3Exp D hD s) =
      Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) := by
  intro D hD
  rw [su3Mat_su3Exp]
  have hsmul : s • D = Matrix.diagonal (fun j => Complex.I * ((s * θ j : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul]
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.diagonal_apply_eq, Complex.ofReal_mul]
      ring
    · simp [D, Matrix.diagonal_apply_ne, hij]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1; funext j
  have hpi : (NormedSpace.exp (fun k : Fin 3 => Complex.I * ((s * θ k : ℝ) : ℂ))) j =
      NormedSpace.exp (Complex.I * ((s * θ j : ℝ) : ℂ)) := by
    have hsum : HasSum
        (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (fun k : Fin 3 => Complex.I * ((s * θ k : ℝ) : ℂ)) ^ n)
        (fun k : Fin 3 => NormedSpace.exp (Complex.I * ((s * θ k : ℝ) : ℂ))) := by
      rw [HasSum, tendsto_pi_nhds]
      intro k
      have hk := NormedSpace.expSeries_div_hasSum_exp (Complex.I * ((s * θ k : ℝ) : ℂ))
      rw [HasSum] at hk
      simpa [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, div_eq_inv_mul] using hk
    have hexp_eq : NormedSpace.exp (fun k : Fin 3 => Complex.I * ((s * θ k : ℝ) : ℂ)) =
        fun k : Fin 3 => NormedSpace.exp (Complex.I * ((s * θ k : ℝ) : ℂ)) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      exact hsum.tsum_eq
    exact congrFun hexp_eq j
  rw [hpi, ← Complex.exp_eq_exp_ℂ]

/-- Explicit `8 × 8` orthogonal matrix representing `Y ↦ Q * Y * Q*` in the Gell-Mann basis. -/
def su3ConjOrthMat (Q : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun a b => frobInner (gellMannE a) (Q.1 * gellMannE b * star Q.1)

/-- `su3ConjOrthMat Q` is orthogonal: `O_Qᵀ * O_Q = I₈` (hence `(det O_Q)² = 1`). -/
lemma su3ConjOrthMat_transpose_mul (Q : Matrix.unitaryGroup (Fin 3) ℂ) :
    (su3ConjOrthMat Q).transpose * su3ConjOrthMat Q = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, su3ConjOrthMat, Matrix.of_apply,
    Matrix.one_apply]
  have hQa : Q.1 * gellMannE a * star Q.1 ∈ su3LieAlgebra :=
    conj_unitary_mem_su3 Q (gellMannE_mem_su3 a)
  have hQb : Q.1 * gellMannE b * star Q.1 ∈ su3LieAlgebra :=
    conj_unitary_mem_su3 Q (gellMannE_mem_su3 b)
  have hexp_b := (su3_gellMannE_expansion hQb).2
  have hinner :
      frobInner (Q.1 * gellMannE a * star Q.1) (Q.1 * gellMannE b * star Q.1) =
        ∑ c : Fin 8, frobInner (gellMannE c) (Q.1 * gellMannE a * star Q.1) *
          frobInner (gellMannE c) (Q.1 * gellMannE b * star Q.1) := by
    conv_lhs => rw [hexp_b]
    rw [frobInner_sum_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [frobInner_real_smul_right, frobInner_comm (Q.1 * gellMannE a * star Q.1) (gellMannE c), mul_comm]
  rw [← hinner, frobInner_conj_unitary, frobInner_gellMannE]

/-- Continuity of `s ↦ su3Mat (su3Exp X hX s)`. -/
private lemma continuous_su3Mat_su3Exp (X : M3) (hX : X ∈ su3LieAlgebra) :
    Continuous (fun s : ℝ => su3Mat (su3Exp X hX s)) := by
  have hd : Differentiable ℝ (fun s : ℝ => su3Mat (su3Exp X hX s)) :=
    fun t => (hasDerivAt_su3Exp X hX t).differentiableAt
  exact hd.continuous

/-- Continuity of `su3DExpIntegrand X hX a b`. -/
private lemma continuous_su3DExpIntegrand (X : M3) (hX : X ∈ su3LieAlgebra) (a b : Fin 8) :
    Continuous (su3DExpIntegrand X hX a b) := by
  unfold su3DExpIntegrand frobInner
  have hc1 : Continuous (fun s : ℝ => su3Mat (su3Exp X hX (-s))) :=
    (continuous_su3Mat_su3Exp X hX).comp continuous_neg
  have hc2 : Continuous (fun s : ℝ => su3Mat (su3Exp X hX s)) :=
    continuous_su3Mat_su3Exp X hX
  have hprod : Continuous (fun s : ℝ => su3Mat (su3Exp X hX (-s)) * gellMannE b * su3Mat (su3Exp X hX s)) :=
    (hc1.mul continuous_const).mul hc2
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hentry : Continuous (fun s : ℝ => (su3Mat (su3Exp X hX (-s)) * gellMannE b * su3Mat (su3Exp X hX s)) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hprod)
  exact (continuous_const.mul (Complex.continuous_re.comp hentry)).add
    (continuous_const.mul (Complex.continuous_im.comp hentry))

/-- Exact orthogonal conjugation invariance of `su3DExpMat`:
`su3DExpMat (Q D Q*) = O_Q * su3DExpMat D * O_Qᵀ`. -/
lemma su3DExpMat_conj_unitary (Q : Matrix.unitaryGroup (Fin 3) ℂ) {D : M3} (hD : D ∈ su3LieAlgebra) :
    su3DExpMat (Q.1 * D * star Q.1) (conj_unitary_mem_su3 Q hD) =
      su3ConjOrthMat Q * su3DExpMat D hD * (su3ConjOrthMat Q).transpose := by
  ext a b
  have hQ1 : star Q.1 * Q.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ2 : Q.1 * star Q.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q.2
  let Qinv : Matrix.unitaryGroup (Fin 3) ℂ :=
    ⟨star Q.1, by rw [Matrix.mem_unitaryGroup_iff]; simp [hQ1]⟩
  have hQa : star Q.1 * gellMannE a * Q.1 ∈ su3LieAlgebra := by
    have h := conj_unitary_mem_su3 Qinv (gellMannE_mem_su3 a)
    simpa [Qinv] using h
  have hQb : star Q.1 * gellMannE b * Q.1 ∈ su3LieAlgebra := by
    have h := conj_unitary_mem_su3 Qinv (gellMannE_mem_su3 b)
    simpa [Qinv] using h
  have hcoeff (c d : Fin 8) :
      frobInner (gellMannE c) (star Q.1 * gellMannE d * Q.1) = su3ConjOrthMat Q d c := by
    unfold su3ConjOrthMat; simp only [Matrix.of_apply]
    have h := frobInner_conj_unitary Q (gellMannE c) (star Q.1 * gellMannE d * Q.1)
    have hsimp : Q.1 * (star Q.1 * gellMannE d * Q.1) * star Q.1 = gellMannE d := by
      calc Q.1 * (star Q.1 * gellMannE d * Q.1) * star Q.1
          = (Q.1 * star Q.1) * gellMannE d * (Q.1 * star Q.1) := by noncomm_ring
        _ = gellMannE d := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    rw [hsimp, frobInner_comm] at h
    exact h.symm
  have hint_eq (s : ℝ) :
      su3DExpIntegrand (Q.1 * D * star Q.1) (conj_unitary_mem_su3 Q hD) a b s =
        ∑ c : Fin 8, ∑ d : Fin 8,
          su3ConjOrthMat Q a c * su3DExpIntegrand D hD c d s * su3ConjOrthMat Q b d := by
    unfold su3DExpIntegrand
    rw [su3Mat_su3Exp_conj_unitary Q hD (-s), su3Mat_su3Exp_conj_unitary Q hD s]
    have hmid :
        Q.1 * su3Mat (su3Exp D hD (-s)) * star Q.1 * gellMannE b *
          (Q.1 * su3Mat (su3Exp D hD s) * star Q.1) =
          Q.1 * (su3Mat (su3Exp D hD (-s)) * (star Q.1 * gellMannE b * Q.1) *
            su3Mat (su3Exp D hD s)) * star Q.1 := by noncomm_ring
    rw [hmid]
    have hpull := frobInner_conj_unitary Qinv
      (gellMannE a)
      (Q.1 * (su3Mat (su3Exp D hD (-s)) * (star Q.1 * gellMannE b * Q.1) * su3Mat (su3Exp D hD s)) * star Q.1)
    have hpull_rhs :
        Qinv.1 * (Q.1 * (su3Mat (su3Exp D hD (-s)) * (star Q.1 * gellMannE b * Q.1) *
          su3Mat (su3Exp D hD s)) * star Q.1) * star Qinv.1 =
          su3Mat (su3Exp D hD (-s)) * (star Q.1 * gellMannE b * Q.1) * su3Mat (su3Exp D hD s) := by
      dsimp only [Qinv]; simp only [star_star]
      calc star Q.1 * (Q.1 * (su3Mat (su3Exp D hD (-s)) * (star Q.1 * gellMannE b * Q.1) *
              su3Mat (su3Exp D hD s)) * star Q.1) * Q.1
          = (star Q.1 * Q.1) * (su3Mat (su3Exp D hD (-s)) * (star Q.1 * gellMannE b * Q.1) *
              su3Mat (su3Exp D hD s)) * (star Q.1 * Q.1) := by noncomm_ring
        _ = _ := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
    have hpull_lhs : Qinv.1 * gellMannE a * star Qinv.1 = star Q.1 * gellMannE a * Q.1 := by
      dsimp only [Qinv]; simp only [star_star]
    rw [← hpull, hpull_lhs, hpull_rhs]
    conv_lhs => rw [(su3_gellMannE_expansion hQa).2, (su3_gellMannE_expansion hQb).2]
    rw [frobInner_sum_left]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [frobInner_real_smul_left, hcoeff c a, Finset.mul_sum, Finset.sum_mul, frobInner_sum_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsmul_mid :
        su3Mat (su3Exp D hD (-s)) * (frobInner (gellMannE d) (star Q.1 * gellMannE b * Q.1) • gellMannE d) *
          su3Mat (su3Exp D hD s) =
          frobInner (gellMannE d) (star Q.1 * gellMannE b * Q.1) •
            (su3Mat (su3Exp D hD (-s)) * gellMannE d * su3Mat (su3Exp D hD s)) := by
      change su3Mat (su3Exp D hD (-s)) *
          ((frobInner (gellMannE d) (star Q.1 * gellMannE b * Q.1) : ℂ) • gellMannE d) *
          su3Mat (su3Exp D hD s) =
          (frobInner (gellMannE d) (star Q.1 * gellMannE b * Q.1) : ℂ) •
            (su3Mat (su3Exp D hD (-s)) * gellMannE d * su3Mat (su3Exp D hD s))
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul_mid, frobInner_real_smul_right, hcoeff d b]; ring
  simp only [su3DExpMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_finsetSum
    (f := fun c s => ∑ d : Fin 8, su3ConjOrthMat Q a c * su3DExpIntegrand D hD c d s * su3ConjOrthMat Q b d)
    fun c _ => (continuous_finsetSum _ fun d _ =>
      (continuous_const.mul (continuous_su3DExpIntegrand D hD c d)).mul continuous_const).intervalIntegrable 0 1]
  have hrhs :
      (∑ x : Fin 8, (∑ x_1 : Fin 8, su3ConjOrthMat Q a x_1 *
          ∫ s in (0 : ℝ)..1, su3DExpIntegrand D hD x_1 x s) * su3ConjOrthMat Q b x) =
      ∑ c : Fin 8, ∑ d : Fin 8,
        (su3ConjOrthMat Q a c * ∫ s in (0 : ℝ)..1, su3DExpIntegrand D hD c d s) *
          su3ConjOrthMat Q b d := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_finsetSum
    (f := fun d s => su3ConjOrthMat Q a c * su3DExpIntegrand D hD c d s * su3ConjOrthMat Q b d)
    fun d _ => ((continuous_const.mul (continuous_su3DExpIntegrand D hD c d)).mul continuous_const).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfac : (fun s => su3ConjOrthMat Q a c * su3DExpIntegrand D hD c d s * su3ConjOrthMat Q b d) =
      fun s => (su3ConjOrthMat Q a c * su3ConjOrthMat Q b d) * su3DExpIntegrand D hD c d s := by
    funext s; ring
  rw [hfac, intervalIntegral.integral_const_mul]; ring

/-- Block-diagonal `2 × 2` rotation block embedded at indices `(p, q)` in `Fin 8`. -/
private def rotBlock8 (p q : Fin 8) (a b : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i = p ∧ j = p then a
    else if i = p ∧ j = q then b
    else if i = q ∧ j = p then -b
    else if i = q ∧ j = q then a
    else if i = j then 1 else 0

/-- Exact determinant of an embedded `2 × 2` rotation block `rotBlock8 p q a b` is `a² + b²`. -/
private lemma det_rotBlock8 {p q : Fin 8} (hpq : p ≠ q) (a b : ℝ) :
    (rotBlock8 p q a b).det = a ^ 2 + b ^ 2 := by
  rw [Matrix.det_apply]
  have hzero : ∀ σ : Equiv.Perm (Fin 8),
      σ ≠ 1 → σ ≠ Equiv.swap p q →
      Equiv.Perm.sign σ • ∏ k : Fin 8, rotBlock8 p q a b (σ k) k = 0 := by
    intro σ h1 hswap
    suffices hprod : ∏ k : Fin 8, rotBlock8 p q a b (σ k) k = 0 by simp [hprod]
    by_contra hne
    have hall : ∀ k : Fin 8, rotBlock8 p q a b (σ k) k ≠ 0 := by
      intro k hk; exact hne (Finset.prod_eq_zero (Finset.mem_univ k) hk)
    have hfix : ∀ k : Fin 8, k ≠ p → k ≠ q → σ k = k := by
      intro k hkp hkq
      have hk := hall k
      unfold rotBlock8 at hk
      simp only [Matrix.of_apply, hkp, hkq, and_false, ↓reduceIte] at hk
      by_contra hsk
      exact hk (if_neg hsk)
    have hσp : σ p = p ∨ σ p = q := by
      have hp := hall p
      unfold rotBlock8 at hp
      simp only [Matrix.of_apply, hpq, and_false, and_true, ↓reduceIte] at hp
      by_contra h
      push Not at h
      simp only [h.1, h.2, ↓reduceIte] at hp
      exact hp rfl
    rcases hσp with hpp | hpq'
    · have hqq : σ q = q := by
        have hq := hall q
        unfold rotBlock8 at hq
        simp only [Matrix.of_apply, hpq.symm, and_false, and_true, ↓reduceIte] at hq
        by_cases hqp : σ q = p
        · exact absurd (σ.injective (hqp.trans hpp.symm)) hpq.symm
        · by_contra hnq
          simp only [hqp, hnq, ↓reduceIte] at hq
          exact hq rfl
      apply h1; apply Equiv.ext; intro k
      by_cases hkp : k = p
      · subst hkp; exact hpp
      · by_cases hkq : k = q
        · subst hkq; exact hqq
        · exact hfix k hkp hkq
    · have hqp : σ q = p := by
        have hq := hall q
        unfold rotBlock8 at hq
        simp only [Matrix.of_apply, hpq.symm, and_false, and_true, ↓reduceIte] at hq
        by_cases hqq : σ q = q
        · exact absurd (σ.injective (hpq'.trans hqq.symm)) hpq
        · by_contra hnp
          simp only [hnp, hqq, ↓reduceIte] at hq
          exact hq rfl
      apply hswap; apply Equiv.ext; intro k
      by_cases hkp : k = p
      · subst hkp; simp [hpq']
      · by_cases hkq : k = q
        · subst hkq; simp [hqp]
        · rw [hfix k hkp hkq, Equiv.swap_apply_of_ne_of_ne hkp hkq]
  have hne_sw : (1 : Equiv.Perm (Fin 8)) ≠ Equiv.swap p q := by
    intro h
    have := congrArg (fun τ : Equiv.Perm (Fin 8) => τ p) h
    simp [hpq] at this
  rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin 8)) (Equiv.swap p q) hne_sw
    (fun σ _ h1 => hzero σ h1.1 h1.2) (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hprod1 : ∏ k : Fin 8, rotBlock8 p q a b k k = a ^ 2 := by
    have hfactor : ∀ k : Fin 8, rotBlock8 p q a b k k =
        if k = p ∨ k = q then a else 1 := by
      intro k
      unfold rotBlock8; simp only [Matrix.of_apply]
      by_cases hkp : k = p
      · subst hkp; simp
      · by_cases hkq : k = q
        · subst hkq; simp [hpq.symm]
        · simp [hkp, hkq]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcard : (Finset.univ.filter fun k : Fin 8 => k = p ∨ k = q).card = 2 := by
      have hset : (Finset.univ.filter fun k : Fin 8 => k = p ∨ k = q) = {p, q} := by
        ext k; simp
      rw [hset, Finset.card_pair hpq]
    rw [hcard]
  have hprod2 : ∏ k : Fin 8, rotBlock8 p q a b (Equiv.swap p q k) k = -(b ^ 2) := by
    have hfactor : ∀ k : Fin 8, rotBlock8 p q a b (Equiv.swap p q k) k =
        if k = p then -b else if k = q then b else 1 := by
      intro k
      unfold rotBlock8; simp only [Matrix.of_apply]
      by_cases hkp : k = p
      · subst hkp; simp [hpq.symm]
      · by_cases hkq : k = q
        · subst hkq; simp [hkp]
        · rw [Equiv.swap_apply_of_ne_of_ne hkp hkq]; simp [hkp, hkq]
    simp_rw [hfactor]
    have h1 : ∏ k ∈ (Finset.univ : Finset (Fin 8)), (if k = p then -b else if k = q then b else 1) =
        (-b) * ∏ k ∈ (Finset.univ.erase p), (if k = p then -b else if k = q then b else 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]; simp
    rw [h1]
    have hq_mem : q ∈ (Finset.univ.erase p : Finset (Fin 8)) :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    rw [← Finset.mul_prod_erase _ _ hq_mem]
    have hqval : (if q = p then -b else if q = q then b else 1) = b := by simp [hpq.symm]
    rw [hqval]
    have hrest : ∏ k ∈ ((Finset.univ.erase p).erase q),
        (if k = p then -b else if k = q then b else 1) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
        have hkp : k ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hkp, hkq]
    rw [hrest, mul_one]; ring
  simp only [Equiv.Perm.coe_one, id_eq, map_one, hprod1, Equiv.Perm.sign_swap hpq, hprod2,
    Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul]
  ring

/-- Exact definitional views of `gellMannE 0..7` (avoiding private `invS2`/`invS6` identifiers). -/
private lemma gellMannE_0_def : gellMannE 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![0, 1, 0; -1, 0, 0; 0, 0, 0] := rfl
private lemma gellMannE_1_def : gellMannE 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := rfl
private lemma gellMannE_2_def : gellMannE 2 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![0, 0, 1; 0, 0, 0; -1, 0, 0] := rfl
private lemma gellMannE_3_def : gellMannE 3 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![0, 0, Complex.I; 0, 0, 0; Complex.I, 0, 0] := rfl
private lemma gellMannE_4_def : gellMannE 4 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![0, 0, 0; 0, 0, 1; 0, -1, 0] := rfl
private lemma gellMannE_5_def : gellMannE 5 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![0, 0, 0; 0, 0, Complex.I; 0, Complex.I, 0] := rfl
private lemma gellMannE_6_def : gellMannE 6 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Matrix.diagonal ![Complex.I, -Complex.I, 0] := rfl
private lemma gellMannE_7_def : gellMannE 7 = (((Real.sqrt 6)⁻¹ : ℝ) : ℂ) • Matrix.diagonal ![Complex.I, Complex.I, (-2 : ℂ) * Complex.I] := rfl

/-- Exact block-diagonal evaluation of `su3DExpMat` for `D = diag(i θ)`. -/
lemma su3DExpMat_diag_eq_prod (θ : Fin 3 → ℝ) (htr : θ 0 + θ 1 + θ 2 = 0) :
    let D : M3 := Matrix.diagonal (fun j => Complex.I * (θ j : ℂ))
    have hD : D ∈ su3LieAlgebra := by
      constructor
      · ext i j
        by_cases hij : i = j
        · subst hij; simp [D, Matrix.star_apply]
        · simp [D, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
      · simp only [D, Matrix.trace_diagonal, Fin.sum_univ_three]
        have h : (θ 0 : ℂ) + (θ 1 : ℂ) + (θ 2 : ℂ) = 0 := by exact_mod_cast htr
        linear_combination Complex.I * h
    su3DExpMat D hD =
      rotBlock8 0 1 (sinc1 (θ 0 - θ 1)) (cosc1 (θ 0 - θ 1)) *
      rotBlock8 2 3 (sinc1 (θ 0 - θ 2)) (cosc1 (θ 0 - θ 2)) *
      rotBlock8 4 5 (sinc1 (θ 1 - θ 2)) (cosc1 (θ 1 - θ 2)) := by
  intro D hD
  have hdiag_conj (b : Fin 8) (s : ℝ) :
      ∀ i j : Fin 3,
        (su3Mat (su3Exp D hD (-s)) * gellMannE b * su3Mat (su3Exp D hD s)) i j =
          Complex.exp (Complex.I * (((-s) * (θ i - θ j) : ℝ) : ℂ)) * gellMannE b i j := by
    intro i j
    rw [su3Mat_su3Exp_diag θ htr (-s), su3Mat_su3Exp_diag θ htr s]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hexp_c_neg (z : ℂ) :
      Complex.exp (-(Complex.I * z)) = Complex.cos z - Complex.sin z * Complex.I := by
    rw [show -(Complex.I * z) = (-z) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hexp_c_pos (z : ℂ) :
      Complex.exp (Complex.I * z) = Complex.cos z + Complex.sin z * Complex.I := by
    rw [mul_comm Complex.I z, Complex.exp_mul_I]
  -- Exact Ad_{exp(-s D)} action on each of the 8 Gell-Mann generators!
  have hAd0 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 0 * su3Mat (su3Exp D hD s) =
        Real.cos (s * (θ 0 - θ 1)) • gellMannE 0 + (-Real.sin (s * (θ 0 - θ 1))) • gellMannE 1 := by
    ext i j; rw [hdiag_conj 0 s i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [gellMannE_0_def, gellMannE_1_def]
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    · rw [hexp_c_neg]; ring
    · rw [show -(Complex.I * ((s : ℂ) * ((θ 1 : ℂ) - (θ 0 : ℂ)))) =
          Complex.I * ((s : ℂ) * ((θ 0 : ℂ) - (θ 1 : ℂ))) by ring, hexp_c_pos]; ring
  have hAd1 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 1 * su3Mat (su3Exp D hD s) =
        Real.sin (s * (θ 0 - θ 1)) • gellMannE 0 + Real.cos (s * (θ 0 - θ 1)) • gellMannE 1 := by
    ext i j; rw [hdiag_conj 1 s i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [gellMannE_0_def, gellMannE_1_def]
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    · rw [hexp_c_neg]
      linear_combination Complex.sin ((s : ℂ) * ((θ 0 : ℂ) - (θ 1 : ℂ))) * (((Real.sqrt 2 : ℂ))⁻¹) * (-Complex.I_sq)
    · rw [show -(Complex.I * ((s : ℂ) * ((θ 1 : ℂ) - (θ 0 : ℂ)))) =
          Complex.I * ((s : ℂ) * ((θ 0 : ℂ) - (θ 1 : ℂ))) by ring, hexp_c_pos]
      linear_combination Complex.sin ((s : ℂ) * ((θ 0 : ℂ) - (θ 1 : ℂ))) * (((Real.sqrt 2 : ℂ))⁻¹) * Complex.I_sq
  have hAd2 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 2 * su3Mat (su3Exp D hD s) =
        Real.cos (s * (θ 0 - θ 2)) • gellMannE 2 + (-Real.sin (s * (θ 0 - θ 2))) • gellMannE 3 := by
    ext i j; rw [hdiag_conj 2 s i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [gellMannE_2_def, gellMannE_3_def]
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    · rw [hexp_c_neg]; ring
    · rw [show -(Complex.I * ((s : ℂ) * ((θ 2 : ℂ) - (θ 0 : ℂ)))) =
          Complex.I * ((s : ℂ) * ((θ 0 : ℂ) - (θ 2 : ℂ))) by ring, hexp_c_pos]; ring
  have hAd3 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 3 * su3Mat (su3Exp D hD s) =
        Real.sin (s * (θ 0 - θ 2)) • gellMannE 2 + Real.cos (s * (θ 0 - θ 2)) • gellMannE 3 := by
    ext i j; rw [hdiag_conj 3 s i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [gellMannE_2_def, gellMannE_3_def]
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    · rw [hexp_c_neg]
      linear_combination Complex.sin ((s : ℂ) * ((θ 0 : ℂ) - (θ 2 : ℂ))) * (((Real.sqrt 2 : ℂ))⁻¹) * (-Complex.I_sq)
    · rw [show -(Complex.I * ((s : ℂ) * ((θ 2 : ℂ) - (θ 0 : ℂ)))) =
          Complex.I * ((s : ℂ) * ((θ 0 : ℂ) - (θ 2 : ℂ))) by ring, hexp_c_pos]
      linear_combination Complex.sin ((s : ℂ) * ((θ 0 : ℂ) - (θ 2 : ℂ))) * (((Real.sqrt 2 : ℂ))⁻¹) * Complex.I_sq
  have hAd4 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 4 * su3Mat (su3Exp D hD s) =
        Real.cos (s * (θ 1 - θ 2)) • gellMannE 4 + (-Real.sin (s * (θ 1 - θ 2))) • gellMannE 5 := by
    ext i j; rw [hdiag_conj 4 s i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [gellMannE_4_def, gellMannE_5_def]
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    · rw [hexp_c_neg]; ring
    · rw [show -(Complex.I * ((s : ℂ) * ((θ 2 : ℂ) - (θ 1 : ℂ)))) =
          Complex.I * ((s : ℂ) * ((θ 1 : ℂ) - (θ 2 : ℂ))) by ring, hexp_c_pos]; ring
  have hAd5 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 5 * su3Mat (su3Exp D hD s) =
        Real.sin (s * (θ 1 - θ 2)) • gellMannE 4 + Real.cos (s * (θ 1 - θ 2)) • gellMannE 5 := by
    ext i j; rw [hdiag_conj 5 s i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [gellMannE_4_def, gellMannE_5_def]
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    · rw [hexp_c_neg]
      linear_combination Complex.sin ((s : ℂ) * ((θ 1 : ℂ) - (θ 2 : ℂ))) * (((Real.sqrt 2 : ℂ))⁻¹) * (-Complex.I_sq)
    · rw [show -(Complex.I * ((s : ℂ) * ((θ 2 : ℂ) - (θ 1 : ℂ)))) =
          Complex.I * ((s : ℂ) * ((θ 1 : ℂ) - (θ 2 : ℂ))) by ring, hexp_c_pos]
      linear_combination Complex.sin ((s : ℂ) * ((θ 1 : ℂ) - (θ 2 : ℂ))) * (((Real.sqrt 2 : ℂ))⁻¹) * Complex.I_sq
  have hAd6 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 6 * su3Mat (su3Exp D hD s) = gellMannE 6 := by
    ext i j; rw [hdiag_conj 6 s i j, gellMannE_6_def]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne, hij]
  have hAd7 (s : ℝ) :
      su3Mat (su3Exp D hD (-s)) * gellMannE 7 * su3Mat (su3Exp D hD s) = gellMannE 7 := by
    ext i j; rw [hdiag_conj 7 s i j, gellMannE_7_def]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne, hij]
  have hint_form (a b : Fin 8) :
      su3DExpIntegrand D hD a b = fun s =>
        if a = 0 ∧ b = 0 then Real.cos (s * (θ 0 - θ 1))
        else if a = 0 ∧ b = 1 then Real.sin (s * (θ 0 - θ 1))
        else if a = 1 ∧ b = 0 then -Real.sin (s * (θ 0 - θ 1))
        else if a = 1 ∧ b = 1 then Real.cos (s * (θ 0 - θ 1))
        else if a = 2 ∧ b = 2 then Real.cos (s * (θ 0 - θ 2))
        else if a = 2 ∧ b = 3 then Real.sin (s * (θ 0 - θ 2))
        else if a = 3 ∧ b = 2 then -Real.sin (s * (θ 0 - θ 2))
        else if a = 3 ∧ b = 3 then Real.cos (s * (θ 0 - θ 2))
        else if a = 4 ∧ b = 4 then Real.cos (s * (θ 1 - θ 2))
        else if a = 4 ∧ b = 5 then Real.sin (s * (θ 1 - θ 2))
        else if a = 5 ∧ b = 4 then -Real.sin (s * (θ 1 - θ 2))
        else if a = 5 ∧ b = 5 then Real.cos (s * (θ 1 - θ 2))
        else if a = 6 ∧ b = 6 then 1
        else if a = 7 ∧ b = 7 then 1
        else 0 := by
    funext s
    unfold su3DExpIntegrand
    fin_cases b <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 8) = 0 from rfl, hAd0 s, frobInner_add_right,
        frobInner_real_smul_right, frobInner_real_smul_right, frobInner_gellMannE, frobInner_gellMannE]
      fin_cases a <;> simp
    · rw [show (⟨1, by decide⟩ : Fin 8) = 1 from rfl, hAd1 s, frobInner_add_right,
        frobInner_real_smul_right, frobInner_real_smul_right, frobInner_gellMannE, frobInner_gellMannE]
      fin_cases a <;> simp
    · rw [show (⟨2, by decide⟩ : Fin 8) = 2 from rfl, hAd2 s, frobInner_add_right,
        frobInner_real_smul_right, frobInner_real_smul_right, frobInner_gellMannE, frobInner_gellMannE]
      fin_cases a <;> simp
    · rw [show (⟨3, by decide⟩ : Fin 8) = 3 from rfl, hAd3 s, frobInner_add_right,
        frobInner_real_smul_right, frobInner_real_smul_right, frobInner_gellMannE, frobInner_gellMannE]
      fin_cases a <;> simp
    · rw [show (⟨4, by decide⟩ : Fin 8) = 4 from rfl, hAd4 s, frobInner_add_right,
        frobInner_real_smul_right, frobInner_real_smul_right, frobInner_gellMannE, frobInner_gellMannE]
      fin_cases a <;> simp
    · rw [show (⟨5, by decide⟩ : Fin 8) = 5 from rfl, hAd5 s, frobInner_add_right,
        frobInner_real_smul_right, frobInner_real_smul_right, frobInner_gellMannE, frobInner_gellMannE]
      fin_cases a <;> simp
    · rw [show (⟨6, by decide⟩ : Fin 8) = 6 from rfl, hAd6 s, frobInner_gellMannE]
      fin_cases a <;> simp
    · rw [show (⟨7, by decide⟩ : Fin 8) = 7 from rfl, hAd7 s, frobInner_gellMannE]
      fin_cases a <;> simp
  ext a b
  unfold su3DExpMat
  simp only [Matrix.of_apply, hint_form]
  fin_cases a <;> fin_cases b <;>
    simp [rotBlock8, Matrix.mul_apply, Fin.sum_univ_eight,
      integral_cos_mul_zero_one, integral_sin_mul_zero_one, intervalIntegral.integral_neg]

/-- **Theorem 2A (FIRST-PRINCIPLES EXACT `8 × 8` `SU(3)` EXPONENTIAL-MAP JACOBIAN DETERMINANT):**
For EVERY `X ∈ su3LieAlgebra` and EVERY unitary spectral decomposition `X = Q * diag(i θ) * Q*`
(`θ 0 + θ 1 + θ 2 = 0`), the `8 × 8` determinant of the left-translated exponential differential
`su3DExpMat X hX` equals the exact Weyl root product `su3HaarJacobian θ`:
  `(su3DExpMat X hX).det = ∏_{j<k} (sin((θ_j - θ_k) / 2) / ((θ_j - θ_k) / 2))²`! -/
theorem su3DExpMat_det_eq_haarJacobian {X : M3} (hX : X ∈ su3LieAlgebra)
    {Q : Matrix.unitaryGroup (Fin 3) ℂ} {θ : Fin 3 → ℝ}
    (htr : θ 0 + θ 1 + θ 2 = 0)
    (hX_eq : X = Q.1 * Matrix.diagonal (fun j => Complex.I * (θ j : ℂ)) * star Q.1) :
    (su3DExpMat X hX).det = su3HaarJacobian θ := by
  let D : M3 := Matrix.diagonal (fun j => Complex.I * (θ j : ℂ))
  have hD : D ∈ su3LieAlgebra := by
    constructor
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [D, Matrix.star_apply]
      · simp [D, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
    · simp only [D, Matrix.trace_diagonal, Fin.sum_univ_three]
      have h : (θ 0 : ℂ) + (θ 1 : ℂ) + (θ 2 : ℂ) = 0 := by exact_mod_cast htr
      linear_combination Complex.I * h
  have hmat : su3DExpMat X hX = su3ConjOrthMat Q * su3DExpMat D hD * (su3ConjOrthMat Q).transpose := by
    subst hX_eq
    exact su3DExpMat_conj_unitary Q hD
  have hOdet_sq : (su3ConjOrthMat Q).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (su3ConjOrthMat_transpose_mul Q)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc (su3ConjOrthMat Q).det * (su3DExpMat D hD).det * (su3ConjOrthMat Q).det
      = (su3ConjOrthMat Q).det ^ 2 * (su3DExpMat D hD).det := by ring
    _ = (su3DExpMat D hD).det := by rw [hOdet_sq, one_mul]
    _ = su3HaarJacobian θ := by
        rw [su3DExpMat_diag_eq_prod θ htr, Matrix.det_mul, Matrix.det_mul,
          det_rotBlock8 (by decide), det_rotBlock8 (by decide), det_rotBlock8 (by decide),
          sinc1_sq_add_cosc1_sq, sinc1_sq_add_cosc1_sq, sinc1_sq_add_cosc1_sq]
        rfl

/-! ### Elementary Trigonometric & Exponential Inequalities for the Exact Log-Jacobian -/

private lemma sin_le_poly5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h1 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := fun x hx => Real.sin_le hx
  have h2 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let f : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop)
        (by intro u _; exact ((Real.hasDerivAt_cos u).sub
          ((hasDerivAt_const u (1 : ℝ)).sub (((hasDerivAt_pow 2 u).div_const 2)))).differentiableAt.differentiableWithinAt)
        (by
          intro u hu
          have hdu : HasDerivAt f (-Real.sin u + u) u :=
            ((Real.hasDerivAt_cos u).sub
              ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv
              (by norm_num)
          rw [hdu.deriv]
          have : 0 ≤ u := by
            simp only [interior_Ici, Set.mem_Ioi] at hu; exact hu.le
          linarith [h1 u this])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp only [f] at h0; norm_num at h0; linarith
  have h3 : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop)
        (by intro u _; exact ((Real.hasDerivAt_sin u).sub
          ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).differentiableAt.differentiableWithinAt)
        (by
          intro u hu
          have hdu : HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u :=
            ((Real.hasDerivAt_sin u).sub
              ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv
              (by norm_num; ring)
          rw [hdu.deriv]
          have : 0 ≤ u := by
            simp only [interior_Ici, Set.mem_Ioi] at hu; exact hu.le
          linarith [h2 u this])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp only [f] at h0; norm_num at h0; linarith
  have h4 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    intro x hx
    let f : ℝ → ℝ := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop)
        (by intro u _; exact ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).differentiableAt.differentiableWithinAt)
        (by
          intro u hu
          have hdu : HasDerivAt f (Real.sin u - (u - u ^ 3 / 6)) u :=
            ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
              ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).congr_deriv
              (by norm_num; ring)
          rw [hdu.deriv]
          have : 0 ≤ u := by
            simp only [interior_Ici, Set.mem_Ioi] at hu; exact hu.le
          linarith [h3 u this])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp only [f] at h0; norm_num at h0; linarith
  let f : ℝ → ℝ := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (by intro u _; exact ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).differentiableAt.differentiableWithinAt)
      (by
        intro u hu
        have hdu : HasDerivAt f ((1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) u :=
          ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
            ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).congr_deriv
            (by norm_num; ring)
        rw [hdu.deriv]
        have : 0 ≤ u := by
          simp only [interior_Ici, Set.mem_Ioi] at hu; exact hu.le
        linarith [h4 u this])
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp only [f] at h0; norm_num at h0; linarith

private lemma poly3_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have h2 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let f : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop)
        (by intro u _; exact ((Real.hasDerivAt_cos u).sub
          ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))).differentiableAt.differentiableWithinAt)
        (by
          intro u hu
          have hdu : HasDerivAt f (-Real.sin u + u) u :=
            ((Real.hasDerivAt_cos u).sub
              ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv
              (by norm_num)
          rw [hdu.deriv]
          have : 0 ≤ u := by
            simp only [interior_Ici, Set.mem_Ioi] at hu; exact hu.le
          linarith [Real.sin_le this])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp only [f] at h0; norm_num at h0; linarith
  let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (by intro u _; exact ((Real.hasDerivAt_sin u).sub
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).differentiableAt.differentiableWithinAt)
      (by
        intro u hu
        have hdu : HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u :=
          ((Real.hasDerivAt_sin u).sub
            ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv
            (by norm_num; ring)
        rw [hdu.deriv]
        have : 0 ≤ u := by
          simp only [interior_Ici, Set.mem_Ioi] at hu; exact hu.le
        linarith [h2 u this])
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp only [f] at h0; norm_num at h0; linarith

private lemma poly3_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 - x ≤ Real.exp (-x) := fun x _ => by
    linarith [Real.add_one_le_exp (-x)]
  have h2 : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    intro x hx
    let f : ℝ → ℝ := fun v => (1 - v + v ^ 2 / 2) - Real.exp (-v)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop)
        (by intro v _; exact ((((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add
          ((hasDerivAt_pow 2 v).div_const 2)).sub ((hasDerivAt_id v).neg.exp)).differentiableAt.differentiableWithinAt)
        (by
          intro v hv
          have hdv : HasDerivAt f (Real.exp (-v) - (1 - v)) v :=
            ((((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add
              ((hasDerivAt_pow 2 v).div_const 2)).sub ((hasDerivAt_id v).neg.exp)).congr_deriv
              (by norm_num; ring)
          rw [hdv.deriv]
          have : 0 ≤ v := by
            simp only [interior_Ici, Set.mem_Ioi] at hv; exact hv.le
          linarith [h1 v this])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp only [f] at h0; norm_num at h0; linarith
  let f : ℝ → ℝ := fun v => Real.exp (-v) - (1 - v + v ^ 2 / 2 - v ^ 3 / 6)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (by intro v _; exact (((hasDerivAt_id v).neg.exp).sub
        ((((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add ((hasDerivAt_pow 2 v).div_const 2)).sub
          ((hasDerivAt_pow 3 v).div_const 6))).differentiableAt.differentiableWithinAt)
      (by
        intro v hv
        have hdv : HasDerivAt f ((1 - v + v ^ 2 / 2) - Real.exp (-v)) v :=
          (((hasDerivAt_id v).neg.exp).sub
            ((((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add ((hasDerivAt_pow 2 v).div_const 2)).sub
              ((hasDerivAt_pow 3 v).div_const 6))).congr_deriv
            (by norm_num; ring)
        rw [hdv.deriv]
        have : 0 ≤ v := by
          simp only [interior_Ici, Set.mem_Ioi] at hv; exact hv.le
        linarith [h2 v this])
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at h0; norm_num at h0; linarith

/-- Global `[0, 1]` range & conjugate-locus positivity of `su3JacFactor`. -/
lemma su3JacFactor_nonneg_le_one (α : ℝ) :
    0 ≤ su3JacFactor α ∧ su3JacFactor α ≤ 1 := by
  unfold su3JacFactor
  by_cases hα : α = 0
  · simp [hα]
  · simp only [hα, ↓reduceIte]
    refine ⟨sq_nonneg _, ?_⟩
    have habs : |Real.sin (α / 2) / (α / 2)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr (div_ne_zero hα (by norm_num)))]
      exact Real.abs_sin_le_abs
    nlinarith [sq_abs (Real.sin (α / 2) / (α / 2)), abs_nonneg (Real.sin (α / 2) / (α / 2))]

/-- Strict positivity of `su3JacFactor α` whenever `|α| < 2 * π`. -/
lemma su3JacFactor_pos_of_abs_lt {α : ℝ} (hα : |α| < 2 * Real.pi) :
    0 < su3JacFactor α := by
  unfold su3JacFactor
  by_cases h0 : α = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hsin_ne : Real.sin (α / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have hgt : -Real.pi < α / 2 := by linarith [(abs_lt.mp hα).1]
        have hlt : α / 2 < 0 := by linarith
        have hpos_neg : 0 < Real.sin (-(α / 2)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos_neg; linarith
      · have hlt : α / 2 < Real.pi := by linarith [(abs_lt.mp hα).2]
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt).ne'
    exact sq_pos_of_ne_zero (div_ne_zero hsin_ne (div_ne_zero h0 (by norm_num)))

/-- Exact two-sided exponential bounds for a single root factor `su3JacFactor α` on `α² ≤ 2`. -/
lemma su3JacFactor_two_sided_exp {α : ℝ} (hα2 : α ^ 2 ≤ 2) :
    Real.exp (-α ^ 2 / 12 - α ^ 4 / 264) ≤ su3JacFactor α ∧
    su3JacFactor α ≤ Real.exp (-α ^ 2 / 12) := by
  unfold su3JacFactor
  by_cases h0 : α = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    set t : ℝ := |α| / 2
    have ht_pos : 0 < t := div_pos (abs_pos.mpr h0) (by norm_num)
    have ht2 : t ^ 2 = α ^ 2 / 4 := by dsimp only [t]; rw [div_pow, sq_abs]; norm_num
    have ht2_le : t ^ 2 ≤ 1 / 2 := by linarith
    have hratio : (Real.sin (α / 2) / (α / 2)) ^ 2 = (Real.sin t / t) ^ 2 := by
      rcases le_or_gt 0 α with hpos | hneg
      · have : t = α / 2 := by dsimp only [t]; rw [abs_of_nonneg hpos]
        rw [this]
      · have : t = -(α / 2) := by dsimp only [t]; rw [abs_of_neg hneg]; ring
        rw [this, Real.sin_neg, neg_div_neg_eq]
    rw [hratio]
    have hlo_sin : 1 - t ^ 2 / 6 ≤ Real.sin t / t := by
      have h := poly3_le_sin ht_pos.le
      rw [le_div_iff₀ ht_pos]; linarith
    have hhi_sin : Real.sin t / t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by
      have h := sin_le_poly5 ht_pos.le
      rw [div_le_iff₀ ht_pos]; linarith
    have hnonneg_lo : 0 ≤ 1 - t ^ 2 / 6 := by linarith
    set u : ℝ := t ^ 2 / 6
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hu_le : u ≤ 1 / 12 := by dsimp only [u]; linarith
    -- Upper bound: `sin t / t ≤ exp(-u)`, square gives `exp(-2 u) = exp(-α² / 12)`.
    have hhi_exp : Real.sin t / t ≤ Real.exp (-u) := by
      have hexp := poly3_le_exp_neg hu0
      have hpoly : 1 - t ^ 2 / 6 + t ^ 4 / 120 ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by
        dsimp only [u]
        have hdiff : (1 - t ^ 2 / 6 + (t ^ 2 / 6) ^ 2 / 2 - (t ^ 2 / 6) ^ 3 / 6) -
            (1 - t ^ 2 / 6 + t ^ 4 / 120) = t ^ 4 * (1 / 180 - t ^ 2 / 1296) := by ring
        have hpos : 0 ≤ t ^ 4 * (1 / 180 - t ^ 2 / 1296) := by
          exact mul_nonneg (by positivity) (by linarith)
        linarith
      exact hhi_sin.trans (hpoly.trans hexp)
    -- Lower bound: `exp(-u - (12/11) u²) ≤ 1 - u ≤ sin t / t`, square gives `exp(-α²/12 - α⁴/264)`.
    have hlo_exp : Real.exp (-u - (12 / 11 : ℝ) * u ^ 2) ≤ Real.sin t / t := by
      have h1 : 1 ≤ (1 - u) * (1 + u + (12 / 11 : ℝ) * u ^ 2) := by
        have hdiff : (1 - u) * (1 + u + (12 / 11 : ℝ) * u ^ 2) - 1 =
            (1 / 11 : ℝ) * u ^ 2 * (1 - 12 * u) := by ring
        have hpos : 0 ≤ (1 / 11 : ℝ) * u ^ 2 * (1 - 12 * u) := by
          exact mul_nonneg (by positivity) (by linarith)
        linarith
      have h2 : 1 + u + (12 / 11 : ℝ) * u ^ 2 ≤ Real.exp (u + (12 / 11 : ℝ) * u ^ 2) := by
        linarith [Real.add_one_le_exp (u + (12 / 11 : ℝ) * u ^ 2)]
      have h3 : 1 ≤ (1 - u) * Real.exp (u + (12 / 11 : ℝ) * u ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
      have h4 : Real.exp (-u - (12 / 11 : ℝ) * u ^ 2) ≤ 1 - u := by
        rw [show -u - (12 / 11 : ℝ) * u ^ 2 = -(u + (12 / 11 : ℝ) * u ^ 2) by ring,
          Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        exact h3
      exact h4.trans (by dsimp only [u] at h4 ⊢; exact hlo_sin)
    constructor
    · have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hlo_exp 2
      rw [← Real.exp_nat_mul] at hsq
      have hexp_eq : (2 : ℕ) * (-u - (12 / 11 : ℝ) * u ^ 2) = -α ^ 2 / 12 - α ^ 4 / 264 := by
        dsimp only [u]
        have ht4 : t ^ 4 = α ^ 4 / 16 := by
          calc t ^ 4 = (t ^ 2) ^ 2 := by ring
            _ = (α ^ 2 / 4) ^ 2 := by rw [ht2]
            _ = α ^ 4 / 16 := by ring
        push_cast; nlinarith [ht2, ht4]
      rwa [hexp_eq] at hsq
    · have hsq := pow_le_pow_left₀ (hnonneg_lo.trans hlo_sin) hhi_exp 2
      rw [← Real.exp_nat_mul] at hsq
      have hexp_eq : (2 : ℕ) * (-u) = -α ^ 2 / 12 := by
        dsimp only [u]; push_cast; linarith [ht2]
      rwa [hexp_eq] at hsq

/-- **Theorem 2B (EXACT TWO-SIDED `SU(3)` EXPONENTIAL-MAP HAAR JACOBIAN & LOG-JACOBIAN BOUNDS):**
For EVERY `X ∈ su3LieAlgebra`:
1. Globally: `0 ≤ (su3DExpMat X hX).det ≤ 1`.
2. Inside the conjugate locus (`‖X‖ < √2 * π`): `0 < (su3DExpMat X hX).det` (strict local
   diffeomorphism).
3. On the small-field ball `‖X‖ ≤ 1`:
   - Exponential form:
     `exp(-(1 / 4) * ‖X‖² - (3 / 176) * ‖X‖⁴) ≤ (su3DExpMat X hX).det ≤ exp(-(1 / 4) * ‖X‖²)`;
   - Logarithmic form:
     `-(1 / 4) * ‖X‖² - (3 / 176) * ‖X‖⁴ ≤ log (su3DExpMat X hX).det ≤ -(1 / 4) * ‖X‖²`! -/
theorem su3DExpMat_det_two_sided_bounds {X : M3} (hX : X ∈ su3LieAlgebra) :
    (0 ≤ (su3DExpMat X hX).det ∧ (su3DExpMat X hX).det ≤ 1) ∧
    (‖X‖ < Real.sqrt 2 * Real.pi → 0 < (su3DExpMat X hX).det) ∧
    (‖X‖ ≤ 1 →
      Real.exp (-(1 / 4 : ℝ) * ‖X‖ ^ 2 - (3 / 176 : ℝ) * ‖X‖ ^ 4) ≤ (su3DExpMat X hX).det ∧
      (su3DExpMat X hX).det ≤ Real.exp (-(1 / 4 : ℝ) * ‖X‖ ^ 2) ∧
      -(1 / 4 : ℝ) * ‖X‖ ^ 2 - (3 / 176 : ℝ) * ‖X‖ ^ 4 ≤ Real.log (su3DExpMat X hX).det ∧
      Real.log (su3DExpMat X hX).det ≤ -(1 / 4 : ℝ) * ‖X‖ ^ 2) := by
  obtain ⟨Q, θ, htr, hnormX, hX_eq⟩ := su3LieAlgebra_unitary_diag hX
  rw [su3DExpMat_det_eq_haarJacobian hX htr hX_eq]
  unfold su3HaarJacobian
  have hf1 := su3JacFactor_nonneg_le_one (θ 0 - θ 1)
  have hf2 := su3JacFactor_nonneg_le_one (θ 0 - θ 2)
  have hf3 := su3JacFactor_nonneg_le_one (θ 1 - θ 2)
  refine ⟨⟨mul_nonneg (mul_nonneg hf1.1 hf2.1) hf3.1, ?_⟩, ?_, ?_⟩
  · have h12 : su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) ≤ 1 := by
      nlinarith [hf1.1, hf1.2, hf2.1, hf2.2]
    nlinarith [mul_nonneg hf1.1 hf2.1, hf3.1, hf3.2]
  · intro hlt
    have hroot_lt (j k : Fin 3) : |θ j - θ k| < 2 * Real.pi := by
      have hsq1 : (θ j - θ k) ^ 2 ≤ 2 * ‖X‖ ^ 2 := by
        rw [hnormX]; exact (su3_root_power_sums htr).2.2 j k
      have hsq2 : 2 * ‖X‖ ^ 2 < (2 * Real.pi) ^ 2 := by
        have h1 : ‖X‖ ^ 2 < (Real.sqrt 2 * Real.pi) ^ 2 :=
          pow_lt_pow_left₀ hlt (norm_nonneg X) (by decide)
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
        linarith
      have hsq3 : |θ j - θ k| ^ 2 < (2 * Real.pi) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (θ j - θ k), Real.pi_pos]
    exact mul_pos (mul_pos (su3JacFactor_pos_of_abs_lt (hroot_lt 0 1))
      (su3JacFactor_pos_of_abs_lt (hroot_lt 0 2)))
      (su3JacFactor_pos_of_abs_lt (hroot_lt 1 2))
  · intro hle1
    have hX2_le : ‖X‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg X]
    have hpow := su3_root_power_sums htr
    have hα1 : (θ 0 - θ 1) ^ 2 ≤ 2 := by linarith [hpow.2.2 0 1, hnormX, hX2_le]
    have hα2 : (θ 0 - θ 2) ^ 2 ≤ 2 := by linarith [hpow.2.2 0 2, hnormX, hX2_le]
    have hα3 : (θ 1 - θ 2) ^ 2 ≤ 2 := by linarith [hpow.2.2 1 2, hnormX, hX2_le]
    have hb1 := su3JacFactor_two_sided_exp hα1
    have hb2 := su3JacFactor_two_sided_exp hα2
    have hb3 := su3JacFactor_two_sided_exp hα3
    have hlo : Real.exp (-(1 / 4 : ℝ) * ‖X‖ ^ 2 - (3 / 176 : ℝ) * ‖X‖ ^ 4) ≤
        su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2) := by
      have hmul : Real.exp (-(θ 0 - θ 1) ^ 2 / 12 - (θ 0 - θ 1) ^ 4 / 264) *
          Real.exp (-(θ 0 - θ 2) ^ 2 / 12 - (θ 0 - θ 2) ^ 4 / 264) *
          Real.exp (-(θ 1 - θ 2) ^ 2 / 12 - (θ 1 - θ 2) ^ 4 / 264) ≤
          su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2) :=
        mul_le_mul (mul_le_mul hb1.1 hb2.1 (Real.exp_pos _).le hf1.1) hb3.1
          (Real.exp_pos _).le (mul_nonneg hf1.1 hf2.1)
      rw [← Real.exp_add, ← Real.exp_add] at hmul
      have hsum_eq :
          (-(θ 0 - θ 1) ^ 2 / 12 - (θ 0 - θ 1) ^ 4 / 264) +
          (-(θ 0 - θ 2) ^ 2 / 12 - (θ 0 - θ 2) ^ 4 / 264) +
          (-(θ 1 - θ 2) ^ 2 / 12 - (θ 1 - θ 2) ^ 4 / 264) =
          -(1 / 4 : ℝ) * ‖X‖ ^ 2 - (3 / 176 : ℝ) * ‖X‖ ^ 4 := by
        have hX4 : ‖X‖ ^ 4 = ((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2) ^ 2 := by
          calc ‖X‖ ^ 4 = (‖X‖ ^ 2) ^ 2 := by ring
            _ = _ := by rw [hnormX]
        linarith [hpow.1, hpow.2.1, hnormX, hX4]
      rwa [hsum_eq] at hmul
    have hhi : su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2) ≤
        Real.exp (-(1 / 4 : ℝ) * ‖X‖ ^ 2) := by
      have hmul : su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2) ≤
          Real.exp (-(θ 0 - θ 1) ^ 2 / 12) * Real.exp (-(θ 0 - θ 2) ^ 2 / 12) *
          Real.exp (-(θ 1 - θ 2) ^ 2 / 12) :=
        mul_le_mul (mul_le_mul hb1.2 hb2.2 hf2.1 (Real.exp_pos _).le) hb3.2
          hf3.1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      rw [← Real.exp_add, ← Real.exp_add] at hmul
      have hsum_eq :
          -(θ 0 - θ 1) ^ 2 / 12 + -(θ 0 - θ 2) ^ 2 / 12 + -(θ 1 - θ 2) ^ 2 / 12 =
          -(1 / 4 : ℝ) * ‖X‖ ^ 2 := by
        linarith [hpow.1, hnormX]
      rwa [hsum_eq] at hmul
    have hpos : 0 < su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2) :=
      lt_of_lt_of_le (Real.exp_pos _) hlo
    have hlog_lo : -(1 / 4 : ℝ) * ‖X‖ ^ 2 - (3 / 176 : ℝ) * ‖X‖ ^ 4 ≤
        Real.log (su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2)) := by
      rw [← Real.log_exp (-(1 / 4 : ℝ) * ‖X‖ ^ 2 - (3 / 176 : ℝ) * ‖X‖ ^ 4)]
      exact Real.log_le_log (Real.exp_pos _) hlo
    have hlog_hi :
        Real.log (su3JacFactor (θ 0 - θ 1) * su3JacFactor (θ 0 - θ 2) * su3JacFactor (θ 1 - θ 2)) ≤
          -(1 / 4 : ℝ) * ‖X‖ ^ 2 := by
      rw [← Real.log_exp (-(1 / 4 : ℝ) * ‖X‖ ^ 2)]
      exact Real.log_le_log hpos hhi
    exact ⟨hlo, hhi, hlog_lo, hlog_hi⟩

/-! ## 3. Haar-Damped Coupled Hessian `H_M(β) = β A_M + (1/2) I`, Per-Block 17-Link Factorization, & Volume-Uniform `136 M⁴`-Dimensional Coupled Gaussian Tail Truncation -/

/-- Exact Haar-damped coupled inter-block Gaussian Hessian `H_M(β) = β A_M + (1 / 2) I_{17 M⁴}`,
absorbing the exact `-(1 / 4) ‖X‖_F²` quadratic Haar-Jacobian term into Lemma #5's `β A_M`. -/
def dampedHessianOp (M : ℕ+) (β : ℝ) :
    (Site M → Fin 17 → ℝ) →ₗ[ℝ] (Site M → Fin 17 → ℝ) :=
  β • coupledHessianOp M + (1 / 2 : ℝ) • LinearMap.id

/-- Exact symmetry, strictly improved spectral bounds `(β/24 + 1/2) I ⪯ H_M(β) ⪯ (3 β + 1/2) I`,
and bijectivity of `dampedHessianOp M β` for EVERY `M ≥ 1` and EVERY `β ≥ 0`. -/
lemma dampedHessianOp_symm_and_bounds (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (u v : Site M → Fin 17 → ℝ) :
    blockVecInner M u (dampedHessianOp M β v) = blockVecInner M (dampedHessianOp M β u) v ∧
    (β / 24 + 1 / 2 : ℝ) * blockVecNormSq M v ≤ blockVecInner M v (dampedHessianOp M β v) ∧
    blockVecInner M v (dampedHessianOp M β v) ≤ (3 * β + 1 / 2 : ℝ) * blockVecNormSq M v := by
  have hbase := coupledHessianOp_symm_and_bounds M u v
  have hbase_v := coupledHessianOp_symm_and_bounds M v v
  have hdef (x y : Site M → Fin 17 → ℝ) :
      blockVecInner M x (dampedHessianOp M β y) =
        β * blockVecInner M x (coupledHessianOp M y) + (1 / 2 : ℝ) * blockVecInner M x y := by
    unfold dampedHessianOp
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [blockVecInner_add_right, blockVecInner_smul_right, blockVecInner_smul_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdef u v, blockVecInner_comm _ (dampedHessianOp M β u) v, hdef v u,
      hbase.1, blockVecInner_comm M v (coupledHessianOp M u), blockVecInner_comm M v u]
  · rw [hdef v v]
    have hlo := mul_le_mul_of_nonneg_left hbase_v.2.2.1 hβ
    rw [← hbase_v.2.1] at hlo
    unfold blockVecNormSq at *
    linarith
  · rw [hdef v v]
    have hhi := mul_le_mul_of_nonneg_left hbase_v.2.2.2 hβ
    rw [← hbase_v.2.1] at hhi
    unfold blockVecNormSq at *
    linarith

lemma dampedHessianOp_bijective (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :
    Function.Bijective (dampedHessianOp M β) := by
  have hinj : Function.Injective (dampedHessianOp M β) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hlo := (dampedHessianOp_symm_and_bounds M hβ v v).2.1
    rw [hv] at hlo
    have hz : blockVecInner M v 0 = 0 := by
      unfold blockVecInner; simp
    rw [hz] at hlo
    have hpos : 0 < β / 24 + 1 / 2 := by linarith
    have hnn := blockVecNormSq_nonneg M v
    have hnorm0 : blockVecNormSq M v = 0 := by nlinarith
    funext y i
    have hsum0 : ∑ z : Site M, ∑ j : Fin 17, (v z j) ^ 2 = 0 := by
      simpa [blockVecNormSq, blockVecInner, sq] using hnorm0
    have hy0 : ∑ j : Fin 17, (v y j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum0 y (Finset.mem_univ y)
    have hi0 : (v y i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hy0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi0
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Unique linear equivalence `H_M(β) : (Site M → Fin 17 → ℝ) ≃ₗ[ℝ] (Site M → Fin 17 → ℝ)` for `β ≥ 0`. -/
def dampedHessianEquiv (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :
    (Site M → Fin 17 → ℝ) ≃ₗ[ℝ] (Site M → Fin 17 → ℝ) :=
  LinearEquiv.ofBijective (dampedHessianOp M β) (dampedHessianOp_bijective M hβ)

/-- **Theorem 3A (EXACT HAAR-DAMPED SADDLE-POINT SCHUR COMPLEMENT & EXACT MGF GAUSSIAN INTEGRAL):**
For EVERY `M ≥ 1`, EVERY `β ≥ 0`, and EVERY source `J : Site M → Fin 17 → ℝ`:
1. Inverse quadratic-form bound:
   `blockVecInner M J (H_M(β)⁻¹ J) ≤ (1 / (β / 24 + 1 / 2)) * blockVecNormSq M J`
   and `blockVecNormSq M (H_M(β)⁻¹ J) ≤ (1 / (β / 24 + 1 / 2))² * blockVecNormSq M J`;
2. Exact completion of the square:
   `-(1 / 2) ⟨v, H_M(β) v⟩ + ⟨J, v⟩ = (1 / 2) ⟨J, H_M(β)⁻¹ J⟩ - (1 / 2) ⟨v - H_M(β)⁻¹ J, H_M(β) (v - H_M(β)⁻¹ J)⟩`;
3. Exact Lebesgue MGF identity over `ℝ^{17 M⁴}`:
   `∫ v, exp(-(1/2) ⟨v, H_M(β) v⟩ + ⟨J, v⟩) = exp((1/2) ⟨J, H_M(β)⁻¹ J⟩) * ∫ ξ, exp(-(1/2) ⟨ξ, H_M(β) ξ⟩)`! -/
theorem dampedHessianOp_saddle_point_and_mgf (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (J : Site M → Fin 17 → ℝ) :
    let w := (dampedHessianEquiv M hβ).symm J
    (blockVecInner M J w ≤ (1 / (β / 24 + 1 / 2 : ℝ)) * blockVecNormSq M J) ∧
    (blockVecNormSq M w ≤ (1 / (β / 24 + 1 / 2 : ℝ)) ^ 2 * blockVecNormSq M J) ∧
    (∀ v : Site M → Fin 17 → ℝ,
      -(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v =
        (1 / 2 : ℝ) * blockVecInner M J w -
        (1 / 2 : ℝ) * blockVecInner M (v - w) (dampedHessianOp M β (v - w))) ∧
    (∫ v : Site M → Fin 17 → ℝ,
      Real.exp (-(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v)) =
      Real.exp ((1 / 2 : ℝ) * blockVecInner M J w) *
      (∫ ξ : Site M → Fin 17 → ℝ,
        Real.exp (-(1 / 2 : ℝ) * blockVecInner M ξ (dampedHessianOp M β ξ))) := by
  intro w
  have hHw : dampedHessianOp M β w = J := (dampedHessianEquiv M hβ).apply_symm_apply J
  have hlam_pos : 0 < β / 24 + 1 / 2 := by linarith
  have hbd := dampedHessianOp_symm_and_bounds M hβ w w
  have h1 : (β / 24 + 1 / 2) * blockVecNormSq M w ≤ blockVecInner M w J := by
    rw [← hHw]; exact hbd.2.1
  have hcs := blockVecInner_sq_le M w J
  have hnn := blockVecNormSq_nonneg M w
  have hnorm : blockVecNormSq M w ≤ (1 / (β / 24 + 1 / 2)) ^ 2 * blockVecNormSq M J := by
    by_cases hw0 : blockVecNormSq M w = 0
    · rw [hw0]; exact mul_nonneg (sq_nonneg _) (blockVecNormSq_nonneg M J)
    · have hw_pos : 0 < blockVecNormSq M w := lt_of_le_of_ne hnn (Ne.symm hw0)
      have hsq : ((β / 24 + 1 / 2) * blockVecNormSq M w) ^ 2 ≤ blockVecNormSq M w * blockVecNormSq M J :=
        (pow_le_pow_left₀ (by positivity) h1 2).trans hcs
      have hdiv : (β / 24 + 1 / 2) ^ 2 * blockVecNormSq M w ≤ blockVecNormSq M J := by
        nlinarith
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hlam_pos)]
      linarith
  have hquad : blockVecInner M J w ≤ (1 / (β / 24 + 1 / 2)) * blockVecNormSq M J := by
    rw [blockVecInner_comm M J w]
    have hle1 : blockVecInner M w J ^ 2 ≤ (1 / (β / 24 + 1 / 2)) ^ 2 * (blockVecNormSq M J) ^ 2 := by
      calc blockVecInner M w J ^ 2 ≤ blockVecNormSq M w * blockVecNormSq M J := hcs
        _ ≤ ((1 / (β / 24 + 1 / 2)) ^ 2 * blockVecNormSq M J) * blockVecNormSq M J :=
            mul_le_mul_of_nonneg_right hnorm (blockVecNormSq_nonneg M J)
        _ = (1 / (β / 24 + 1 / 2)) ^ 2 * (blockVecNormSq M J) ^ 2 := by ring
    have hrhs_nn : 0 ≤ (1 / (β / 24 + 1 / 2)) * blockVecNormSq M J :=
      mul_nonneg (by positivity) (blockVecNormSq_nonneg M J)
    nlinarith [sq_nonneg (blockVecInner M w J - (1 / (β / 24 + 1 / 2)) * blockVecNormSq M J)]
  have hcomplete (v : Site M → Fin 17 → ℝ) :
      -(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v =
        (1 / 2 : ℝ) * blockVecInner M J w -
        (1 / 2 : ℝ) * blockVecInner M (v - w) (dampedHessianOp M β (v - w)) := by
    have hsub_l (a b c : Site M → Fin 17 → ℝ) :
        blockVecInner M (a - b) c = blockVecInner M a c - blockVecInner M b c := by
      have h := blockVecInner_add_left M a (-b) c
      have hneg : blockVecInner M (-b) c = -blockVecInner M b c := by
        simpa using blockVecInner_smul_left M (-1) b c
      simpa [sub_eq_add_neg, hneg] using h
    have hsub_r (a b c : Site M → Fin 17 → ℝ) :
        blockVecInner M a (b - c) = blockVecInner M a b - blockVecInner M a c := by
      rw [blockVecInner_comm, hsub_l, blockVecInner_comm, blockVecInner_comm M c a]
    rw [map_sub, hsub_l, hsub_r, hsub_r, hHw]
    have hsym : blockVecInner M w (dampedHessianOp M β v) = blockVecInner M J v := by
      rw [(dampedHessianOp_symm_and_bounds M hβ w v).1, hHw]
    have hcomm1 : blockVecInner M v J = blockVecInner M J v := blockVecInner_comm M v J
    have hcomm2 : blockVecInner M w J = blockVecInner M J w := blockVecInner_comm M w J
    rw [hsym, hcomm1, hcomm2]; ring
  have hmgf :
      (∫ v : Site M → Fin 17 → ℝ,
        Real.exp (-(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v)) =
        Real.exp ((1 / 2 : ℝ) * blockVecInner M J w) *
        (∫ ξ : Site M → Fin 17 → ℝ,
          Real.exp (-(1 / 2 : ℝ) * blockVecInner M ξ (dampedHessianOp M β ξ))) := by
    have hfn :
        (fun v : Site M → Fin 17 → ℝ =>
          Real.exp (-(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v)) =
        fun v => Real.exp ((1 / 2 : ℝ) * blockVecInner M J w) *
          Real.exp (-(1 / 2 : ℝ) * blockVecInner M (v + (-w)) (dampedHessianOp M β (v + (-w)))) := by
      funext v
      rw [← sub_eq_add_neg, hcomplete v, ← Real.exp_add]; congr 1; ring
    rw [hfn, MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_add_right_eq_self
      (fun ξ => Real.exp (-(1 / 2 : ℝ) * blockVecInner M ξ (dampedHessianOp M β ξ))) (-w)
  exact ⟨hquad, hnorm, hcomplete, hmgf⟩

/-- **Theorem 3B (STRENGTHENED VOLUME-UNIFORM COMBES–THOMAS DECAY FOR HAAR-DAMPED `H_M(β)`):**
Adding the exact `SU(3)` Haar-Jacobian damping `+(1/2) I` commutes identically with the
exponential block weight `w(z) = exp(μ · d₁(z, y'))`, strictly strengthening the `μ = 1 / 4`
Combes–Thomas Green's function decay to `(1 / (β / 40 + 1 / 2))² * exp(-(1/2) d₁(y, y'))`
uniformly for ALL `M ≥ 1` and ALL `β ≥ 0`! -/
theorem dampedHessianOp_combes_thomas_exp_decay (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (y y' : Site M) (u : Fin 17 → ℝ) :
    (∑ i : Fin 17, (((dampedHessianEquiv M hβ).symm (blockDelta M y' u)) y i) ^ 2) ≤
      (1 / (β / 40 + 1 / 2 : ℝ)) ^ 2 *
      Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) *
      ∑ i : Fin 17, (u i) ^ 2 := by
  set μ : ℝ := 1 / 4
  let w : Site M → ℝ := fun z => Real.exp (μ * (torusDist1 M z y' : ℝ))
  let g : Site M → Fin 17 → ℝ := (dampedHessianEquiv M hβ).symm (blockDelta M y' u)
  let v : Site M → Fin 17 → ℝ := fun z i => w z * g z i
  have hHg : dampedHessianOp M β g = blockDelta M y' u :=
    (dampedHessianEquiv M hβ).apply_symm_apply (blockDelta M y' u)
  have hwinv_v : (fun z i => (w z)⁻¹ * v z i) = g := by
    funext z i; dsimp only [v]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hbase_ct := (coupledHessianOp_combes_thomas_exp_decay M y y' u).1 μ v (by dsimp [μ]; norm_num)
  have hcosh_le : Real.cosh μ - 1 ≤ 1 / 30 := by
    dsimp only [μ]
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
  have hcoerc_base : (1 / 40 : ℝ) * blockVecNormSq M v ≤
      blockVecInner M (fun z i => w z * v z i)
        (coupledHessianOp M (fun z i => (w z)⁻¹ * v z i)) := by
    have hnn := blockVecNormSq_nonneg M v
    have hgap : (1 / 40 : ℝ) ≤ (1 / 24 : ℝ) - (1 / 2 : ℝ) * (Real.cosh μ - 1) := by linarith
    exact (mul_le_mul_of_nonneg_right hgap hnn).trans hbase_ct
  have hid_inv :
      blockVecInner M (fun z i => w z * v z i) (fun z i => (w z)⁻¹ * v z i) =
        blockVecNormSq M v := by
    unfold blockVecInner blockVecNormSq
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
    have hw : w z * (w z)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc w z * v z i * ((w z)⁻¹ * v z i) = (w z * (w z)⁻¹) * (v z i * v z i) := by ring
      _ = v z i * v z i := by rw [hw, one_mul]
  have hcoerc_damped :
      (β / 40 + 1 / 2 : ℝ) * blockVecNormSq M v ≤
        blockVecInner M (fun z i => w z * v z i) (dampedHessianOp M β g) := by
    rw [← hwinv_v]
    unfold dampedHessianOp
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [blockVecInner_add_right, blockVecInner_smul_right, blockVecInner_smul_right, hid_inv]
    have hmul := mul_le_mul_of_nonneg_left hcoerc_base hβ
    linarith
  have hrhs_eq :
      blockVecInner M (fun z i => w z * v z i) (dampedHessianOp M β g) =
        blockVecInner M v (blockDelta M y' u) := by
    rw [hHg]
    unfold blockVecInner blockDelta
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzy : z = y'
    · subst hzy
      have hwy : w z = 1 := by dsimp only [w]; rw [torusDist1_self, Nat.cast_zero, mul_zero, Real.exp_zero]
      simp [hwy]
    · simp [hzy]
  rw [hrhs_eq] at hcoerc_damped
  have hnorm_v : blockVecNormSq M v ≤
      (1 / (β / 40 + 1 / 2 : ℝ)) ^ 2 * blockVecNormSq M (blockDelta M y' u) := by
    have hcs := blockVecInner_sq_le M v (blockDelta M y' u)
    have hnn := blockVecNormSq_nonneg M v
    have hc_pos : 0 < β / 40 + 1 / 2 := by linarith
    by_cases hv0 : blockVecNormSq M v = 0
    · rw [hv0]; exact mul_nonneg (sq_nonneg _) (blockVecNormSq_nonneg M _)
    · have hv_pos : 0 < blockVecNormSq M v := lt_of_le_of_ne hnn (Ne.symm hv0)
      have hsq : ((β / 40 + 1 / 2) * blockVecNormSq M v) ^ 2 ≤
          blockVecNormSq M v * blockVecNormSq M (blockDelta M y' u) :=
        (pow_le_pow_left₀ (by positivity) hcoerc_damped 2).trans hcs
      have hdiv : (β / 40 + 1 / 2) ^ 2 * blockVecNormSq M v ≤ blockVecNormSq M (blockDelta M y' u) := by
        nlinarith
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc_pos)]
      linarith
  have hdelta_sq : blockVecNormSq M (blockDelta M y' u) = ∑ i : Fin 17, (u i) ^ 2 := by
    unfold blockVecNormSq blockVecInner blockDelta
    rw [Finset.sum_eq_single y' (fun z _ hzy => by simp [hzy]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [sq]
  have hsingle : (w y) ^ 2 * ∑ i : Fin 17, (g y i) ^ 2 ≤ blockVecNormSq M v := by
    have hterm : (w y) ^ 2 * ∑ i : Fin 17, (g y i) ^ 2 = ∑ i : Fin 17, v y i * v y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [v]; ring
    rw [hterm]
    exact Finset.single_le_sum (f := fun z => ∑ i : Fin 17, v z i * v z i)
      (fun z _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Finset.mem_univ y)
  have hwy2 : (w y) ^ 2 = Real.exp ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) := by
    dsimp only [w, μ]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hcomb := hsingle.trans (hnorm_v.trans_eq (by rw [hdelta_sq]))
  rw [hwy2] at hcomb
  have hdiv := (le_div_iff₀' (Real.exp_pos ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)))).mpr hcomb
  calc ∑ i : Fin 17, (g y i) ^ 2
      ≤ ((1 / (β / 40 + 1 / 2 : ℝ)) ^ 2 * ∑ i : Fin 17, (u i) ^ 2) /
          Real.exp ((1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) := hdiv
    _ = (1 / (β / 40 + 1 / 2 : ℝ)) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * (torusDist1 M y y' : ℝ)) *
          ∑ i : Fin 17, (u i) ^ 2 := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf

/-! ### Per-Block 17-Link Haar-Jacobian Factorization -/

/-- Exact single-link quartic Haar-Jacobian log-remainder `log det(d exp_X) + (1 / 4) ‖X‖_F²`. -/
def su3JacQuarticRem (X : M3) (hX : X ∈ su3LieAlgebra) : ℝ :=
  Real.log (su3DExpMat X hX).det + (1 / 4 : ℝ) * ‖X‖ ^ 2

/-- Exact per-block 17-link quartic Haar-Jacobian polymer activity `exp(∑_{i : Fin 17} rem_i) - 1`. -/
def block17JacPolymer (X : Fin 17 → M3) (hX : ∀ i : Fin 17, X i ∈ su3LieAlgebra) : ℝ :=
  Real.exp (∑ i : Fin 17, su3JacQuarticRem (X i) (hX i)) - 1

/-- **Theorem 3C (EXACT PER-BLOCK 17-LINK HAAR-JACOBIAN FACTORIZATION & VOLUME- AND β-INDEPENDENT QUARTIC BOUND):**
For ANY `17` small-field interior `su(3)` link variables `X : Fin 17 → M3` with `‖X i‖ ≤ r ≤ 1`:
1. Exact factorization of the 17-link Jacobian determinant:
   `∏ i : Fin 17, (su3DExpMat (X i) (hX i)).det = exp(-(1 / 4) * ∑ i, ‖X i‖²) * (1 + block17JacPolymer X hX)`;
2. Exact non-positivity & volume- and β-independent quartic activity bound:
   `-(51 / 176) * r⁴ ≤ block17JacPolymer X hX ≤ 0`, hence
   `|block17JacPolymer X hX| ≤ (51 / 176) * r⁴`! -/
theorem su3_block17_haar_jacobian_factorization (X : Fin 17 → M3)
    (hX : ∀ i : Fin 17, X i ∈ su3LieAlgebra) {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hball : ∀ i : Fin 17, ‖X i‖ ≤ r) :
    (∏ i : Fin 17, (su3DExpMat (X i) (hX i)).det) =
      Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin 17, ‖X i‖ ^ 2) * (1 + block17JacPolymer X hX) ∧
    -(51 / 176 : ℝ) * r ^ 4 ≤ block17JacPolymer X hX ∧
    block17JacPolymer X hX ≤ 0 ∧
    |block17JacPolymer X hX| ≤ (51 / 176 : ℝ) * r ^ 4 := by
  have hrem_bds (i : Fin 17) :
      -(3 / 176 : ℝ) * r ^ 4 ≤ su3JacQuarticRem (X i) (hX i) ∧
      su3JacQuarticRem (X i) (hX i) ≤ 0 ∧
      0 < (su3DExpMat (X i) (hX i)).det := by
    have hXi1 : ‖X i‖ ≤ 1 := (hball i).trans hr1
    have hb := (su3DExpMat_det_two_sided_bounds (hX i)).2.2 hXi1
    have hpos : 0 < (su3DExpMat (X i) (hX i)).det := lt_of_lt_of_le (Real.exp_pos _) hb.1
    have hpow4 : ‖X i‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hball i) 4
    unfold su3JacQuarticRem
    exact ⟨by nlinarith [hb.2.2.1], by linarith [hb.2.2.2], hpos⟩
  have hfact :
      (∏ i : Fin 17, (su3DExpMat (X i) (hX i)).det) =
        Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin 17, ‖X i‖ ^ 2) * (1 + block17JacPolymer X hX) := by
    unfold block17JacPolymer
    rw [add_sub_cancel, ← Real.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold su3JacQuarticRem
    have hsimp : -(1 / 4 : ℝ) * ‖X i‖ ^ 2 + (Real.log (su3DExpMat (X i) (hX i)).det + (1 / 4 : ℝ) * ‖X i‖ ^ 2) =
        Real.log (su3DExpMat (X i) (hX i)).det := by ring
    rw [hsimp, Real.exp_log (hrem_bds i).2.2]
  have hsum_lo : -(51 / 176 : ℝ) * r ^ 4 ≤ ∑ i : Fin 17, su3JacQuarticRem (X i) (hX i) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hrem_bds i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  have hsum_hi : ∑ i : Fin 17, su3JacQuarticRem (X i) (hX i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => (hrem_bds i).2.1
  have hpoly_hi : block17JacPolymer X hX ≤ 0 := by
    unfold block17JacPolymer
    have : Real.exp (∑ i : Fin 17, su3JacQuarticRem (X i) (hX i)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr hsum_hi
    simpa using sub_nonpos.mpr this
  have hpoly_lo : -(51 / 176 : ℝ) * r ^ 4 ≤ block17JacPolymer X hX := by
    unfold block17JacPolymer
    have h1 := Real.add_one_le_exp (∑ i : Fin 17, su3JacQuarticRem (X i) (hX i))
    linarith
  have habs : |block17JacPolymer X hX| ≤ (51 / 176 : ℝ) * r ^ 4 := by
    rw [abs_of_nonpos hpoly_hi]; linarith
  exact ⟨hfact, hpoly_lo, hpoly_hi, habs⟩

/-! ### Volume-Uniform `136 M⁴`-Dimensional Coupled Gaussian Integrability & Cramér–Chernoff Tail Bounds -/

/-- Single-color coupled damped Gaussian Boltzmann weight on `Site M → Fin 17 → ℝ`. -/
def dampedGaussWeight (M : ℕ+) (β : ℝ) (ξ : Site M → Fin 17 → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * blockVecInner M ξ (dampedHessianOp M β ξ))

/-- Full `8`-color (`su(3)`) coupled damped Gaussian weight on `Fin 8 → Site M → Fin 17 → ℝ`. -/
def su3DampedGaussWeight (M : ℕ+) (β : ℝ) (Ξ : Fin 8 → Site M → Fin 17 → ℝ) : ℝ :=
  ∏ a : Fin 8, dampedGaussWeight M β (Ξ a)

private lemma continuous_dampedGaussWeight (M : ℕ+) (β : ℝ) :
    Continuous (dampedGaussWeight M β) := by
  unfold dampedGaussWeight blockVecInner
  have hlin : Continuous (fun ξ : Site M → Fin 17 → ℝ => dampedHessianOp M β ξ) :=
    LinearMap.continuous_of_finiteDimensional (dampedHessianOp M β)
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun i _ => ?_
  have hc1 : Continuous (fun ξ : Site M → Fin 17 → ℝ => ξ y i) :=
    (continuous_apply i).comp (continuous_apply y)
  have hc2 : Continuous (fun ξ : Site M → Fin 17 → ℝ => dampedHessianOp M β ξ y i) :=
    (continuous_apply i).comp ((continuous_apply y).comp hlin)
  exact hc1.mul hc2

private lemma integrable_iso_block_gaussian (M : ℕ+) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Site M → Fin 17 → ℝ => Real.exp (-c * blockVecNormSq M ξ)) volume := by
  have hfn :
      (fun ξ : Site M → Fin 17 → ℝ => Real.exp (-c * blockVecNormSq M ξ)) =
      fun ξ => ∏ y : Site M, ∏ i : Fin 17, Real.exp (-c * (ξ y i) ^ 2) := by
    funext ξ
    unfold blockVecNormSq blockVecInner
    simp_rw [Finset.mul_sum, Real.exp_sum, ← sq]
  rw [hfn, MeasureTheory.volume_pi]
  refine MeasureTheory.Integrable.fintype_prod (f := fun (_ : Site M) (v : Fin 17 → ℝ) =>
      ∏ i : Fin 17, Real.exp (-c * (v i) ^ 2)) fun _ => ?_
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod (f := fun (_ : Fin 17) (x : ℝ) =>
    Real.exp (-c * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hc

private lemma setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ x in s ∪ t, f x ∂μ) ≤ (∫ x in s, f x ∂μ) + (∫ x in t, f x ∂μ) := by
  rw [← MeasureTheory.integral_indicator (hs.union ht), ← MeasureTheory.integral_indicator hs,
    ← MeasureTheory.integral_indicator ht, ← MeasureTheory.integral_add (hf.indicator hs) (hf.indicator ht)]
  refine MeasureTheory.integral_mono (hf.indicator (hs.union ht))
    ((hf.indicator hs).add (hf.indicator ht)) fun x => ?_
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt, hf0 x]

private lemma integral_iso_block_gaussian_pos (M : ℕ+) {c : ℝ} (hc : 0 < c) :
    0 < ∫ ξ : Site M → Fin 17 → ℝ, Real.exp (-c * blockVecNormSq M ξ) := by
  have hfn :
      (fun ξ : Site M → Fin 17 → ℝ => Real.exp (-c * blockVecNormSq M ξ)) =
      fun ξ => ∏ y : Site M, ∏ i : Fin 17, Real.exp (-c * (ξ y i) ^ 2) := by
    funext ξ
    unfold blockVecNormSq blockVecInner
    simp_rw [Finset.mul_sum, Real.exp_sum, ← sq]
  rw [hfn, MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Site M) (v : Fin 17 → ℝ) =>
      ∏ i : Fin 17, Real.exp (-c * (v i) ^ 2))]
  refine Finset.prod_pos fun _ _ => ?_
  rw [MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin 17) (x : ℝ) =>
      Real.exp (-c * x ^ 2))]
  refine Finset.prod_pos fun _ _ => ?_
  rw [integral_gaussian]
  exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)

/-- Strict positivity and Lebesgue integrability of `dampedGaussWeight M β` and its tilted MGF
integrand on `ℝ^{17 M⁴}` for ALL `M ≥ 1` and ALL `β ≥ 0`. -/
lemma dampedGaussWeight_integrable_and_pos (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (dampedGaussWeight M β) volume ∧
    0 < ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ ∧
    (∀ J : Site M → Fin 17 → ℝ,
      Integrable (fun v : Site M → Fin 17 → ℝ =>
        Real.exp (-(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v))
        volume) := by
  have hlo_c : 0 < (β / 24 + 1 / 2 : ℝ) / 2 := by linarith
  have hhi_c : 0 < (3 * β + 1 / 2 : ℝ) / 2 := by linarith
  have hint_w : Integrable (dampedGaussWeight M β) volume := by
    refine (integrable_iso_block_gaussian M hlo_c).mono'
      (continuous_dampedGaussWeight M β).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    unfold dampedGaussWeight
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd := (dampedHessianOp_symm_and_bounds M hβ ξ ξ).2.1
    exact Real.exp_le_exp.mpr (by linarith)
  have hpos_w : 0 < ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ := by
    have hle : (∫ ξ : Site M → Fin 17 → ℝ, Real.exp (-((3 * β + 1 / 2 : ℝ) / 2) * blockVecNormSq M ξ)) ≤
        ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ := by
      refine integral_mono (integrable_iso_block_gaussian M hhi_c) hint_w fun ξ => ?_
      unfold dampedGaussWeight
      have hbd := (dampedHessianOp_symm_and_bounds M hβ ξ ξ).2.2
      exact Real.exp_le_exp.mpr (by linarith)
    exact lt_of_lt_of_le (integral_iso_block_gaussian_pos M hhi_c) hle
  have hint_mgf (J : Site M → Fin 17 → ℝ) :
      Integrable (fun v : Site M → Fin 17 → ℝ =>
        Real.exp (-(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v))
        volume := by
    set w := (dampedHessianEquiv M hβ).symm J
    have hcomp := (dampedHessianOp_saddle_point_and_mgf M hβ J).2.2.1
    have hfn :
        (fun v : Site M → Fin 17 → ℝ =>
          Real.exp (-(1 / 2 : ℝ) * blockVecInner M v (dampedHessianOp M β v) + blockVecInner M J v)) =
        fun v => Real.exp ((1 / 2 : ℝ) * blockVecInner M J w) * dampedGaussWeight M β (v + (-w)) := by
      funext v
      unfold dampedGaussWeight
      rw [← sub_eq_add_neg, hcomp v, ← Real.exp_add]; congr 1; ring
    rw [hfn]
    exact (hint_w.comp_add_right (-w)).const_mul _
  exact ⟨hint_w, hpos_w, hint_mgf⟩

/-- **Theorem 3D (VOLUME-UNIFORM COUPLED-HESSIAN CRAMÉR–CHERNOFF SINGLE-COORDINATE TAIL BOUND):**
For EVERY volume `M ≥ 1`, EVERY `β ≥ 0`, EVERY block/chord coordinate `(y, i)`, and EVERY `s ≥ 0`:
  `(∫ ξ in {ξ | s ≤ |ξ y i|}, dampedGaussWeight M β ξ) ≤ 2 * exp(-(1 / 2) * (β / 24 + 1 / 2) * s²) * ∫ ξ, dampedGaussWeight M β ξ`
with **ZERO dependence on the lattice volume `M`**! -/
theorem dampedGaussian_coord_chernoff_tail (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (y : Site M) (i : Fin 17) {s : ℝ} (hs : 0 ≤ s) :
    (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ |ξ y i|}, dampedGaussWeight M β ξ) ≤
      2 * Real.exp (-(1 / 2 : ℝ) * (β / 24 + 1 / 2 : ℝ) * s ^ 2) *
        ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ := by
  have hint := dampedGaussWeight_integrable_and_pos M hβ
  set lam : ℝ := β / 24 + 1 / 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  -- Unit basis vector `e = δ_{y, i}` with `‖e‖² = 1`.
  let e : Site M → Fin 17 → ℝ := fun z j => if z = y ∧ j = i then 1 else 0
  have he_norm : blockVecNormSq M e = 1 := by
    unfold blockVecNormSq blockVecInner
    rw [Finset.sum_eq_single y (fun z _ hzy => Finset.sum_eq_zero fun j _ => by simp [e, hzy])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [e, hji])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [e]
  have he_inner (ξ : Site M → Fin 17 → ℝ) : blockVecInner M e ξ = ξ y i := by
    unfold blockVecInner
    rw [Finset.sum_eq_single y (fun z _ hzy => Finset.sum_eq_zero fun j _ => by simp [e, hzy])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [e, hji])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [e]
  -- One-sided Chernoff helper for `sgn ∈ {1, -1}`: `∫_{s ≤ sgn * ξ y i} w ≤ exp(-(1/2) lam s²) Z`.
  have hone_side (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ sgn * ξ y i}, dampedGaussWeight M β ξ) ≤
        Real.exp (-(1 / 2 : ℝ) * lam * s ^ 2) *
          ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ := by
    set t : ℝ := lam * s
    have ht0 : 0 ≤ t := mul_nonneg hlam_pos.le hs
    let J : Site M → Fin 17 → ℝ := (t * sgn) • e
    have hJ_inner (ξ : Site M → Fin 17 → ℝ) : blockVecInner M J ξ = t * (sgn * ξ y i) := by
      dsimp only [J]; rw [blockVecInner_smul_left, he_inner]; ring
    have hJ_norm : blockVecNormSq M J = t ^ 2 := by
      unfold blockVecNormSq; dsimp only [J]
      rw [blockVecInner_smul_left, blockVecInner_smul_right]
      change (t * sgn) * ((t * sgn) * blockVecNormSq M e) = t ^ 2
      rw [he_norm]; nlinarith [hsgn]
    have hmgf := dampedHessianOp_saddle_point_and_mgf M hβ J
    have hmarkov :
        Real.exp (t * s) *
            (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ sgn * ξ y i}, dampedGaussWeight M β ξ) ≤
          ∫ ξ : Site M → Fin 17 → ℝ,
            Real.exp (-(1 / 2 : ℝ) * blockVecInner M ξ (dampedHessianOp M β ξ) + blockVecInner M J ξ) := by
      rw [← MeasureTheory.integral_const_mul]
      have hmono :
          (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ sgn * ξ y i},
              Real.exp (t * s) * dampedGaussWeight M β ξ) ≤
            ∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ sgn * ξ y i},
              Real.exp (-(1 / 2 : ℝ) * blockVecInner M ξ (dampedHessianOp M β ξ) + blockVecInner M J ξ) := by
        refine setIntegral_mono_on ((hint.1.const_mul _).integrableOn)
          ((hint.2.2 J).integrableOn) ?_ fun ξ hξ => ?_
        · exact (isClosed_le (by fun_prop) (by fun_prop : Continuous fun ξ : Site M → Fin 17 → ℝ => sgn * ξ y i)).measurableSet
        · unfold dampedGaussWeight
          rw [← Real.exp_add, hJ_inner ξ]
          exact Real.exp_le_exp.mpr (by
            have : t * s ≤ t * (sgn * ξ y i) := mul_le_mul_of_nonneg_left hξ ht0
            linarith)
      exact hmono.trans (MeasureTheory.setIntegral_le_integral (hint.2.2 J)
        (ae_of_all _ fun _ => (Real.exp_pos _).le))
    rw [hmgf.2.2.2] at hmarkov
    have hexp_bd : Real.exp ((1 / 2 : ℝ) * blockVecInner M J ((dampedHessianEquiv M hβ).symm J)) ≤
        Real.exp ((1 / 2 : ℝ) * (1 / lam) * t ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hq := hmgf.1
      rw [hJ_norm] at hq
      dsimp only [lam] at *
      linarith
    have hcomb :
        Real.exp (t * s) *
            (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ sgn * ξ y i}, dampedGaussWeight M β ξ) ≤
          Real.exp ((1 / 2 : ℝ) * (1 / lam) * t ^ 2) *
            ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ :=
      hmarkov.trans (mul_le_mul_of_nonneg_right hexp_bd hint.2.1.le)
    have hdiv := (le_div_iff₀' (Real.exp_pos (t * s))).mpr hcomb
    refine hdiv.trans_eq ?_
    rw [mul_div_right_comm, ← Real.exp_sub]
    congr 2; dsimp only [t]; field_simp [hlam_pos.ne']; ring
  -- Union bound `{s ≤ |ξ y i|} = {s ≤ ξ y i} ∪ {s ≤ -ξ y i}`.
  have hS_pos : MeasurableSet {ξ : Site M → Fin 17 → ℝ | s ≤ (1 : ℝ) * ξ y i} :=
    (isClosed_le (by fun_prop) (by fun_prop : Continuous fun ξ : Site M → Fin 17 → ℝ => (1 : ℝ) * ξ y i)).measurableSet
  have hS_neg : MeasurableSet {ξ : Site M → Fin 17 → ℝ | s ≤ (-1 : ℝ) * ξ y i} :=
    (isClosed_le (by fun_prop) (by fun_prop : Continuous fun ξ : Site M → Fin 17 → ℝ => (-1 : ℝ) * ξ y i)).measurableSet
  have hsub : {ξ : Site M → Fin 17 → ℝ | s ≤ |ξ y i|} ⊆
      {ξ : Site M → Fin 17 → ℝ | s ≤ (1 : ℝ) * ξ y i} ∪
      {ξ : Site M → Fin 17 → ℝ | s ≤ (-1 : ℝ) * ξ y i} := by
    intro ξ hξ
    rcases le_or_gt 0 (ξ y i) with hpos | hneg
    · left; rw [Set.mem_setOf_eq, one_mul]; rwa [Set.mem_setOf_eq, abs_of_nonneg hpos] at hξ
    · right; rw [Set.mem_setOf_eq]; rw [Set.mem_setOf_eq, abs_of_neg hneg] at hξ; linarith
  have hmono_set :
      (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ |ξ y i|}, dampedGaussWeight M β ξ) ≤
        (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ (1 : ℝ) * ξ y i}, dampedGaussWeight M β ξ) +
        (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ (-1 : ℝ) * ξ y i}, dampedGaussWeight M β ξ) := by
    calc (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ |ξ y i|}, dampedGaussWeight M β ξ)
        ≤ ∫ ξ in ({ξ : Site M → Fin 17 → ℝ | s ≤ (1 : ℝ) * ξ y i} ∪
            {ξ : Site M → Fin 17 → ℝ | s ≤ (-1 : ℝ) * ξ y i}), dampedGaussWeight M β ξ :=
            MeasureTheory.setIntegral_mono_set hint.1.integrableOn
              (ae_of_all _ fun _ => (Real.exp_pos _).le) (Eventually.of_forall hsub)
      _ ≤ (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ (1 : ℝ) * ξ y i}, dampedGaussWeight M β ξ) +
          (∫ ξ in {ξ : Site M → Fin 17 → ℝ | s ≤ (-1 : ℝ) * ξ y i}, dampedGaussWeight M β ξ) :=
            setIntegral_union_le_of_nonneg hint.1 (fun _ => (Real.exp_pos _).le) hS_pos hS_neg
  have hp1 := hone_side 1 (by norm_num)
  have hm1 := hone_side (-1) (by norm_num)
  linarith

/-- **Theorem 3E (VOLUME-UNIFORM `136 M⁴`-DIMENSIONAL COUPLED `su(3)` LINK & 17-LINK BLOCK TAIL BOUNDS):**
For EVERY volume `M ≥ 1`, EVERY `β ≥ 0`, EVERY block `y : Site M`, and EVERY cutoff `r ≥ 0`:
Let `Z_8 := ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ > 0`. Then:
1. Single `su(3)` link (`‖∑ a, Ξ a y i • E_a‖_F ≥ r`) tail bound:
   `∫ Ξ in {Ξ | r ≤ ‖∑ a, Ξ a y i • E_a‖}, su3DampedGaussWeight M β Ξ ≤ 16 * exp(-(β / 384 + 1 / 32) * r²) * Z_8`;
2. Whole `2⁴` block (any of the 17 interior links exceeds `r`) tail bound:
   `∫ Ξ in {Ξ | ∃ i : Fin 17, r ≤ ‖∑ a, Ξ a y i • E_a‖}, su3DampedGaussWeight M β Ξ ≤ 272 * exp(-(β / 384 + 1 / 32) * r²) * Z_8`!
Both bounds are **100% independent of `M`** and proved directly on the `136 M⁴`-dimensional Lebesgue integral! -/
theorem su3DampedGaussian_block_tail_uniform (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (y : Site M) {r : ℝ} (hr : 0 ≤ r) :
    let Z8 := ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ
    0 < Z8 ∧
    (∀ i : Fin 17,
      (∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
          r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖},
        su3DampedGaussWeight M β Ξ) ≤
        16 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8) ∧
    ((∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
          ∃ i : Fin 17, r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖},
        su3DampedGaussWeight M β Ξ) ≤
        272 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8) := by
  intro Z8
  have hint1 := dampedGaussWeight_integrable_and_pos M hβ
  have hint8 : Integrable (su3DampedGaussWeight M β) volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (f := fun (_ : Fin 8) => dampedGaussWeight M β)
      fun _ => hint1.1
  have hZ8_eq : Z8 = (∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ) ^ 8 := by
    dsimp only [Z8, su3DampedGaussWeight]
    rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    simp [Finset.prod_const]
  have hZ8_pos : 0 < Z8 := by rw [hZ8_eq]; exact pow_pos hint1.2.1 8
  have hcont_eval (a : Fin 8) (i : Fin 17) :
      Continuous (fun Ξ : Fin 8 → Site M → Fin 17 → ℝ => Ξ a y i) :=
    (continuous_apply i).comp ((continuous_apply y).comp (continuous_apply a))
  -- Single color `a₀` tail integral factors across `Fin 8` into `tail(a₀) * Z₁^7`!
  have hcolor_tail (i : Fin 17) (a₀ : Fin 8) :
      (∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ | r / Real.sqrt 8 ≤ |Ξ a₀ y i|},
        su3DampedGaussWeight M β Ξ) ≤
        2 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8 := by
    set s : ℝ := r / Real.sqrt 8
    have hs : 0 ≤ s := div_nonneg hr (Real.sqrt_nonneg 8)
    let S0 : Set (Site M → Fin 17 → ℝ) := {ξ | s ≤ |ξ y i|}
    let S8 : Set (Fin 8 → Site M → Fin 17 → ℝ) := {Ξ | s ≤ |Ξ a₀ y i|}
    have hS0_meas : MeasurableSet S0 :=
      (isClosed_le (by fun_prop) (by fun_prop : Continuous fun ξ : Site M → Fin 17 → ℝ => |ξ y i|)).measurableSet
    have hind_eq :
        (fun Ξ : Fin 8 → Site M → Fin 17 → ℝ => S8.indicator (su3DampedGaussWeight M β) Ξ) =
        fun Ξ => ∏ a : Fin 8,
          (if a = a₀ then S0.indicator (dampedGaussWeight M β) (Ξ a) else dampedGaussWeight M β (Ξ a)) := by
      funext Ξ
      by_cases hmem : Ξ ∈ S8
      · have hmem' : s ≤ |Ξ a₀ y i| := hmem
        rw [Set.indicator_of_mem hmem]; unfold su3DampedGaussWeight
        refine Finset.prod_congr rfl fun a _ => ?_
        by_cases ha : a = a₀
        · subst ha; simp [S0, hmem']
        · simp [ha]
      · have hmem' : ¬ s ≤ |Ξ a₀ y i| := hmem
        rw [Set.indicator_of_notMem hmem]; symm
        refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
        simp [S0, hmem']
    have hset_meas : MeasurableSet S8 :=
      (isClosed_le continuous_const ((hcont_eval a₀ i).abs)).measurableSet
    change (∫ Ξ in S8, su3DampedGaussWeight M β Ξ) ≤ _
    rw [← MeasureTheory.integral_indicator hset_meas, hind_eq, MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (a : Fin 8) (ξ : Site M → Fin 17 → ℝ) =>
          if a = a₀ then S0.indicator (dampedGaussWeight M β) ξ else dampedGaussWeight M β ξ)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
    simp only [↓reduceIte, MeasureTheory.integral_indicator hS0_meas]
    have hrest :
        ∏ x ∈ (Finset.univ.erase a₀ : Finset (Fin 8)),
          ∫ ξ : Site M → Fin 17 → ℝ,
            (if x = a₀ then S0.indicator (dampedGaussWeight M β) ξ else dampedGaussWeight M β ξ) =
        (∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ) ^ 7 := by
      have hcongr :
          ∏ x ∈ (Finset.univ.erase a₀ : Finset (Fin 8)),
            ∫ ξ : Site M → Fin 17 → ℝ,
              (if x = a₀ then S0.indicator (dampedGaussWeight M β) ξ else dampedGaussWeight M β ξ) =
          ∏ _x ∈ (Finset.univ.erase a₀ : Finset (Fin 8)),
            ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ :=
        Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a₀)]
      simp
    rw [hrest]
    have hch := dampedGaussian_coord_chernoff_tail M hβ y i hs
    have hexp_eq : -(1 / 2 : ℝ) * (β / 24 + 1 / 2 : ℝ) * s ^ 2 = -(β / 384 + 1 / 32 : ℝ) * r ^ 2 := by
      dsimp only [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hexp_eq] at hch
    calc (∫ ξ in S0, dampedGaussWeight M β ξ) *
            (∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ) ^ 7
        ≤ (2 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) *
            ∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ) *
            (∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ) ^ 7 :=
          mul_le_mul_of_nonneg_right hch (pow_nonneg hint1.2.1.le 7)
      _ = 2 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8 := by
          rw [hZ8_eq]; ring
  -- Helper: finite union bound on `Set.indicator` over any `Finset`!
  have hunion_le : ∀ {ι : Type} (s : Finset ι) (A : ι → Set (Fin 8 → Site M → Fin 17 → ℝ)),
      (∀ k ∈ s, MeasurableSet (A k)) →
      (∫ Ξ in ⋃ k ∈ s, A k, su3DampedGaussWeight M β Ξ) ≤
        ∑ k ∈ s, ∫ Ξ in A k, su3DampedGaussWeight M β Ξ := by
    intro ι s A hA
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
        have hAk : MeasurableSet (A k) := hA k (Finset.mem_insert_self k t)
        have hAt : MeasurableSet (⋃ j ∈ t, A j) :=
          MeasurableSet.biUnion (Finset.countable_toSet t) fun j hj =>
            hA j (Finset.mem_insert_of_mem hj)
        have h1 := setIntegral_union_le_of_nonneg hint8
          (fun Ξ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hAk hAt
        exact h1.trans (add_le_add le_rfl (ih fun j hj => hA j (Finset.mem_insert_of_mem hj)))
  -- 1. Single-link bound (union over `Fin 8`).
  have hlink (i : Fin 17) :
      (∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
          r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖},
        su3DampedGaussWeight M β Ξ) ≤
        16 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8 := by
    have hsub :
        {Ξ : Fin 8 → Site M → Fin 17 → ℝ | r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖} ⊆
          ⋃ a ∈ (Finset.univ : Finset (Fin 8)),
            {Ξ : Fin 8 → Site M → Fin 17 → ℝ | r / Real.sqrt 8 ≤ |Ξ a y i|} := by
      intro Ξ hΞ
      rw [Set.mem_iUnion₂]
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ a : Fin 8, (Ξ a y i) ^ 2 < r ^ 2 := by
        have hlt (a : Fin 8) : (Ξ a y i) ^ 2 < r ^ 2 / 8 := by
          have ha : |Ξ a y i| < r / Real.sqrt 8 := not_le.mp (hall a (Finset.mem_univ a))
          have hsq := pow_lt_pow_left₀ ha (abs_nonneg _) (by decide : 2 ≠ 0)
          rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at hsq
          exact hsq
        have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
          fun a _ => hlt a
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
        linarith
      have hge : r ^ 2 ≤ ∑ a : Fin 8, (Ξ a y i) ^ 2 := by
        rw [← gellMannE_lincomb_norm_sq (fun a => Ξ a y i)]
        exact pow_le_pow_left₀ hr hΞ 2
      linarith
    have hmono := MeasureTheory.setIntegral_mono_set hint8.integrableOn
      (ae_of_all _ fun Ξ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
    have hun := hunion_le (Finset.univ : Finset (Fin 8))
      (fun a => {Ξ : Fin 8 → Site M → Fin 17 → ℝ | r / Real.sqrt 8 ≤ |Ξ a y i|})
      fun a _ => (isClosed_le (continuous_const (y := r / Real.sqrt 8)) ((hcont_eval a i).abs)).measurableSet
    have hsum_le :
        (∑ a : Fin 8, ∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ | r / Real.sqrt 8 ≤ |Ξ a y i|},
          su3DampedGaussWeight M β Ξ) ≤
          ∑ _a : Fin 8, (2 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8) :=
      Finset.sum_le_sum fun a _ => hcolor_tail i a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    exact (hmono.trans hun).trans (hsum_le.trans_eq (by push_cast; ring))
  -- 2. Single-block bound (union over `Fin 17`).
  have hblock :
      (∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
          ∃ i : Fin 17, r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖},
        su3DampedGaussWeight M β Ξ) ≤
        272 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8 := by
    have heq :
        {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
          ∃ i : Fin 17, r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖} =
          ⋃ i ∈ (Finset.univ : Finset (Fin 17)),
            {Ξ : Fin 8 → Site M → Fin 17 → ℝ | r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖} := by
      ext Ξ; simp
    rw [heq]
    have hcont_norm (i : Fin 17) :
        Continuous (fun Ξ : Fin 8 → Site M → Fin 17 → ℝ => ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖) :=
      (continuous_finsetSum Finset.univ fun a _ =>
        show Continuous (fun Ξ : Fin 8 → Site M → Fin 17 → ℝ => Ξ a y i • gellMannE a) from
          (hcont_eval a i).smul (continuous_const (y := gellMannE a))).norm
    have hun := hunion_le (Finset.univ : Finset (Fin 17))
      (fun i => {Ξ : Fin 8 → Site M → Fin 17 → ℝ | r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖})
      fun i _ => (isClosed_le (continuous_const (y := r)) (hcont_norm i)).measurableSet
    have hsum_le :
        (∑ i : Fin 17, ∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
            r ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖},
          su3DampedGaussWeight M β Ξ) ≤
          ∑ _i : Fin 17, (16 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * r ^ 2) * Z8) :=
      Finset.sum_le_sum fun i _ => hlink i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    linarith
  exact ⟨hZ8_pos, hlink, hblock⟩

/-- **Theorem 3F (MASTER HAAR-JACOBIAN + COUPLED GAUSSIAN TAIL + SMALL- AND LARGE-FIELD BRIDGE AT `β ≥ 10²¹`):**
Wires Foundational Balaban Lemma #8 directly into Lemma #5's
`su3_small_field_large_field_nonempty_intersection` at the exact common cutoff
`r(β) = balabanR β`, `δ(β) = balabanDelta β`, `ε(β) = balabanEps β` for EVERY `β ≥ 10²¹`
and EVERY lattice size `M ≥ 1`:
1. **Per-block 17-link quartic Haar-Jacobian activity `< 10⁻³⁰`** (independent of `M`!);
2. **Combined small-field non-Gaussian + quartic Haar-Jacobian polymer cap `≤ 1 / 46`**
   (remaining strictly inside Lemma #5's 16-neighbor Kotecký–Preiss convergence ball!);
3. **Volume-uniform `136 M⁴`-dimensional coupled-Gaussian single-block tail probability `< 1 / 10000`:**
   `272 * exp(-(β / 384 + 1 / 32) * (balabanR β)²) < 1 / 10000`, giving
   `P_{μ_{H_M(β)}}(∃ i : Fin 17, ‖X_{y, i}‖_F ≥ balabanR β) < 1 / 10000` uniformly in `M ≥ 1`!;
4. **Simultaneous Large-Field 8D Axial Peierls KP Convergence** (`< 321 / 100000`) on
   `PublicWilson.wilsonLaw su3GaugeGroup` for ALL `M ≥ 1`!
*(Honesty label: `β ≥ 10²¹` is strictly where this analytic upper estimate simultaneously
certifies all bounds, NOT a physical failure bound below `10²¹`.)* -/
theorem su3_haar_jacobian_small_field_master (M : ℕ+) {β : ℝ} (hβ : (10 : ℝ) ^ 21 ≤ β) :
    (51 / 176 : ℝ) * (balabanR β) ^ 4 < 1 / (10 : ℝ) ^ 30 ∧
    β * (16 * (balabanR β) ^ 3 + (249 / 2 : ℝ) * (balabanR β) ^ 4) +
      (51 / 176 : ℝ) * (balabanR β) ^ 4 ≤ 1 / 46 ∧
    272 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * (balabanR β) ^ 2) < 1 / 10000 ∧
    (∀ y : Site M,
      (∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
          ∃ i : Fin 17, balabanR β ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖},
        su3DampedGaussWeight M β Ξ) ≤
        (1 / 10000 : ℝ) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ) ∧
    (∀ Y : Finset (Site M),
      ((wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)
        {U | ∀ y ∈ Y, IsLargeFieldBlock M (balabanDelta β) U y}).toReal ≤
        (321 / 100000 : ℝ) ^ Y.card) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h5 := su3_small_field_large_field_nonempty_intersection M hβ
  set u : ℝ := β ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hβ_pos _
  have hu_cube : u ^ 3 = β := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; norm_num
  have hu_ge : (10 : ℝ) ^ 7 ≤ u := by
    have hpow : ((10 : ℝ) ^ 7) ^ 3 ≤ u ^ 3 := by rw [hu_cube]; norm_num at hβ ⊢; linarith
    by_contra hlt; push Not at hlt
    have : u ^ 3 < ((10 : ℝ) ^ 7) ^ 3 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    linarith
  have hr_eq : balabanR β = 1 / (10 * u) := by
    unfold balabanR
    have hneg : β ^ (-(1 : ℝ) / 3) = u⁻¹ := by
      dsimp only [u]; rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hβ_pos.le]
    rw [hneg]; field_simp [hu_pos.ne']
  have hr_le : balabanR β ≤ 1 / (10 : ℝ) ^ 8 := by
    rw [hr_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hjac_tiny : (51 / 176 : ℝ) * (balabanR β) ^ 4 < 1 / (10 : ℝ) ^ 30 := by
    have h4 : (balabanR β) ^ 4 ≤ (1 / (10 : ℝ) ^ 8) ^ 4 :=
      pow_le_pow_left₀ h5.1.le hr_le 4
    have hnum : (51 / 176 : ℝ) * (1 / (10 : ℝ) ^ 8) ^ 4 < 1 / (10 : ℝ) ^ 30 := by norm_num
    nlinarith
  have hcomb_kp :
      β * (16 * (balabanR β) ^ 3 + (249 / 2 : ℝ) * (balabanR β) ^ 4) +
        (51 / 176 : ℝ) * (balabanR β) ^ 4 ≤ 1 / 46 := by
    have hexact :
        β * (16 * (balabanR β) ^ 3 + (249 / 2 : ℝ) * (balabanR β) ^ 4) =
          16 / 1000 + (249 / 20000 : ℝ) / u := by
      rw [hr_eq, ← hu_cube]; field_simp [hu_pos.ne']; ring
    have hinv : (249 / 20000 : ℝ) / u ≤ (249 / 20000 : ℝ) / (10 : ℝ) ^ 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hu_ge
    rw [hexact]
    have hsmall : (1 / (10 : ℝ) ^ 30) ≤ 1 / 1000000 := by norm_num
    linarith
  have htail_lt : 272 * Real.exp (-(β / 384 + 1 / 32 : ℝ) * (balabanR β) ^ 2) < 1 / 10000 := by
    have hexp_ge : 260 ≤ (β / 384 + 1 / 32 : ℝ) * (balabanR β) ^ 2 := by
      have hbr2 : β * (balabanR β) ^ 2 = u / 100 := by
        rw [hr_eq, ← hu_cube]; field_simp [hu_pos.ne']; ring
      have hnn : 0 ≤ (1 / 32 : ℝ) * (balabanR β) ^ 2 := by positivity
      linarith
    have hexp_le : Real.exp (-(β / 384 + 1 / 32 : ℝ) * (balabanR β) ^ 2) ≤ Real.exp (-260) :=
      Real.exp_le_exp.mpr (by linarith)
    have h260 : (2720001 : ℝ) ≤ Real.exp 260 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 260) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h
      norm_num at h ⊢; linarith
    have hinv260 : Real.exp (-260) ≤ 1 / 2720001 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h260
    linarith
  have hblock_int (y : Site M) :
      (∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ |
          ∃ i : Fin 17, balabanR β ≤ ‖∑ a : Fin 8, Ξ a y i • gellMannE a‖},
        su3DampedGaussWeight M β Ξ) ≤
        (1 / 10000 : ℝ) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ := by
    have hb := su3DampedGaussian_block_tail_uniform M hβ_pos.le y h5.1.le
    exact hb.2.2.trans (mul_le_mul_of_nonneg_right htail_lt.le hb.1.le)
  exact ⟨hjac_tiny, hcomb_kp, htail_lt, hblock_int, h5.2.2.2.2.2⟩

/-! ## 4. Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`) -/

/-- **Negative Control #1 (Conjugate-Locus Singularity):**
At `θ = (π, -π, 0)` (`X = diag(i π, -i π, 0) ∈ su(3)`, `‖X‖_F = √2 * π`), the exact `8 × 8`
exponential-map Jacobian determinant vanishes identically (`(su3DExpMat X hX).det = 0`), proving
the conjugate-locus threshold `‖X‖ < √2 * π` in Theorem 2B is SHARP! -/
theorem neg_ctrl_01_conjugate_locus_jacobian_vanishes :
    ∃ (X : M3) (hX : X ∈ su3LieAlgebra),
      ‖X‖ = Real.sqrt 2 * Real.pi ∧ (su3DExpMat X hX).det = 0 := by
  let θ : Fin 3 → ℝ := ![Real.pi, -Real.pi, 0]
  let X : M3 := Matrix.diagonal (fun j => Complex.I * (θ j : ℂ))
  have htr : θ 0 + θ 1 + θ 2 = 0 := by simp [θ]
  have hX : X ∈ su3LieAlgebra := by
    constructor
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [X, Matrix.star_apply]
      · simp [X, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
    · simp only [X, Matrix.trace_diagonal, Fin.sum_univ_three, θ]
      simp
  have hnorm : ‖X‖ = Real.sqrt 2 * Real.pi := by
    have hsq : ‖X‖ ^ 2 = (Real.sqrt 2 * Real.pi) ^ 2 := by
      rw [frob_norm_sq_eq_inner, frobInner_eq_trace_re]
      have hst : star X = Matrix.diagonal (fun j => -(Complex.I * (θ j : ℂ))) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [X, Matrix.star_apply]
        · simp [X, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
      rw [hst, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
      have hθ0 : θ 0 = Real.pi := rfl
      have hθ1 : θ 1 = -Real.pi := rfl
      have hθ2 : θ 2 = 0 := rfl
      rw [hθ0, hθ1, hθ2]
      simp only [Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hrhs_nn : 0 ≤ Real.sqrt 2 * Real.pi := mul_nonneg (Real.sqrt_nonneg 2) Real.pi_pos.le
    nlinarith [norm_nonneg X, hrhs_nn]
  have hX_eq : X = (1 : Matrix.unitaryGroup (Fin 3) ℂ).1 * X * star (1 : Matrix.unitaryGroup (Fin 3) ℂ).1 := by
    simp
  have hdet : (su3DExpMat X hX).det = 0 := by
    rw [su3DExpMat_det_eq_haarJacobian hX htr hX_eq]
    unfold su3HaarJacobian su3JacFactor
    have h01 : θ 0 - θ 1 = 2 * Real.pi := by simp [θ]; ring
    simp [h01, Real.sin_pi]
  exact ⟨X, hX, hnorm, hdet⟩

/-- **Negative Control #2 (`u(3) \ su(3)` Central Direction Breaks Killing Form & Damping):**
The central skew-Hermitian matrix `Z = i I₃ ∈ u(3) \ su(3)` satisfies `star Z = -Z` and
`‖Z‖_F² = 3`, yet `su3Ad Z Y = 0` for all `Y`, so `∑ a, ‖su3Ad Z (gellMannE a)‖² = 0 ≠ 6 * 3 = 18` —
proving tracelessness (`SU(3)` vs `U(3)`) is structurally essential for the `-6 ‖X‖²` Killing form
and `-(1 / 4) ‖X‖²` Jacobian damping! -/
theorem neg_ctrl_02_u3_central_breaks_killing_and_damping :
    let Z : M3 := Complex.I • (1 : M3)
    star Z = -Z ∧ ‖Z‖ ^ 2 = 3 ∧
    (∑ a : Fin 8, ‖su3Ad Z (gellMannE a)‖ ^ 2) = 0 ∧
    (∑ a : Fin 8, ‖su3Ad Z (gellMannE a)‖ ^ 2) ≠ 6 * ‖Z‖ ^ 2 := by
  intro Z
  have hst : star Z = -Z := by
    dsimp only [Z]; rw [star_smul, star_one]; simp
  have hnorm : ‖Z‖ ^ 2 = 3 := by
    rw [frob_norm_sq_eq_inner, frobInner_eq_trace_re, hst]
    dsimp only [Z]
    rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Complex.I_mul_I, neg_smul, neg_neg, one_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hsum : (∑ a : Fin 8, ‖su3Ad Z (gellMannE a)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have had : su3Ad Z (gellMannE a) = 0 := by
      unfold su3Ad; dsimp only [Z]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
    rw [had, norm_zero]; norm_num
  exact ⟨hst, hnorm, hsum, by rw [hsum, hnorm]; norm_num⟩

/-- **Negative Control #3 (Böttcher–Wenzel Constant `√2` Is Exact/Sharp on `su(3)`):**
The orthonormal Gell-Mann pair `(E₆, E₀)` satisfies `‖[E₆, E₀]‖_F² = 2 * ‖E₆‖_F² * ‖E₀‖_F² = 2`,
proving no strictly smaller constant `< √2` can hold for `su(3)`! -/
theorem neg_ctrl_03_bottcher_wenzel_sqrt2_sharp :
    ‖su3Ad (gellMannE 6) (gellMannE 0)‖ ^ 2 =
      2 * ‖gellMannE 6‖ ^ 2 * ‖gellMannE 0‖ ^ 2 ∧
    ‖su3Ad (gellMannE 6) (gellMannE 0)‖ ^ 2 = 2 := by
  have hn6 : ‖gellMannE 6‖ ^ 2 = 1 := by
    rw [frob_norm_sq_eq_inner, frobInner_gellMannE]; simp
  have hn0 : ‖gellMannE 0‖ ^ 2 = 1 := by
    rw [frob_norm_sq_eq_inner, frobInner_gellMannE]; simp
  have hbr : su3Ad (gellMannE 6) (gellMannE 0) = Real.sqrt 2 • gellMannE 1 := by
    have hsq2_c : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ext i j
    rw [gellMannE_6_def, gellMannE_0_def, gellMannE_1_def]
    simp only [su3Ad, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;>
      (ring_nf; rw [inv_pow, hsq2_c]; ring)
  have hn1 : ‖gellMannE 1‖ ^ 2 = 1 := by
    rw [frob_norm_sq_eq_inner, frobInner_gellMannE]; simp
  have hsq : ‖su3Ad (gellMannE 6) (gellMannE 0)‖ ^ 2 = 2 := by
    rw [hbr, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt (by norm_num), hn1, mul_one]
  exact ⟨by rw [hsq, hn6, hn0]; ring, hsq⟩

/-- **Negative Control #4 (Wrong-Sign `+(1 / 4) ‖X‖²` Jacobian Exceeds `1` & Violates `det ≤ 1`):**
Flipping the sign of the quadratic Haar-Jacobian exponent from `-(1 / 4) ‖X‖²` to `+(1 / 4) ‖X‖²`
strictly exceeds `1` (and hence strictly exceeds `(su3DExpMat X hX).det`) for EVERY nonzero
`X ∈ su3LieAlgebra`! -/
theorem neg_ctrl_04_wrong_sign_jacobian_exceeds_one {X : M3} (hX : X ∈ su3LieAlgebra)
    (hX_ne : X ≠ 0) :
    (su3DExpMat X hX).det ≤ 1 ∧ 1 < Real.exp ((1 / 4 : ℝ) * ‖X‖ ^ 2) := by
  have hpos : 0 < (1 / 4 : ℝ) * ‖X‖ ^ 2 := by
    have hnpos : 0 < ‖X‖ := norm_pos_iff.mpr hX_ne
    positivity
  exact ⟨(su3DExpMat_det_two_sided_bounds hX).1.2, Real.one_lt_exp_iff.mpr hpos⟩

/-- **Negative Control #5 (Unfactored Monolithic `17 M⁴`-Link Jacobian Diverges with Volume `M`):**
Without per-block `17`-link factorization, the monolithic global quartic Jacobian ratio
`exp((51 / 176) * (M : ℝ)⁴ * r⁴)` exceeds ANY finite ceiling `C` for sufficiently large `M` at any
fixed `r > 0` — proving per-block factorization (Theorem 3C) is structurally mandatory for
volume-uniform Balaban RG! -/
theorem neg_ctrl_05_monolithic_jacobian_diverges_with_volume {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ M : ℕ+, C < Real.exp ((51 / 176 : ℝ) * (M.val : ℝ) ^ 4 * r ^ 4) := by
  have hc_pos : 0 < (51 / 176 : ℝ) * r ^ 4 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C / ((51 / 176 : ℝ) * r ^ 4)))
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
  refine ⟨⟨N, hN_pos⟩, ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hN_le4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
    have h2 : (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    nlinarith
  have hC_lt : C < (51 / 176 : ℝ) * (N : ℝ) * r ^ 4 := by
    have h2 : C / ((51 / 176 : ℝ) * r ^ 4) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have h3 := (div_lt_iff₀ hc_pos).mp h2
    linarith
  have hlin : (51 / 176 : ℝ) * (N : ℝ) * r ^ 4 ≤ (51 / 176 : ℝ) * (N : ℝ) ^ 4 * r ^ 4 := by
    have : (N : ℝ) * ((51 / 176 : ℝ) * r ^ 4) ≤ (N : ℝ) ^ 4 * ((51 / 176 : ℝ) * r ^ 4) :=
      mul_le_mul_of_nonneg_right hN_le4 hc_pos.le
    linarith
  have hexp := Real.add_one_le_exp ((51 / 176 : ℝ) * (N : ℝ) ^ 4 * r ^ 4)
  change C < Real.exp ((51 / 176 : ℝ) * (N : ℝ) ^ 4 * r ^ 4)
  linarith

/-- **Negative Control #6 (Critical Cutoff `r(β) = c β^{-1/2}` Fails Weak-Coupling Tail Decay):**
At the critical Gaussian scaling `r(β) = c / √β`, the coupled Gaussian tail exponent
`(β / 384) * r(β)² = c² / 384` is identically CONSTANT for ALL `β > 0` (never diverging to `+∞`),
so the small-field Gaussian tail probability NEVER vanishes as `β → ∞`! -/
theorem neg_ctrl_06_critical_cutoff_fails_tail_decay {c β : ℝ} (hβ : 0 < β) :
    (β / 384 : ℝ) * (c / Real.sqrt β) ^ 2 = c ^ 2 / 384 := by
  rw [div_pow, Real.sq_sqrt hβ.le]
  field_simp [hβ.ne']

end

end YangMills.SU3BalabanHaarJac

-- Axiom-cleanliness verification (strictly standard Lean 4 core axioms; zero sorry / native_decide).
#print axioms YangMills.SU3BalabanHaarJac.su3_gellMannE_expansion
#print axioms YangMills.SU3BalabanHaarJac.su3Ad_killing_form
#print axioms YangMills.SU3BalabanHaarJac.su3LieAlgebra_unitary_diag
#print axioms YangMills.SU3BalabanHaarJac.su3_bottcher_wenzel
#print axioms YangMills.SU3BalabanHaarJac.su3DExpMat_det_eq_haarJacobian
#print axioms YangMills.SU3BalabanHaarJac.su3DExpMat_det_two_sided_bounds
#print axioms YangMills.SU3BalabanHaarJac.dampedHessianOp_saddle_point_and_mgf
#print axioms YangMills.SU3BalabanHaarJac.dampedHessianOp_combes_thomas_exp_decay
#print axioms YangMills.SU3BalabanHaarJac.su3_block17_haar_jacobian_factorization
#print axioms YangMills.SU3BalabanHaarJac.dampedGaussian_coord_chernoff_tail
#print axioms YangMills.SU3BalabanHaarJac.su3DampedGaussian_block_tail_uniform
#print axioms YangMills.SU3BalabanHaarJac.su3_haar_jacobian_small_field_master
#print axioms YangMills.SU3BalabanHaarJac.neg_ctrl_01_conjugate_locus_jacobian_vanishes
#print axioms YangMills.SU3BalabanHaarJac.neg_ctrl_02_u3_central_breaks_killing_and_damping
#print axioms YangMills.SU3BalabanHaarJac.neg_ctrl_03_bottcher_wenzel_sqrt2_sharp
#print axioms YangMills.SU3BalabanHaarJac.neg_ctrl_04_wrong_sign_jacobian_exceeds_one
#print axioms YangMills.SU3BalabanHaarJac.neg_ctrl_05_monolithic_jacobian_diverges_with_volume
#print axioms YangMills.SU3BalabanHaarJac.neg_ctrl_06_critical_cutoff_fails_tail_decay
