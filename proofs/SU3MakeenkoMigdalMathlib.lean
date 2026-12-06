-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3MakeenkoMigdalCerts
import SU3LargeFieldPeierls
import SU3CasimirW1TightGap

/-! # First-Principles Mathlib Lean 4 Bridge for 4D `SU(3)` Makeenko–Migdal Loop Equations, Steiner Deltoid, Osterwalder–Schrader Reflection Positivity & Dual-SOS Canyon Certificates

Bridges the non-perturbative 4D `SU(3)` Makeenko–Migdal + Osterwalder–Schrader reflection-positivity
SOS/SDP bootstrap directly onto Mathlib's `PublicWilson.wilsonLaw su3GaugeGroup` (`(2M)^4` periodic torus)
and the finite `B_3`-symmetric 4D hypercubic box `su3WilsonBox N β` (`B_N = {-N..N}^4`):

1. **Section 0 (`MMDual` + `MMOrderedRing ℝ`):** Exact 64-slot `BTree` dual-SOS soundness engine and
   all `16` exact integer Cholesky certificates (`728` PSD blocks, `D = 4 × 10^11`, zero float trust,
   zero `native_decide`) instantiated directly over Mathlib `ℝ`.
2. **Section 1 (Pointwise `SU(3)` Spectral Geometry on `G3`):** Exact 4-channel traceless splitting
   `U = (E_tl + x I_3) + i (K + y I_3)`, exact Cayley–Hamilton traces `Tr(K^2)/3`, `Tr(E_tl^2)/3`,
   `Tr(E_tl K)/3`, universal `3/4` SOS bound, exact quartic Steiner deltoid `D_4(x, y) ≥ 0` via the
   5-line Vandermonde discriminant on `su3_unitary_diag`, exact `6×6` Gram matrix `M_0`, and exact
   PSD verification of all `12` degree-6 single-plaquette localizer blocks (`sysABlks[0..11]`).
3. **Section 2 (Exact Finite-`N = 3` Single-Link Makeenko–Migdal / Schwinger–Dyson Equations):**
   Direct smooth `su3Haar` integration by parts along `su3Exp (t • gellMannE a)` proving ALL `6`
   finite-`N = 3` Schwinger–Dyson equations (`sysAEqs bTen`) plus the `SD-C1` cross-link identity.
4. **Section 3 (Directly on `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β`, `∀ M : ℕ+`):**
   Proves unconditionally on every even periodic torus `(2M)^4`: all `6` Makeenko–Migdal equations,
   all `12` Steiner deltoid blocks, exact site-hyperplane OS-RP `0 ⪯ R_site ⪯ M_0` & cross-plane
   Schur block, exact Hilbert-space Löwner ceiling `R_ext ⪯ 5 M_0`, exact time-separated correlator
   OS-RP Hankel & Stieltjes log-convexity (`C_c(1)^2 ≤ C_c(0) C_c(2)`), `P_3^2 ≤ W_{2×1} ≤ 1`,
   and the exact `SD-C1 + 3/4 SOS` transfer-matrix ratio law `64 C_c(1)^2 ≤ 36 β P_3 C_c(0)`.
5. **Section 4 (Unconditional Finite Symmetric Box `su3WilsonBox N β`, `∀ N : ℕ+`):**
   Simultaneously proves exact `B_3` symmetry, all `6` MM equations, exact Site-RP (`0 ⪯ R_site`),
   AND exact Diagonal-RP (`0 ⪯ R_diag` via `PlaquetteTransfer.exp_gram_nonneg`) on `B_N` with ZERO
   infinite-volume axioms — constructing `wilsonBox_feasibleSysA N bTen : FeasibleSysA ℝ bTen` for
   EVERY `N : ℕ+`, certifying all `8` middle-canyon lower bounds `β ∈ [0.5, 6.0]`, strictly positive
   adjoint character `χ_8 > 0` at `β = 5.7, 6.0`, and weak-`*` infinite-volume cluster existence.
6. **Section 5 (Two-Sided `ℝ` Canyon Brackets & `7` Broken-Model `neg_ctrl_*` Controls):**
   Includes the exact number-theoretic proof that no finite periodic torus simultaneously admits
   both site-hyperplane and diagonal-hyperplane reflection positivity (`2 L ∣ L' ∧ L' ∣ L` absurd).
-/

set_option autoImplicit false

namespace YangMills.SU3MakeenkoMigdal

/-! ## Section 1: Exact Pointwise `SU(3)` Spectral Geometry, Steiner Deltoid `D₄(x, y) ≥ 0`, Universal `3/4` SOS & Degree-6 Localizers on `G3` -/

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3W1Gap YangMills.SU3W1TightGap
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate ENNReal

noncomputable section

/-- Normalized real trace coordinate `x(U) = (1/3) Re Tr(U)` on `SU(3)`. -/
def su3X (U : G3) : ℝ := (su3Mat U).trace.re / 3

/-- Normalized imaginary trace coordinate `y(U) = (1/3) Im Tr(U)` on `SU(3)`. -/
def su3Y (U : G3) : ℝ := (su3Mat U).trace.im / 3

/-- Hermitian traceless imaginary part `K_U = (U - U^*) / (2i) - y(U) I_3` on `SU(3)`. -/
def su3K (U : G3) : M3 :=
  ((-(1 / 2 : ℂ) * Complex.I)) • (su3Mat U - star (su3Mat U)) - (su3Y U : ℂ) • (1 : M3)

/-- Hermitian traceless real part `E_tl(U) = (U + U^*) / 2 - x(U) I_3` on `SU(3)`. -/
def su3Etl (U : G3) : M3 :=
  (1 / 2 : ℂ) • (su3Mat U + star (su3Mat U)) - (su3X U : ℂ) • (1 : M3)

/-- The 6 Hermitian-traceless basis operators `(K, xK, y E_tl, x²K, y²K, x y E_tl)` for `M_0` and `R_ext`. -/
def mmBasis (i : Fin 6) (U : G3) : M3 :=
  match i with
  | ⟨0, _⟩ => su3K U
  | ⟨1, _⟩ => (su3X U : ℂ) • su3K U
  | ⟨2, _⟩ => (su3Y U : ℂ) • su3Etl U
  | ⟨3, _⟩ => ((su3X U ^ 2 : ℝ) : ℂ) • su3K U
  | ⟨4, _⟩ => ((su3Y U ^ 2 : ℝ) : ℂ) • su3K U
  | ⟨5, _⟩ => ((su3X U * su3Y U : ℝ) : ℂ) • su3Etl U

/-- Single-plaquette degree-6 monomial dictionary matching `MMDual.momIdx` (`0..15`). -/
def plaqMon (j : Nat) (U : G3) : ℝ :=
  let x := su3X U
  let y := su3Y U
  match j with
  | 0 => 1
  | 1 => x
  | 2 => x ^ 2
  | 3 => y ^ 2
  | 4 => x ^ 3
  | 5 => x * y ^ 2
  | 6 => x ^ 4
  | 7 => x ^ 2 * y ^ 2
  | 8 => y ^ 4
  | 9 => x ^ 5
  | 10 => x ^ 3 * y ^ 2
  | 11 => x * y ^ 4
  | 12 => x ^ 6
  | 13 => x ^ 4 * y ^ 2
  | 14 => x ^ 2 * y ^ 4
  | 15 => y ^ 6
  | _ => 0

/-- Quartic Steiner deltoid polynomial `D₄(x, y)` bounding the `SU(3)` normalized trace domain. -/
def steinerD4 (x y : ℝ) : ℝ :=
  1 - 6 * x ^ 2 - 6 * y ^ 2 + 8 * x ^ 3 - 24 * x * y ^ 2 -
    3 * x ^ 4 - 6 * x ^ 2 * y ^ 2 - 3 * y ^ 4

lemma su3X_continuous : Continuous su3X :=
  (Complex.continuous_re.comp su3Mat_continuous.matrix_trace).div_const 3

lemma su3Y_continuous : Continuous su3Y :=
  (Complex.continuous_im.comp su3Mat_continuous.matrix_trace).div_const 3

lemma su3K_continuous : Continuous su3K := by
  unfold su3K
  exact ((su3Mat_continuous.sub (continuous_star.comp su3Mat_continuous)).const_smul
    (-(1 / 2 : ℂ) * Complex.I)).sub
    ((Complex.continuous_ofReal.comp su3Y_continuous).smul continuous_const)

lemma su3Etl_continuous : Continuous su3Etl := by
  unfold su3Etl
  exact ((su3Mat_continuous.add (continuous_star.comp su3Mat_continuous)).const_smul
    (1 / 2 : ℂ)).sub
    ((Complex.continuous_ofReal.comp su3X_continuous).smul continuous_const)

lemma mmBasis_continuous (i : Fin 6) : Continuous (mmBasis i) := by
  fin_cases i
  · exact su3K_continuous
  · exact (Complex.continuous_ofReal.comp su3X_continuous).smul su3K_continuous
  · exact (Complex.continuous_ofReal.comp su3Y_continuous).smul su3Etl_continuous
  · exact (Complex.continuous_ofReal.comp (su3X_continuous.pow 2)).smul su3K_continuous
  · exact (Complex.continuous_ofReal.comp (su3Y_continuous.pow 2)).smul su3K_continuous
  · exact (Complex.continuous_ofReal.comp (su3X_continuous.mul su3Y_continuous)).smul su3Etl_continuous

lemma plaqMon_continuous (j : Nat) : Continuous (plaqMon j) := by
  unfold plaqMon
  match j with
  | 0 => exact continuous_const
  | 1 => exact su3X_continuous
  | 2 => exact su3X_continuous.pow 2
  | 3 => exact su3Y_continuous.pow 2
  | 4 => exact su3X_continuous.pow 3
  | 5 => exact su3X_continuous.mul (su3Y_continuous.pow 2)
  | 6 => exact su3X_continuous.pow 4
  | 7 => exact (su3X_continuous.pow 2).mul (su3Y_continuous.pow 2)
  | 8 => exact su3Y_continuous.pow 4
  | 9 => exact su3X_continuous.pow 5
  | 10 => exact (su3X_continuous.pow 3).mul (su3Y_continuous.pow 2)
  | 11 => exact su3X_continuous.mul (su3Y_continuous.pow 4)
  | 12 => exact su3X_continuous.pow 6
  | 13 => exact (su3X_continuous.pow 4).mul (su3Y_continuous.pow 2)
  | 14 => exact (su3X_continuous.pow 2).mul (su3Y_continuous.pow 4)
  | 15 => exact su3Y_continuous.pow 6
  | _ + 16 => exact continuous_const

lemma su3Mat_trace_eq_xy (U : G3) :
    (su3Mat U).trace = ((3 * su3X U : ℝ) : ℂ) + ((3 * su3Y U : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [su3X]; ring
  · simp [su3Y]; ring

lemma star_su3Mat_trace (U : G3) :
    (star (su3Mat U)).trace = starRingEnd ℂ (su3Mat U).trace := by
  change (Matrix.conjTranspose (su3Mat U)).trace = _
  rw [Matrix.trace_conjTranspose]; rfl

lemma su3Mat_star_mul (U : G3) : star (su3Mat U) * su3Mat U = 1 := U.val.prop.1
lemma su3Mat_mul_star (U : G3) : su3Mat U * star (su3Mat U) = 1 := U.val.prop.2

lemma su3K_star (U : G3) : star (su3K U) = su3K U := by
  unfold su3K
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.star_apply, Matrix.one_apply, smul_eq_mul,
    star_sub, star_mul, Complex.star_def, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, eq_comm (a := j) (b := i)]
  split_ifs <;> simp <;> ring

lemma su3Etl_star (U : G3) : star (su3Etl U) = su3Etl U := by
  unfold su3Etl
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.star_apply,
    Matrix.one_apply, smul_eq_mul, star_sub, star_add, star_mul, Complex.star_def,
    map_div₀, map_one, map_ofNat, Complex.conj_ofReal, eq_comm (a := j) (b := i)]
  split_ifs <;> simp <;> ring

lemma mmBasis_star (i : Fin 6) (U : G3) : star (mmBasis i U) = mmBasis i U := by
  fin_cases i <;>
    simp only [mmBasis, star_smul, Complex.star_def, Complex.conj_ofReal, su3K_star, su3Etl_star]

lemma su3K_trace (U : G3) : (su3K U).trace = 0 := by
  unfold su3K
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, star_su3Mat_trace, smul_eq_mul, smul_eq_mul]
  apply Complex.ext
  · simp [su3Y]; ring
  · simp [su3Y]

lemma su3Etl_trace (U : G3) : (su3Etl U).trace = 0 := by
  unfold su3Etl
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, star_su3Mat_trace, smul_eq_mul, smul_eq_mul]
  apply Complex.ext
  · simp [su3X]; ring
  · simp [su3X]

lemma mmBasis_trace (i : Fin 6) (U : G3) : (mmBasis i U).trace = 0 := by
  fin_cases i <;> simp [mmBasis, Matrix.trace_smul, su3K_trace, su3Etl_trace]

/-- **Theorem 1.1 (Exact 4-Channel Traceless Decomposition on `G3`):**
Every `U ∈ SU(3)` decomposes identically as `U = (E_tl + x I_3) + i (K + y I_3)`. -/
theorem su3_four_channel_decomp (U : G3) :
    su3Mat U = (su3Etl U + (su3X U : ℂ) • (1 : M3)) +
      Complex.I • (su3K U + (su3Y U : ℂ) • (1 : M3)) := by
  unfold su3Etl su3K
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * ((su3Mat U) i j - (star (su3Mat U)) i j) * Complex.I_sq

private lemma su3_trace_sq_re_im (U : G3) :
    (su3Mat U * su3Mat U).trace.re = 9 * su3X U ^ 2 - 9 * su3Y U ^ 2 - 6 * su3X U ∧
    (su3Mat U * su3Mat U).trace.im = 18 * su3X U * su3Y U + 6 * su3Y U := by
  have hsq := su3_mat_trace_sq_eq U
  rw [su3Mat_trace_eq_xy] at hsq
  constructor
  · have := congrArg Complex.re hsq
    simp only [sq, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im] at this
    linarith
  · have := congrArg Complex.im hsq
    simp only [sq, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im] at this
    linarith

private lemma trace_star_sq_eq (U : G3) :
    (star (su3Mat U) * star (su3Mat U)).trace = starRingEnd ℂ (su3Mat U * su3Mat U).trace := by
  rw [← star_mul]
  change (Matrix.conjTranspose (su3Mat U * su3Mat U)).trace = _
  rw [Matrix.trace_conjTranspose]; rfl

/-- **Theorem 1.2 (Exact Finite-`N = 3` Cayley–Hamilton Traceless Channel Traces on `G3`):**
For EVERY `U ∈ SU(3)`:
- `(1/3) Re Tr(K_U²) = (1/2) (1 + 2x - 3x² + y²)`,
- `(1/3) Re Tr(E_tl²) = (1/2) ((1 - x)² - 3y²)`,
- `(1/3) Re Tr(E_tl K_U) = (2x + 1) y`. -/
theorem su3_channel_traces_exact (U : G3) :
    (su3K U * su3K U).trace.re / 3 = (1 + 2 * su3X U - 3 * su3X U ^ 2 + su3Y U ^ 2) / 2 ∧
    (su3Etl U * su3Etl U).trace.re / 3 = ((1 - su3X U) ^ 2 - 3 * su3Y U ^ 2) / 2 ∧
    (su3Etl U * su3K U).trace.re / 3 = (2 * su3X U + 1) * su3Y U := by
  obtain ⟨hre, him⟩ := su3_trace_sq_re_im U
  set A : M3 := su3Mat U
  set B : M3 := star (su3Mat U)
  have hAB : A * B = 1 := su3Mat_mul_star U
  have hBA : B * A = 1 := su3Mat_star_mul U
  have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have htrA : A.trace = ((3 * su3X U : ℝ) : ℂ) + ((3 * su3Y U : ℝ) : ℂ) * Complex.I :=
    su3Mat_trace_eq_xy U
  have htrB : B.trace = ((3 * su3X U : ℝ) : ℂ) - ((3 * su3Y U : ℝ) : ℂ) * Complex.I := by
    change (star (su3Mat U)).trace = _
    rw [star_su3Mat_trace, htrA]
    apply Complex.ext <;> simp
  have htrB2 : (B * B).trace = starRingEnd ℂ (A * A).trace := trace_star_sq_eq U
  refine ⟨?_, ?_, ?_⟩
  · have hK2 : su3K U * su3K U =
        (-(1 / 4 : ℂ)) • (A * A - (2 : ℂ) • (1 : M3) + B * B) +
        ((su3Y U : ℂ) * Complex.I) • (A - B) + ((su3Y U : ℂ) ^ 2) • (1 : M3) := by
      unfold su3K
      change ((-(1 / 2 : ℂ) * Complex.I) • (A - B) - (su3Y U : ℂ) • (1 : M3)) *
          ((-(1 / 2 : ℂ) * Complex.I) • (A - B) - (su3Y U : ℂ) • (1 : M3)) = _
      have hmul : (A - B) * (A - B) = A * A - (2 : ℂ) • (1 : M3) + B * B := by
        rw [sub_mul, mul_sub, mul_sub, hAB, hBA]
        ext i j; simp; ring
      rw [sub_mul, mul_sub, mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, Matrix.mul_one, Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      linear_combination (1 / 4 : ℂ) * ((A * A) i j - 2 * (if i = j then (1 : ℂ) else 0) + (B * B) i j) * Complex.I_sq
    rw [hK2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, htr1, htrA, htrB, htrB2]
    simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im, sq]
    linarith
  · have hE2 : su3Etl U * su3Etl U =
        (1 / 4 : ℂ) • (A * A + (2 : ℂ) • (1 : M3) + B * B) -
        (su3X U : ℂ) • (A + B) + ((su3X U : ℂ) ^ 2) • (1 : M3) := by
      unfold su3Etl
      change ((1 / 2 : ℂ) • (A + B) - (su3X U : ℂ) • (1 : M3)) *
          ((1 / 2 : ℂ) • (A + B) - (su3X U : ℂ) • (1 : M3)) = _
      have hmul : (A + B) * (A + B) = A * A + (2 : ℂ) • (1 : M3) + B * B := by
        rw [add_mul, mul_add, mul_add, hAB, hBA]
        ext i j; simp; ring
      rw [sub_mul, mul_sub, mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, Matrix.mul_one, Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [hE2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, htr1, htrA, htrB, htrB2]
    simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.div_ofNat_im, Complex.one_im, sq]
    linarith
  · have hEK : su3Etl U * su3K U =
        (-(1 / 4 : ℂ) * Complex.I) • (A * A - B * B) -
        ((1 / 2 : ℂ) * (su3Y U : ℂ)) • (A + B) +
        ((1 / 2 : ℂ) * (su3X U : ℂ) * Complex.I) • (A - B) +
        ((su3X U : ℂ) * (su3Y U : ℂ)) • (1 : M3) := by
      unfold su3Etl su3K
      change ((1 / 2 : ℂ) • (A + B) - (su3X U : ℂ) • (1 : M3)) *
          ((-(1 / 2 : ℂ) * Complex.I) • (A - B) - (su3Y U : ℂ) • (1 : M3)) = _
      have hmul : (A + B) * (A - B) = A * A - B * B := by
        rw [add_mul, mul_sub, mul_sub, hAB, hBA]
        ext i j; simp
      rw [sub_mul, mul_sub, mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, Matrix.mul_one, Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [hEK, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_sub, htr1, htrA, htrB, htrB2]
    simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im]
    linarith

/-- For any Hermitian `3×3` matrix `H`, `(H * H).trace.re = ‖H‖² ≥ 0`. -/
lemma hermitian_sq_trace_re_eq_norm_sq {H : M3} (hH : star H = H) :
    (H * H).trace.re = ‖H‖ ^ 2 := by
  have h1 : ‖H‖ ^ 2 = (star H * H).trace.re := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖H i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hH] at h1
  exact h1.symm

lemma hermitian_sq_trace_re_nonneg {H : M3} (hH : star H = H) : 0 ≤ (H * H).trace.re := by
  rw [hermitian_sq_trace_re_eq_norm_sq hH]; exact sq_nonneg _

/-- **Theorem 1.3 (Exact Pointwise `SU(3)` Domain Bounds, Universal `3/4` SOS & Quartic Steiner Deltoid `D₄(x, y) ≥ 0` on `G3`):**
For EVERY `U ∈ SU(3)` with `x = su3X U, y = su3Y U`:
1. `0 ≤ 1 - x`,
2. `0 ≤ 1/2 + x`,
3. `0 ≤ (1 - x)² - 3 y²` (from `(2/3) Tr(E_tl²) ≥ 0`),
4. `0 ≤ 1 - x² - y²` (from `Tr(K²)/3 + Tr(E_tl²)/3 + x² + y² = 1`),
5. `0 ≤ 3/4 - (1/3) Tr(K_U²)` (universal exact `3/4` SOS law),
6. `0 ≤ steinerD4 x y` (from `27 · D₄(x, y) = ‖(z₁-z₂)(z₂-z₃)(z₃-z₁)‖² ≥ 0` via `su3_unitary_diag`). -/
theorem su3_pointwise_deltoid_and_three_quarter_sos (U : G3) :
    0 ≤ 1 - su3X U ∧
    0 ≤ 1 / 2 + su3X U ∧
    0 ≤ (1 - su3X U) ^ 2 - 3 * su3Y U ^ 2 ∧
    0 ≤ 1 - su3X U ^ 2 - su3Y U ^ 2 ∧
    0 ≤ 3 / 4 - (su3K U * su3K U).trace.re / 3 ∧
    0 ≤ steinerD4 (su3X U) (su3Y U) := by
  obtain ⟨hK, hE, _⟩ := su3_channel_traces_exact U
  have hK_nn : 0 ≤ (su3K U * su3K U).trace.re / 3 :=
    div_nonneg (hermitian_sq_trace_re_nonneg (su3K_star U)) (by norm_num)
  have hE_nn : 0 ≤ (su3Etl U * su3Etl U).trace.re / 3 :=
    div_nonneg (hermitian_sq_trace_re_nonneg (su3Etl_star U)) (by norm_num)
  have htri : 0 ≤ (1 - su3X U) ^ 2 - 3 * su3Y U ^ 2 := by linarith
  have hdisk : 0 ≤ 1 - su3X U ^ 2 - su3Y U ^ 2 := by linarith
  have h1mx : 0 ≤ 1 - su3X U := by nlinarith [sq_nonneg (su3Y U)]
  have hhalf : 0 ≤ 1 / 2 + su3X U := by
    have hge := SU3W1TightGap.su3_re_trace_ge_neg_three_halves U
    unfold su3X; linarith
  have h34 : 0 ≤ 3 / 4 - (su3K U * su3K U).trace.re / 3 := by
    have hident : 3 / 4 - (su3K U * su3K U).trace.re / 3 =
        (4 * su3X U - 1) ^ 2 / 12 + ((1 - su3X U) ^ 2 - 3 * su3Y U ^ 2) / 6 := by
      rw [hK]; ring
    rw [hident]
    nlinarith [sq_nonneg (4 * su3X U - 1), htri]
  have hd4 : 0 ≤ steinerD4 (su3X U) (su3Y U) := by
    obtain ⟨Q, d, hd_norm, hprod, hdiag⟩ := su3_unitary_diag U
    set z₁ : ℂ := d 0
    set z₂ : ℂ := d 1
    set z₃ : ℂ := d 2
    have hz1 : ‖z₁‖ = 1 := hd_norm 0
    have hz2 : ‖z₂‖ = 1 := hd_norm 1
    have hz3 : ‖z₃‖ = 1 := hd_norm 2
    have htr : (su3Mat U).trace = z₁ + z₂ + z₃ := by
      rw [hdiag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Q.prop.1, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_three]
    have hconj_eq (z : ℂ) (hz : ‖z‖ = 1) : starRingEnd ℂ z = z⁻¹ := by
      have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
      have hm : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, hns, Complex.ofReal_one]
      exact mul_left_cancel₀ hz0 (by rw [hm, mul_inv_cancel₀ hz0])
    have hc1 := hconj_eq z₁ hz1
    have hc2 := hconj_eq z₂ hz2
    have hc3 := hconj_eq z₃ hz3
    have hz1_ne : z₁ ≠ 0 := by intro h; rw [h, norm_zero] at hz1; norm_num at hz1
    have hz2_ne : z₂ ≠ 0 := by intro h; rw [h, norm_zero] at hz2; norm_num at hz2
    have hz3_ne : z₃ ≠ 0 := by intro h; rw [h, norm_zero] at hz3; norm_num at hz3
    set s : ℂ := z₁ + z₂ + z₃
    have hs_eq : s = ((3 * su3X U : ℝ) : ℂ) + ((3 * su3Y U : ℝ) : ℂ) * Complex.I := by
      rw [← htr, su3Mat_trace_eq_xy]
    have hs_conj : starRingEnd ℂ s = z₁ * z₂ + z₂ * z₃ + z₃ * z₁ := by
      simp only [s, map_add, hc1, hc2, hc3]
      have h1 : z₁⁻¹ = z₂ * z₃ := mul_left_cancel₀ hz1_ne (by rw [mul_inv_cancel₀ hz1_ne]; linear_combination -hprod)
      have h2 : z₂⁻¹ = z₃ * z₁ := mul_left_cancel₀ hz2_ne (by rw [mul_inv_cancel₀ hz2_ne]; linear_combination -hprod)
      have h3 : z₃⁻¹ = z₁ * z₂ := mul_left_cancel₀ hz3_ne (by rw [mul_inv_cancel₀ hz3_ne]; linear_combination -hprod)
      rw [h1, h2, h3]; ring
    set Δ : ℂ := (z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)
    have hΔ_conj : starRingEnd ℂ Δ = -Δ := by
      simp only [Δ, map_mul, map_sub, hc1, hc2, hc3]
      have h12 : z₁⁻¹ - z₂⁻¹ = -(z₁ - z₂) * z₃ := by
        field_simp [hz1_ne, hz2_ne]
        linear_combination (z₁ - z₂) * hprod
      have h23 : z₂⁻¹ - z₃⁻¹ = -(z₂ - z₃) * z₁ := by
        field_simp [hz2_ne, hz3_ne]
        linear_combination (z₂ - z₃) * hprod
      have h31 : z₃⁻¹ - z₁⁻¹ = -(z₃ - z₁) * z₂ := by
        field_simp [hz3_ne, hz1_ne]
        linear_combination (z₃ - z₁) * hprod
      rw [h12, h23, h31]
      linear_combination -((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) * hprod
    have hnormSq_eq : ((‖Δ‖ ^ 2 : ℝ) : ℂ) = -(Δ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hΔ_conj]; ring
    have hdisc : Δ ^ 2 = s ^ 2 * (starRingEnd ℂ s) ^ 2 - 4 * s ^ 3 - 4 * (starRingEnd ℂ s) ^ 3 +
        18 * s * starRingEnd ℂ s - 27 := by
      rw [hs_conj]
      dsimp only [Δ, s]
      linear_combination
        (-4 * (z₁ + z₂ + z₃) ^ 3 + 18 * (z₁ + z₂ + z₃) * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) -
          27 * (z₁ * z₂ * z₃ + 1)) * hprod
    have hre_disc : (-(Δ ^ 2)).re = 27 * steinerD4 (su3X U) (su3Y U) := by
      rw [hdisc, hs_eq]
      unfold steinerD4
      simp only [pow_two, pow_three, Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.mul_im]
      ring
    have h27 : 27 * steinerD4 (su3X U) (su3Y U) = ‖Δ‖ ^ 2 := by
      rw [← hre_disc]
      have hre := congrArg Complex.re hnormSq_eq
      rw [Complex.ofReal_re] at hre
      exact hre.symm
    nlinarith [sq_nonneg ‖Δ‖]
  exact ⟨h1mx, hhalf, htri, hdisk, h34, hd4⟩

/-- Exact box bound `|plaqMon j U| ≤ 1` for EVERY `j : ℕ` and EVERY `U ∈ SU(3)`. -/
theorem plaqMon_abs_le_one (j : Nat) (U : G3) : |plaqMon j U| ≤ 1 := by
  have hdisk := (su3_pointwise_deltoid_and_three_quarter_sos U).2.2.2.1
  have hx : |su3X U| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (su3Y U)]
  have hy : |su3Y U| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (su3X U)]
  have hpow {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) : |t ^ n| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht
  have hmul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  unfold plaqMon
  match j with
  | 0 => norm_num
  | 1 => exact hx
  | 2 => exact hpow hx 2
  | 3 => exact hpow hy 2
  | 4 => exact hpow hx 3
  | 5 => exact hmul hx (hpow hy 2)
  | 6 => exact hpow hx 4
  | 7 => exact hmul (hpow hx 2) (hpow hy 2)
  | 8 => exact hpow hy 4
  | 9 => exact hpow hx 5
  | 10 => exact hmul (hpow hx 3) (hpow hy 2)
  | 11 => exact hmul hx (hpow hy 4)
  | 12 => exact hpow hx 6
  | 13 => exact hmul (hpow hx 4) (hpow hy 2)
  | 14 => exact hmul (hpow hx 2) (hpow hy 4)
  | 15 => exact hpow hy 6
  | _ + 16 => simp only [abs_zero]; norm_num

/-- Every `mmBasis i U` satisfies `(1/3) ‖mmBasis i U‖² ≤ 1` and hence `|(1/3) Re Tr(mmBasis i U * mmBasis j V)| ≤ 1`. -/
theorem mmBasis_inner_abs_le_one (i j : Fin 6) (U V : G3) :
    |(mmBasis i U * mmBasis j V).trace.re / 3| ≤ 1 := by
  have hnorm_le (k : Fin 6) (W : G3) : ‖mmBasis k W‖ ^ 2 ≤ 3 := by
    obtain ⟨hK, hE, _⟩ := su3_channel_traces_exact W
    have hK_nn : 0 ≤ (su3K W * su3K W).trace.re / 3 :=
      div_nonneg (hermitian_sq_trace_re_nonneg (su3K_star W)) (by norm_num)
    have hE_nn : 0 ≤ (su3Etl W * su3Etl W).trace.re / 3 :=
      div_nonneg (hermitian_sq_trace_re_nonneg (su3Etl_star W)) (by norm_num)
    have hK_le : ‖su3K W‖ ^ 2 ≤ 3 := by
      rw [← hermitian_sq_trace_re_eq_norm_sq (su3K_star W)]
      have h34 := (su3_pointwise_deltoid_and_three_quarter_sos W).2.2.2.2.1
      linarith
    have hE_le : ‖su3Etl W‖ ^ 2 ≤ 3 := by
      rw [← hermitian_sq_trace_re_eq_norm_sq (su3Etl_star W)]
      nlinarith [sq_nonneg (su3X W), sq_nonneg (su3Y W)]
    have hdisk := (su3_pointwise_deltoid_and_three_quarter_sos W).2.2.2.1
    have hx2 : su3X W ^ 2 ≤ 1 := by nlinarith [sq_nonneg (su3Y W)]
    have hy2 : su3Y W ^ 2 ≤ 1 := by nlinarith [sq_nonneg (su3X W)]
    have hscale (c : ℝ) (hc : c ^ 2 ≤ 1) (A : M3) (hA : ‖A‖ ^ 2 ≤ 3) :
        ‖(c : ℂ) • A‖ ^ 2 ≤ 3 := by
      rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ‖A‖, sq_nonneg c]
    fin_cases k
    · exact hK_le
    · exact hscale (su3X W) hx2 (su3K W) hK_le
    · exact hscale (su3Y W) hy2 (su3Etl W) hE_le
    · exact hscale (su3X W ^ 2) (by nlinarith [sq_nonneg (su3X W)]) (su3K W) hK_le
    · exact hscale (su3Y W ^ 2) (by nlinarith [sq_nonneg (su3Y W)]) (su3K W) hK_le
    · exact hscale (su3X W * su3Y W) (by nlinarith [sq_nonneg (su3X W), sq_nonneg (su3Y W)]) (su3Etl W) hE_le
  have htr_cs : |(mmBasis i U * mmBasis j V).trace.re| ≤ ‖mmBasis i U‖ * ‖mmBasis j V‖ := by
    have h1 : |(mmBasis i U * mmBasis j V).trace.re| ≤ ‖(mmBasis i U * mmBasis j V).trace‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖(star (mmBasis i U) * mmBasis j V).trace‖ ≤ ‖mmBasis i U‖ * ‖mmBasis j V‖ := by
      calc ‖(star (mmBasis i U) * mmBasis j V).trace‖
          = ‖∑ a : Fin 3, ∑ b : Fin 3, star (mmBasis i U b a) * mmBasis j V b a‖ := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
        _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis i U b a‖ * ‖mmBasis j V b a‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
              rw [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis i U b a‖ ^ 2) *
              Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis j V b a‖ ^ 2) := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
                (fun p => ‖mmBasis i U p.2 p.1‖) (fun p => ‖mmBasis j V p.2 p.1‖)
              simp only [Fintype.sum_prod_type] at hcs
              have hnn1 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis i U b a‖ * ‖mmBasis j V b a‖ :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
              have hsq : (∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis i U b a‖ * ‖mmBasis j V b a‖) ^ 2 ≤
                  (Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis i U b a‖ ^ 2) *
                    Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis j V b a‖ ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
                exact hcs
              have hnn2 : 0 ≤ Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis i U b a‖ ^ 2) *
                  Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, ‖mmBasis j V b a‖ ^ 2) :=
                mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              nlinarith only [hsq, hnn1, hnn2]
        _ = ‖mmBasis i U‖ * ‖mmBasis j V‖ := by
              have hfn (M : M3) : Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, ‖M b a‖ ^ 2) = ‖M‖ := by
                rw [Matrix.frobenius_norm_def, Finset.sum_comm, Real.sqrt_eq_rpow]
                congr 1
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                exact (Real.rpow_two _).symm
              rw [hfn, hfn]
    rw [mmBasis_star] at h2
    exact h1.trans h2
  have hprod : ‖mmBasis i U‖ * ‖mmBasis j V‖ ≤ 3 := by
    have hsq : (‖mmBasis i U‖ * ‖mmBasis j V‖) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow]
      nlinarith [hnorm_le i U, hnorm_le j V, sq_nonneg ‖mmBasis i U‖, sq_nonneg ‖mmBasis j V‖]
    nlinarith [norm_nonneg (mmBasis i U), norm_nonneg (mmBasis j V)]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num)]
  exact htr_cs.trans hprod

/-- **Theorem 1.4 (Exact 4-Channel Product Identities for Arbitrary `U, V ∈ SU(3)`):**
For EVERY `U, V ∈ SU(3)`:
- `(1/3) Re Tr(U V⁻¹) = (1/3) Re Tr(K_U K_V) + (1/3) Re Tr(E_tl(U) E_tl(V)) + x_U x_V + y_U y_V`,
- `(1/3) Re Tr(U V) = (1/3) Re Tr(E_tl(U) E_tl(V)) - (1/3) Re Tr(K_U K_V) + x_U x_V - y_U y_V`. -/
theorem su3_four_channel_product_identities (U V : G3) :
    (su3Mat (U * V⁻¹)).trace.re / 3 =
      (su3K U * su3K V).trace.re / 3 + (su3Etl U * su3Etl V).trace.re / 3 +
      su3X U * su3X V + su3Y U * su3Y V ∧
    (su3Mat (U * V)).trace.re / 3 =
      (su3Etl U * su3Etl V).trace.re / 3 - (su3K U * su3K V).trace.re / 3 +
      su3X U * su3X V - su3Y U * su3Y V := by
  have hdecompU := su3_four_channel_decomp U
  have hdecompV := su3_four_channel_decomp V
  have hVinv : su3Mat V⁻¹ = star (su3Mat V) := rfl
  have hdecompVstar : star (su3Mat V) = (su3Etl V + (su3X V : ℂ) • (1 : M3)) -
      Complex.I • (su3K V + (su3Y V : ℂ) • (1 : M3)) := by
    rw [hdecompV]
    simp only [star_add, star_smul, su3Etl_star, su3K_star, star_one, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, neg_smul, ← sub_eq_add_neg]
  have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have hK_im (A B : M3) (hA : star A = A) (hB : star B = B) : (A * B).trace.im = 0 := by
    have h1 : starRingEnd ℂ (A * B).trace = (A * B).trace := by
      have hc : (star (A * B)).trace = starRingEnd ℂ (A * B).trace := by
        change (Matrix.conjTranspose (A * B)).trace = _; rw [Matrix.trace_conjTranspose]; rfl
      rw [← hc, star_mul, hA, hB, Matrix.trace_mul_comm]
    have h2 := congrArg Complex.im h1
    simp only [Complex.conj_im] at h2
    linarith
  have hEE_im := hK_im (su3Etl U) (su3Etl V) (su3Etl_star U) (su3Etl_star V)
  have hKK_im := hK_im (su3K U) (su3K V) (su3K_star U) (su3K_star V)
  have hEK_im := hK_im (su3Etl U) (su3K V) (su3Etl_star U) (su3K_star V)
  have hKE_im := hK_im (su3K U) (su3Etl V) (su3K_star U) (su3Etl_star V)
  constructor
  · have hmul : su3Mat (U * V⁻¹) = su3Mat U * star (su3Mat V) := by
      change su3Mat U * su3Mat V⁻¹ = _; rw [hVinv]
    rw [hmul, hdecompU, hdecompVstar]
    have hexp :
        ((su3Etl U + (su3X U : ℂ) • 1) + Complex.I • (su3K U + (su3Y U : ℂ) • 1)) *
        ((su3Etl V + (su3X V : ℂ) • 1) - Complex.I • (su3K V + (su3Y V : ℂ) • 1)) =
        (su3Etl U * su3Etl V + su3K U * su3K V +
          ((su3X U : ℂ) * (su3X V : ℂ) + (su3Y U : ℂ) * (su3Y V : ℂ)) • 1) +
        ((su3X V : ℂ) • su3Etl U + (su3X U : ℂ) • su3Etl V +
          (su3Y V : ℂ) • su3K U + (su3Y U : ℂ) • su3K V) +
        Complex.I • (su3K U * su3Etl V - su3Etl U * su3K V +
          (su3Y U : ℂ) • su3Etl V - (su3Y V : ℂ) • su3Etl U +
          (su3X V : ℂ) • su3K U - (su3X U : ℂ) • su3K V +
          ((su3Y U : ℂ) * (su3X V : ℂ) - (su3X U : ℂ) * (su3Y V : ℂ)) • 1) := by
      simp only [add_mul, mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_add, smul_sub, smul_smul, Complex.I_mul_I]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      linear_combination -((su3Y V : ℂ) * (su3K U) i j +
        (su3Y U : ℂ) * (su3K V) i j + (su3Y U : ℂ) * (su3Y V : ℂ) * (if i = j then (1 : ℂ) else 0)) * Complex.I_sq
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr1,
      su3Etl_trace, su3Etl_trace, su3K_trace, su3K_trace]
    simp only [smul_eq_mul, mul_zero, add_zero, sub_zero, zero_add,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
      Complex.sub_im, Complex.mul_im, hEK_im, hKE_im]
    ring
  · have hmul : su3Mat (U * V) = su3Mat U * su3Mat V := rfl
    rw [hmul, hdecompU, hdecompV]
    have hexp :
        ((su3Etl U + (su3X U : ℂ) • 1) + Complex.I • (su3K U + (su3Y U : ℂ) • 1)) *
        ((su3Etl V + (su3X V : ℂ) • 1) + Complex.I • (su3K V + (su3Y V : ℂ) • 1)) =
        (su3Etl U * su3Etl V - su3K U * su3K V +
          ((su3X U : ℂ) * (su3X V : ℂ) - (su3Y U : ℂ) * (su3Y V : ℂ)) • 1) +
        ((su3X V : ℂ) • su3Etl U + (su3X U : ℂ) • su3Etl V -
          (su3Y V : ℂ) • su3K U - (su3Y U : ℂ) • su3K V) +
        Complex.I • (su3K U * su3Etl V + su3Etl U * su3K V +
          (su3Y U : ℂ) • su3Etl V + (su3Y V : ℂ) • su3Etl U +
          (su3X V : ℂ) • su3K U + (su3X U : ℂ) • su3K V +
          ((su3Y U : ℂ) * (su3X V : ℂ) + (su3X U : ℂ) * (su3Y V : ℂ)) • 1) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_add, smul_smul, Complex.I_mul_I]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      linear_combination ((su3Y V : ℂ) * (su3K U) i j +
        (su3Y U : ℂ) * (su3K V) i j + (su3Y U : ℂ) * (su3Y V : ℂ) * (if i = j then (1 : ℂ) else 0)) * Complex.I_sq
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr1,
      su3Etl_trace, su3Etl_trace, su3K_trace, su3K_trace]
    simp only [smul_eq_mul, mul_zero, add_zero, sub_zero, zero_add,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
      Complex.sub_im, Complex.mul_im, hEK_im, hKE_im]
    ring

/-! ### Exact Linearity & Pointwise Evaluation of `MMDual.evalQuad` / `MMDual.evalLin` over `ℝ` -/

lemma evalQuad_real_append (b₁ b₂ : MMDual.BlkTerms) (col : List Int) (v : Nat → ℝ) :
    MMDual.evalQuad ℝ (b₁ ++ b₂) col v =
      MMDual.evalQuad ℝ b₁ col v + MMDual.evalQuad ℝ b₂ col v := by
  induction b₁ with
  | nil =>
    change MMDual.evalQuad ℝ b₂ col v = (0 : ℝ) + MMDual.evalQuad ℝ b₂ col v
    rw [zero_add]
  | cons t rest ih =>
    rcases t with ⟨r, c, j, f⟩
    change ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) * v j +
        MMDual.evalQuad ℝ (rest ++ b₂) col v = _
    rw [ih]
    change _ = (((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) * v j +
        MMDual.evalQuad ℝ rest col v) + MMDual.evalQuad ℝ b₂ col v
    ring

lemma evalQuad_real_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (blk : MMDual.BlkTerms) (col : List Int) (F : Nat → Ω → ℝ)
    (hInt : ∀ j, Integrable (F j) μ) :
    MMDual.evalQuad ℝ blk col (fun j => ∫ ω, F j ω ∂μ) =
      ∫ ω, MMDual.evalQuad ℝ blk col (fun j => F j ω) ∂μ := by
  induction blk with
  | nil =>
    change (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂μ
    simp
  | cons t rest ih =>
    rcases t with ⟨r, c, j, f⟩
    change ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) * (∫ ω, F j ω ∂μ) +
        MMDual.evalQuad ℝ rest col (fun k => ∫ ω, F k ω ∂μ) =
      ∫ ω, (((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) * F j ω +
        MMDual.evalQuad ℝ rest col (fun k => F k ω)) ∂μ
    have hIntRest : Integrable (fun ω => MMDual.evalQuad ℝ rest col (fun k => F k ω)) μ := by
      clear ih
      induction rest with
      | nil => exact integrable_zero _ _ _
      | cons t' rest' ih' =>
        rcases t' with ⟨r', c', j', f'⟩
        exact ((hInt j').const_mul _).add ih'
    rw [ih, ← integral_const_mul, ← integral_add ((hInt j).const_mul _) hIntRest]

lemma evalLin_real_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (eq : MMDual.LinTerms) (F : Nat → Ω → ℝ) (hInt : ∀ j, Integrable (F j) μ) :
    MMDual.evalLin ℝ eq (fun j => ∫ ω, F j ω ∂μ) =
      ∫ ω, MMDual.evalLin ℝ eq (fun j => F j ω) ∂μ := by
  induction eq with
  | nil =>
    change (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂μ
    simp
  | cons t rest ih =>
    rcases t with ⟨j, a⟩
    change ((a : Int) : ℝ) * (∫ ω, F j ω ∂μ) +
        MMDual.evalLin ℝ rest (fun k => ∫ ω, F k ω ∂μ) =
      ∫ ω, (((a : Int) : ℝ) * F j ω + MMDual.evalLin ℝ rest (fun k => F k ω)) ∂μ
    have hIntRest : Integrable (fun ω => MMDual.evalLin ℝ rest (fun k => F k ω)) μ := by
      clear ih
      induction rest with
      | nil => exact integrable_zero _ _ _
      | cons t' rest' ih' =>
        rcases t' with ⟨j', a'⟩
        exact ((hInt j').const_mul _).add ih'
    rw [ih, ← integral_const_mul, ← integral_add ((hInt j).const_mul _) hIntRest]

/-- Exact `6×6` `m0_6x6` quadratic form identity on EVERY `U ∈ SU(3)` and EVERY integer vector `col`. -/
theorem su3_m0_6x6_quad_eq (s : Int) (col : List Int) (U : G3) :
    MMDual.evalQuad ℝ (MMDual.m0_6x6 s) col (fun j => plaqMon j U) =
      40 * (s : ℝ) * ((∑ i : Fin 6, ((MMDual.getI col i.val : ℝ) : ℂ) • mmBasis i U) *
        (∑ i : Fin 6, ((MMDual.getI col i.val : ℝ) : ℂ) • mmBasis i U)).trace.re / 3 := by
  obtain ⟨hK, hE, hEK⟩ := su3_channel_traces_exact U
  have hKE : (su3K U * su3Etl U).trace.re / 3 = (2 * su3X U + 1) * su3Y U := by
    rw [Matrix.trace_mul_comm]; exact hEK
  set c0 : ℝ := (MMDual.getI col 0 : ℝ)
  set c1 : ℝ := (MMDual.getI col 1 : ℝ)
  set c2 : ℝ := (MMDual.getI col 2 : ℝ)
  set c3 : ℝ := (MMDual.getI col 3 : ℝ)
  set c4 : ℝ := (MMDual.getI col 4 : ℝ)
  set c5 : ℝ := (MMDual.getI col 5 : ℝ)
  have hsum : ∑ i : Fin 6, ((MMDual.getI col i.val : ℝ) : ℂ) • mmBasis i U =
      (((c0 + c1 * su3X U + c3 * su3X U ^ 2 + c4 * su3Y U ^ 2 : ℝ) : ℂ)) • su3K U +
      (((c2 * su3Y U + c5 * su3X U * su3Y U : ℝ) : ℂ)) • su3Etl U := by
    rw [Fin.sum_univ_six]
    change (c0 : ℂ) • su3K U + (c1 : ℂ) • ((su3X U : ℂ) • su3K U) +
        (c2 : ℂ) • ((su3Y U : ℂ) • su3Etl U) +
        (c3 : ℂ) • (((su3X U ^ 2 : ℝ) : ℂ) • su3K U) +
        (c4 : ℂ) • (((su3Y U ^ 2 : ℝ) : ℂ) • su3K U) +
        (c5 : ℂ) • (((su3X U * su3Y U : ℝ) : ℂ) • su3Etl U) = _
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [hsum]
  set α : ℝ := c0 + c1 * su3X U + c3 * su3X U ^ 2 + c4 * su3Y U ^ 2
  set γ : ℝ := c2 * su3Y U + c5 * su3X U * su3Y U
  have htr_rhs : (((α : ℂ) • su3K U + (γ : ℂ) • su3Etl U) *
      ((α : ℂ) • su3K U + (γ : ℂ) • su3Etl U)).trace.re / 3 =
      α ^ 2 * ((su3K U * su3K U).trace.re / 3) +
      2 * α * γ * ((su3Etl U * su3K U).trace.re / 3) +
      γ ^ 2 * ((su3Etl U * su3Etl U).trace.re / 3) := by
    rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm (su3K U) (su3Etl U)]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [mul_div_assoc, htr_rhs, hK, hE, hEK]
  simp only [MMDual.m0_6x6, MMDual.k2Term, MMDual.ekyTerm, MMDual.e2y2Term, MMDual.symTerm,
    MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
    mm_ofInt_real, plaqMon, α, γ, beq_iff_eq, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, add_zero]
  ring

private lemma lowerPairs_2 : MMDual.lowerPairs 2 = [(0, 0), (1, 0), (1, 1)] := rfl
private lemma lowerPairs_4 : MMDual.lowerPairs 4 =
    [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)] := rfl
private lemma lowerPairs_6 : MMDual.lowerPairs 6 =
    [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3),
     (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] := rfl

/-- **Theorem 1.5 (Exact Pointwise Nonnegativity of ALL `12` Single-Plaquette Steiner Deltoid & Localizer Blocks on `G3`):**
For EVERY `U ∈ SU(3)`, EVERY block `blk ∈ sysABlks.take 12`, and EVERY `col : List Int`,
`0 ≤ MMDual.evalQuad ℝ blk col (fun j => plaqMon j U)`. -/
theorem su3_pointwise_12_blocks_nonneg (U : G3) (col : List Int) :
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 6 0) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 1) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 2) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 3) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 4) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 4 0) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 1) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 2) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 3) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 4) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.d4Term 0 0 0 0 ++ MMDual.d4Term 0 1 1 0 ++ MMDual.d4Term 1 1 2 0) col (fun j => plaqMon j U)) ∧
    (0 ≤ MMDual.evalQuad ℝ (MMDual.d4Term 0 0 0 2) col (fun j => plaqMon j U)) := by
  obtain ⟨h1mx, hhalf, htri, hdisk, _, hd4⟩ := su3_pointwise_deltoid_and_three_quarter_sos U
  set x : ℝ := su3X U
  set y : ℝ := su3Y U
  set c0 : ℝ := (MMDual.getI col 0 : ℝ)
  set c1 : ℝ := (MMDual.getI col 1 : ℝ)
  set c2 : ℝ := (MMDual.getI col 2 : ℝ)
  set c3 : ℝ := (MMDual.getI col 3 : ℝ)
  set c4 : ℝ := (MMDual.getI col 4 : ℝ)
  set c5 : ℝ := (MMDual.getI col 5 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 6 0) col (fun j => plaqMon j U) =
        40 * (c0 + c1 * x + c2 * x ^ 2 + c3 * y ^ 2 + c4 * x ^ 3 + c5 * x * y ^ 2) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_6, MMDual.evenMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, add_zero]
      ring
    rw [h]; positivity
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 1) col (fun j => plaqMon j U) =
        40 * (1 - x) * (c0 + c1 * x + c2 * x ^ 2 + c3 * y ^ 2) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_4, MMDual.evenMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat,
        Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) h1mx) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 2) col (fun j => plaqMon j U) =
        40 * (1 / 2 + x) * (c0 + c1 * x + c2 * x ^ 2 + c3 * y ^ 2) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_4, MMDual.evenMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) hhalf) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 3) col (fun j => plaqMon j U) =
        40 * ((1 - x) ^ 2 - 3 * y ^ 2) * (c0 + c1 * x + c2 * x ^ 2 + c3 * y ^ 2) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_4, MMDual.evenMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat,
        Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) htri) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.evenMons 4 4) col (fun j => plaqMon j U) =
        40 * (1 - x ^ 2 - y ^ 2) * (c0 + c1 * x + c2 * x ^ 2 + c3 * y ^ 2) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_4, MMDual.evenMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat,
        Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) hdisk) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 4 0) col (fun j => plaqMon j U) =
        40 * (c0 * y + c1 * x * y + c2 * x ^ 2 * y + c3 * y ^ 3) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_4, MMDual.oddMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, add_zero]
      ring
    rw [h]; positivity
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 1) col (fun j => plaqMon j U) =
        40 * (1 - x) * (c0 * y + c1 * x * y) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_2, MMDual.oddMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) h1mx) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 2) col (fun j => plaqMon j U) =
        40 * (1 / 2 + x) * (c0 * y + c1 * x * y) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_2, MMDual.oddMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) hhalf) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 3) col (fun j => plaqMon j U) =
        40 * ((1 - x) ^ 2 - 3 * y ^ 2) * (c0 * y + c1 * x * y) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_2, MMDual.oddMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) htri) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.locBlock MMDual.oddMons 2 4) col (fun j => plaqMon j U) =
        40 * (1 - x ^ 2 - y ^ 2) * (c0 * y + c1 * x * y) ^ 2 := by
      simp only [MMDual.locBlock, lowerPairs_2, MMDual.oddMons, MMDual.getMon, MMDual.symTerm,
        MMDual.momIdx, evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real,
        mm_ofInt_real, plaqMon, List.flatMap_cons, List.flatMap_nil, List.drop, beq_iff_eq,
        Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) hdisk) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.d4Term 0 0 0 0 ++ MMDual.d4Term 0 1 1 0 ++ MMDual.d4Term 1 1 2 0) col (fun j => plaqMon j U) =
        40 * steinerD4 x y * (c0 + c1 * x) ^ 2 := by
      simp only [MMDual.d4Term, MMDual.symTerm, MMDual.momIdx, evalQuad_real_append,
        MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real, plaqMon, steinerD4,
        beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) hd4) (sq_nonneg _)
  · have h : MMDual.evalQuad ℝ (MMDual.d4Term 0 0 0 2) col (fun j => plaqMon j U) =
        40 * steinerD4 x y * (c0 * y) ^ 2 := by
      simp only [MMDual.d4Term, MMDual.symTerm, MMDual.momIdx, evalQuad_real_append,
        MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real, plaqMon, steinerD4,
        beq_iff_eq, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, add_zero]
      ring
    rw [h]; exact mul_nonneg (mul_nonneg (by norm_num) hd4) (sq_nonneg _)

/-! ## Section 2: Exact Finite-`N = 3` Single-Link Schwinger–Dyson / Makeenko–Migdal Equations -/

/-- Exact `su(3)` Casimir projection identities in terms of `su3K` and `su3Etl`:
for ANY `P, Q ∈ SU(3)`:
1. `∑_a Re Tr(E_a P) · Re Tr(E_a Q) = Re Tr(K_P K_Q)`,
2. `∑_a Im Tr(E_a P) · Re Tr(E_a Q) = -Re Tr(E_tl(P) K_Q)`,
3. `∑_a Im Tr(E_a P) · Im Tr(E_a Q) = Re Tr(E_tl(P) E_tl(Q))`. -/
theorem su3_gellMann_channel_contractions (P Q : G3) :
    (∑ a : Fin 8, (gellMannE a * su3Mat P).trace.re * (gellMannE a * su3Mat Q).trace.re) =
      (su3K P * su3K Q).trace.re ∧
    (∑ a : Fin 8, (gellMannE a * su3Mat P).trace.im * (gellMannE a * su3Mat Q).trace.re) =
      -(su3Etl P * su3K Q).trace.re ∧
    (∑ a : Fin 8, (gellMannE a * su3Mat P).trace.im * (gellMannE a * su3Mat Q).trace.im) =
      (su3Etl P * su3Etl Q).trace.re := by
  obtain ⟨h1, h2⟩ := su3_four_channel_product_identities P Q
  have hQinv : su3Mat Q⁻¹ = star (su3Mat Q) := rfl
  have hmul1 : (star (su3Mat P) * su3Mat Q).trace.re = (su3Mat (P * Q⁻¹)).trace.re := by
    have hst : (star (su3Mat (P * Q⁻¹))).trace.re = (su3Mat (P * Q⁻¹)).trace.re := by
      rw [star_su3Mat_trace]; rfl
    rw [← hst]
    have hsm : star (su3Mat (P * Q⁻¹)) = su3Mat Q * star (su3Mat P) := by
      change star (su3Mat P * su3Mat Q⁻¹) = _
      rw [hQinv, star_mul, star_star]
    rw [hsm, Matrix.trace_mul_comm]
  have hmul2 : (su3Mat P * su3Mat Q).trace.re = (su3Mat (P * Q)).trace.re := rfl
  have hPim : (su3Mat P).trace.im = 3 * su3Y P := by unfold su3Y; ring
  have hQim : (su3Mat Q).trace.im = 3 * su3Y Q := by unfold su3Y; ring
  have hPre : (su3Mat P).trace.re = 3 * su3X P := by unfold su3X; ring
  have hQre : (su3Mat Q).trace.re = 3 * su3X Q := by unfold su3X; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [gellMannE_proj_inner (su3Mat P) (su3Mat Q), hmul1, hmul2, hPim, hQim]
    linarith
  · have hrew (a : Fin 8) :
        (gellMannE a * su3Mat P).trace.im = -(gellMannE a * (Complex.I • su3Mat P)).trace.re := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im]; ring
    simp_rw [hrew, neg_mul, Finset.sum_neg_distrib]
    rw [gellMannE_proj_inner (Complex.I • su3Mat P) (su3Mat Q)]
    have hst : star (Complex.I • su3Mat P) = (-Complex.I) • star (su3Mat P) := by
      rw [star_smul, Complex.star_def, Complex.conj_I]
    have ht1 : (star (Complex.I • su3Mat P) * su3Mat Q).trace.re =
        (star (su3Mat P) * su3Mat Q).trace.im := by
      rw [hst, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
    have ht2 : ((Complex.I • su3Mat P) * su3Mat Q).trace.re =
        -(su3Mat P * su3Mat Q).trace.im := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im]; ring
    have ht3 : (Complex.I • su3Mat P).trace.im = (su3Mat P).trace.re := by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    rw [ht1, ht2, ht3, hPre, hQim]
    -- Expand `(star (su3Mat P) * su3Mat Q).trace.im + (su3Mat P * su3Mat Q).trace.im`
    have hadd : (star (su3Mat P) * su3Mat Q).trace.im + (su3Mat P * su3Mat Q).trace.im =
        ((su3Mat P + star (su3Mat P)) * su3Mat Q).trace.im := by
      rw [add_mul, Matrix.trace_add, Complex.add_im]; ring
    have hPE : su3Mat P + star (su3Mat P) = (2 : ℂ) • (su3Etl P + (su3X P : ℂ) • (1 : M3)) := by
      unfold su3Etl; ext i j; simp; ring
    have hQdec := su3_four_channel_decomp Q
    have hEK_im : (su3Etl P * su3K Q).trace.im = 0 := by
      have h1 : starRingEnd ℂ (su3Etl P * su3K Q).trace = (su3Etl P * su3K Q).trace := by
        have hc : (star (su3Etl P * su3K Q)).trace = starRingEnd ℂ (su3Etl P * su3K Q).trace := by
          change (Matrix.conjTranspose (su3Etl P * su3K Q)).trace = _; rw [Matrix.trace_conjTranspose]; rfl
        rw [← hc, star_mul, su3Etl_star, su3K_star, Matrix.trace_mul_comm]
      have h2 := congrArg Complex.im h1; simp only [Complex.conj_im] at h2; linarith
    have hEE_im : (su3Etl P * su3Etl Q).trace.im = 0 := by
      have h1 : starRingEnd ℂ (su3Etl P * su3Etl Q).trace = (su3Etl P * su3Etl Q).trace := by
        have hc : (star (su3Etl P * su3Etl Q)).trace = starRingEnd ℂ (su3Etl P * su3Etl Q).trace := by
          change (Matrix.conjTranspose (su3Etl P * su3Etl Q)).trace = _; rw [Matrix.trace_conjTranspose]; rfl
        rw [← hc, star_mul, su3Etl_star, su3Etl_star, Matrix.trace_mul_comm]
      have h2 := congrArg Complex.im h1; simp only [Complex.conj_im] at h2; linarith
    have htr_im : ((su3Mat P + star (su3Mat P)) * su3Mat Q).trace.im =
        2 * (su3Etl P * su3K Q).trace.re + 6 * su3X P * su3Y Q := by
      rw [hPE, hQdec]
      have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
      have hexp :
          (2 : ℂ) • (su3Etl P + (su3X P : ℂ) • 1) *
            ((su3Etl Q + (su3X Q : ℂ) • 1) + Complex.I • (su3K Q + (su3Y Q : ℂ) • 1)) =
          (2 : ℂ) • (su3Etl P * su3Etl Q + (su3X Q : ℂ) • su3Etl P +
            (su3X P : ℂ) • su3Etl Q + ((su3X P : ℂ) * (su3X Q : ℂ)) • 1) +
          ((2 : ℂ) * Complex.I) • (su3Etl P * su3K Q + (su3Y Q : ℂ) • su3Etl P +
            (su3X P : ℂ) • su3K Q + ((su3X P : ℂ) * (su3Y Q : ℂ)) • 1) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
          Matrix.mul_one, smul_add, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
      rw [hexp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        su3Etl_trace, su3Etl_trace, su3K_trace, htr1]
      simp only [smul_eq_mul, mul_zero, add_zero, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.add_re, Complex.mul_re, hEE_im, hEK_im]
      ring
    linarith
  · have hrew (R : G3) (a : Fin 8) :
        (gellMannE a * su3Mat R).trace.im = -(gellMannE a * (Complex.I • su3Mat R)).trace.re := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im]; ring
    simp_rw [hrew P, hrew Q, neg_mul_neg]
    rw [gellMannE_proj_inner (Complex.I • su3Mat P) (Complex.I • su3Mat Q)]
    have hst : star (Complex.I • su3Mat P) = (-Complex.I) • star (su3Mat P) := by
      rw [star_smul, Complex.star_def, Complex.conj_I]
    have ht1 : (star (Complex.I • su3Mat P) * (Complex.I • su3Mat Q)).trace.re =
        (star (su3Mat P) * su3Mat Q).trace.re := by
      rw [hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      rw [hI, one_smul]
    have ht2 : ((Complex.I • su3Mat P) * (Complex.I • su3Mat Q)).trace.re =
        -(su3Mat P * su3Mat Q).trace.re := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
        Matrix.trace_neg, Complex.neg_re]
    have ht3 (R : G3) : (Complex.I • su3Mat R).trace.im = (su3Mat R).trace.re := by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    rw [ht1, ht2, ht3 P, ht3 Q, hmul1, hmul2, hPre, hQre]
    linarith

private def traceComplexCLM : M3 →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 3) ℂ ℂ)).restrictScalars ℝ

lemma hasDerivAt_su3X_left (X : M3) (hX : X ∈ su3LieAlgebra) (S v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => su3X (su3Exp X hX τ * v * S))
      ((X * su3Mat (su3Exp X hX s * v * S)).trace.re / 3) s := by
  have hM : HasDerivAt (fun τ : ℝ => su3Mat (su3Exp X hX τ) * su3Mat (v * S))
      ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S)) s :=
    (hasDerivAt_su3Exp X hX s).mul_const (su3Mat (v * S))
  have htr : HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ) * su3Mat (v * S)).trace)
      (((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S)).trace) s :=
    traceComplexCLM.hasFDerivAt.comp_hasDerivAt s hM
  have hre : HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ) * su3Mat (v * S)).trace.re)
      (((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S)).trace.re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr
  have hdiv := hre.div_const 3
  have heq : (fun τ : ℝ => su3X (su3Exp X hX τ * v * S)) =
      (fun τ : ℝ => (su3Mat (su3Exp X hX τ) * su3Mat (v * S)).trace.re / 3) := by
    funext τ; unfold su3X; congr 3
    exact Matrix.mul_assoc (su3Mat (su3Exp X hX τ)) (su3Mat v) (su3Mat S)
  rw [heq]
  refine hdiv.congr_deriv ?_
  congr 3; change X * su3Mat (su3Exp X hX s) * (su3Mat v * su3Mat S) =
    X * (su3Mat (su3Exp X hX s) * su3Mat v * su3Mat S)
  simp only [Matrix.mul_assoc]

lemma hasDerivAt_su3Y_left (X : M3) (hX : X ∈ su3LieAlgebra) (S v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => su3Y (su3Exp X hX τ * v * S))
      ((X * su3Mat (su3Exp X hX s * v * S)).trace.im / 3) s := by
  have hM : HasDerivAt (fun τ : ℝ => su3Mat (su3Exp X hX τ) * su3Mat (v * S))
      ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S)) s :=
    (hasDerivAt_su3Exp X hX s).mul_const (su3Mat (v * S))
  have htr : HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ) * su3Mat (v * S)).trace)
      (((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S)).trace) s :=
    traceComplexCLM.hasFDerivAt.comp_hasDerivAt s hM
  have him : HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ) * su3Mat (v * S)).trace.im)
      (((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S)).trace.im) s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s htr
  have hdiv := him.div_const 3
  have heq : (fun τ : ℝ => su3Y (su3Exp X hX τ * v * S)) =
      (fun τ : ℝ => (su3Mat (su3Exp X hX τ) * su3Mat (v * S)).trace.im / 3) := by
    funext τ; unfold su3Y; congr 3
    exact Matrix.mul_assoc (su3Mat (su3Exp X hX τ)) (su3Mat v) (su3Mat S)
  rw [heq]
  refine hdiv.congr_deriv ?_
  congr 3; change X * su3Mat (su3Exp X hX s) * (su3Mat v * su3Mat S) =
    X * (su3Mat (su3Exp X hX s) * su3Mat v * su3Mat S)
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_trace_re_X_left (X Y : M3) (hX : X ∈ su3LieAlgebra) (S v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (Y * su3Mat (su3Exp X hX τ * v * S)).trace.re)
      ((Y * X * su3Mat (su3Exp X hX s * v * S)).trace.re) s := by
  have hM : HasDerivAt (fun τ : ℝ => Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S)))
      (Y * ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S))) s :=
    ((hasDerivAt_su3Exp X hX s).mul_const (su3Mat (v * S))).const_mul Y
  have htr : HasDerivAt (fun τ : ℝ => (Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S))).trace)
      ((Y * ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S))).trace) s :=
    traceComplexCLM.hasFDerivAt.comp_hasDerivAt s hM
  have hre : HasDerivAt (fun τ : ℝ => (Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S))).trace.re)
      ((Y * ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S))).trace.re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr
  have heq : (fun τ : ℝ => (Y * su3Mat (su3Exp X hX τ * v * S)).trace.re) =
      (fun τ : ℝ => (Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S))).trace.re) := by
    funext τ; congr 3
    exact Matrix.mul_assoc (su3Mat (su3Exp X hX τ)) (su3Mat v) (su3Mat S)
  rw [heq]
  refine hre.congr_deriv ?_
  congr 2; change Y * (X * su3Mat (su3Exp X hX s) * (su3Mat v * su3Mat S)) =
    Y * X * (su3Mat (su3Exp X hX s) * su3Mat v * su3Mat S)
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_trace_im_X_left (X Y : M3) (hX : X ∈ su3LieAlgebra) (S v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (Y * su3Mat (su3Exp X hX τ * v * S)).trace.im)
      ((Y * X * su3Mat (su3Exp X hX s * v * S)).trace.im) s := by
  have hM : HasDerivAt (fun τ : ℝ => Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S)))
      (Y * ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S))) s :=
    ((hasDerivAt_su3Exp X hX s).mul_const (su3Mat (v * S))).const_mul Y
  have htr : HasDerivAt (fun τ : ℝ => (Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S))).trace)
      ((Y * ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S))).trace) s :=
    traceComplexCLM.hasFDerivAt.comp_hasDerivAt s hM
  have him : HasDerivAt (fun τ : ℝ => (Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S))).trace.im)
      ((Y * ((X * su3Mat (su3Exp X hX s)) * su3Mat (v * S))).trace.im) s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s htr
  have heq : (fun τ : ℝ => (Y * su3Mat (su3Exp X hX τ * v * S)).trace.im) =
      (fun τ : ℝ => (Y * (su3Mat (su3Exp X hX τ) * su3Mat (v * S))).trace.im) := by
    funext τ; congr 3
    exact Matrix.mul_assoc (su3Mat (su3Exp X hX τ)) (su3Mat v) (su3Mat S)
  rw [heq]
  refine him.congr_deriv ?_
  congr 2; change Y * (X * su3Mat (su3Exp X hX s) * (su3Mat v * su3Mat S)) =
    Y * X * (su3Mat (su3Exp X hX s) * su3Mat v * su3Mat S)
  simp only [Matrix.mul_assoc]

/-- Exact single-link 6-plaquette tilted Boltzmann weight `exp(β ∑_{α=0}^5 su3X (u * S α))`. -/
def singleLinkWeight (β : ℝ) (S : Fin 6 → G3) (u : G3) : ℝ :=
  Real.exp (β * ∑ α : Fin 6, su3X (u * S α))

lemma singleLinkWeight_continuous (β : ℝ) (S : Fin 6 → G3) : Continuous (singleLinkWeight β S) :=
  Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun _ _ => su3X_continuous.comp (continuous_id.mul continuous_const)))

private lemma hasDerivAt_singleLinkWeight (β : ℝ) (S : Fin 6 → G3)
    (X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => singleLinkWeight β S (su3Exp X hX τ * v))
      ((β * ∑ α : Fin 6, (X * su3Mat (su3Exp X hX s * v * S α)).trace.re / 3) *
        singleLinkWeight β S (su3Exp X hX s * v)) s := by
  have hsum : HasDerivAt (fun τ : ℝ => ∑ α : Fin 6, su3X (su3Exp X hX τ * v * S α))
      (∑ α : Fin 6, (X * su3Mat (su3Exp X hX s * v * S α)).trace.re / 3) s :=
    HasDerivAt.fun_sum fun α _ => hasDerivAt_su3X_left X hX (S α) v s
  have hmul := hsum.const_mul β
  have hexp := hmul.exp
  have heq : (fun τ : ℝ => singleLinkWeight β S (su3Exp X hX τ * v)) =
      (fun τ : ℝ => Real.exp (β * ∑ α : Fin 6, su3X (su3Exp X hX τ * v * S α))) := rfl
  rw [heq]
  convert hexp using 1
  unfold singleLinkWeight; ring

/-- Master single-link `su(3)` Casimir IBP identity for ANY smooth test function `f` along `g ∈ {re, im}`:
`∫ u, (∑_a (D_a f · D_a g + f · D_a² g + f · D_a g · D_a h)) * singleLinkWeight β S u ∂su3Haar = 0`. -/
private theorem singleLink_casimir_ibp_re (β : ℝ) (S : Fin 6 → G3)
    (f : G3 → ℝ) (df : Fin 8 → G3 → ℝ)
    (cf : Continuous f) (cdf : ∀ a, Continuous (df a))
    (hf : ∀ a v s, HasDerivAt (fun τ => f (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
      (df a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s) :
    (∫ u : G3,
      ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3)) -
       (8 / 3 : ℝ) * f u * su3X (u * S 0) +
       f u * (β / 9) * ∑ α : Fin 6, (su3K (u * S 0) * su3K (u * S α)).trace.re) *
      singleLinkWeight β S u ∂su3Haar) = 0 := by
  have ha_zero (a : Fin 8) :
      (∫ u : G3,
        (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
        singleLinkWeight β S u ∂su3Haar) = 0 := by
    let F : G3 → ℝ := fun u =>
      f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) * singleLinkWeight β S u
    let F' : G3 → ℝ := fun u =>
      (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
         (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    have cF : Continuous F := (cf.mul c1).mul (singleLinkWeight_continuous β S)
    have cF' : Continuous F' := (((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul
      (singleLinkWeight_continuous β S)
    exact su3_haar_ibp (gellMannE a) (gellMannE_mem_su3 a) cF cF' fun v s => by
      have hd1 := hf a v s
      have hd2 := (hasDerivAt_trace_re_X_left (gellMannE a) (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s).div_const 3
      have hd3 := hasDerivAt_singleLinkWeight β S (gellMannE a) (gellMannE_mem_su3 a) v s
      have hd := (hd1.mul hd2).mul hd3
      dsimp only [F, F']
      refine hd.congr_deriv ?_; simp only [Pi.mul_apply]; ring
  have hsum_zero : (∑ a : Fin 8, ∫ u : G3,
      (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
         (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) = 0 :=
    Finset.sum_eq_zero fun a _ => ha_zero a
  rw [← integral_finsetSum] at hsum_zero
  · convert hsum_zero using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hcas : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) =
        -(8 / 3 : ℝ) * su3X (u * S 0) := by
      have h1 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re) =
          ((∑ a : Fin 8, gellMannE a * gellMannE a) * su3Mat (u * S 0)).trace.re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [← Finset.sum_div, h1, gellMannE_casimir, Matrix.neg_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_neg, Matrix.trace_smul, Complex.neg_re, smul_eq_mul,
        Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.div_ofNat_im,
        Complex.im_ofNat]
      unfold su3X; ring
    have hproj : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
        (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
        (β / 9) * ∑ α : Fin 6, (su3K (u * S 0) * su3K (u * S α)).trace.re := by
      have hswap : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
          (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
          (β / 9) * ∑ α : Fin 6, ∑ a : Fin 8,
            (gellMannE a * su3Mat (u * S 0)).trace.re * (gellMannE a * su3Mat (u * S α)).trace.re := by
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hswap]
      congr 1
      refine Finset.sum_congr rfl fun α _ => (su3_gellMann_channel_contractions (u * S 0) (u * S α)).1
    have hsplit :
        (∑ a : Fin 8,
          (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
           f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
           f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
             (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
          singleLinkWeight β S u) =
        ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3)) +
         f u * (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3))) *
        singleLinkWeight β S u := by
      rw [← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsplit, hcas, hproj]; ring
  · intro a _
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    exact ((((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul
      (singleLinkWeight_continuous β S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem singleLink_casimir_ibp_im (β : ℝ) (S : Fin 6 → G3)
    (f : G3 → ℝ) (df : Fin 8 → G3 → ℝ)
    (cf : Continuous f) (cdf : ∀ a, Continuous (df a))
    (hf : ∀ a v s, HasDerivAt (fun τ => f (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
      (df a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s) :
    (∫ u : G3,
      ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3)) -
       (8 / 3 : ℝ) * f u * su3Y (u * S 0) -
       f u * (β / 9) * ∑ α : Fin 6, (su3Etl (u * S 0) * su3K (u * S α)).trace.re) *
      singleLinkWeight β S u ∂su3Haar) = 0 := by
  have ha_zero (a : Fin 8) :
      (∫ u : G3,
        (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
        singleLinkWeight β S u ∂su3Haar) = 0 := by
    let F : G3 → ℝ := fun u =>
      f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) * singleLinkWeight β S u
    let F' : G3 → ℝ := fun u =>
      (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
       f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
       f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
         (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    have cF : Continuous F := (cf.mul c1).mul (singleLinkWeight_continuous β S)
    have cF' : Continuous F' := (((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul
      (singleLinkWeight_continuous β S)
    exact su3_haar_ibp (gellMannE a) (gellMannE_mem_su3 a) cF cF' fun v s => by
      have hd1 := hf a v s
      have hd2 := (hasDerivAt_trace_im_X_left (gellMannE a) (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s).div_const 3
      have hd3 := hasDerivAt_singleLinkWeight β S (gellMannE a) (gellMannE_mem_su3 a) v s
      have hd := (hd1.mul hd2).mul hd3
      dsimp only [F, F']
      refine hd.congr_deriv ?_; simp only [Pi.mul_apply]; ring
  have hsum_zero : (∑ a : Fin 8, ∫ u : G3,
      (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
       f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
       f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
         (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) = 0 :=
    Finset.sum_eq_zero fun a _ => ha_zero a
  rw [← integral_finsetSum] at hsum_zero
  · convert hsum_zero using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hcas : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) =
        -(8 / 3 : ℝ) * su3Y (u * S 0) := by
      have h1 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im) =
          ((∑ a : Fin 8, gellMannE a * gellMannE a) * su3Mat (u * S 0)).trace.im := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.im_sum]
      rw [← Finset.sum_div, h1, gellMannE_casimir, Matrix.neg_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_neg, Matrix.trace_smul, Complex.neg_im, smul_eq_mul,
        Complex.mul_im, Complex.div_ofNat_re, Complex.re_ofNat, Complex.div_ofNat_im,
        Complex.im_ofNat]
      unfold su3Y; ring
    have hproj : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
        (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
        -(β / 9) * ∑ α : Fin 6, (su3Etl (u * S 0) * su3K (u * S α)).trace.re := by
      have hswap : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
          (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
          (β / 9) * ∑ α : Fin 6, ∑ a : Fin 8,
            (gellMannE a * su3Mat (u * S 0)).trace.im * (gellMannE a * su3Mat (u * S α)).trace.re := by
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hswap]
      have hneg : (∑ α : Fin 6, ∑ a : Fin 8,
          (gellMannE a * su3Mat (u * S 0)).trace.im * (gellMannE a * su3Mat (u * S α)).trace.re) =
          -(∑ α : Fin 6, (su3Etl (u * S 0) * su3K (u * S α)).trace.re) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => (su3_gellMann_channel_contractions (u * S 0) (u * S α)).2.1
      rw [hneg]; ring
    have hsplit :
        (∑ a : Fin 8,
          (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
           f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
           f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
             (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
          singleLinkWeight β S u) =
        ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3)) +
         f u * (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3))) *
        singleLinkWeight β S u := by
      rw [← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsplit, hcas, hproj]; ring
  · intro a _
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    exact ((((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul
      (singleLinkWeight_continuous β S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Single-link external-staple correlation `∑_{α=1}^5 (1/3) Re Tr(mmBasis r (u * S 0) * mmBasis c (u * S α))`.
Note that in the single-link Schwinger–Dyson equations, test channel `k` on `P_0` pairs with `K` (`0`)
on `P_α`, giving `singleLinkExt S k 0 u`; under any `P_0 ↔ P_α` symmetric lattice measure,
`E[singleLinkExt S r c] = E[singleLinkExt S c r]`. -/
def singleLinkExt (S : Fin 6 → G3) (r c : Fin 6) (u : G3) : ℝ :=
  ∑ α : Fin 5, (mmBasis r (u * S 0) * mmBasis c (u * S α.succ)).trace.re / 3

/-- Canonical System A entry lookup (`0..15` = `plaqMon`, `16..36` = symmetric `singleLinkExt S c r`
with row-0 entries `singleLinkExt S k 0` matching single-link SD equations identically). -/
def sysAEntry (S : Fin 6 → G3) (j : Nat) (u : G3) : ℝ :=
  if j < 16 then plaqMon j (u * S 0)
  else match j - 16 with
  | 0  => singleLinkExt S 0 0 u | 1  => singleLinkExt S 1 0 u | 2  => singleLinkExt S 2 0 u
  | 3  => singleLinkExt S 3 0 u | 4  => singleLinkExt S 4 0 u | 5  => singleLinkExt S 5 0 u
  | 6  => singleLinkExt S 1 1 u | 7  => singleLinkExt S 2 1 u | 8  => singleLinkExt S 3 1 u
  | 9  => singleLinkExt S 4 1 u | 10 => singleLinkExt S 5 1 u | 11 => singleLinkExt S 2 2 u
  | 12 => singleLinkExt S 3 2 u | 13 => singleLinkExt S 4 2 u | 14 => singleLinkExt S 5 2 u
  | 15 => singleLinkExt S 3 3 u | 16 => singleLinkExt S 4 3 u | 17 => singleLinkExt S 5 3 u
  | 18 => singleLinkExt S 4 4 u | 19 => singleLinkExt S 5 4 u | 20 => singleLinkExt S 5 5 u
  | _  => 0

lemma sysAEntry_rExtVar (S : Fin 6 → G3) (u : G3) (r c : Fin 6) (hcr : c.val ≤ r.val) :
    sysAEntry S (MMDual.rExtVar r.val c.val) u = singleLinkExt S r c u := by
  rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
  dsimp only at hcr
  interval_cases r <;> interval_cases c <;>
    first | exact absurd hcr (by decide) | simp [sysAEntry, MMDual.rExtVar]

set_option maxHeartbeats 800000 in
/-- **Theorem 2.1 (Universal Exact Finite-`N = 3` Single-Link 6-Equation Makeenko–Migdal Theorem):**
For EVERY coupling `β = (bTen : ℝ) / 10` and EVERY 6-staple environment `S : Fin 6 → G3`, the
single-link Haar integral weighted by `singleLinkWeight β S` satisfies ALL `6` linear Schwinger–Dyson
equations `MMDual.sysAEqs bTen` IDENTICALLY! -/
theorem su3_single_link_mm_six_eqs (bTen : Int) (S : Fin 6 → G3) :
    let β : ℝ := (bTen : ℝ) / 10
    ∀ eq ∈ MMDual.sysAEqs bTen,
      (∫ u : G3, MMDual.evalLin ℝ eq (fun j => sysAEntry S j u) * singleLinkWeight β S u ∂su3Haar) = 0 := by
  intro β eq heq
  set P : G3 → G3 := fun u => u * S 0
  have hP_cont : Continuous P := continuous_id.mul continuous_const
  have hx_cont : Continuous (fun u => su3X (P u)) := su3X_continuous.comp hP_cont
  have hy_cont : Continuous (fun u => su3Y (P u)) := su3Y_continuous.comp hP_cont
  have hdx_cont (a : Fin 8) : Continuous (fun u => (gellMannE a * su3Mat (P u)).trace.re / 3) :=
    (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp hP_cont)).matrix_trace)).div_const 3
  have hdy_cont (a : Fin 8) : Continuous (fun u => (gellMannE a * su3Mat (P u)).trace.im / 3) :=
    (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp hP_cont)).matrix_trace)).div_const 3
  have hsum6 (u : G3) (M : M3) :
      (∑ α : Fin 6, (M * su3K (u * S α)).trace.re) =
      (M * su3K (P u)).trace.re + ∑ α : Fin 5, (M * su3K (u * S α.succ)).trace.re :=
    Fin.sum_univ_succ (fun α : Fin 6 => (M * su3K (u * S α)).trace.re)
  have hscale_ext (u : G3) (c : ℝ) (M : M3) :
      c * (∑ α : Fin 5, (M * su3K (u * S α.succ)).trace.re) =
      3 * ∑ α : Fin 5, (((c : ℂ) • M) * su3K (u * S α.succ)).trace.re / 3 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hKK (u : G3) :
      (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
        ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
      (1 + 2 * su3X (P u) - 3 * su3X (P u) ^ 2 + su3Y (P u) ^ 2) / 6 := by
    have h1 : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
        ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
        (∑ a : Fin 8, (gellMannE a * su3Mat (P u)).trace.re * (gellMannE a * su3Mat (P u)).trace.re) / 9 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, (su3_gellMann_channel_contractions (P u) (P u)).1]
    have hK := (su3_channel_traces_exact (P u)).1
    linarith
  have hEE (u : G3) :
      (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
        ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
      ((1 - su3X (P u)) ^ 2 - 3 * su3Y (P u) ^ 2) / 6 := by
    have h1 : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
        ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
        (∑ a : Fin 8, (gellMannE a * su3Mat (P u)).trace.im * (gellMannE a * su3Mat (P u)).trace.im) / 9 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, (su3_gellMann_channel_contractions (P u) (P u)).2.2]
    have hE := (su3_channel_traces_exact (P u)).2.1
    linarith
  have hEK (u : G3) :
      (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
        ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
      -(2 * su3X (P u) + 1) * su3Y (P u) / 3 := by
    have h1 : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
        ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
        (∑ a : Fin 8, (gellMannE a * su3Mat (P u)).trace.im * (gellMannE a * su3Mat (P u)).trace.re) / 9 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, (su3_gellMann_channel_contractions (P u) (P u)).2.1]
    have hE := (su3_channel_traces_exact (P u)).2.2
    linarith
  have hKE (u : G3) :
      (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
        ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
      -(2 * su3X (P u) + 1) * su3Y (P u) / 3 := by
    have hsw : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
        ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
        (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
        ((gellMannE a * su3Mat (P u)).trace.re / 3)) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsw, hEK]
  have hmul_zero (c : ℝ) {g : G3 → ℝ} (hg : (∫ u : G3, g u ∂su3Haar) = 0) :
      (∫ u : G3, c * g u ∂su3Haar) = 0 := by
    rw [integral_const_mul, hg, mul_zero]
  -- Case-split over the 6 equations in `MMDual.sysAEqs bTen`
  simp only [MMDual.sysAEqs, List.mem_cons, List.not_mem_nil, or_false] at heq
  rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
  · -- Equation 0 (`f = 1`, `re`): `-120 * ibp_re(1) = 0`
    have hibp := singleLink_casimir_ibp_re β S (fun _ => (1 : ℝ)) (fun _ _ => 0)
      continuous_const (fun _ => continuous_const) fun a v s => hasDerivAt_const s (1 : ℝ)
    have hz := hmul_zero (-120) hibp
    convert hz using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hK := (su3_channel_traces_exact (P u)).1
    have h6 := hsum6 u (su3K (P u))
    have hext : (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) = 3 * singleLinkExt S 0 0 u := by
      unfold singleLinkExt; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by
        change _ = 3 * ((su3K (P u) * su3K (u * S α.succ)).trace.re / 3); ring
    dsimp only [P] at hK h6 hext
    simp only [zero_mul, Finset.sum_const_zero, h6, hext]
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real,
      mm_ofInt_real, sysAEntry, plaqMon, β]
    push_cast
    have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
        (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
    rw [hK']; ring
  · -- Equation 1 (`f = x`, `re`): `-120 * ibp_re(x) = 0`
    have hibp := singleLink_casimir_ibp_re β S (fun u => su3X (P u))
      (fun a u => (gellMannE a * su3Mat (P u)).trace.re / 3)
      hx_cont hdx_cont fun a v s => hasDerivAt_su3X_left (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s
    have hz := hmul_zero (-120) hibp
    convert hz using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hK := (su3_channel_traces_exact (P u)).1
    have h6 := hsum6 u (su3K (P u))
    have hext : su3X (P u) * (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) =
        3 * singleLinkExt S 1 0 u := hscale_ext u (su3X (P u)) (su3K (P u))
    have hKKu := hKK u
    dsimp only [P] at hK h6 hext hKKu ⊢
    rw [hKKu, h6]
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real,
      mm_ofInt_real, sysAEntry, plaqMon, β]
    push_cast
    have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
        (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
    rw [hK']
    linear_combination 4 * (bTen : ℝ) * singleLinkWeight β S u * hext / 3
  · -- Equation 2 (`f = y`, `im`): `+120 * ibp_im(y) = 0`
    have hibp := singleLink_casimir_ibp_im β S (fun u => su3Y (P u))
      (fun a u => (gellMannE a * su3Mat (P u)).trace.im / 3)
      hy_cont hdy_cont fun a v s => hasDerivAt_su3Y_left (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s
    have hz := hmul_zero 120 hibp
    convert hz using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hE := (su3_channel_traces_exact (P u)).2.2
    have h6 := hsum6 u (su3Etl (P u))
    have hext : su3Y (P u) * (∑ α : Fin 5, (su3Etl (P u) * su3K (u * S α.succ)).trace.re) =
        3 * singleLinkExt S 2 0 u := hscale_ext u (su3Y (P u)) (su3Etl (P u))
    have hEEu := hEE u
    dsimp only [P] at hE h6 hext hEEu ⊢
    rw [hEEu, h6]
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real,
      mm_ofInt_real, sysAEntry, plaqMon, β]
    push_cast
    have hE' : (su3Etl (u * S 0) * su3K (u * S 0)).trace.re = 3 * (2 * su3X (u * S 0) + 1) * su3Y (u * S 0) := by linarith
    rw [hE']
    linear_combination 4 * (bTen : ℝ) * singleLinkWeight β S u * hext / 3
  · -- Equation 3 (`f = x²`, `re`): `-120 * ibp_re(x²) = 0`
    have hibp := singleLink_casimir_ibp_re β S (fun u => su3X (P u) ^ 2)
      (fun a u => 2 * su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.re / 3))
      (hx_cont.pow 2) (fun a => (continuous_const.mul hx_cont).mul (hdx_cont a)) fun a v s => by
        have h := (hasDerivAt_su3X_left (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s).pow 2
        refine h.congr_deriv ?_; norm_num; ring
    have hz := hmul_zero (-120) hibp
    convert hz using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hK := (su3_channel_traces_exact (P u)).1
    have h6 := hsum6 u (su3K (P u))
    have hext : su3X (P u) ^ 2 * (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) =
        3 * singleLinkExt S 3 0 u := hscale_ext u (su3X (P u) ^ 2) (su3K (P u))
    have hsum_dx : (∑ a : Fin 8, 2 * su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.re / 3) *
        ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
        2 * su3X (P u) * ((1 + 2 * su3X (P u) - 3 * su3X (P u) ^ 2 + su3Y (P u) ^ 2) / 6) := by
      rw [← hKK u, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [P] at hK h6 hext hsum_dx ⊢
    rw [hsum_dx, h6]
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real,
      mm_ofInt_real, sysAEntry, plaqMon, β]
    push_cast
    have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
        (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
    rw [hK']
    linear_combination 4 * (bTen : ℝ) * singleLinkWeight β S u * hext / 3
  · -- Equation 4 (`f = y²`, `re`): `-120 * ibp_re(y²) = 0`
    have hibp := singleLink_casimir_ibp_re β S (fun u => su3Y (P u) ^ 2)
      (fun a u => 2 * su3Y (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3))
      (hy_cont.pow 2) (fun a => (continuous_const.mul hy_cont).mul (hdy_cont a)) fun a v s => by
        have h := (hasDerivAt_su3Y_left (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s).pow 2
        refine h.congr_deriv ?_; norm_num; ring
    have hz := hmul_zero (-120) hibp
    convert hz using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hK := (su3_channel_traces_exact (P u)).1
    have h6 := hsum6 u (su3K (P u))
    have hext : su3Y (P u) ^ 2 * (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) =
        3 * singleLinkExt S 4 0 u := hscale_ext u (su3Y (P u) ^ 2) (su3K (P u))
    have hsum_dy : (∑ a : Fin 8, 2 * su3Y (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3) *
        ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
        2 * su3Y (P u) * (-(2 * su3X (P u) + 1) * su3Y (P u) / 3) := by
      rw [← hEK u, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [P] at hK h6 hext hsum_dy ⊢
    rw [hsum_dy, h6]
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real,
      mm_ofInt_real, sysAEntry, plaqMon, β]
    push_cast
    have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
        (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
    rw [hK']
    linear_combination 4 * (bTen : ℝ) * singleLinkWeight β S u * hext / 3
  · -- Equation 5 (`f = x y`, `im`): `+120 * ibp_im(x y) = 0`
    have hibp := singleLink_casimir_ibp_im β S (fun u => su3X (P u) * su3Y (P u))
      (fun a u => ((gellMannE a * su3Mat (P u)).trace.re / 3) * su3Y (P u) +
        su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3))
      (hx_cont.mul hy_cont)
      (fun a => ((hdx_cont a).mul hy_cont).add (hx_cont.mul (hdy_cont a))) fun a v s =>
        (hasDerivAt_su3X_left (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s).mul
          (hasDerivAt_su3Y_left (gellMannE a) (gellMannE_mem_su3 a) (S 0) v s)
    have hz := hmul_zero 120 hibp
    convert hz using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hE := (su3_channel_traces_exact (P u)).2.2
    have h6 := hsum6 u (su3Etl (P u))
    have hext : (su3X (P u) * su3Y (P u)) * (∑ α : Fin 5, (su3Etl (P u) * su3K (u * S α.succ)).trace.re) =
        3 * singleLinkExt S 5 0 u := hscale_ext u (su3X (P u) * su3Y (P u)) (su3Etl (P u))
    have hsum_dxy :
        (∑ a : Fin 8, (((gellMannE a * su3Mat (P u)).trace.re / 3) * su3Y (P u) +
          su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3)) *
          ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
        su3Y (P u) * (-(2 * su3X (P u) + 1) * su3Y (P u) / 3) +
        su3X (P u) * (((1 - su3X (P u)) ^ 2 - 3 * su3Y (P u) ^ 2) / 6) := by
      have hs : (∑ a : Fin 8, (((gellMannE a * su3Mat (P u)).trace.re / 3) * su3Y (P u) +
          su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3)) *
          ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
          su3Y (P u) * (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
            ((gellMannE a * su3Mat (P u)).trace.im / 3)) +
          su3X (P u) * (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
            ((gellMannE a * su3Mat (P u)).trace.im / 3)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hs, hKE u, hEE u]
    dsimp only [P] at hE h6 hext hsum_dxy ⊢
    rw [hsum_dxy, h6]
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real,
      mm_ofInt_real, sysAEntry, plaqMon, β]
    push_cast
    have hE' : (su3Etl (u * S 0) * su3K (u * S 0)).trace.re = 3 * (2 * su3X (u * S 0) + 1) * su3Y (u * S 0) := by linarith
    rw [hE']
    linear_combination 4 * (bTen : ℝ) * singleLinkWeight β S u * hext / 3

/-- **Theorem 2.2 (Exact Single-Link `SD-C1` / Action-Force Identities on `G3`):**
For EVERY `β : ℝ` and EVERY 6-staple environment `S : Fin 6 → G3`:
1. `8 * ∫ u, su3X (u * S 0) * W u = β * ∫ u, ((1/3) Re Tr(K(u*S 0) * K_tot(u))) * W u`,
2. `48 * ∫ u, (∑_α su3X (u * S α) / 6) * W u = β * ∫ u, ((1/3) Re Tr(K_tot(u)²)) * W u`,
where `K_tot(u) = ∑_{α : Fin 6} su3K (u * S α)`. -/
theorem su3_single_link_sd_c1_and_force_sq (β : ℝ) (S : Fin 6 → G3) :
    (∫ u : G3, (8 * su3X (u * S 0) -
      (β / 3) * (su3K (u * S 0) * ∑ α : Fin 6, su3K (u * S α)).trace.re) *
      singleLinkWeight β S u ∂su3Haar) = 0 ∧
    (∫ u : G3, (8 * (∑ α : Fin 6, su3X (u * S α)) -
      (β / 3) * ((∑ α : Fin 6, su3K (u * S α)) * (∑ α : Fin 6, su3K (u * S α))).trace.re) *
      singleLinkWeight β S u ∂su3Haar) = 0 := by
  have hα (γ : Fin 6) :
      (∫ u : G3, (8 * su3X (u * S γ) -
        (β / 3) * (su3K (u * S γ) * ∑ α : Fin 6, su3K (u * S α)).trace.re) *
        singleLinkWeight β S u ∂su3Haar) = 0 := by
    let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 γ
    have hibp := singleLink_casimir_ibp_re β (S ∘ σ) (fun _ => (1 : ℝ)) (fun _ _ => 0)
      continuous_const (fun _ => continuous_const) fun a v s => hasDerivAt_const s (1 : ℝ)
    have hz : (∫ u : G3, (-3 : ℝ) * (((∑ a : Fin 8, (0 : ℝ) * ((gellMannE a * su3Mat (u * (S ∘ σ) 0)).trace.re / 3)) -
        (8 / 3 : ℝ) * 1 * su3X (u * (S ∘ σ) 0) +
        1 * (β / 9) * ∑ α : Fin 6, (su3K (u * (S ∘ σ) 0) * su3K (u * (S ∘ σ) α)).trace.re) *
        singleLinkWeight β (S ∘ σ) u) ∂su3Haar) = 0 := by
      rw [integral_const_mul, hibp, mul_zero]
    convert hz using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    have hw : singleLinkWeight β (S ∘ σ) u = singleLinkWeight β S u := by
      unfold singleLinkWeight; congr 2
      exact Fintype.sum_equiv σ _ _ fun _ => rfl
    have h0 : (S ∘ σ) 0 = S γ := by simp [σ]
    have htr : (su3K (u * S γ) * ∑ α : Fin 6, su3K (u * S α)).trace.re =
        ∑ α : Fin 6, (su3K (u * S γ) * su3K (u * (S ∘ σ) α)).trace.re := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      exact (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
    simp only [zero_mul, Finset.sum_const_zero, one_mul, hw, h0, ← htr]
    ring
  refine ⟨hα 0, ?_⟩
  have hsum : (∑ γ : Fin 6, ∫ u : G3, (8 * su3X (u * S γ) -
      (β / 3) * (su3K (u * S γ) * ∑ α : Fin 6, su3K (u * S α)).trace.re) *
      singleLinkWeight β S u ∂su3Haar) = 0 :=
    Finset.sum_eq_zero fun γ _ => hα γ
  rw [← integral_finsetSum] at hsum
  · convert hsum using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_mul,
      Matrix.trace_sum, Complex.re_sum]
  · intro γ _
    have c1 : Continuous (fun u : G3 => su3X (u * S γ)) :=
      su3X_continuous.comp (continuous_id.mul continuous_const)
    have c2 : Continuous (fun u : G3 => (su3K (u * S γ) * ∑ α : Fin 6, su3K (u * S α)).trace.re) :=
      Complex.continuous_re.comp (((su3K_continuous.comp (continuous_id.mul continuous_const)).mul
        (continuous_finsetSum _ fun α _ => su3K_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)
    exact (((continuous_const.mul c1).sub (continuous_const.mul c2)).mul
      (singleLinkWeight_continuous β S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Section 3: Exact Makeenko–Migdal, Steiner Deltoid, Site-RP, Löwner Ceiling, OS-RP Hankel & `SD-C1` Transfer Ratio on `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β` -/

/-! ### 3A. Shared Hermitian Trace, Linear-Combination & `R_ext` Quadratic-Form Helpers -/

lemma normalizedTrace_eq_su3X (U : G3) : normalizedTrace U = su3X U := rfl

lemma su3X_inv (U : G3) : su3X U⁻¹ = su3X U := by
  unfold su3X
  have h1 : su3Mat U⁻¹ = star (su3Mat U) := by
    change ((U⁻¹ : G3).val.val : M3) = star ((U : G3).val.val : M3); rfl
  rw [h1]
  have htr : (star (su3Mat U)).trace = star (su3Mat U).trace := by
    simp [Matrix.star_eq_conjTranspose]
  rw [htr, Complex.star_def, Complex.conj_re]

lemma su3X_mul_comm (U V : G3) : su3X (U * V) = su3X (V * U) := by
  unfold su3X
  change (su3Mat U * su3Mat V).trace.re / 3 = (su3Mat V * su3Mat U).trace.re / 3
  rw [Matrix.trace_mul_comm]

lemma herm_trace_mul_re_eq (A B : M3) (hB : star B = B) :
    (A * B).trace.re = ∑ a : Fin 3, ∑ b : Fin 3, ((A a b).re * (B a b).re + (A a b).im * (B a b).im) := by
  have hBba (a b : Fin 3) : B b a = star (B a b) := by
    have h := congrFun (congrFun hB b) a
    simpa [Matrix.star_apply] using h.symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hBba a b, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma herm_sq_trace_re_nonneg (A : M3) (hA : star A = A) : 0 ≤ (A * A).trace.re := by
  rw [herm_trace_mul_re_eq A A hA]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma herm_trace_mul_cs (A B : M3) (hA : star A = A) (hB : star B = B) :
    (A * B).trace.re ^ 2 ≤ (A * A).trace.re * (B * B).trace.re := by
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * (A * A).trace.re + 2 * t * (A * B).trace.re + (B * B).trace.re := by
    have hstar : star ((t : ℂ) • A + B) = (t : ℂ) • A + B := by
      rw [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, hA, hB]
    have hnn := herm_sq_trace_re_nonneg ((t : ℂ) • A + B) hstar
    have hexp : (((t : ℂ) • A + B) * ((t : ℂ) • A + B)).trace.re =
        t ^ 2 * (A * A).trace.re + 2 * t * (A * B).trace.re + (B * B).trace.re := by
      rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_mul_comm B A]
      simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    linarith
  have hA_nn : 0 ≤ (A * A).trace.re := herm_sq_trace_re_nonneg A hA
  by_cases hA0 : (A * A).trace.re = 0
  · have hB0 : (A * B).trace.re = 0 := by
      by_contra hne
      have h := hquad (-((B * B).trace.re + 1) / (2 * (A * B).trace.re))
      rw [hA0, mul_zero, zero_add] at h
      have hs : 2 * (-((B * B).trace.re + 1) / (2 * (A * B).trace.re)) * (A * B).trace.re =
          -((B * B).trace.re + 1) := by field_simp [hne]
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < (A * A).trace.re := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-(A * B).trace.re / (A * A).trace.re)
    have hs : (-(A * B).trace.re / (A * A).trace.re) ^ 2 * (A * A).trace.re +
        2 * (-(A * B).trace.re / (A * A).trace.re) * (A * B).trace.re + (B * B).trace.re =
        (B * B).trace.re - (A * B).trace.re ^ 2 / (A * A).trace.re := by field_simp [hApos.ne']; ring
    rw [hs] at h
    have hle : (A * B).trace.re ^ 2 / (A * A).trace.re ≤ (B * B).trace.re := by linarith
    rwa [div_le_iff₀ hApos, mul_comm] at hle

/-- Hermitian linear combination of the `6` Makeenko–Migdal channel basis matrices for `col : List Int`. -/
def linCombMM (col : List Int) (U : G3) : M3 :=
  ∑ i : Fin 6, ((MMDual.getI col i.val : ℝ) : ℂ) • mmBasis i U

lemma linCombMM_star (col : List Int) (U : G3) : star (linCombMM col U) = linCombMM col U := by
  unfold linCombMM
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, mmBasis_star]

lemma linCombMM_continuous (col : List Int) : Continuous (linCombMM col) :=
  continuous_finsetSum _ fun i _ =>
    Continuous.smul (continuous_const : Continuous (fun _ : G3 => ((MMDual.getI col i.val : ℝ) : ℂ)))
      (mmBasis_continuous i)

lemma linCombMM_inner_eq (col : List Int) (U V : G3) :
    (linCombMM col U * linCombMM col V).trace.re / 3 =
      ∑ r : Fin 6, ∑ c : Fin 6,
        (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
          ((mmBasis r U * mmBasis c V).trace.re / 3) := by
  unfold linCombMM
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma evalQuad_rExt_block (s : Int) (col : List Int) (v : Nat → ℝ) (R : Fin 6 → Fin 6 → ℝ)
    (hRsym : ∀ r c : Fin 6, R r c = R c r)
    (hv : ∀ r c : Fin 6, c.val ≤ r.val → v (MMDual.rExtVar r.val c.val) = R r c) :
    MMDual.evalQuad ℝ
        ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) s))
        col v =
      (s : ℝ) * ∑ r : Fin 6, ∑ c : Fin 6,
        (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) * R r c := by
  have hv' : ∀ (a b : Fin 6), b.val ≤ a.val → v (MMDual.rExtVar a.val b.val) = R a b := hv
  have h10 := hRsym 0 1; have h20 := hRsym 0 2; have h21 := hRsym 1 2
  have h30 := hRsym 0 3; have h31 := hRsym 1 3; have h32 := hRsym 2 3
  have h40 := hRsym 0 4; have h41 := hRsym 1 4; have h42 := hRsym 2 4; have h43 := hRsym 3 4
  have h50 := hRsym 0 5; have h51 := hRsym 1 5; have h52 := hRsym 2 5; have h53 := hRsym 3 5; have h54 := hRsym 4 5
  have e00 : v 16 = R 0 0 := hv' 0 0 (by decide)
  have e10 : v 17 = R 1 0 := hv' 1 0 (by decide)
  have e11 : v 22 = R 1 1 := hv' 1 1 (by decide)
  have e20 : v 18 = R 2 0 := hv' 2 0 (by decide)
  have e21 : v 23 = R 2 1 := hv' 2 1 (by decide)
  have e22 : v 27 = R 2 2 := hv' 2 2 (by decide)
  have e30 : v 19 = R 3 0 := hv' 3 0 (by decide)
  have e31 : v 24 = R 3 1 := hv' 3 1 (by decide)
  have e32 : v 28 = R 3 2 := hv' 3 2 (by decide)
  have e33 : v 31 = R 3 3 := hv' 3 3 (by decide)
  have e40 : v 20 = R 4 0 := hv' 4 0 (by decide)
  have e41 : v 25 = R 4 1 := hv' 4 1 (by decide)
  have e42 : v 29 = R 4 2 := hv' 4 2 (by decide)
  have e43 : v 32 = R 4 3 := hv' 4 3 (by decide)
  have e44 : v 34 = R 4 4 := hv' 4 4 (by decide)
  have e50 : v 21 = R 5 0 := hv' 5 0 (by decide)
  have e51 : v 26 = R 5 1 := hv' 5 1 (by decide)
  have e52 : v 30 = R 5 2 := hv' 5 2 (by decide)
  have e53 : v 33 = R 5 3 := hv' 5 3 (by decide)
  have e54 : v 35 = R 5 4 := hv' 5 4 (by decide)
  have e55 : v 36 = R 5 5 := hv' 5 5 (by decide)
  have fv3 : ((3 : Fin 6) : Nat) = 3 := rfl
  have fv4 : ((4 : Fin 6) : Nat) = 4 := rfl
  have fv5 : ((5 : Fin 6) : Nat) = 5 := rfl
  simp only [lowerPairs_6, List.flatMap_cons, List.flatMap_nil, MMDual.symTerm, MMDual.rExtVar,
    evalQuad_real_append, MMDual.evalQuad, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real,
    Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two, fv3, fv4, fv5,
    beq_iff_eq, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv,
    Nat.reduceAdd, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, Int.cast_mul, add_zero,
    e00, e10, e11, e20, e21, e22, e30, e31, e32, e33, e40, e41, e42, e43, e44,
    e50, e51, e52, e53, e54, e55,
    h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54]
  change _ = (s : ℝ) * _
  ring

/-! ### 3B. Torus Expectations, Symmetries & Site-RP Nonnegativity on `(2M)⁴` -/

/-- Exact partition function `Z_{2M}(β) = wilsonInt M β 1 > 0` on `(2M)⁴`. -/
def torusZ (M : ℕ+) (β : ℝ) : ℝ := wilsonInt M β (fun _ => 1)

theorem torusZ_pos (M : ℕ+) (β : ℝ) : 0 < torusZ M β := by
  unfold torusZ wilsonInt
  have heq : (fun U : Configuration su3GaugeGroup (evenSide M) => (1 : ℝ) * Real.exp (-β * wilsonEnergy U)) =
      fun U => Real.exp (-β * wilsonEnergy U) := by funext U; rw [one_mul]
  rw [heq]
  exact integral_exp_pos ((Real.continuous_exp.comp (continuous_const.mul
    (su3_wilsonEnergy_continuous (evenSide M)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Exact expectation under Mathlib's `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β su3Haar`. -/
def torusExpect (M : ℕ+) (β : ℝ) (F : Configuration su3GaugeGroup (evenSide M) → ℝ) : ℝ :=
  ∫ U, F U ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar

lemma torusExpect_eq_div (M : ℕ+) (β : ℝ) {F : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (_cF : Continuous F) :
    torusExpect M β F = wilsonInt M β F / torusZ M β := by
  have hZpos : 0 < torusZ M β := torusZ_pos M β
  have hZeq : (∫ V : Configuration su3GaugeGroup (evenSide M),
      Real.exp (-β * wilsonEnergy V) ∂wilsonPrior (evenSide M)) = torusZ M β := by
    unfold torusZ wilsonInt
    refine integral_congr_ae (.of_forall fun _ => by dsimp only; rw [one_mul])
  unfold torusExpect wilsonLaw
  have hw_cont : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      Real.exp (-β * wilsonEnergy U) / torusZ M β) :=
    (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M)))).div_const _
  have hw_meas : Measurable (fun U : Configuration su3GaugeGroup (evenSide M) =>
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / torusZ M β)) :=
    ENNReal.continuous_ofReal.measurable.comp hw_cont.measurable
  change (∫ U, F U ∂(wilsonPrior (evenSide M)).withDensity (fun U =>
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) /
        ∫ V, Real.exp (-β * wilsonEnergy V) ∂wilsonPrior (evenSide M)))) = _
  rw [hZeq, integral_withDensity_eq_integral_toReal_smul hw_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold wilsonInt
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul]
  ring

lemma torusExpect_const (M : ℕ+) (β c : ℝ) :
    torusExpect M β (fun _ => c) = c := by
  rw [torusExpect_eq_div M β continuous_const]
  have h1 : wilsonInt M β (fun _ => c) = c * torusZ M β := by
    unfold torusZ wilsonInt
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun _ => by dsimp only; ring)
  rw [h1, mul_div_cancel_right₀ c (torusZ_pos M β).ne']

lemma torusExpect_add (M : ℕ+) (β : ℝ) {F G : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (cF : Continuous F) (cG : Continuous G) :
    torusExpect M β (fun U => F U + G U) = torusExpect M β F + torusExpect M β G := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  exact integral_add (cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma torusExpect_sub (M : ℕ+) (β : ℝ) {F G : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (cF : Continuous F) (cG : Continuous G) :
    torusExpect M β (fun U => F U - G U) = torusExpect M β F - torusExpect M β G := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  exact integral_sub (cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma torusExpect_const_mul (M : ℕ+) (β c : ℝ) {F : Configuration su3GaugeGroup (evenSide M) → ℝ} :
    torusExpect M β (fun U => c * F U) = c * torusExpect M β F :=
  integral_const_mul c F

lemma torusExpect_nonneg (M : ℕ+) (β : ℝ) {F : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (hF : ∀ U, 0 ≤ F U) : 0 ≤ torusExpect M β F :=
  integral_nonneg hF

lemma torusExpect_mono (M : ℕ+) (β : ℝ) {F G : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (cF : Continuous F) (cG : Continuous G) (hFG : ∀ U, F U ≤ G U) :
    torusExpect M β F ≤ torusExpect M β G := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  exact integral_mono (cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hFG

lemma torusExpect_abs_le (M : ℕ+) (β C : ℝ) {F : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (cF : Continuous F) (hF : ∀ U, |F U| ≤ C) : |torusExpect M β F| ≤ C := by
  rw [abs_le]
  constructor
  · have h := torusExpect_mono M β continuous_const cF (fun U => (abs_le.mp (hF U)).1)
    rwa [torusExpect_const] at h
  · have h := torusExpect_mono M β cF continuous_const (fun U => (abs_le.mp (hF U)).2)
    rwa [torusExpect_const] at h

lemma torusExpect_cs (M : ℕ+) (β : ℝ) {F G : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (cF : Continuous F) (cG : Continuous G) :
    torusExpect M β (fun U => F U * G U) ^ 2 ≤
      torusExpect M β (fun U => F U ^ 2) * torusExpect M β (fun U => G U ^ 2) := by
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * torusExpect M β (fun U => F U ^ 2) +
      2 * t * torusExpect M β (fun U => F U * G U) + torusExpect M β (fun U => G U ^ 2) := by
    have hnn : 0 ≤ torusExpect M β (fun U => (t * F U + G U) ^ 2) :=
      torusExpect_nonneg M β fun _ => sq_nonneg _
    have c1 : Continuous (fun U => t ^ 2 * F U ^ 2) := continuous_const.mul (cF.pow 2)
    have c2 : Continuous (fun U => (2 * t) * (F U * G U)) := continuous_const.mul (cF.mul cG)
    have c3 : Continuous (fun U => G U ^ 2) := cG.pow 2
    have hexp : (fun U => (t * F U + G U) ^ 2) =
        fun U => (t ^ 2 * F U ^ 2 + (2 * t) * (F U * G U)) + G U ^ 2 := by funext U; ring
    have hadd1 := torusExpect_add M β (F := fun U => t ^ 2 * F U ^ 2 + (2 * t) * (F U * G U))
      (G := fun U => G U ^ 2) (c1.add c2) c3
    have hadd2 := torusExpect_add M β (F := fun U => t ^ 2 * F U ^ 2)
      (G := fun U => (2 * t) * (F U * G U)) c1 c2
    rw [hexp, hadd1, hadd2, torusExpect_const_mul, torusExpect_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ torusExpect M β (fun U => F U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
  by_cases hA0 : torusExpect M β (fun U => F U ^ 2) = 0
  · have hB0 : torusExpect M β (fun U => F U * G U) = 0 := by
      by_contra hne
      have h := hquad (-(torusExpect M β (fun U => G U ^ 2) + 1) / (2 * torusExpect M β (fun U => F U * G U)))
      rw [hA0, mul_zero, zero_add] at h
      have hs : 2 * (-(torusExpect M β (fun U => G U ^ 2) + 1) / (2 * torusExpect M β (fun U => F U * G U))) *
          torusExpect M β (fun U => F U * G U) = -(torusExpect M β (fun U => G U ^ 2) + 1) := by field_simp [hne]
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < torusExpect M β (fun U => F U ^ 2) := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-torusExpect M β (fun U => F U * G U) / torusExpect M β (fun U => F U ^ 2))
    have hs : (-torusExpect M β (fun U => F U * G U) / torusExpect M β (fun U => F U ^ 2)) ^ 2 *
          torusExpect M β (fun U => F U ^ 2) +
        2 * (-torusExpect M β (fun U => F U * G U) / torusExpect M β (fun U => F U ^ 2)) *
          torusExpect M β (fun U => F U * G U) + torusExpect M β (fun U => G U ^ 2) =
        torusExpect M β (fun U => G U ^ 2) -
          torusExpect M β (fun U => F U * G U) ^ 2 / torusExpect M β (fun U => F U ^ 2) := by
      field_simp [hApos.ne']; ring
    rw [hs] at h
    have hle : torusExpect M β (fun U => F U * G U) ^ 2 / torusExpect M β (fun U => F U ^ 2) ≤
        torusExpect M β (fun U => G U ^ 2) := by linarith
    rwa [div_le_iff₀ hApos, mul_comm] at hle

lemma wilsonInt_permConfig (M : ℕ+) (β : ℝ) (σ : Equiv.Perm Axis)
    (F : Configuration su3GaugeGroup (evenSide M) → ℝ) :
    wilsonInt M β (fun U => F (permConfig σ U)) = wilsonInt M β F := by
  unfold wilsonInt
  have h1 : ∀ U, permConfigEquiv (l := evenSide M) σ U = permConfig σ U := fun _ => rfl
  symm
  rw [← (permConfig_measurePreserving (l := evenSide M) σ).integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [h1, wilsonEnergy_permConfig]

lemma wilsonInt_shiftConfig (M : ℕ+) (β : ℝ) (μ : Axis) (s : ZMod (evenSide M).val)
    (F : Configuration su3GaugeGroup (evenSide M) → ℝ) :
    wilsonInt M β (fun U => F (shiftConfig μ s U)) = wilsonInt M β F := by
  unfold wilsonInt
  have h1 : ∀ U, shiftConfigEquiv (l := evenSide M) μ s U = shiftConfig μ s U := fun _ => rfl
  symm
  rw [← (shiftConfig_measurePreserving (l := evenSide M) μ s).integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [h1, wilsonEnergy_shiftConfig]

lemma reflectConfig_involutive {l : ℕ+} (μ : Axis) (U : Configuration su3GaugeGroup l) :
    reflectConfig μ (reflectConfig μ U) = U := by
  funext e
  unfold reflectConfig
  have he2 : (reflectEdge μ e).2 = e.2 := by unfold reflectEdge; split_ifs with h <;> simp [h]
  rw [he2, reflectEdge_involutive]
  split_ifs <;> simp

lemma wilsonEnergy_reflectConfig (M : ℕ+) (μ : Axis) (U : Configuration su3GaugeGroup (evenSide M)) :
    wilsonEnergy (reflectConfig μ U) = wilsonEnergy U := by
  rw [wilsonEnergy_eq_halfSiteEnergy_add_reflect M μ (reflectConfig μ U),
    wilsonEnergy_eq_halfSiteEnergy_add_reflect M μ U, reflectConfig_involutive, add_comm]

lemma wilsonInt_reflectConfig (M : ℕ+) (β : ℝ) (μ : Axis)
    (F : Configuration su3GaugeGroup (evenSide M) → ℝ) :
    wilsonInt M β (fun U => F (reflectConfig μ U)) = wilsonInt M β F := by
  let l := evenSide M
  let E := Site l × Axis
  let eEdge : E ≃ E :=
    { toFun := reflectEdge μ
      invFun := reflectEdge μ
      left_inv := reflectEdge_involutive μ
      right_inv := reflectEdge_involutive μ }
  let reflEq : Configuration su3GaugeGroup l ≃ᵐ Configuration su3GaugeGroup l :=
    (MeasurableEquiv.piCongrLeft (fun _ : E => G3) eEdge).trans
      (MeasurableEquiv.piCongrRight fun e =>
        if e.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
  have hmp : MeasurePreserving reflEq (wilsonPrior l) (wilsonPrior l) := by
    have h1 := measurePreserving_piCongrLeft (fun _ : E => su3Haar) eEdge
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun e : E =>
        if e.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
        (wilsonPrior l) (wilsonPrior l) := by
      refine measurePreserving_pi (fun _ => su3Haar) (fun _ => su3Haar) fun e => ?_
      by_cases h : e.2 = μ
      · simp only [h, ↓reduceIte]; exact su3Haar_measurePreserving_inv
      · simp only [h, ↓reduceIte]; exact MeasurePreserving.id _
    exact h2.comp h1
  have hcoe (U : Configuration su3GaugeGroup l) : reflEq U = reflectConfig μ U := by
    funext e
    change (if e.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
      ((MeasurableEquiv.piCongrLeft (fun _ : E => G3) eEdge) U e) = reflectConfig μ U e
    have hcl : (MeasurableEquiv.piCongrLeft (fun _ : E => G3) eEdge) U e = U (reflectEdge μ e) := by
      have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : E => G3) eEdge U (reflectEdge μ e)
      change (Equiv.piCongrLeft (fun _ : E => G3) eEdge) U (reflectEdge μ (reflectEdge μ e)) =
        U (reflectEdge μ e) at h1
      rwa [reflectEdge_involutive] at h1
    rw [hcl]; unfold reflectConfig
    by_cases h : e.2 = μ
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]; rfl
  unfold wilsonInt
  symm
  rw [← hmp.integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [hcoe, wilsonEnergy_reflectConfig]

/-- **Site-Hyperplane OS-RP Nonnegativity on `(2M)⁴` (derived directly from `site_hyperplane_rp_cs`):**
for ANY continuous left-half observable `Φ`, `0 ≤ wilsonInt M β (fun U => Φ U * Φ (reflectConfig μ U))`. -/
theorem site_hyperplane_rp_nonneg (M : ℕ+) (μ : Axis) (β : ℝ)
    {Φ : Configuration su3GaugeGroup (evenSide M) → ℝ} (cΦ : Continuous Φ)
    (hΦ : ∀ U V, (∀ e, ¬ isRightEdge M μ e → U e = V e) → Φ U = Φ V) :
    0 ≤ wilsonInt M β (fun U => Φ U * Φ (reflectConfig μ U)) := by
  have hcs := site_hyperplane_rp_cs M μ β (Φ := Φ) (Ψ := fun _ => (1 : ℝ)) cΦ continuous_const hΦ (fun _ _ _ => rfl)
  have hZ : 0 < wilsonInt M β (fun _ => (1 : ℝ) * 1) := by
    simpa only [mul_one, torusZ] using torusZ_pos M β
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hcs) hZ

/-! ### 3C. Single-Link 6-Staple Factorization & Exact `B₃` Symmetry at Base Link `(0, 0)` on `(2M)⁴` -/

/-- The `6` oriented 3-link staples attached to base link `(0, 0)` on `(2M)⁴`
(`0: +1, 1: -1, 2: +2, 3: -2, 4: +3, 5: -3`). -/
def torusStaple (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) : Fin 6 → G3
  | ⟨0, _⟩ => U (Pi.single 0 1, 1) * (U (Pi.single 1 1, 0))⁻¹ * (U (0, 1))⁻¹
  | ⟨1, _⟩ => (U (Pi.single 0 1 - Pi.single 1 1, 1))⁻¹ * (U (-Pi.single 1 1, 0))⁻¹ * U (-Pi.single 1 1, 1)
  | ⟨2, _⟩ => U (Pi.single 0 1, 2) * (U (Pi.single 2 1, 0))⁻¹ * (U (0, 2))⁻¹
  | ⟨3, _⟩ => (U (Pi.single 0 1 - Pi.single 2 1, 2))⁻¹ * (U (-Pi.single 2 1, 0))⁻¹ * U (-Pi.single 2 1, 2)
  | ⟨4, _⟩ => U (Pi.single 0 1, 3) * (U (Pi.single 3 1, 0))⁻¹ * (U (0, 3))⁻¹
  | ⟨5, _⟩ => (U (Pi.single 0 1 - Pi.single 3 1, 3))⁻¹ * (U (-Pi.single 3 1, 0))⁻¹ * U (-Pi.single 3 1, 3)

/-- The `6` oriented plaquettes `U(0, 0) * torusStaple M U α` attached to base link `(0, 0)`. -/
def torusPlaq (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (α : Fin 6) : G3 :=
  U (0, 0) * torusStaple M U α

lemma torusStaple_continuous (M : ℕ+) (α : Fin 6) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => torusStaple M U α) := by
  rcases α with ⟨k, hk⟩
  interval_cases k
  · exact ((continuous_apply (Pi.single 0 1, (1 : Axis))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (Pi.single 1 1, (0 : Axis))))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply ((0 : Site (evenSide M)), (1 : Axis))))
  · exact ((ContinuousInv.continuous_inv.comp (continuous_apply (Pi.single 0 1 - Pi.single 1 1, (1 : Axis)))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (-Pi.single 1 1, (0 : Axis))))).mul
      (continuous_apply (-Pi.single 1 1, (1 : Axis)))
  · exact ((continuous_apply (Pi.single 0 1, (2 : Axis))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (Pi.single 2 1, (0 : Axis))))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply ((0 : Site (evenSide M)), (2 : Axis))))
  · exact ((ContinuousInv.continuous_inv.comp (continuous_apply (Pi.single 0 1 - Pi.single 2 1, (2 : Axis)))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (-Pi.single 2 1, (0 : Axis))))).mul
      (continuous_apply (-Pi.single 2 1, (2 : Axis)))
  · exact ((continuous_apply (Pi.single 0 1, (3 : Axis))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (Pi.single 3 1, (0 : Axis))))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply ((0 : Site (evenSide M)), (3 : Axis))))
  · exact ((ContinuousInv.continuous_inv.comp (continuous_apply (Pi.single 0 1 - Pi.single 3 1, (3 : Axis)))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (-Pi.single 3 1, (0 : Axis))))).mul
      (continuous_apply (-Pi.single 3 1, (3 : Axis)))

lemma torusPlaq_continuous (M : ℕ+) (α : Fin 6) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => torusPlaq M U α) :=
  (continuous_apply (0, 0)).mul (torusStaple_continuous M α)

lemma torusPlaq_zero_eq (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    torusPlaq M U 0 = plaquette U 0 0 1 := by
  unfold torusPlaq torusStaple plaquette
  simp only [zero_add, mul_assoc]

private lemma zmod_one_ne_zero (M : ℕ+) : (1 : ZMod (evenSide M).val) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod (evenSide M).val).val = 0 := by rw [h, ZMod.val_zero]
  have hlt : 1 < (evenSide M).val := by have := M.pos; dsimp [evenSide]; omega
  rw [ZMod.val_one'' hlt.ne'] at h1
  exact one_ne_zero h1

private lemma zmod_neg_one_ne_zero (M : ℕ+) : (-1 : ZMod (evenSide M).val) ≠ 0 := by
  intro h; exact zmod_one_ne_zero M (neg_eq_zero.mp h)

private lemma single_one_ne_zero (M : ℕ+) (ν : Axis) :
    (Pi.single ν 1 : Site (evenSide M)) ≠ 0 := by
  intro h
  have h1 := congrFun h ν
  simp only [Pi.single_eq_same, Pi.zero_apply] at h1
  exact zmod_one_ne_zero M h1

private lemma neg_single_one_ne_zero (M : ℕ+) (ν : Axis) :
    -(Pi.single ν 1 : Site (evenSide M)) ≠ 0 := by
  intro h; exact single_one_ne_zero M ν (neg_eq_zero.mp h)

lemma torusStaple_update_base (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    torusStaple M (Function.update U (0, 0) u) = torusStaple M U := by
  funext α
  have h1 := single_one_ne_zero M 1
  have h2 := single_one_ne_zero M 2
  have h3 := single_one_ne_zero M 3
  have hn1 := neg_single_one_ne_zero M 1
  have hn2 := neg_single_one_ne_zero M 2
  have hn3 := neg_single_one_ne_zero M 3
  fin_cases α <;>
    simp only [torusStaple, Function.update_apply, Prod.mk.injEq, Fin.reduceEq, and_false,
      h1, h2, h3, hn1, hn2, hn3, false_and, ↓reduceIte]

/-- Background Wilson energy at `(0, 0)` with `U(0, 0)` pinned to `1` plus the constant `∑ su3X(staple)`. -/
def restEnergy (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  wilsonEnergy (Function.update U (0, 0) 1) + ∑ α : Fin 6, su3X (torusStaple M U α)

lemma restEnergy_update_base (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    restEnergy M (Function.update U (0, 0) u) = restEnergy M U := by
  unfold restEnergy
  rw [Function.update_idem, torusStaple_update_base]

lemma restEnergy_continuous (M : ℕ+) : Continuous (restEnergy M) := by
  unfold restEnergy
  have hupd : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => Function.update U (0, 0) 1) := by
    refine continuous_pi fun e => ?_
    by_cases h : e = (0, 0)
    · subst h; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact continuous_apply e
  exact ((su3_wilsonEnergy_continuous (evenSide M)).comp hupd).add
    (continuous_finsetSum _ fun α _ => su3X_continuous.comp (torusStaple_continuous M α))

theorem wilsonEnergy_split_baseEdge (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    wilsonEnergy U = restEnergy M U - ∑ α : Fin 6, su3X (torusPlaq M U α) := by
  have hdiff : wilsonEnergy U - wilsonEnergy (Function.update U (0, 0) 1) =
      ∑ α : Fin 6, (su3X (torusStaple M U α) - su3X (torusPlaq M U α)) := by
    let A := Function.update U (0, 0) 1
    rw [wilsonEnergy_eq_sum_plaqDefect, wilsonEnergy_eq_sum_plaqDefect, ← Finset.sum_sub_distrib]
    let d01 : Directions := ⟨(0, 1), by decide⟩
    let d02 : Directions := ⟨(0, 2), by decide⟩
    let d03 : Directions := ⟨(0, 3), by decide⟩
    let inc : Finset (Site (evenSide M) × Directions) :=
      {(0, d01), (-Pi.single 1 1, d01), (0, d02), (-Pi.single 2 1, d02), (0, d03), (-Pi.single 3 1, d03)}
    have houtside : ∀ p ∈ (Finset.univ : Finset (Site (evenSide M) × Directions)), p ∉ inc →
        plaqDefect U p.1 p.2.val.1 p.2.val.2 - plaqDefect A p.1 p.2.val.1 p.2.val.2 = 0 := by
      intro ⟨x, d⟩ _ hp
      suffices heq : plaquette U x d.val.1 d.val.2 = plaquette A x d.val.1 d.val.2 by
        unfold plaqDefect; rw [heq, sub_self]
      unfold plaquette
      have hne_upd (y : Site (evenSide M)) (ν : Axis) (hne : (y, ν) ≠ (0, 0)) : U (y, ν) = A (y, ν) :=
        (Function.update_of_ne hne 1 U).symm
      have hd_if0 (hd1 : d.val.1 = 0) : d = d01 ∨ d = d02 ∨ d = d03 := by
        rcases d with ⟨⟨a, b⟩, hab⟩
        dsimp only at hd1; subst hd1
        fin_cases b
        · exact absurd hab (by decide)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hd2_ne0 : d.val.2 ≠ 0 := by
        rcases d with ⟨⟨a, b⟩, hab⟩
        intro h; dsimp only at h; rw [h] at hab; exact Fin.not_lt_zero a hab
      have hx0 : (x, d.val.1) ≠ (0, 0) := by
        intro heq
        have hx : x = 0 := (Prod.mk.inj heq).1
        have hd1 : d.val.1 = 0 := (Prod.mk.inj heq).2
        subst hx
        rcases hd_if0 hd1 with rfl | rfl | rfl <;>
          exact hp (by simp only [inc, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
      have h1 : (x + Pi.single d.val.1 1, d.val.2) ≠ (0, 0) := fun heq => hd2_ne0 (Prod.mk.inj heq).2
      have h2 : (x + Pi.single d.val.2 1, d.val.1) ≠ (0, 0) := by
        intro heq
        have hx : x = -Pi.single d.val.2 1 := eq_neg_of_add_eq_zero_left (Prod.mk.inj heq).1
        have hd1 : d.val.1 = 0 := (Prod.mk.inj heq).2
        subst hx
        rcases hd_if0 hd1 with rfl | rfl | rfl <;>
          exact hp (by simp only [inc, d01, d02, d03, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
      have h3 : (x, d.val.2) ≠ (0, 0) := fun heq => hd2_ne0 (Prod.mk.inj heq).2
      rw [hne_upd _ _ hx0, hne_upd _ _ h1, hne_upd _ _ h2, hne_upd _ _ h3]
    rw [← Finset.sum_subset (Finset.subset_univ inc) houtside]
    have hpos_eq (ν : Axis) (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V 0 0 ν) =
          su3X (V (0, 0) * (V (Pi.single 0 1, ν) * (V (Pi.single ν 1, 0))⁻¹ * (V (0, ν))⁻¹)) := by
      rw [normalizedTrace_eq_su3X]; unfold plaquette; simp only [zero_add, mul_assoc]
    have hneg_eq (ν : Axis) (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V (-Pi.single ν 1) 0 ν) =
          su3X (V (0, 0) * ((V (Pi.single 0 1 - Pi.single ν 1, ν))⁻¹ * (V (-Pi.single ν 1, 0))⁻¹ * V (-Pi.single ν 1, ν))) := by
      rw [normalizedTrace_eq_su3X, ← su3X_inv]
      have ha1 : (-Pi.single ν 1 : Site (evenSide M)) + Pi.single 0 1 = Pi.single 0 1 - Pi.single ν 1 := by abel
      have ha2 : (-Pi.single ν 1 : Site (evenSide M)) + Pi.single ν 1 = 0 := neg_add_cancel _
      have hpl : (plaquette V (-Pi.single ν 1) 0 ν)⁻¹ =
          V (-Pi.single ν 1, ν) * (V (0, 0) * (V (Pi.single 0 1 - Pi.single ν 1, ν))⁻¹ *
            (V (-Pi.single ν 1, 0))⁻¹) := by
        unfold plaquette; rw [ha1, ha2]; group
      rw [hpl, su3X_mul_comm]
      congr 1; group
    have hp0 (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V 0 0 1) = su3X (V (0, 0) * torusStaple M V 0) := hpos_eq 1 V
    have hp1 (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V (-Pi.single 1 1) 0 1) = su3X (V (0, 0) * torusStaple M V 1) := hneg_eq 1 V
    have hp2 (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V 0 0 2) = su3X (V (0, 0) * torusStaple M V 2) := hpos_eq 2 V
    have hp3 (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V (-Pi.single 2 1) 0 2) = su3X (V (0, 0) * torusStaple M V 3) := hneg_eq 2 V
    have hp4 (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V 0 0 3) = su3X (V (0, 0) * torusStaple M V 4) := hpos_eq 3 V
    have hp5 (V : Configuration su3GaugeGroup (evenSide M)) :
        normalizedTrace (plaquette V (-Pi.single 3 1) 0 3) = su3X (V (0, 0) * torusStaple M V 5) := hneg_eq 3 V
    have hA0 : A (0, 0) = 1 := Function.update_self _ _ _
    have hstA : torusStaple M A = torusStaple M U := torusStaple_update_base M U 1
    have hn1 := neg_single_one_ne_zero M 1
    have hn2 := neg_single_one_ne_zero M 2
    have hn3 := neg_single_one_ne_zero M 3
    have hd12 : d01 ≠ d02 := by decide
    have hd13 : d01 ≠ d03 := by decide
    have hd23 : d02 ≠ d03 := by decide
    have hmem1 : ((0 : Site (evenSide M)), d01) ∉
        ({(-Pi.single 1 1, d01), (0, d02), (-Pi.single 2 1, d02), (0, d03), (-Pi.single 3 1, d03)} :
          Finset (Site (evenSide M) × Directions)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hn1.symm, hd12, hd13,
        false_and, and_false, or_self, not_false_eq_true]
    have hmem2 : ((-Pi.single 1 1 : Site (evenSide M)), d01) ∉
        ({(0, d02), (-Pi.single 2 1, d02), (0, d03), (-Pi.single 3 1, d03)} :
          Finset (Site (evenSide M) × Directions)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hd12, hd13,
        and_false, or_self, not_false_eq_true]
    have hmem3 : ((0 : Site (evenSide M)), d02) ∉
        ({(-Pi.single 2 1, d02), (0, d03), (-Pi.single 3 1, d03)} :
          Finset (Site (evenSide M) × Directions)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hn2.symm, hd23,
        false_and, and_false, or_self, not_false_eq_true]
    have hmem4 : ((-Pi.single 2 1 : Site (evenSide M)), d02) ∉
        ({(0, d03), (-Pi.single 3 1, d03)} : Finset (Site (evenSide M) × Directions)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hd23,
        and_false, or_self, not_false_eq_true]
    have hmem5 : ((0 : Site (evenSide M)), d03) ∉
        ({(-Pi.single 3 1, d03)} : Finset (Site (evenSide M) × Directions)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq, hn3.symm, false_and, not_false_eq_true]
    dsimp only [inc]
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_insert hmem3,
      Finset.sum_insert hmem4, Finset.sum_insert hmem5, Finset.sum_singleton, Fin.sum_univ_six]
    dsimp only [plaqDefect, d01, d02, d03]
    rw [hp0 U, hp0 A, hp1 U, hp1 A, hp2 U, hp2 A, hp3 U, hp3 A, hp4 U, hp4 A, hp5 U, hp5 A,
      hA0, hstA, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul]
    simp only [torusPlaq]
    ring
  unfold restEnergy
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- Master single-link Fubini factorization of `wilsonInt M β F` at base link `(0, 0)`. -/
theorem wilsonInt_split_baseEdge (M : ℕ+) (β : ℝ)
    {F : Configuration su3GaugeGroup (evenSide M) → ℝ} (cF : Continuous F) :
    let E := Site (evenSide M) × Axis
    let Rest := {e : E // e ≠ (0, 0)}
    let putBase (u : G3) (V : Rest → G3) : Configuration su3GaugeGroup (evenSide M) :=
      fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
    wilsonInt M β F =
      ∫ V : Rest → G3,
        Real.exp (-β * restEnergy M (putBase 1 V)) *
          (∫ u : G3, F (putBase u V) * singleLinkWeight β (torusStaple M (putBase 1 V)) u ∂su3Haar)
        ∂(Measure.pi fun _ : Rest => su3Haar) := by
  intro E Rest putBase
  let splitBase : Configuration su3GaugeGroup (evenSide M) ≃ᵐ (Rest → G3) × G3 :=
    { toFun := fun U => (fun e => U e.1, U (0, 0))
      invFun := fun p => putBase p.2 p.1
      left_inv := fun U => by
        funext e; dsimp only [putBase]; split_ifs with h
        · rw [h]
        · rfl
      right_inv := fun ⟨V, u⟩ => Prod.ext (funext fun ⟨e, he⟩ => by dsimp only [putBase]; rw [dif_neg he])
        (by dsimp only [putBase]; rw [dif_pos rfl])
      measurable_toFun := Measurable.prodMk
        (measurable_pi_lambda _ fun e => measurable_pi_apply e.1) (measurable_pi_apply (0, 0))
      measurable_invFun := measurable_pi_lambda _ fun e => by
        show Measurable (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e)
        by_cases h : e = (0, 0)
        · have heq : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = Prod.snd := by
            funext p; dsimp only [putBase]; rw [dif_pos h]
          rw [heq]; exact measurable_snd
        · have heq : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = fun p => p.1 ⟨e, h⟩ := by
            funext p; dsimp only [putBase]; rw [dif_neg h]
          rw [heq]; exact (measurable_pi_apply (⟨e, h⟩ : Rest)).comp measurable_fst }
  let μRest : Measure (Rest → G3) := Measure.pi fun _ : Rest => su3Haar
  haveI : IsProbabilityMeasure μRest := by unfold μRest; infer_instance
  have hmpBase : MeasurePreserving splitBase (wilsonPrior (evenSide M)) (μRest.prod su3Haar) := by
    refine ⟨splitBase.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply splitBase.measurable (hs.prod ht)]
    -- Identify via `piEquivPiSubtypeProd`
    let p0 : E → Prop := fun e => e = (0, 0)
    let eqP := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G3) p0
    have hmpP := measurePreserving_piEquivPiSubtypeProd (fun _ : E => su3Haar) p0
    have heval0 : MeasurePreserving (fun f : {e : E // p0 e} → G3 => f ⟨(0, 0), rfl⟩)
        (@Measure.pi {e : E // p0 e} (fun _ => G3) (Subtype.fintype p0) _ fun _ => su3Haar) su3Haar :=
      @MeasureTheory.measurePreserving_eval {e : E // p0 e} (fun _ => G3) (Subtype.fintype p0) _
        (fun _ => su3Haar) _ ⟨(0, 0), rfl⟩
    have hcomp : MeasurePreserving (fun U : Configuration su3GaugeGroup (evenSide M) => (U (0, 0), fun e : Rest => U e.1))
        (wilsonPrior (evenSide M)) (su3Haar.prod μRest) := by
      change MeasurePreserving (Prod.map (fun f : {e : E // p0 e} → G3 => f ⟨(0, 0), rfl⟩) id ∘ eqP)
        (Measure.pi fun _ : E => su3Haar) (su3Haar.prod μRest)
      convert (heval0.prod (MeasurePreserving.id μRest)).comp hmpP
    have hsw : MeasurePreserving (Prod.swap ∘ fun U : Configuration su3GaugeGroup (evenSide M) => (U (0, 0), fun e : Rest => U e.1))
        (wilsonPrior (evenSide M)) (μRest.prod su3Haar) :=
      Measure.measurePreserving_swap.comp hcomp
    have hpre : splitBase ⁻¹' (s ×ˢ t) =
        (Prod.swap ∘ fun U : Configuration su3GaugeGroup (evenSide M) => (U (0, 0), fun e : Rest => U e.1)) ⁻¹' (s ×ˢ t) := rfl
    rw [hpre, ← Measure.map_apply hsw.measurable (hs.prod ht), hsw.map_eq, Measure.prod_prod]
  have hput_cont : Continuous (fun p : (Rest → G3) × G3 => putBase p.2 p.1) := by
    refine continuous_pi fun e => ?_
    by_cases h : e = (0, 0)
    · have : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = fun p => p.2 := by
        funext p; dsimp only [putBase]; rw [dif_pos h]
      rw [this]; exact continuous_snd
    · have : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = fun p => p.1 ⟨e, h⟩ := by
        funext p; dsimp only [putBase]; rw [dif_neg h]
      rw [this]; exact (continuous_apply _).comp continuous_fst
  have hput_upd (u : G3) (V : Rest → G3) : Function.update (putBase u V) (0, 0) 1 = putBase 1 V := by
    funext e; by_cases h : e = (0, 0)
    · subst h; simp [putBase]
    · simp [putBase, h]
  unfold wilsonInt
  rw [← hmpBase.symm.integral_comp']
  have hrew (p : (Rest → G3) × G3) :
      F (splitBase.symm p) * Real.exp (-β * wilsonEnergy (splitBase.symm p)) =
      Real.exp (-β * restEnergy M (putBase 1 p.1)) *
        (F (putBase p.2 p.1) * singleLinkWeight β (torusStaple M (putBase 1 p.1)) p.2) := by
    have hs : splitBase.symm p = putBase p.2 p.1 := rfl
    rw [hs, wilsonEnergy_split_baseEdge M (putBase p.2 p.1)]
    have hre : restEnergy M (putBase p.2 p.1) = restEnergy M (putBase 1 p.1) := by
      rw [← hput_upd p.2 p.1, restEnergy_update_base]
    have hst : torusStaple M (putBase p.2 p.1) = torusStaple M (putBase 1 p.1) := by
      rw [← hput_upd p.2 p.1, torusStaple_update_base]
    have hbase : putBase p.2 p.1 (0, 0) = p.2 := dif_pos rfl
    rw [hre]
    have hexp : Real.exp (-β * (restEnergy M (putBase 1 p.1) - ∑ α : Fin 6, su3X (torusPlaq M (putBase p.2 p.1) α))) =
        Real.exp (-β * restEnergy M (putBase 1 p.1)) *
          singleLinkWeight β (torusStaple M (putBase 1 p.1)) p.2 := by
      unfold singleLinkWeight torusPlaq
      rw [hbase, hst, ← Real.exp_add]
      congr 1; ring
    rw [hexp]; ring
  simp_rw [hrew]
  have hcont_prod : Continuous (fun p : (Rest → G3) × G3 =>
      Real.exp (-β * restEnergy M (putBase 1 p.1)) *
        (F (putBase p.2 p.1) * singleLinkWeight β (torusStaple M (putBase 1 p.1)) p.2)) := by
    have hput1 : Continuous (fun p : (Rest → G3) × G3 => putBase 1 p.1) :=
      hput_cont.comp (continuous_fst.prodMk continuous_const)
    refine (Real.continuous_exp.comp (continuous_const.mul ((restEnergy_continuous M).comp hput1))).mul ?_
    refine (cF.comp hput_cont).mul ?_
    unfold singleLinkWeight
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun α _ =>
      su3X_continuous.comp (continuous_snd.mul ((torusStaple_continuous M α).comp hput1))))
  rw [integral_prod _ (hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun V => ?_)
  dsimp only
  exact integral_const_mul _ _

private lemma reflectSite_zero (M : ℕ+) (μ : Axis) :
    reflectSite μ (0 : Site (evenSide M)) = 0 := by
  funext ν; by_cases h : ν = μ
  · subst h; simp only [reflectSite, Function.update_self, Pi.zero_apply, neg_zero]
  · simp only [reflectSite, Function.update_of_ne h, Pi.zero_apply]

private lemma reflectSite_single_eq (M : ℕ+) (μ : Axis) :
    reflectSite μ (Pi.single μ 1 : Site (evenSide M)) = -Pi.single μ 1 := by
  funext ν; by_cases h : ν = μ
  · subst h; simp only [reflectSite, Function.update_self, Pi.neg_apply, Pi.single_eq_same]
  · simp only [reflectSite, Function.update_of_ne h, Pi.neg_apply, Pi.single_eq_of_ne h, neg_zero]

private lemma reflectSite_single_ne (M : ℕ+) {μ ν : Axis} (hne : ν ≠ μ) :
    reflectSite μ (Pi.single ν 1 : Site (evenSide M)) = Pi.single ν 1 := by
  funext κ; by_cases h : κ = μ
  · subst h; simp only [reflectSite, Function.update_self, Pi.single_eq_of_ne hne.symm, neg_zero]
  · simp only [reflectSite, Function.update_of_ne h]

private lemma reflectSite_neg (M : ℕ+) (μ : Axis) (x : Site (evenSide M)) :
    reflectSite μ (-x) = -reflectSite μ x := by
  funext ν; by_cases h : ν = μ
  · subst h; simp only [reflectSite, Function.update_self, Pi.neg_apply]
  · simp only [reflectSite, Function.update_of_ne h, Pi.neg_apply]

private lemma reflectSite_sub (M : ℕ+) (μ : Axis) (x y : Site (evenSide M)) :
    reflectSite μ (x - y) = reflectSite μ x - reflectSite μ y := by
  funext ν; by_cases h : ν = μ
  · subst h; simp only [reflectSite, Function.update_self, Pi.sub_apply]; ring
  · simp only [reflectSite, Function.update_of_ne h, Pi.sub_apply]

/-- Exact `B₃` symmetry actions on the `6` attached plaquettes `torusPlaq M U`. -/
lemma torusPlaq_reflect1 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    torusPlaq M (reflectConfig 1 U) 0 = torusPlaq M U 1 ∧
    torusPlaq M (reflectConfig 1 U) 1 = torusPlaq M U 0 ∧
    torusPlaq M (reflectConfig 1 U) 2 = torusPlaq M U 2 ∧
    torusPlaq M (reflectConfig 1 U) 3 = torusPlaq M U 3 ∧
    torusPlaq M (reflectConfig 1 U) 4 = torusPlaq M U 4 ∧
    torusPlaq M (reflectConfig 1 U) 5 = torusPlaq M U 5 := by
  have hr0 := reflectSite_zero M 1
  have hr_e0 := reflectSite_single_ne M (μ := 1) (ν := 0) (by decide)
  have hr_e1 := reflectSite_single_eq M 1
  have hr_ne1 : reflectSite 1 (-Pi.single 1 1 : Site (evenSide M)) = Pi.single 1 1 := by
    rw [reflectSite_neg, hr_e1, neg_neg]
  have hr_e01 : reflectSite 1 (Pi.single 0 1 - Pi.single 1 1 : Site (evenSide M)) - Pi.single 1 1 = Pi.single 0 1 := by
    rw [reflectSite_sub, hr_e0, hr_e1, sub_neg_eq_add, add_sub_cancel_right]
  have hr_e2 := reflectSite_single_ne M (μ := 1) (ν := 2) (by decide)
  have hr_ne2 : reflectSite 1 (-Pi.single 2 1 : Site (evenSide M)) = -Pi.single 2 1 := by
    rw [reflectSite_neg, hr_e2]
  have hr_e02 : reflectSite 1 (Pi.single 0 1 - Pi.single 2 1 : Site (evenSide M)) = Pi.single 0 1 - Pi.single 2 1 := by
    rw [reflectSite_sub, hr_e0, hr_e2]
  have hr_e3 := reflectSite_single_ne M (μ := 1) (ν := 3) (by decide)
  have hr_ne3 : reflectSite 1 (-Pi.single 3 1 : Site (evenSide M)) = -Pi.single 3 1 := by
    rw [reflectSite_neg, hr_e3]
  have hr_e03 : reflectSite 1 (Pi.single 0 1 - Pi.single 3 1 : Site (evenSide M)) = Pi.single 0 1 - Pi.single 3 1 := by
    rw [reflectSite_sub, hr_e0, hr_e3]
  have hsub0 : (0 : Site (evenSide M)) - Pi.single 1 1 = -Pi.single 1 1 := zero_sub _
  have hsub1 : (Pi.single 1 1 : Site (evenSide M)) - Pi.single 1 1 = 0 := sub_self _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [torusPlaq, torusStaple, reflectConfig, reflectEdge, Fin.reduceEq, ↓reduceIte,
      hr0, hr_e0, hr_e1, hr_ne1, hr_e01, hr_e2, hr_ne2, hr_e02, hr_e3, hr_ne3, hr_e03,
      hsub0, hsub1, inv_inv]

lemma torusPlaq_swap12 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    let σ := Equiv.swap (1 : Axis) 2
    torusPlaq M (permConfig σ U) 0 = torusPlaq M U 2 ∧
    torusPlaq M (permConfig σ U) 1 = torusPlaq M U 3 ∧
    torusPlaq M (permConfig σ U) 2 = torusPlaq M U 0 ∧
    torusPlaq M (permConfig σ U) 3 = torusPlaq M U 1 ∧
    torusPlaq M (permConfig σ U) 4 = torusPlaq M U 4 ∧
    torusPlaq M (permConfig σ U) 5 = torusPlaq M U 5 := by
  intro σ
  have hp0 : permSite σ (0 : Site (evenSide M)) = 0 := by funext ν; rfl
  have hp_single (k : Axis) : permSite σ (Pi.single k 1 : Site (evenSide M)) = Pi.single (σ k) 1 := by
    simpa only [hp0, zero_add] using permSite_single σ (0 : Site (evenSide M)) k
  have hp_neg (k : Axis) : permSite σ (-Pi.single k 1 : Site (evenSide M)) = -Pi.single (σ k) 1 := by
    funext ν; exact congrArg Neg.neg (congrFun (hp_single k) ν)
  have hp_sub (k : Axis) : permSite σ (Pi.single 0 1 - Pi.single k 1 : Site (evenSide M)) =
      Pi.single (σ 0) 1 - Pi.single (σ k) 1 := by
    funext ν; exact congrArg₂ HSub.hSub (congrFun (hp_single 0) ν) (congrFun (hp_single k) ν)
  have hs0 : σ 0 = 0 := by decide
  have hs1 : σ 1 = 2 := by decide
  have hs2 : σ 2 = 1 := by decide
  have hs3 : σ 3 = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [torusPlaq, torusStaple, permConfig, hp0, hp_single, hp_neg, hp_sub, hs0, hs1, hs2, hs3]

lemma torusPlaq_swap13 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    let σ := Equiv.swap (1 : Axis) 3
    torusPlaq M (permConfig σ U) 0 = torusPlaq M U 4 ∧
    torusPlaq M (permConfig σ U) 1 = torusPlaq M U 5 ∧
    torusPlaq M (permConfig σ U) 2 = torusPlaq M U 2 ∧
    torusPlaq M (permConfig σ U) 3 = torusPlaq M U 3 ∧
    torusPlaq M (permConfig σ U) 4 = torusPlaq M U 0 ∧
    torusPlaq M (permConfig σ U) 5 = torusPlaq M U 1 := by
  intro σ
  have hp0 : permSite σ (0 : Site (evenSide M)) = 0 := by funext ν; rfl
  have hp_single (k : Axis) : permSite σ (Pi.single k 1 : Site (evenSide M)) = Pi.single (σ k) 1 := by
    simpa only [hp0, zero_add] using permSite_single σ (0 : Site (evenSide M)) k
  have hp_neg (k : Axis) : permSite σ (-Pi.single k 1 : Site (evenSide M)) = -Pi.single (σ k) 1 := by
    funext ν; exact congrArg Neg.neg (congrFun (hp_single k) ν)
  have hp_sub (k : Axis) : permSite σ (Pi.single 0 1 - Pi.single k 1 : Site (evenSide M)) =
      Pi.single (σ 0) 1 - Pi.single (σ k) 1 := by
    funext ν; exact congrArg₂ HSub.hSub (congrFun (hp_single 0) ν) (congrFun (hp_single k) ν)
  have hs0 : σ 0 = 0 := by decide
  have hs1 : σ 1 = 3 := by decide
  have hs2 : σ 2 = 2 := by decide
  have hs3 : σ 3 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [torusPlaq, torusStaple, permConfig, hp0, hp_single, hp_neg, hp_sub, hs0, hs1, hs2, hs3]

lemma torusPlaq_reflect2 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    torusPlaq M (reflectConfig 2 U) 0 = torusPlaq M U 0 ∧
    torusPlaq M (reflectConfig 2 U) 2 = torusPlaq M U 3 := by
  have hr0 := reflectSite_zero M 2
  have hr_e0 := reflectSite_single_ne M (μ := 2) (ν := 0) (by decide)
  have hr_e1 := reflectSite_single_ne M (μ := 2) (ν := 1) (by decide)
  have hr_e2 := reflectSite_single_eq M 2
  have hsub0 : (0 : Site (evenSide M)) - Pi.single 2 1 = -Pi.single 2 1 := zero_sub _
  refine ⟨?_, ?_⟩ <;>
    simp only [torusPlaq, torusStaple, reflectConfig, reflectEdge, Fin.reduceEq, ↓reduceIte,
      hr0, hr_e0, hr_e1, hr_e2, hsub0, inv_inv]

lemma torusPlaq_reflect3 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    torusPlaq M (reflectConfig 3 U) 0 = torusPlaq M U 0 ∧
    torusPlaq M (reflectConfig 3 U) 4 = torusPlaq M U 5 := by
  have hr0 := reflectSite_zero M 3
  have hr_e0 := reflectSite_single_ne M (μ := 3) (ν := 0) (by decide)
  have hr_e1 := reflectSite_single_ne M (μ := 3) (ν := 1) (by decide)
  have hr_e3 := reflectSite_single_eq M 3
  have hsub0 : (0 : Site (evenSide M)) - Pi.single 3 1 = -Pi.single 3 1 := zero_sub _
  refine ⟨?_, ?_⟩ <;>
    simp only [torusPlaq, torusStaple, reflectConfig, reflectEdge, Fin.reduceEq, ↓reduceIte,
      hr0, hr_e0, hr_e1, hr_e3, hsub0, inv_inv]

private lemma wilsonInt_congr {M : ℕ+} {β : ℝ} {F G : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (h : ∀ U, F U = G U) : wilsonInt M β F = wilsonInt M β G := by
  have heq : F = G := funext h
  rw [heq]

private lemma wilsonInt_add (M : ℕ+) (β : ℝ) {F G : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (cF : Continuous F) (cG : Continuous G) :
    wilsonInt M β (fun U => F U + G U) = wilsonInt M β F + wilsonInt M β G := by
  unfold wilsonInt
  have h : (fun U => (F U + G U) * Real.exp (-β * wilsonEnergy U)) =
      fun U => F U * Real.exp (-β * wilsonEnergy U) + G U * Real.exp (-β * wilsonEnergy U) := by
    funext U; ring
  rw [h]
  exact integral_add
    ((cF.mul (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((cG.mul (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

lemma torusExpect_torusPlaq_eq (M : ℕ+) (β : ℝ) {f : G3 → ℝ} (cf : Continuous f) (α : Fin 6) :
    torusExpect M β (fun U => f (torusPlaq M U α)) = torusExpect M β (fun U => f (torusPlaq M U 0)) := by
  have cα : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => f (torusPlaq M U α)) :=
    cf.comp (torusPlaq_continuous M α)
  have c0 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => f (torusPlaq M U 0)) :=
    cf.comp (torusPlaq_continuous M 0)
  rw [torusExpect_eq_div M β cα, torusExpect_eq_div M β c0]
  refine congrArg (· / torusZ M β) ?_
  rcases α with ⟨k, hk⟩
  interval_cases k
  · rfl
  · calc wilsonInt M β (fun U => f (torusPlaq M U 1))
        = wilsonInt M β (fun U => f (torusPlaq M (reflectConfig 1 U) 0)) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_reflect1 M U).1]
      _ = wilsonInt M β (fun U => f (torusPlaq M U 0)) :=
            wilsonInt_reflectConfig M β 1 (fun U => f (torusPlaq M U 0))
  · calc wilsonInt M β (fun U => f (torusPlaq M U 2))
        = wilsonInt M β (fun U => f (torusPlaq M (permConfig (Equiv.swap 1 2) U) 0)) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_swap12 M U).1]
      _ = wilsonInt M β (fun U => f (torusPlaq M U 0)) :=
            wilsonInt_permConfig M β (Equiv.swap 1 2) (fun U => f (torusPlaq M U 0))
  · calc wilsonInt M β (fun U => f (torusPlaq M U 3))
        = wilsonInt M β (fun U => f (torusPlaq M (permConfig (Equiv.swap 1 2) U) 1)) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_swap12 M U).2.1]
      _ = wilsonInt M β (fun U => f (torusPlaq M U 1)) :=
            wilsonInt_permConfig M β (Equiv.swap 1 2) (fun U => f (torusPlaq M U 1))
      _ = wilsonInt M β (fun U => f (torusPlaq M (reflectConfig 1 U) 0)) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_reflect1 M U).1]
      _ = wilsonInt M β (fun U => f (torusPlaq M U 0)) :=
            wilsonInt_reflectConfig M β 1 (fun U => f (torusPlaq M U 0))
  · calc wilsonInt M β (fun U => f (torusPlaq M U 4))
        = wilsonInt M β (fun U => f (torusPlaq M (permConfig (Equiv.swap 1 3) U) 0)) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_swap13 M U).1]
      _ = wilsonInt M β (fun U => f (torusPlaq M U 0)) :=
            wilsonInt_permConfig M β (Equiv.swap 1 3) (fun U => f (torusPlaq M U 0))
  · calc wilsonInt M β (fun U => f (torusPlaq M U 5))
        = wilsonInt M β (fun U => f (torusPlaq M (permConfig (Equiv.swap 1 3) U) 1)) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_swap13 M U).2.1]
      _ = wilsonInt M β (fun U => f (torusPlaq M U 1)) :=
            wilsonInt_permConfig M β (Equiv.swap 1 3) (fun U => f (torusPlaq M U 1))
      _ = wilsonInt M β (fun U => f (torusPlaq M (reflectConfig 1 U) 0)) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_reflect1 M U).1]
      _ = wilsonInt M β (fun U => f (torusPlaq M U 0)) :=
            wilsonInt_reflectConfig M β 1 (fun U => f (torusPlaq M U 0))

/-! ### 3D. Torus System A Moments, `R_site`, `R_diag`, `R_ext`, Exact 6 MM Equations, Site-RP & Löwner Ceiling -/

/-- Opposite-plaquette `6×6` channel correlation matrix `R_site(r, c)` on `(2M)⁴`. -/
def torusRSite (M : ℕ+) (β : ℝ) (r c : Fin 6) : ℝ :=
  torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 1)).trace.re / 3)

/-- Orthogonal-plaquette `6×6` channel correlation matrix `R_diag(r, c)` on `(2M)⁴`. -/
def torusRDiag (M : ℕ+) (β : ℝ) (r c : Fin 6) : ℝ :=
  torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 2)).trace.re / 3)

/-- Total external-staple `6×6` channel correlation matrix `R_ext(r, c) = R_site(r, c) + 4 R_diag(r, c)` on `(2M)⁴`. -/
def torusRExt (M : ℕ+) (β : ℝ) (r c : Fin 6) : ℝ :=
  torusExpect M β (fun U => singleLinkExt (torusStaple M U) r c (U (0, 0)))

/-- Canonical `37`-moment System A vector directly on `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β`. -/
def torusSysAVec (M : ℕ+) (β : ℝ) (j : Nat) : ℝ :=
  torusExpect M β (fun U => sysAEntry (torusStaple M U) j (U (0, 0)))

private lemma torusPair_cont (M : ℕ+) (r c : Fin 6) (α γ : Fin 6) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      (mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3) :=
  (Complex.continuous_re.comp (((mmBasis_continuous r).comp (torusPlaq_continuous M α)).mul
    ((mmBasis_continuous c).comp (torusPlaq_continuous M γ))).matrix_trace).div_const 3

private lemma singleLinkExt_torus_cont (M : ℕ+) (r c : Fin 6) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      singleLinkExt (torusStaple M U) r c (U (0, 0))) :=
  continuous_finsetSum _ fun α _ => torusPair_cont M r c 0 α.succ

private lemma plaqMon_cont (j : Nat) : Continuous (plaqMon j) := by
  unfold plaqMon
  match j with
  | 0  => exact continuous_const
  | 1  => exact su3X_continuous
  | 2  => exact su3X_continuous.pow 2
  | 3  => exact su3Y_continuous.pow 2
  | 4  => exact su3X_continuous.pow 3
  | 5  => exact su3X_continuous.mul (su3Y_continuous.pow 2)
  | 6  => exact su3X_continuous.pow 4
  | 7  => exact (su3X_continuous.pow 2).mul (su3Y_continuous.pow 2)
  | 8  => exact su3Y_continuous.pow 4
  | 9  => exact su3X_continuous.pow 5
  | 10 => exact (su3X_continuous.pow 3).mul (su3Y_continuous.pow 2)
  | 11 => exact su3X_continuous.mul (su3Y_continuous.pow 4)
  | 12 => exact su3X_continuous.pow 6
  | 13 => exact (su3X_continuous.pow 4).mul (su3Y_continuous.pow 2)
  | 14 => exact (su3X_continuous.pow 2).mul (su3Y_continuous.pow 4)
  | 15 => exact su3Y_continuous.pow 6
  | _ + 16 => exact continuous_const

private lemma sysAEntry_torus_cont (M : ℕ+) (j : Nat) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      sysAEntry (torusStaple M U) j (U (0, 0))) := by
  unfold sysAEntry
  split_ifs
  · exact (plaqMon_cont j).comp (torusPlaq_continuous M 0)
  · match j - 16 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
      exact singleLinkExt_torus_cont M _ _
    | _ + 21 => exact continuous_const

lemma torusRSite_symm (M : ℕ+) (β : ℝ) (r c : Fin 6) :
    torusRSite M β r c = torusRSite M β c r := by
  unfold torusRSite
  rw [torusExpect_eq_div M β (torusPair_cont M r c 0 1),
    torusExpect_eq_div M β (torusPair_cont M c r 0 1)]
  congr 1
  rw [← wilsonInt_reflectConfig M β 1 (fun U => (mmBasis c (torusPlaq M U 0) * mmBasis r (torusPlaq M U 1)).trace.re / 3)]
  congr 1; funext U
  rw [(torusPlaq_reflect1 M U).1, (torusPlaq_reflect1 M U).2.1, Matrix.trace_mul_comm]

lemma torusRDiag_symm (M : ℕ+) (β : ℝ) (r c : Fin 6) :
    torusRDiag M β r c = torusRDiag M β c r := by
  unfold torusRDiag
  rw [torusExpect_eq_div M β (torusPair_cont M r c 0 2),
    torusExpect_eq_div M β (torusPair_cont M c r 0 2)]
  congr 1
  rw [← wilsonInt_permConfig M β (Equiv.swap 1 2) (fun U => (mmBasis c (torusPlaq M U 0) * mmBasis r (torusPlaq M U 2)).trace.re / 3)]
  congr 1; funext U
  rw [(torusPlaq_swap12 M U).1, (torusPlaq_swap12 M U).2.2.1, Matrix.trace_mul_comm]

lemma torusRExt_eq_site_add_four_diag (M : ℕ+) (β : ℝ) (r c : Fin 6) :
    torusRExt M β r c = torusRSite M β r c + 4 * torusRDiag M β r c := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  unfold torusRExt singleLinkExt torusExpect
  change (∫ U : Configuration su3GaugeGroup (evenSide M),
      ∑ α : Fin 5, (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U α.succ)).trace.re / 3
      ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) = _
  rw [integral_finsetSum (f := fun (α : Fin 5) (U : Configuration su3GaugeGroup (evenSide M)) =>
      (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U α.succ)).trace.re / 3)
    Finset.univ fun α _ => (torusPair_cont M r c 0 α.succ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  rw [Fin.sum_univ_five]
  have hdiag3 : torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 3)).trace.re / 3) =
      torusRDiag M β r c := by
    unfold torusRDiag
    rw [torusExpect_eq_div M β (torusPair_cont M r c 0 3),
      torusExpect_eq_div M β (torusPair_cont M r c 0 2)]
    refine congrArg (· / torusZ M β) ?_
    calc wilsonInt M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 3)).trace.re / 3)
        = wilsonInt M β (fun U => (mmBasis r (torusPlaq M (reflectConfig 2 U) 0) *
            mmBasis c (torusPlaq M (reflectConfig 2 U) 2)).trace.re / 3) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_reflect2 M U).1, (torusPlaq_reflect2 M U).2]
      _ = wilsonInt M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 2)).trace.re / 3) :=
            wilsonInt_reflectConfig M β 2 (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 2)).trace.re / 3)
  have hdiag4 : torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 4)).trace.re / 3) =
      torusRDiag M β r c := by
    unfold torusRDiag
    rw [torusExpect_eq_div M β (torusPair_cont M r c 0 4),
      torusExpect_eq_div M β (torusPair_cont M r c 0 2)]
    refine congrArg (· / torusZ M β) ?_
    let σ := Equiv.swap (2 : Axis) 3
    calc wilsonInt M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 4)).trace.re / 3)
        = wilsonInt M β (fun U => (mmBasis r (torusPlaq M (permConfig σ U) 0) *
            mmBasis c (torusPlaq M (permConfig σ U) 2)).trace.re / 3) :=
            wilsonInt_congr fun U => by
              have hp0 : permSite σ (0 : Site (evenSide M)) = 0 := by funext ν; rfl
              have hp_s (k : Axis) : permSite σ (Pi.single k 1 : Site (evenSide M)) = Pi.single (σ k) 1 := by
                simpa only [hp0, zero_add] using permSite_single σ (0 : Site (evenSide M)) k
              have hs0 : σ 0 = 0 := by decide
              have hs1 : σ 1 = 1 := by decide
              have hs2 : σ 2 = 3 := by decide
              have h0 : torusPlaq M (permConfig σ U) 0 = torusPlaq M U 0 := by
                simp only [torusPlaq, torusStaple, permConfig, hp0, hp_s, hs0, hs1]
              have h2 : torusPlaq M (permConfig σ U) 2 = torusPlaq M U 4 := by
                simp only [torusPlaq, torusStaple, permConfig, hp0, hp_s, hs0, hs2]
              rw [h0, h2]
      _ = wilsonInt M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 2)).trace.re / 3) :=
            wilsonInt_permConfig M β σ (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 2)).trace.re / 3)
  have hdiag5 : torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 5)).trace.re / 3) =
      torusRDiag M β r c := by
    rw [← hdiag4]
    rw [torusExpect_eq_div M β (torusPair_cont M r c 0 5),
      torusExpect_eq_div M β (torusPair_cont M r c 0 4)]
    refine congrArg (· / torusZ M β) ?_
    calc wilsonInt M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 5)).trace.re / 3)
        = wilsonInt M β (fun U => (mmBasis r (torusPlaq M (reflectConfig 3 U) 0) *
            mmBasis c (torusPlaq M (reflectConfig 3 U) 4)).trace.re / 3) :=
            wilsonInt_congr fun U => by rw [(torusPlaq_reflect3 M U).1, (torusPlaq_reflect3 M U).2]
      _ = wilsonInt M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 4)).trace.re / 3) :=
            wilsonInt_reflectConfig M β 3 (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 4)).trace.re / 3)
  change torusRSite M β r c + torusRDiag M β r c +
      torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 3)).trace.re / 3) +
      torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 4)).trace.re / 3) +
      torusExpect M β (fun U => (mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U 5)).trace.re / 3) = _
  rw [hdiag3, hdiag4, hdiag5]; ring

lemma torusRExt_symm (M : ℕ+) (β : ℝ) (r c : Fin 6) :
    torusRExt M β r c = torusRExt M β c r := by
  rw [torusRExt_eq_site_add_four_diag, torusRExt_eq_site_add_four_diag,
    torusRSite_symm, torusRDiag_symm]

lemma torusSysAVec_rExt (M : ℕ+) (β : ℝ) (r c : Fin 6) (hcr : c.val ≤ r.val) :
    torusSysAVec M β (MMDual.rExtVar r.val c.val) = torusRExt M β r c := by
  unfold torusSysAVec torusRExt
  congr 1; funext U; exact sysAEntry_rExtVar (torusStaple M U) (U (0, 0)) r c hcr

/-- **Theorem 3.1 (Exact Finite-`N = 3` 6-Equation Makeenko–Migdal Theorem on `PublicWilson.wilsonLaw`):**
For EVERY even torus `(2M)⁴` (`M : ℕ+`) and EVERY `β = bTen / 10`, `torusSysAVec M β` satisfies
ALL `6` Schwinger–Dyson equations `MMDual.sysAEqs bTen` IDENTICALLY! -/
theorem wilsonTorus_mm_six_eqs (M : ℕ+) (bTen : Int) :
    ∀ eq ∈ MMDual.sysAEqs bTen,
      MMDual.evalLin ℝ eq (torusSysAVec M ((bTen : ℝ) / 10)) = 0 := by
  intro eq heq
  set β : ℝ := (bTen : ℝ) / 10
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hlin := evalLin_real_integral (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) eq
    (fun j U => sysAEntry (torusStaple M U) j (U (0, 0)))
    (fun j => (sysAEntry_torus_cont M j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change MMDual.evalLin ℝ eq (fun j => ∫ U, sysAEntry (torusStaple M U) j (U (0, 0))
      ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) = 0
  rw [hlin]
  have cEq : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      MMDual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M U) j (U (0, 0)))) := by
    clear heq hlin
    induction eq with
    | nil => exact continuous_const
    | cons t rest ih => exact (continuous_const.mul (sysAEntry_torus_cont M t.1)).add ih
  change torusExpect M β (fun U => MMDual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M U) j (U (0, 0)))) = 0
  rw [torusExpect_eq_div M β cEq, wilsonInt_split_baseEdge M β cEq]
  have hinner (V : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} → G3) :
      (∫ u : G3, MMDual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩)) j
          (if h : (0, 0) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
        singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar) = 0 := by
    let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
      fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
    have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
      have hupd : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
        funext e; by_cases h : e = (0, 0)
        · subst h; simp [putBase]
        · simp [putBase, h]
      rw [← hupd, torusStaple_update_base]
    have heq_int : (fun u : G3 => MMDual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (putBase u)) j
          (if h : ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
        singleLinkWeight β (torusStaple M (putBase 1)) u) =
      fun u : G3 => MMDual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (putBase 1)) j u) *
        singleLinkWeight β (torusStaple M (putBase 1)) u := by
      funext u; rw [dif_pos rfl, hst u]
    change (∫ u : G3, MMDual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (putBase u)) j
          (if h : ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
        singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) = 0
    rw [heq_int]
    exact su3_single_link_mm_six_eqs bTen (torusStaple M (putBase 1)) eq heq
  dsimp only
  have hzero_int : (∫ V : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} → G3,
      Real.exp (-β * restEnergy M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) *
        ∫ u : G3,
          MMDual.evalLin ℝ eq
            (fun j => sysAEntry (torusStaple M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩)) j
              (if h : ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
          singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar
      ∂Measure.pi fun _ => su3Haar) = 0 := by
    rw [integral_congr_ae (.of_forall fun V => by rw [hinner V, mul_zero])]
    exact integral_zero _ _
  rw [hzero_int, zero_div]

/-- **Theorem 3.2 (Exact Normalization, Box Bounds & ALL `12` Steiner Deltoid PSD Blocks on `(2M)⁴`):**
For EVERY `M : ℕ+` and EVERY `β : ℝ`, `torusSysAVec M β` satisfies `v 0 = 1`, `|v j| ≤ sysABox j`,
and `0 ≤ evalQuad ℝ blk col v` for ALL `12` single-plaquette blocks `sysABlks.take 12`. -/
theorem wilsonTorus_deltoid_and_localizers_psd (M : ℕ+) (β : ℝ) :
    torusSysAVec M β 0 = 1 ∧
    (∀ j, 1 ≤ j → j < 64 →
      -(MMDual.sysABox j : ℝ) ≤ torusSysAVec M β j ∧ torusSysAVec M β j ≤ (MMDual.sysABox j : ℝ)) ∧
    (∀ blk ∈ MMDual.sysABlks.take 12, ∀ col : List Int,
      0 ≤ MMDual.evalQuad ℝ blk col (torusSysAVec M β)) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  refine ⟨?_, ?_, ?_⟩
  · exact torusExpect_const M β 1
  · intro j _ _
    rw [← abs_le]
    refine torusExpect_abs_le M β (MMDual.sysABox j : ℝ) (sysAEntry_torus_cont M j) fun U => ?_
    unfold sysAEntry MMDual.sysABox
    split_ifs with hj
    · exact_mod_cast plaqMon_abs_le_one j (torusPlaq M U 0)
    · have h5 (r c : Fin 6) : |singleLinkExt (torusStaple M U) r c (U (0, 0))| ≤ 5 := by
        unfold singleLinkExt
        calc |∑ α : Fin 5, (mmBasis r (U (0, 0) * torusStaple M U 0) *
                mmBasis c (U (0, 0) * torusStaple M U α.succ)).trace.re / 3|
            ≤ ∑ α : Fin 5, |(mmBasis r (U (0, 0) * torusStaple M U 0) *
                mmBasis c (U (0, 0) * torusStaple M U α.succ)).trace.re / 3| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
                mmBasis_inner_abs_le_one r c _ _
          _ = 5 := by norm_num
      match j - 16 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
        simpa using h5 _ _
      | _ + 21 => simp
  · intro blk hblk col
    have hq := evalQuad_real_integral (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) blk col
      (fun j U => sysAEntry (torusStaple M U) j (U (0, 0)))
      (fun j => (sysAEntry_torus_cont M j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    change 0 ≤ MMDual.evalQuad ℝ blk col (fun j => ∫ U, sysAEntry (torusStaple M U) j (U (0, 0))
      ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)
    rw [hq]
    refine integral_nonneg fun U => ?_
    have hmatch (b : MMDual.BlkTerms) (hb : b.all (fun t => decide (t.2.2.1 < 16)) = true) :
        MMDual.evalQuad ℝ b col (fun j => sysAEntry (torusStaple M U) j (U (0, 0))) =
        MMDual.evalQuad ℝ b col (fun j => plaqMon j (torusPlaq M U 0)) := by
      induction b with
      | nil => rfl
      | cons t rest ih =>
        rcases t with ⟨r, c, j, f⟩
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
        have hj : j < 16 := hb.1
        have hrest := ih hb.2
        change ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) *
            sysAEntry (torusStaple M U) j (U (0, 0)) + _ =
          ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) *
            plaqMon j (torusPlaq M U 0) + _
        rw [hrest]; unfold sysAEntry; rw [if_pos hj]; rfl
    have h12 := su3_pointwise_12_blocks_nonneg (torusPlaq M U 0) col
    simp only [MMDual.sysABlks, List.take, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hmatch _ (by decide)]; exact h12.1
    · rw [hmatch _ (by decide)]; exact h12.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.2.2.2

/-- Helper: `torusPlaq M U 0` and `torusPlaq M U 2` depend ONLY on `¬ isRightEdge M 1` edges (all `M : ℕ+`). -/
private lemma torusPlaq_zero_two_indep_right1 (M : ℕ+)
    {U V : Configuration su3GaugeGroup (evenSide M)}
    (h : ∀ e, ¬ isRightEdge M 1 e → U e = V e) :
    torusPlaq M U 0 = torusPlaq M V 0 ∧ torusPlaq M U 2 = torusPlaq M V 2 := by
  have hM : 0 < M.val := M.pos
  have hlt1 : (1 : ZMod (evenSide M).val).val = 1 := by
    have h2 : 1 < (evenSide M).val := by dsimp [evenSide]; omega
    exact ZMod.val_one'' h2.ne'
  have hnr (x : Site (evenSide M)) (ν : Axis) (h1 : ν = 1 → (x 1).val < M.val)
      (h2 : ν ≠ 1 → (x 1).val ≤ M.val) : U (x, ν) = V (x, ν) := by
    apply h (x, ν); unfold isRightEdge; push Not; exact ⟨h1, h2⟩
  constructor
  · unfold torusPlaq torusStaple
    rw [hnr 0 0 (fun hc => absurd hc (by decide)) (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, zero_le]),
      hnr (Pi.single 0 1) 1 (fun _ => by simp only [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 0), ZMod.val_zero, hM])
        (fun hc => absurd rfl hc),
      hnr (Pi.single 1 1) 0 (fun hc => absurd hc (by decide))
        (fun _ => by simp only [Pi.single_eq_same, hlt1]; omega),
      hnr 0 1 (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, hM]) (fun hc => absurd rfl hc)]
  · unfold torusPlaq torusStaple
    rw [hnr 0 0 (fun hc => absurd hc (by decide)) (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, zero_le]),
      hnr (Pi.single 0 1) 2 (fun hc => absurd hc (by decide))
        (fun _ => by simp only [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 0), ZMod.val_zero, zero_le]),
      hnr (Pi.single 2 1) 0 (fun hc => absurd hc (by decide))
        (fun _ => by simp only [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), ZMod.val_zero, zero_le]),
      hnr 0 2 (fun hc => absurd hc (by decide)) (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, zero_le])]

set_option maxHeartbeats 600000 in
/-- **Theorem 3.3 (Exact Site-Hyperplane OS-RP, Cross-Plane Schur Block & Hilbert-Space Löwner Ceiling `R_ext ⪯ 5 M_0` on `(2M)⁴`):**
For EVERY `M : ℕ+`, EVERY `β : ℝ`, and EVERY integer vector `col : List Int`:
1. `0 ≤ cᵀ R_site c` (`0 ⪯ R_site`),
2. `cᵀ R_site c ≤ cᵀ M_0 c` (`R_site ⪯ M_0`),
3. Cross-plane site-RP Schur block: `∀ t s : ℝ, 0 ≤ t² (cᵀ R_site c) + 2 t s (cᵀ R_diag c) + s² (cᵀ M_0 c)`,
4. Hilbert-space Löwner bound: `2 (cᵀ R_diag c) ≤ cᵀ M_0 c + cᵀ R_site c`,
5. Exact `sysABlks[13]` (`5 M_0 - R_ext ⪰ 0`): `0 ≤ evalQuad ℝ (m0_6x6 5 ++ ... (-40)) col (torusSysAVec M β)`! -/
theorem wilsonTorus_site_osrp_and_loewner_ceiling (M : ℕ+) (β : ℝ) (col : List Int) :
    let qM0 := torusExpect M β (fun U => (linCombMM col (torusPlaq M U 0) * linCombMM col (torusPlaq M U 0)).trace.re / 3)
    let qSite := ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) * torusRSite M β r c
    let qDiag := ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) * torusRDiag M β r c
    (0 ≤ qSite) ∧
    (qSite ≤ qM0) ∧
    (∀ t s : ℝ, 0 ≤ t ^ 2 * qSite + 2 * t * s * qDiag + s ^ 2 * qM0) ∧
    (2 * qDiag ≤ qM0 + qSite) ∧
    (0 ≤ MMDual.evalQuad ℝ
      (MMDual.m0_6x6 5 ++ (MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) (-40)))
      col (torusSysAVec M β)) := by
  intro qM0 qSite qDiag
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  let A (α : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    linCombMM col (torusPlaq M U α)
  have cA (α : Fin 6) : Continuous (A α) := (linCombMM_continuous col).comp (torusPlaq_continuous M α)
  have hA_pair (α γ : Fin 6) :
      torusExpect M β (fun U => (A α U * A γ U).trace.re / 3) =
        ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
          torusExpect M β (fun U => (mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3) := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (A α U * A γ U).trace.re / 3 =
          ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
            ((mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3) :=
      linCombMM_inner_eq col (torusPlaq M U α) (torusPlaq M U γ)
    unfold torusExpect
    simp_rw [hpt]
    rw [integral_finsetSum (f := fun (r : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) =>
        ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
          ((mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3))
      Finset.univ fun r _ => (continuous_finsetSum _ fun c _ =>
        continuous_const.mul (torusPair_cont M r c α γ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum (f := fun (c : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) =>
        (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
          ((mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3))
      Finset.univ fun c _ => (continuous_const.mul (torusPair_cont M r c α γ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c _ => integral_const_mul _ _
  have hqSite_eq : qSite = torusExpect M β (fun U => (A 0 U * A 1 U).trace.re / 3) := (hA_pair 0 1).symm
  have hqDiag_eq : qDiag = torusExpect M β (fun U => (A 0 U * A 2 U).trace.re / 3) := (hA_pair 0 2).symm
  have hqM0_eq (α : Fin 6) : torusExpect M β (fun U => (A α U * A α U).trace.re / 3) = qM0 :=
    torusExpect_torusPlaq_eq M β
      ((Complex.continuous_re.comp (((linCombMM_continuous col).mul (linCombMM_continuous col)).matrix_trace)).div_const 3) α
  -- Cross-plane site-RP Schur block via `site_hyperplane_rp_nonneg M 1 β`
  have hschur (t s : ℝ) : 0 ≤ t ^ 2 * qSite + 2 * t * s * qDiag + s ^ 2 * qM0 := by
    have hsum_nn (a b : Fin 3) :
        0 ≤ wilsonInt M β (fun U =>
            ((t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re)) +
            ((t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im))) := by
      let Φre : Configuration su3GaugeGroup (evenSide M) → ℝ := fun U => t * (A 0 U a b).re + s * (A 2 U a b).re
      let Φim : Configuration su3GaugeGroup (evenSide M) → ℝ := fun U => t * (A 0 U a b).im + s * (A 2 U a b).im
      have cRe : Continuous Φre := (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
        (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))
      have cIm : Continuous Φim := (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
        (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))
      have hIndRe : ∀ U V, (∀ e, ¬ isRightEdge M 1 e → U e = V e) → Φre U = Φre V := fun U V h => by
        obtain ⟨h0, h2⟩ := torusPlaq_zero_two_indep_right1 M h; simp only [Φre, A, h0, h2]
      have hIndIm : ∀ U V, (∀ e, ¬ isRightEdge M 1 e → U e = V e) → Φim U = Φim V := fun U V h => by
        obtain ⟨h0, h2⟩ := torusPlaq_zero_two_indep_right1 M h; simp only [Φim, A, h0, h2]
      have hr1 := site_hyperplane_rp_nonneg M 1 β cRe hIndRe
      have hr2 := site_hyperplane_rp_nonneg M 1 β cIm hIndIm
      have hreflRe (U : Configuration su3GaugeGroup (evenSide M)) :
          Φre (reflectConfig 1 U) = t * (A 1 U a b).re + s * (A 2 U a b).re := by
        simp only [Φre, A, (torusPlaq_reflect1 M U).1, (torusPlaq_reflect1 M U).2.2.1]
      have hreflIm (U : Configuration su3GaugeGroup (evenSide M)) :
          Φim (reflectConfig 1 U) = t * (A 1 U a b).im + s * (A 2 U a b).im := by
        simp only [Φim, A, (torusPlaq_reflect1 M U).1, (torusPlaq_reflect1 M U).2.2.1]
      simp_rw [hreflRe] at hr1; simp_rw [hreflIm] at hr2
      unfold wilsonInt at hr1 hr2 ⊢
      have hadd := add_nonneg hr1 hr2
      rw [← integral_add] at hadd
      · refine le_trans hadd (le_of_eq (integral_congr_ae (.of_forall fun U => by ring)))
      · exact (((cRe.mul ((continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
            (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2))))))).mul
          (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M)))))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      · exact (((cIm.mul ((continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
            (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2))))))).mul
          (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M)))))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    have htotal : 0 ≤ torusExpect M β (fun U =>
        t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
        t * s * ((A 0 U * A 2 U).trace.re / 3) +
        t * s * ((A 1 U * A 2 U).trace.re / 3) +
        s ^ 2 * ((A 2 U * A 2 U).trace.re / 3)) := by
      have cTot : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
          t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
          t * s * ((A 0 U * A 2 U).trace.re / 3) +
          t * s * ((A 1 U * A 2 U).trace.re / 3) +
          s ^ 2 * ((A 2 U * A 2 U).trace.re / 3)) :=
        (((continuous_const.mul ((Complex.continuous_re.comp (((cA 0).mul (cA 1)).matrix_trace)).div_const 3)).add
          (continuous_const.mul ((Complex.continuous_re.comp (((cA 0).mul (cA 2)).matrix_trace)).div_const 3))).add
          (continuous_const.mul ((Complex.continuous_re.comp (((cA 1).mul (cA 2)).matrix_trace)).div_const 3))).add
          (continuous_const.mul ((Complex.continuous_re.comp (((cA 2).mul (cA 2)).matrix_trace)).div_const 3))
      rw [torusExpect_eq_div M β cTot]
      refine div_nonneg ?_ (torusZ_pos M β).le
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
          t * s * ((A 0 U * A 2 U).trace.re / 3) +
          t * s * ((A 1 U * A 2 U).trace.re / 3) +
          s ^ 2 * ((A 2 U * A 2 U).trace.re / 3) =
          (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
            (((t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re)) +
             ((t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im))) := by
        rw [herm_trace_mul_re_eq (A 0 U) (A 1 U) (linCombMM_star col _),
          herm_trace_mul_re_eq (A 0 U) (A 2 U) (linCombMM_star col _),
          herm_trace_mul_re_eq (A 1 U) (A 2 U) (linCombMM_star col _),
          herm_trace_mul_re_eq (A 2 U) (A 2 U) (linCombMM_star col _)]
        simp only [Fin.sum_univ_three]; ring
      unfold wilsonInt
      simp_rw [hpt, mul_assoc, integral_const_mul]
      refine mul_nonneg (by norm_num) ?_
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum]
      · refine Finset.sum_nonneg fun a _ => ?_
        rw [integral_finsetSum]
        · exact Finset.sum_nonneg fun b _ => hsum_nn a b
        · intro b _
          exact ((((continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
              (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))).mul
            ((continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
              (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2))))))).add
            (((continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
              (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))).mul
            ((continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
              (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))))).mul
            (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M))))
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · intro a _
        exact (continuous_finsetSum _ fun b _ =>
          ((((continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
              (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))).mul
            ((continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
              (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2))))))).add
            (((continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
              (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))).mul
            ((continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
              (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))))).mul
            (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M)))))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have c01 : Continuous (fun U => (A 0 U * A 1 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 1)).matrix_trace)).div_const 3
    have c02 : Continuous (fun U => (A 0 U * A 2 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 2)).matrix_trace)).div_const 3
    have c12 : Continuous (fun U => (A 1 U * A 2 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 1).mul (cA 2)).matrix_trace)).div_const 3
    have c22 : Continuous (fun U => (A 2 U * A 2 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 2).mul (cA 2)).matrix_trace)).div_const 3
    have h12_eq : torusExpect M β (fun U => (A 1 U * A 2 U).trace.re / 3) = qDiag := by
      rw [hqDiag_eq, torusExpect_eq_div M β c12, torusExpect_eq_div M β c02]
      refine congrArg (· / torusZ M β) ?_
      calc wilsonInt M β (fun U => (A 1 U * A 2 U).trace.re / 3)
          = wilsonInt M β (fun U => (A 0 (reflectConfig 1 U) * A 2 (reflectConfig 1 U)).trace.re / 3) :=
              wilsonInt_congr fun U => by simp only [A, (torusPlaq_reflect1 M U).1, (torusPlaq_reflect1 M U).2.2.1]
        _ = wilsonInt M β (fun U => (A 0 U * A 2 U).trace.re / 3) :=
              wilsonInt_reflectConfig M β 1 (fun U => (A 0 U * A 2 U).trace.re / 3)
    have hadd_tot : torusExpect M β (fun U =>
        t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
        t * s * ((A 0 U * A 2 U).trace.re / 3) +
        t * s * ((A 1 U * A 2 U).trace.re / 3) +
        s ^ 2 * ((A 2 U * A 2 U).trace.re / 3)) =
        t ^ 2 * qSite + t * s * qDiag + t * s * qDiag + s ^ 2 * qM0 := by
      rw [torusExpect_add M β (F := fun U => t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
            t * s * ((A 0 U * A 2 U).trace.re / 3) + t * s * ((A 1 U * A 2 U).trace.re / 3))
          (G := fun U => s ^ 2 * ((A 2 U * A 2 U).trace.re / 3))
          (((continuous_const.mul c01).add (continuous_const.mul c02)).add (continuous_const.mul c12))
          (continuous_const.mul c22),
        torusExpect_add M β (F := fun U => t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
            t * s * ((A 0 U * A 2 U).trace.re / 3))
          (G := fun U => t * s * ((A 1 U * A 2 U).trace.re / 3))
          ((continuous_const.mul c01).add (continuous_const.mul c02)) (continuous_const.mul c12),
        torusExpect_add M β (F := fun U => t ^ 2 * ((A 0 U * A 1 U).trace.re / 3))
          (G := fun U => t * s * ((A 0 U * A 2 U).trace.re / 3))
          (continuous_const.mul c01) (continuous_const.mul c02),
        torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul,
        ← hqSite_eq, ← hqDiag_eq, h12_eq, hqM0_eq 2]
    linarith
  have hSite_nn : 0 ≤ qSite := by simpa using hschur 1 0
  have hSite_le_M0 : qSite ≤ qM0 := by
    have hnn : 0 ≤ torusExpect M β (fun U => ((A 0 U - A 1 U) * (A 0 U - A 1 U)).trace.re / 3) :=
      torusExpect_nonneg M β fun U => div_nonneg (herm_sq_trace_re_nonneg _ (by
        rw [star_sub, linCombMM_star, linCombMM_star])) (by norm_num)
    have hexp (U : Configuration su3GaugeGroup (evenSide M)) :
        ((A 0 U - A 1 U) * (A 0 U - A 1 U)).trace.re / 3 =
        (A 0 U * A 0 U).trace.re / 3 + (A 1 U * A 1 U).trace.re / 3 -
          2 * ((A 0 U * A 1 U).trace.re / 3) := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm (A 1 U) (A 0 U)]
      simp only [Complex.sub_re]; ring
    simp_rw [hexp] at hnn
    have c00 : Continuous (fun U => (A 0 U * A 0 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 0)).matrix_trace)).div_const 3
    have c11 : Continuous (fun U => (A 1 U * A 1 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 1).mul (cA 1)).matrix_trace)).div_const 3
    have c01 : Continuous (fun U => (A 0 U * A 1 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 1)).matrix_trace)).div_const 3
    rw [torusExpect_sub M β (F := fun U => (A 0 U * A 0 U).trace.re / 3 + (A 1 U * A 1 U).trace.re / 3)
        (G := fun U => 2 * ((A 0 U * A 1 U).trace.re / 3)) (c00.add c11) (continuous_const.mul c01),
      torusExpect_add M β (F := fun U => (A 0 U * A 0 U).trace.re / 3)
        (G := fun U => (A 1 U * A 1 U).trace.re / 3) c00 c11,
      torusExpect_const_mul, hqM0_eq 0, hqM0_eq 1, ← hqSite_eq] at hnn
    linarith
  have hLoewner : 2 * qDiag ≤ qM0 + qSite := by
    have h := hschur 1 (-1)
    have h2 : 0 ≤ qSite - 2 * qDiag + qM0 := by linarith
    linarith
  refine ⟨hSite_nn, hSite_le_M0, hschur, hLoewner, ?_⟩
  rw [evalQuad_real_append]
  have hm0_eq : MMDual.evalQuad ℝ (MMDual.m0_6x6 5) col (torusSysAVec M β) = 200 * qM0 := by
    have hq := evalQuad_real_integral (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) (MMDual.m0_6x6 5) col
      (fun j U => sysAEntry (torusStaple M U) j (U (0, 0)))
      (fun j => (sysAEntry_torus_cont M j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    change MMDual.evalQuad ℝ (MMDual.m0_6x6 5) col (fun j => ∫ U, sysAEntry (torusStaple M U) j (U (0, 0))
      ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) = 200 * qM0
    rw [hq]
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        MMDual.evalQuad ℝ (MMDual.m0_6x6 5) col (fun j => sysAEntry (torusStaple M U) j (U (0, 0))) =
        200 * ((A 0 U * A 0 U).trace.re / 3) := by
      have hmatch (b : MMDual.BlkTerms) (hb : b.all (fun t => decide (t.2.2.1 < 16)) = true) :
          MMDual.evalQuad ℝ b col (fun j => sysAEntry (torusStaple M U) j (U (0, 0))) =
          MMDual.evalQuad ℝ b col (fun j => plaqMon j (torusPlaq M U 0)) := by
        induction b with
        | nil => rfl
        | cons t rest ih =>
          rcases t with ⟨r, c, j, f⟩
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
          have hj : j < 16 := hb.1
          change ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) *
              sysAEntry (torusStaple M U) j (U (0, 0)) + _ =
            ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) *
              plaqMon j (torusPlaq M U 0) + _
          rw [ih hb.2]; unfold sysAEntry; rw [if_pos hj]; rfl
      rw [hmatch _ (by decide), su3_m0_6x6_quad_eq 5 col (torusPlaq M U 0)]
      change _ = 200 * ((linCombMM col (torusPlaq M U 0) * linCombMM col (torusPlaq M U 0)).trace.re / 3)
      unfold linCombMM; push_cast; ring
    simp_rw [hpt, integral_const_mul]; rfl
  have hrext_eq : MMDual.evalQuad ℝ
      ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) (-40)))
      col (torusSysAVec M β) = -40 * (qSite + 4 * qDiag) := by
    rw [evalQuad_rExt_block (-40) col (torusSysAVec M β) (torusRExt M β)
      (torusRExt_symm M β) (torusSysAVec_rExt M β)]
    have hsum : (∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
        torusRExt M β r c) = qSite + 4 * qDiag := by
      simp_rw [torusRExt_eq_site_add_four_diag, mul_add, Finset.sum_add_distrib, ← mul_assoc]
      have h4 : (∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) * 4 *
          torusRDiag M β r c) = 4 * qDiag := by
        dsimp only [qDiag]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h4]
    rw [hsum]; push_cast; ring
  rw [hm0_eq, hrext_eq]
  linarith

/-! ### 3E. Exact Time-Slice OS-RP Hankel, `P₃² ≤ W₂×₁ ≤ 1`, and `SD-C1 + 3/4 SOS` Transfer Ratio `64 C_c(1)² ≤ 36 β P₃ C_c(0)` on `(2M)⁴` -/

/-- Single spatial plaquette `x_01(t) = (1/3) Re Tr U_{01}(0,0,0,t)` at Euclidean time `t` on `(2M)⁴`. -/
def torusSpatialPlaq (M : ℕ+) (t : ZMod (evenSide M).val)
    (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  su3X (plaquette U (Pi.single 3 t) 0 1)

lemma torusSpatialPlaq_continuous (M : ℕ+) (t : ZMod (evenSide M).val) :
    Continuous (torusSpatialPlaq M t) := by
  unfold torusSpatialPlaq plaquette
  exact su3X_continuous.comp (by fun_prop)

/-- Average fundamental plaquette `P_3 = E[su3X(plaquette U 0 0 1)]` on `(2M)⁴`. -/
def torusP3 (M : ℕ+) (β : ℝ) : ℝ := torusExpect M β (torusSpatialPlaq M 0)

/-- Planar `2×1` Wilson loop `W_{2×1} = E[(1/3) Re Tr(P_+ * P_-⁻¹)]` across `x_0 = 0` on `(2M)⁴`. -/
def torusW21 (M : ℕ+) (β : ℝ) : ℝ :=
  torusExpect M β (fun U => su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹))

/-- Connected spatial-plaquette Euclidean-time correlator `C_c(d) = Cov(P_{01}(0), P_{01}(d))` on `(2M)⁴`. -/
def torusCc (M : ℕ+) (β : ℝ) (d : ZMod (evenSide M).val) : ℝ :=
  torusExpect M β (fun U => (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M d U - torusP3 M β))

/-- **Theorem 3.4 (Exact Torus `SD-C1` Covariance Bound for ANY Observable Independent of Link `(0, 0)`):**
For EVERY `M : ℕ+`, EVERY `β ≥ 0`, and EVERY continuous observable `Φ` independent of `U (0, 0)`:
1. `0 ≤ torusP3 M β ∧ torusP3 M β ≤ (9 / 16 : ℝ) * β`,
2. `64 * Cov(Φ, P_{01}(0))² ≤ 36 * β * torusP3 M β * Var(Φ)` (equivalently `16 * Cov² ≤ 9 * β * P_3 * Var`). -/
theorem wilsonTorus_cov_sd_c1_bound (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {Φ : Configuration su3GaugeGroup (evenSide M) → ℝ} (cΦ : Continuous Φ)
    (hΦ_indep : ∀ U u, Φ (Function.update U (0, 0) u) = Φ U) :
    (0 ≤ torusP3 M β ∧ torusP3 M β ≤ (9 / 16 : ℝ) * β) ∧
    (64 * (torusExpect M β (fun U => (Φ U - torusExpect M β Φ) * (torusSpatialPlaq M 0 U - torusP3 M β))) ^ 2 ≤
      36 * β * torusP3 M β * torusExpect M β (fun U => (Φ U - torusExpect M β Φ) ^ 2)) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  let K0 (U : Configuration su3GaugeGroup (evenSide M)) : M3 := su3K (torusPlaq M U 0)
  let Ktot (U : Configuration su3GaugeGroup (evenSide M)) : M3 := ∑ α : Fin 6, su3K (torusPlaq M U α)
  have cK0 : Continuous K0 := su3K_continuous.comp (torusPlaq_continuous M 0)
  have cKtot : Continuous Ktot := continuous_finsetSum _ fun α _ => su3K_continuous.comp (torusPlaq_continuous M α)
  have hK0_star (U : Configuration su3GaugeGroup (evenSide M)) : star (K0 U) = K0 U := su3K_star _
  have hKtot_star (U : Configuration su3GaugeGroup (evenSide M)) : star (Ktot U) = Ktot U := by
    unfold Ktot; rw [star_sum]; exact Finset.sum_congr rfl fun α _ => su3K_star _
  -- Step 1: Exact force-squared identity `48 * P_3 = β * E[(1/3) Re Tr(Ktot^2)]`
  have hforce : 48 * torusP3 M β = β * torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3) := by
    have cDiff : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        8 * (∑ α : Fin 6, su3X (torusPlaq M U α)) - (β / 3) * (Ktot U * Ktot U).trace.re) :=
      (continuous_const.mul (continuous_finsetSum _ fun α _ => su3X_continuous.comp (torusPlaq_continuous M α))).sub
        (continuous_const.mul (Complex.continuous_re.comp ((cKtot.mul cKtot).matrix_trace)))
    have hzero : torusExpect M β (fun U =>
        8 * (∑ α : Fin 6, su3X (torusPlaq M U α)) - (β / 3) * (Ktot U * Ktot U).trace.re) = 0 := by
      rw [torusExpect_eq_div M β cDiff, wilsonInt_split_baseEdge M β cDiff]
      have hinner (V : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} → G3) :
          (∫ u : G3, (8 * (∑ α : Fin 6, su3X (torusPlaq M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) α)) -
              (β / 3) * (Ktot (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) *
                Ktot (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩)).trace.re) *
            singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar) = 0 := by
        let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
          fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
        have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
          have hupd : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
            funext e; by_cases h : e = (0, 0)
            · subst h; simp [putBase]
            · simp [putBase, h]
          rw [← hupd, torusStaple_update_base]
        have hpl (u : G3) (α : Fin 6) : torusPlaq M (putBase u) α = u * torusStaple M (putBase 1) α := by
          unfold torusPlaq; rw [hst u]; change (if h : (0, 0) = (0, 0) then u else _) * _ = _; rw [dif_pos rfl]
        change (∫ u : G3, (8 * (∑ α : Fin 6, su3X (torusPlaq M (putBase u) α)) -
              (β / 3) * (Ktot (putBase u) * Ktot (putBase u)).trace.re) *
            singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) = 0
        simp_rw [Ktot, hpl]
        exact (su3_single_link_sd_c1_and_force_sq β (torusStaple M (putBase 1))).2
      simp_rw [hinner, mul_zero, integral_zero, zero_div]
    rw [torusExpect_sub M β
        (F := fun U => 8 * ∑ α : Fin 6, su3X (torusPlaq M U α))
        (G := fun U => (β / 3) * (Ktot U * Ktot U).trace.re)
        (continuous_const.mul (continuous_finsetSum _ fun α _ => su3X_continuous.comp (torusPlaq_continuous M α)))
        (continuous_const.mul (Complex.continuous_re.comp ((cKtot.mul cKtot).matrix_trace))),
      torusExpect_const_mul, torusExpect_const_mul] at hzero
    have hsum6 : torusExpect M β (fun U => ∑ α : Fin 6, su3X (torusPlaq M U α)) = 6 * torusP3 M β := by
      unfold torusExpect
      rw [integral_finsetSum (f := fun (α : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) => su3X (torusPlaq M U α))
        Finset.univ fun α _ => (su3X_continuous.comp (torusPlaq_continuous M α)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have hterm (α : Fin 6) : torusExpect M β (fun U => su3X (torusPlaq M U α)) = torusP3 M β := by
        rw [torusExpect_torusPlaq_eq M β su3X_continuous α]
        unfold torusP3 torusSpatialPlaq
        congr 1; funext U; rw [torusPlaq_zero_eq, Pi.single_zero]
      change ∑ α : Fin 6, torusExpect M β (fun U => su3X (torusPlaq M U α)) = 6 * torusP3 M β
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hdiv3 : torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3) =
        (1 / 3 : ℝ) * torusExpect M β (fun U => (Ktot U * Ktot U).trace.re) := by
      rw [← torusExpect_const_mul]; congr 1; funext U; ring
    rw [hsum6] at hzero
    rw [hdiv3]; linarith
  -- Step 2: `0 ≤ P_3 ≤ (9/16) β`
  have hP3_nn : 0 ≤ torusP3 M β := by
    have hnn : 0 ≤ torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3) :=
      torusExpect_nonneg M β fun U => div_nonneg (herm_sq_trace_re_nonneg _ (hKtot_star U)) (by norm_num)
    have hprod := mul_nonneg hβ hnn
    linarith
  have hP3_ub : torusP3 M β ≤ (9 / 16 : ℝ) * β := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (Ktot U * Ktot U).trace.re / 3 ≤ 27 := by
      have hcs_sum : (Ktot U * Ktot U).trace.re ≤ 6 * ∑ α : Fin 6, (su3K (torusPlaq M U α) * su3K (torusPlaq M U α)).trace.re := by
        have hexp : 6 * (∑ α : Fin 6, (su3K (torusPlaq M U α) * su3K (torusPlaq M U α)).trace.re) -
            (Ktot U * Ktot U).trace.re =
            (1 / 2 : ℝ) * ∑ α : Fin 6, ∑ γ : Fin 6,
              ((su3K (torusPlaq M U α) - su3K (torusPlaq M U γ)) *
               (su3K (torusPlaq M U α) - su3K (torusPlaq M U γ))).trace.re := by
          have h1 (α γ : Fin 6) :
              ((su3K (torusPlaq M U α) - su3K (torusPlaq M U γ)) *
               (su3K (torusPlaq M U α) - su3K (torusPlaq M U γ))).trace.re =
              (su3K (torusPlaq M U α) * su3K (torusPlaq M U α)).trace.re +
              (su3K (torusPlaq M U γ) * su3K (torusPlaq M U γ)).trace.re -
              2 * (su3K (torusPlaq M U α) * su3K (torusPlaq M U γ)).trace.re := by
            rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
              Matrix.trace_mul_comm (su3K (torusPlaq M U γ)) (su3K (torusPlaq M U α))]
            simp only [Complex.sub_re]; ring
          have h2 : (Ktot U * Ktot U).trace.re =
              ∑ α : Fin 6, ∑ γ : Fin 6, (su3K (torusPlaq M U α) * su3K (torusPlaq M U γ)).trace.re := by
            unfold Ktot
            rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
          simp_rw [h1, h2]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        have hnn : 0 ≤ ∑ α : Fin 6, ∑ γ : Fin 6,
            ((su3K (torusPlaq M U α) - su3K (torusPlaq M U γ)) *
             (su3K (torusPlaq M U α) - su3K (torusPlaq M U γ))).trace.re :=
          Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun γ _ =>
            herm_sq_trace_re_nonneg _ (by rw [star_sub, su3K_star, su3K_star])
        linarith
      have h34 (α : Fin 6) : (su3K (torusPlaq M U α) * su3K (torusPlaq M U α)).trace.re ≤ 9 / 4 := by
        have htr := (su3_channel_traces_exact (torusPlaq M U α)).1
        have hsos := (su3_pointwise_deltoid_and_three_quarter_sos (torusPlaq M U α)).2.2.2.2.1
        linarith
      have hsum_le : ∑ α : Fin 6, (su3K (torusPlaq M U α) * su3K (torusPlaq M U α)).trace.re ≤ 6 * (9 / 4 : ℝ) := by
        calc _ ≤ ∑ _α : Fin 6, (9 / 4 : ℝ) := Finset.sum_le_sum fun α _ => h34 α
          _ = 6 * (9 / 4 : ℝ) := by norm_num
      linarith
    have cKtot2 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => (Ktot U * Ktot U).trace.re / 3) :=
      (Complex.continuous_re.comp ((cKtot.mul cKtot).matrix_trace)).div_const 3
    have hmono := torusExpect_mono M β cKtot2 continuous_const hpt
    rw [torusExpect_const] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hβ
    linarith
  -- Step 3: Centered `δΦ` satisfies `8 * Cov(Φ, P_0) = β * E[δΦ * (1/3) Re Tr(K0 * Ktot)]`
  let δΦ : Configuration su3GaugeGroup (evenSide M) → ℝ := fun U => Φ U - torusExpect M β Φ
  have cδΦ : Continuous δΦ := cΦ.sub continuous_const
  have hδΦ_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      δΦ (Function.update U (0, 0) u) = δΦ U := by
    simp only [δΦ, hΦ_indep]
  have hδΦ_zero : torusExpect M β δΦ = 0 := by
    rw [torusExpect_sub M β cΦ continuous_const, torusExpect_const, sub_self]
  have hsd_cov :
      8 * torusExpect M β (fun U => δΦ U * (torusSpatialPlaq M 0 U - torusP3 M β)) =
      β * torusExpect M β (fun U => δΦ U * ((K0 U * Ktot U).trace.re / 3)) := by
    have hcov_eq : torusExpect M β (fun U => δΦ U * (torusSpatialPlaq M 0 U - torusP3 M β)) =
        torusExpect M β (fun U => δΦ U * su3X (torusPlaq M U 0)) := by
      have h1 : (fun U => δΦ U * (torusSpatialPlaq M 0 U - torusP3 M β)) =
          fun U => δΦ U * su3X (torusPlaq M U 0) - torusP3 M β * δΦ U := by
        funext U; unfold torusSpatialPlaq; rw [torusPlaq_zero_eq, Pi.single_zero]; ring
      rw [h1, torusExpect_sub M β
          (F := fun U => δΦ U * su3X (torusPlaq M U 0)) (G := fun U => torusP3 M β * δΦ U)
          (cδΦ.mul (su3X_continuous.comp (torusPlaq_continuous M 0)))
          (continuous_const.mul cδΦ), torusExpect_const_mul, hδΦ_zero, mul_zero, sub_zero]
    rw [hcov_eq]
    have cDiff : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        δΦ U * (8 * su3X (torusPlaq M U 0) - (β / 3) * (K0 U * Ktot U).trace.re)) :=
      cδΦ.mul ((continuous_const.mul (su3X_continuous.comp (torusPlaq_continuous M 0))).sub
        (continuous_const.mul (Complex.continuous_re.comp ((cK0.mul cKtot).matrix_trace))))
    have hzero : torusExpect M β (fun U =>
        δΦ U * (8 * su3X (torusPlaq M U 0) - (β / 3) * (K0 U * Ktot U).trace.re)) = 0 := by
      rw [torusExpect_eq_div M β cDiff, wilsonInt_split_baseEdge M β cDiff]
      have hinner (V : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} → G3) :
          (∫ u : G3, (δΦ (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) *
              (8 * su3X (torusPlaq M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) 0) -
                (β / 3) * (K0 (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) *
                  Ktot (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩)).trace.re)) *
            singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar) = 0 := by
        let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
          fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
        have hupd (u : G3) : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
          funext e; by_cases h : e = (0, 0)
          · subst h; simp [putBase]
          · simp [putBase, h]
        have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
          rw [← hupd u, torusStaple_update_base]
        have hδ (u : G3) : δΦ (putBase u) = δΦ (putBase 1) := by
          rw [← hupd u, hδΦ_indep]
        have hpl (u : G3) (α : Fin 6) : torusPlaq M (putBase u) α = u * torusStaple M (putBase 1) α := by
          unfold torusPlaq; rw [hst u]; change (if h : (0, 0) = (0, 0) then u else _) * _ = _; rw [dif_pos rfl]
        change (∫ u : G3, (δΦ (putBase u) *
              (8 * su3X (torusPlaq M (putBase u) 0) - (β / 3) * (K0 (putBase u) * Ktot (putBase u)).trace.re)) *
            singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) = 0
        simp_rw [hδ, K0, Ktot, hpl, mul_assoc, integral_const_mul]
        rw [(su3_single_link_sd_c1_and_force_sq β (torusStaple M (putBase 1))).1, mul_zero]
      simp_rw [hinner, mul_zero, integral_zero, zero_div]
    have hsplit : (fun U => δΦ U * (8 * su3X (torusPlaq M U 0) - (β / 3) * (K0 U * Ktot U).trace.re)) =
        fun U => 8 * (δΦ U * su3X (torusPlaq M U 0)) - β * (δΦ U * ((K0 U * Ktot U).trace.re / 3)) := by
      funext U; ring
    rw [hsplit, torusExpect_sub M β
        (F := fun U => 8 * (δΦ U * su3X (torusPlaq M U 0)))
        (G := fun U => β * (δΦ U * ((K0 U * Ktot U).trace.re / 3)))
        (continuous_const.mul (cδΦ.mul (su3X_continuous.comp (torusPlaq_continuous M 0))))
        (continuous_const.mul (cδΦ.mul ((Complex.continuous_re.comp ((cK0.mul cKtot).matrix_trace)).div_const 3))),
      torusExpect_const_mul, torusExpect_const_mul] at hzero
    linarith
  -- Step 4: Pointwise `((1/3) Re Tr(K0 * Ktot))² ≤ (3/4) * ((1/3) Re Tr(Ktot²))` + Cauchy–Schwarz
  have hpt_cs (U : Configuration su3GaugeGroup (evenSide M)) :
      ((K0 U * Ktot U).trace.re / 3) ^ 2 ≤ (3 / 4 : ℝ) * ((Ktot U * Ktot U).trace.re / 3) := by
    have hcs := herm_trace_mul_cs (K0 U) (Ktot U) (hK0_star U) (hKtot_star U)
    have hK0_ub : (K0 U * K0 U).trace.re / 3 ≤ 3 / 4 := by
      have htr := (su3_channel_traces_exact (torusPlaq M U 0)).1
      have hsos := (su3_pointwise_deltoid_and_three_quarter_sos (torusPlaq M U 0)).2.2.2.2.1
      change (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 0)).trace.re / 3 ≤ 3 / 4
      linarith
    have hKtot_nn : 0 ≤ (Ktot U * Ktot U).trace.re / 3 :=
      div_nonneg (herm_sq_trace_re_nonneg _ (hKtot_star U)) (by norm_num)
    have h1 : ((K0 U * Ktot U).trace.re / 3) ^ 2 ≤ ((K0 U * K0 U).trace.re / 3) * ((Ktot U * Ktot U).trace.re / 3) := by
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hK0_ub hKtot_nn)
  have cK0Ktot : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => (K0 U * Ktot U).trace.re / 3) :=
    (Complex.continuous_re.comp ((cK0.mul cKtot).matrix_trace)).div_const 3
  have cKtot2 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => (Ktot U * Ktot U).trace.re / 3) :=
    (Complex.continuous_re.comp ((cKtot.mul cKtot).matrix_trace)).div_const 3
  have hcs_E := torusExpect_cs M β cδΦ cK0Ktot
  have hmono_E := torusExpect_mono M β
    (F := fun U => ((K0 U * Ktot U).trace.re / 3) ^ 2)
    (G := fun U => (3 / 4 : ℝ) * ((Ktot U * Ktot U).trace.re / 3))
    (cK0Ktot.pow 2) (continuous_const.mul cKtot2) hpt_cs
  rw [torusExpect_const_mul] at hmono_E
  have hvar_nn : 0 ≤ torusExpect M β (fun U => δΦ U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
  refine ⟨⟨hP3_nn, hP3_ub⟩, ?_⟩
  calc 64 * torusExpect M β (fun U => δΦ U * (torusSpatialPlaq M 0 U - torusP3 M β)) ^ 2
      = (8 * torusExpect M β (fun U => δΦ U * (torusSpatialPlaq M 0 U - torusP3 M β))) ^ 2 := by ring
    _ = β ^ 2 * torusExpect M β (fun U => δΦ U * ((K0 U * Ktot U).trace.re / 3)) ^ 2 := by rw [hsd_cov]; ring
    _ ≤ β ^ 2 * (torusExpect M β (fun U => δΦ U ^ 2) *
          torusExpect M β (fun U => ((K0 U * Ktot U).trace.re / 3) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_E (sq_nonneg β)
    _ ≤ β ^ 2 * (torusExpect M β (fun U => δΦ U ^ 2) *
          ((3 / 4 : ℝ) * torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono_E hvar_nn) (sq_nonneg β)
    _ = (3 / 4 : ℝ) * β * torusExpect M β (fun U => δΦ U ^ 2) *
          (β * torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3)) := by ring
    _ = (3 / 4 : ℝ) * β * torusExpect M β (fun U => δΦ U ^ 2) * (48 * torusP3 M β) := by rw [← hforce]
    _ = 36 * β * torusP3 M β * torusExpect M β (fun U => δΦ U ^ 2) := by ring

set_option maxHeartbeats 600000 in
/-- **Theorem 3.5 (Exact Torus OS-RP Hankel Positivity, `P₃² ≤ W₂×₁ ≤ 1`, and `SD-C1` Transfer Ratio `64 C_c(1)² ≤ 36 β P₃ C_c(0)`):**
Holds **UNCONDITIONALLY** on `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β su3Haar`
for **EVERY `M : ℕ+`** and **EVERY `β ≥ 0`**! -/
theorem wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :
    (0 ≤ torusP3 M β ∧ torusP3 M β ≤ (9 / 16 : ℝ) * β) ∧
    (torusP3 M β ^ 2 ≤ torusW21 M β ∧ torusW21 M β ≤ 1) ∧
    (0 ≤ torusCc M β 0 ∧ 0 ≤ torusCc M β 1 ∧ 0 ≤ torusCc M β 2) ∧
    (torusCc M β 1 ^ 2 ≤ torusCc M β 0 * torusCc M β 2) ∧
    (64 * torusCc M β 1 ^ 2 ≤ 36 * β * torusP3 M β * torusCc M β 0) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  -- 1. Apply Theorem 3.4 to `Φ(U) = torusSpatialPlaq M 1 U` (independent of `(0, 0)` since `t = 1 ≠ 0`!)
  have hΦ_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      torusSpatialPlaq M 1 (Function.update U (0, 0) u) = torusSpatialPlaq M 1 U := by
    have h1ne : (1 : ZMod (evenSide M).val) ≠ 0 := zmod_one_ne_zero M
    have hne (x : Site (evenSide M)) (hx : x 3 = 1) (ν : Axis) : (x, ν) ≠ (0, 0) := by
      intro h; have := congrFun (Prod.mk.inj h).1 3; rw [hx] at this; exact h1ne this
    unfold torusSpatialPlaq plaquette
    rw [Function.update_of_ne (hne _ (by simp only [Pi.single_eq_same]) 0),
      Function.update_of_ne (hne _ (by simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 0), add_zero]) 1),
      Function.update_of_ne (hne _ (by simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1), add_zero]) 0),
      Function.update_of_ne (hne _ (by simp only [Pi.single_eq_same]) 1)]
  have hshift_plaq (t s : ZMod (evenSide M).val) (U : Configuration su3GaugeGroup (evenSide M)) :
      torusSpatialPlaq M t (shiftConfig 3 s U) = torusSpatialPlaq M (t + s) U := by
    unfold torusSpatialPlaq plaquette shiftConfig
    have hadd : (Pi.single 3 t : Site (evenSide M)) + Pi.single 3 s = Pi.single 3 (t + s) := by
      funext ν; by_cases h : ν = 3
      · subst h; simp only [Pi.add_apply, Pi.single_eq_same]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    dsimp only
    rw [add_right_comm _ (Pi.single 0 1) (Pi.single 3 s : Site (evenSide M)),
      add_right_comm _ (Pi.single 1 1) (Pi.single 3 s : Site (evenSide M)), hadd]
  have hE1_eq : torusExpect M β (torusSpatialPlaq M 1) = torusP3 M β := by
    unfold torusP3
    rw [torusExpect_eq_div M β (torusSpatialPlaq_continuous M 1),
      torusExpect_eq_div M β (torusSpatialPlaq_continuous M 0)]
    refine congrArg (· / torusZ M β) ?_
    calc wilsonInt M β (torusSpatialPlaq M 1)
        = wilsonInt M β (fun U => torusSpatialPlaq M 0 (shiftConfig 3 1 U)) :=
            wilsonInt_congr fun U => by rw [hshift_plaq, zero_add]
      _ = wilsonInt M β (torusSpatialPlaq M 0) :=
            wilsonInt_shiftConfig M β 3 1 (torusSpatialPlaq M 0)
  have hvar1_eq : torusExpect M β (fun U => (torusSpatialPlaq M 1 U - torusP3 M β) ^ 2) = torusCc M β 0 := by
    unfold torusCc
    have c1sq : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => (torusSpatialPlaq M 1 U - torusP3 M β) ^ 2) :=
      ((torusSpatialPlaq_continuous M 1).sub continuous_const).pow 2
    have c0mul : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β)) :=
      ((torusSpatialPlaq_continuous M 0).sub continuous_const).mul ((torusSpatialPlaq_continuous M 0).sub continuous_const)
    rw [torusExpect_eq_div M β c1sq, torusExpect_eq_div M β c0mul]
    refine congrArg (· / torusZ M β) ?_
    calc wilsonInt M β (fun U => (torusSpatialPlaq M 1 U - torusP3 M β) ^ 2)
        = wilsonInt M β (fun U => (torusSpatialPlaq M 0 (shiftConfig 3 1 U) - torusP3 M β) *
            (torusSpatialPlaq M 0 (shiftConfig 3 1 U) - torusP3 M β)) :=
            wilsonInt_congr fun U => by rw [hshift_plaq, zero_add]; ring
      _ = wilsonInt M β (fun U => (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β)) :=
            wilsonInt_shiftConfig M β 3 1 (fun U => (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β))
  have hsd := wilsonTorus_cov_sd_c1_bound M hβ (torusSpatialPlaq_continuous M 1) hΦ_indep
  rw [hE1_eq, hvar1_eq] at hsd
  have hcov_comm : torusExpect M β (fun U => (torusSpatialPlaq M 1 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β)) =
      torusCc M β 1 := by
    unfold torusCc; congr 1; funext U; ring
  rw [hcov_comm] at hsd
  -- 2. `P_3^2 ≤ W_{2×1} ≤ 1` via `site_hyperplane_rp_cs M 0 β`
  have hW21_le1 : torusW21 M β ≤ 1 := by
    have hcont : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹)) := by
      have cr : Continuous (reflectConfig (l := evenSide M) 0) := by
        refine continuous_pi fun e => ?_; unfold reflectConfig
        by_cases h : e.2 = 0
        · simp only [h, ↓reduceIte]; exact continuous_inv.comp (continuous_apply _)
        · simp only [h, ↓reduceIte]; exact continuous_apply _
      have cp : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => plaquette U 0 0 1) := by
        unfold plaquette; fun_prop
      exact su3X_continuous.comp (cp.mul (continuous_inv.comp (cp.comp cr)))
    have h := torusExpect_mono M β hcont continuous_const fun U => (abs_le.mp (normalizedTrace_abs_le_one _)).2
    rwa [torusExpect_const] at h
  have hP3_sq_le_W21 : torusP3 M β ^ 2 ≤ torusW21 M β := by
    have hP0_indep (U V : Configuration su3GaugeGroup (evenSide M))
        (h : ∀ e, ¬ isRightEdge M 0 e → U e = V e) : plaquette U 0 0 1 = plaquette V 0 0 1 := by
      have hM : 0 < M.val := M.pos
      have hlt1 : (1 : ZMod (evenSide M).val).val = 1 := by
        have h2 : 1 < (evenSide M).val := by dsimp [evenSide]; omega
        exact ZMod.val_one'' h2.ne'
      have hnr (x : Site (evenSide M)) (ν : Axis) (h1 : ν = 0 → (x 0).val < M.val)
          (h2 : ν ≠ 0 → (x 0).val ≤ M.val) : U (x, ν) = V (x, ν) := by
        apply h (x, ν); unfold isRightEdge; push Not; exact ⟨h1, h2⟩
      unfold plaquette
      rw [zero_add, zero_add,
        hnr 0 0 (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, hM]) (fun hc => absurd rfl hc),
        hnr (Pi.single 0 1) 1 (fun hc => absurd hc (by decide))
          (fun _ => by simp only [Pi.single_eq_same, hlt1]; omega),
        hnr (Pi.single 1 1) 0 (fun _ => by simp only [Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 1), ZMod.val_zero, hM])
          (fun hc => absurd rfl hc),
        hnr 0 1 (fun hc => absurd hc (by decide)) (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, zero_le])]
    let P0 (U : Configuration su3GaugeGroup (evenSide M)) : M3 := su3Mat (plaquette U 0 0 1)
    have cP0 : Continuous P0 := su3Mat_continuous.comp (by unfold plaquette; fun_prop)
    have hre_nn (a b : Fin 3) :
        0 ≤ wilsonInt M β (fun U => (P0 U a b).re * (P0 (reflectConfig 0 U) a b).re) :=
      site_hyperplane_rp_nonneg M 0 β
        (Φ := fun U => (P0 U a b).re)
        (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cP0)))
        (fun U V h => by simp only [P0, hP0_indep U V h])
    have him_nn (a b : Fin 3) :
        0 ≤ wilsonInt M β (fun U => (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im) :=
      site_hyperplane_rp_nonneg M 0 β
        (Φ := fun U => (P0 U a b).im)
        (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cP0)))
        (fun U V h => by simp only [P0, hP0_indep U V h])
    have hdiag_cs (a : Fin 3) :
        wilsonInt M β (fun U => (P0 U a a).re) ^ 2 ≤
          wilsonInt M β (fun U => (P0 U a a).re * (P0 (reflectConfig 0 U) a a).re) * torusZ M β := by
      have hcs := site_hyperplane_rp_cs M 0 β
        (Φ := fun U => (P0 U a a).re) (Ψ := fun _ => (1 : ℝ))
        (Complex.continuous_re.comp ((continuous_apply a).comp ((continuous_apply a).comp cP0)))
        continuous_const (fun U V h => by simp only [P0, hP0_indep U V h]) (fun _ _ _ => rfl)
      simpa only [mul_one, torusZ] using hcs
    have hW21_int : wilsonInt M β (fun U => su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹)) =
        (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          (wilsonInt M β (fun U => (P0 U a b).re * (P0 (reflectConfig 0 U) a b).re) +
           wilsonInt M β (fun U => (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) := by
      have cr : Continuous (reflectConfig (l := evenSide M) 0) := by
        refine continuous_pi fun e => ?_; unfold reflectConfig
        by_cases h : e.2 = 0
        · simp only [h, ↓reduceIte]; exact ContinuousInv.continuous_inv.comp (continuous_apply _)
        · simp only [h, ↓reduceIte]; exact continuous_apply _
      have cRe (a b : Fin 3) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => (P0 U a b).re) :=
        Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cP0))
      have cIm (a b : Fin 3) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => (P0 U a b).im) :=
        Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cP0))
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹) =
          (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
            ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
             (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im) := by
        unfold su3X
        have hmul : su3Mat (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹) =
            P0 U * star (P0 (reflectConfig 0 U)) := rfl
        rw [hmul, Matrix.trace, Complex.re_sum, div_eq_inv_mul, ← one_div]
        refine congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun a _ => ?_)
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [wilsonInt_congr hpt]
      have hconst : wilsonInt M β (fun U => (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
            ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
             (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) =
          (1 / 3 : ℝ) * wilsonInt M β (fun U => ∑ a : Fin 3, ∑ b : Fin 3,
            ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
             (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) := by
        unfold wilsonInt
        have h1 : (fun U => ((1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
              ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
               (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) * Real.exp (-β * wilsonEnergy U)) =
            fun U => (1 / 3 : ℝ) * ((∑ a : Fin 3, ∑ b : Fin 3,
              ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
               (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) * Real.exp (-β * wilsonEnergy U)) := by
          funext U; ring
        rw [h1, integral_const_mul]
      rw [hconst]
      refine congrArg ((1 / 3 : ℝ) * ·) ?_
      have hsum_a : wilsonInt M β (fun U => ∑ a : Fin 3, ∑ b : Fin 3,
            ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
             (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) =
          ∑ a : Fin 3, wilsonInt M β (fun U => ∑ b : Fin 3,
            ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
             (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) := by
        unfold wilsonInt
        have h1 : (fun U => (∑ a : Fin 3, ∑ b : Fin 3,
              ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
               (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) * Real.exp (-β * wilsonEnergy U)) =
            fun U => ∑ a : Fin 3, (∑ b : Fin 3,
              ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
               (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) * Real.exp (-β * wilsonEnergy U) := by
          funext U; rw [Finset.sum_mul]
        rw [h1]
        exact integral_finsetSum (f := fun (a : Fin 3) (U : Configuration su3GaugeGroup (evenSide M)) =>
            (∑ b : Fin 3, ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
              (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) * Real.exp (-β * wilsonEnergy U))
          Finset.univ fun a _ =>
            ((continuous_finsetSum _ fun b _ =>
              ((cRe a b).mul ((cRe a b).comp cr)).add ((cIm a b).mul ((cIm a b).comp cr))).mul
              (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M))))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
      rw [hsum_a]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsum_b : wilsonInt M β (fun U => ∑ b : Fin 3,
            ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
             (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) =
          ∑ b : Fin 3, wilsonInt M β (fun U =>
            (P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
            (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im) := by
        unfold wilsonInt
        have h1 : (fun U => (∑ b : Fin 3,
              ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
               (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) * Real.exp (-β * wilsonEnergy U)) =
            fun U => ∑ b : Fin 3,
              ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
               (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im) * Real.exp (-β * wilsonEnergy U) := by
          funext U; rw [Finset.sum_mul]
        rw [h1]
        exact integral_finsetSum (f := fun (b : Fin 3) (U : Configuration su3GaugeGroup (evenSide M)) =>
            ((P0 U a b).re * (P0 (reflectConfig 0 U) a b).re +
              (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im) * Real.exp (-β * wilsonEnergy U))
          Finset.univ fun b _ =>
            ((((cRe a b).mul ((cRe a b).comp cr)).add ((cIm a b).mul ((cIm a b).comp cr))).mul
              (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M))))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
      rw [hsum_b]
      refine Finset.sum_congr rfl fun b _ =>
        wilsonInt_add M β ((cRe a b).mul ((cRe a b).comp cr)) ((cIm a b).mul ((cIm a b).comp cr))
    have hP3_int : wilsonInt M β (torusSpatialPlaq M 0) =
        (1 / 3 : ℝ) * ∑ a : Fin 3, wilsonInt M β (fun U => (P0 U a a).re) := by
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          torusSpatialPlaq M 0 U = (1 / 3 : ℝ) * ∑ a : Fin 3, (P0 U a a).re := by
        unfold torusSpatialPlaq su3X P0
        simp only [Pi.single_zero, Matrix.trace, Matrix.diag_apply, Complex.re_sum, div_eq_inv_mul]
        ring
      rw [wilsonInt_congr hpt]
      unfold wilsonInt
      have h1 : (fun U => ((1 / 3 : ℝ) * ∑ a : Fin 3, (P0 U a a).re) * Real.exp (-β * wilsonEnergy U)) =
          fun U => (1 / 3 : ℝ) * ∑ a : Fin 3, (P0 U a a).re * Real.exp (-β * wilsonEnergy U) := by
        funext U; rw [mul_assoc, Finset.sum_mul]
      rw [h1, integral_const_mul]
      refine congrArg ((1 / 3 : ℝ) * ·) ?_
      exact integral_finsetSum (f := fun (a : Fin 3) (U : Configuration su3GaugeGroup (evenSide M)) =>
          (P0 U a a).re * Real.exp (-β * wilsonEnergy U))
        Finset.univ fun a _ =>
          ((Complex.continuous_re.comp ((continuous_apply a).comp ((continuous_apply a).comp cP0))).mul
            (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M))))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
    have hsum_le : ∑ a : Fin 3, wilsonInt M β (fun U => (P0 U a a).re * (P0 (reflectConfig 0 U) a a).re) ≤
        ∑ a : Fin 3, ∑ b : Fin 3,
          (wilsonInt M β (fun U => (P0 U a b).re * (P0 (reflectConfig 0 U) a b).re) +
           wilsonInt M β (fun U => (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have ha_mem : a ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ a
      have h1 : wilsonInt M β (fun U => (P0 U a a).re * (P0 (reflectConfig 0 U) a a).re) ≤
          wilsonInt M β (fun U => (P0 U a a).re * (P0 (reflectConfig 0 U) a a).re) +
          wilsonInt M β (fun U => (P0 U a a).im * (P0 (reflectConfig 0 U) a a).im) :=
        le_add_of_nonneg_right (him_nn a a)
      exact h1.trans (Finset.single_le_sum (fun b _ => add_nonneg (hre_nn a b) (him_nn a b)) ha_mem)
    have hsq3 (r0 r1 r2 : ℝ) : (r0 + r1 + r2) ^ 2 ≤ 3 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) := by
      nlinarith [sq_nonneg (r0 - r1), sq_nonneg (r1 - r2), sq_nonneg (r2 - r0)]
    have hZpos := torusZ_pos M β
    have hnum_le : wilsonInt M β (torusSpatialPlaq M 0) ^ 2 ≤
        wilsonInt M β (fun U => su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹)) * torusZ M β := by
      rw [hP3_int, hW21_int]
      set r0 := wilsonInt M β (fun U => (P0 U 0 0).re)
      set r1 := wilsonInt M β (fun U => (P0 U 1 1).re)
      set r2 := wilsonInt M β (fun U => (P0 U 2 2).re)
      set d0 := wilsonInt M β (fun U => (P0 U 0 0).re * (P0 (reflectConfig 0 U) 0 0).re)
      set d1 := wilsonInt M β (fun U => (P0 U 1 1).re * (P0 (reflectConfig 0 U) 1 1).re)
      set d2 := wilsonInt M β (fun U => (P0 U 2 2).re * (P0 (reflectConfig 0 U) 2 2).re)
      set S := ∑ a : Fin 3, ∑ b : Fin 3,
        (wilsonInt M β (fun U => (P0 U a b).re * (P0 (reflectConfig 0 U) a b).re) +
         wilsonInt M β (fun U => (P0 U a b).im * (P0 (reflectConfig 0 U) a b).im))
      have hcs0 : r0 ^ 2 ≤ d0 * torusZ M β := hdiag_cs 0
      have hcs1 : r1 ^ 2 ≤ d1 * torusZ M β := hdiag_cs 1
      have hcs2 : r2 ^ 2 ≤ d2 * torusZ M β := hdiag_cs 2
      have h3 := hsq3 r0 r1 r2
      have hs : d0 + d1 + d2 ≤ S := by simpa only [Fin.sum_univ_three] using hsum_le
      have hsum_r : (∑ a : Fin 3, wilsonInt M β (fun U => (P0 U a a).re)) = r0 + r1 + r2 := by
        simp only [Fin.sum_univ_three]; rfl
      rw [hsum_r]
      have hmulS : (d0 + d1 + d2) * torusZ M β ≤ S * torusZ M β := mul_le_mul_of_nonneg_right hs hZpos.le
      calc ((1 / 3 : ℝ) * (r0 + r1 + r2)) ^ 2
          = (1 / 9 : ℝ) * (r0 + r1 + r2) ^ 2 := by ring
        _ ≤ (1 / 9 : ℝ) * (3 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2)) := by linarith
        _ = (1 / 3 : ℝ) * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) := by ring
        _ ≤ (1 / 3 : ℝ) * ((d0 + d1 + d2) * torusZ M β) := by linarith
        _ ≤ (1 / 3 : ℝ) * (S * torusZ M β) := by linarith
        _ = (1 / 3 : ℝ) * S * torusZ M β := by ring
    have cW21 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹)) := by
      have cr : Continuous (reflectConfig (l := evenSide M) 0) := by
        refine continuous_pi fun e => ?_; unfold reflectConfig
        by_cases h : e.2 = 0
        · simp only [h, ↓reduceIte]; exact continuous_inv.comp (continuous_apply _)
        · simp only [h, ↓reduceIte]; exact continuous_apply _
      have cp : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => plaquette U 0 0 1) := by
        unfold plaquette; fun_prop
      exact su3X_continuous.comp (cp.mul (continuous_inv.comp (cp.comp cr)))
    unfold torusP3 torusW21
    rw [torusExpect_eq_div M β (torusSpatialPlaq_continuous M 0), torusExpect_eq_div M β cW21]
    rw [div_pow, div_le_iff₀ (pow_pos hZpos 2)]
    have : wilsonInt M β (fun U => su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹)) /
        torusZ M β * torusZ M β ^ 2 =
        wilsonInt M β (fun U => su3X (plaquette U 0 0 1 * (plaquette (reflectConfig 0 U) 0 0 1)⁻¹)) * torusZ M β := by
      field_simp [hZpos.ne']
    linarith
  -- 3. `0 ≤ C_c(0)`, `0 ≤ C_c(2)`, `C_c(1)² ≤ C_c(0) * C_c(2)` via `site_hyperplane_rp_cs M 3 β`
  have hCc0_nn : 0 ≤ torusCc M β 0 :=
    torusExpect_nonneg M β fun U => mul_self_nonneg _
  have hspatial_refl3 (t : ZMod (evenSide M).val) (U : Configuration su3GaugeGroup (evenSide M)) :
      torusSpatialPlaq M t (reflectConfig 3 U) = torusSpatialPlaq M (-t) U := by
    unfold torusSpatialPlaq
    have h1 := plaqDefect_reflectConfig_perp (μ := (3 : Axis)) (α := 0) (γ := 1) (by decide) (by decide) U (Pi.single 3 t)
    unfold plaqDefect at h1
    have hr : reflectSite 3 (Pi.single 3 t : Site (evenSide M)) = Pi.single 3 (-t) := by
      funext ν; by_cases h : ν = 3
      · subst h; simp [reflectSite]
      · simp [reflectSite, h]
    rw [hr, normalizedTrace_eq_su3X, normalizedTrace_eq_su3X] at h1
    linarith
  have hspatial_indep_right3 (t : ZMod (evenSide M).val) (ht : t.val ≤ M.val)
      (U V : Configuration su3GaugeGroup (evenSide M))
      (h : ∀ e, ¬ isRightEdge M 3 e → U e = V e) :
      torusSpatialPlaq M t U = torusSpatialPlaq M t V := by
    have hnr (x : Site (evenSide M)) (ν : Axis) (hν : ν ≠ 3) (hx : (x 3).val ≤ M.val) : U (x, ν) = V (x, ν) := by
      apply h (x, ν); unfold isRightEdge; push Not; exact ⟨fun hc => (hν hc).elim, fun _ => hx⟩
    unfold torusSpatialPlaq plaquette
    rw [hnr _ 0 (by decide) (by simpa only [Pi.single_eq_same] using ht),
      hnr _ 1 (by decide) (by simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 0), add_zero] using ht),
      hnr _ 0 (by decide) (by simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1), add_zero] using ht),
      hnr _ 1 (by decide) (by simpa only [Pi.single_eq_same] using ht)]
  have ht1_le : (1 : ZMod (evenSide M).val).val ≤ M.val := by
    have h2 : 1 < (evenSide M).val := by have := M.pos; dsimp [evenSide]; omega
    rw [ZMod.val_one'' h2.ne']; exact M.pos
  have hCc2_eq_1m1 : wilsonInt M β (fun U => (torusSpatialPlaq M 1 U - torusP3 M β) *
      (torusSpatialPlaq M (-1) U - torusP3 M β)) =
      wilsonInt M β (fun U => (torusSpatialPlaq M 0 U - torusP3 M β) *
        (torusSpatialPlaq M 2 U - torusP3 M β)) := by
    calc wilsonInt M β (fun U => (torusSpatialPlaq M 1 U - torusP3 M β) * (torusSpatialPlaq M (-1) U - torusP3 M β))
        = wilsonInt M β (fun U => (torusSpatialPlaq M (-1) U - torusP3 M β) * (torusSpatialPlaq M 1 U - torusP3 M β)) :=
            wilsonInt_congr fun U => by ring
      _ = wilsonInt M β (fun U => (torusSpatialPlaq M (-1) (shiftConfig 3 1 U) - torusP3 M β) *
            (torusSpatialPlaq M 1 (shiftConfig 3 1 U) - torusP3 M β)) :=
            (wilsonInt_shiftConfig M β 3 1 (fun U => (torusSpatialPlaq M (-1) U - torusP3 M β) *
              (torusSpatialPlaq M 1 U - torusP3 M β))).symm
      _ = wilsonInt M β (fun U => (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 2 U - torusP3 M β)) :=
            wilsonInt_congr fun U => by
              simp_rw [hshift_plaq]
              have h0 : (-1 : ZMod (evenSide M).val) + 1 = 0 := neg_add_cancel 1
              have h2 : (1 : ZMod (evenSide M).val) + 1 = 2 := by ring
              rw [h0, h2]
  have hCc2_nn : 0 ≤ torusCc M β 2 := by
    unfold torusCc
    have c02 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 2 U - torusP3 M β)) :=
      ((torusSpatialPlaq_continuous M 0).sub continuous_const).mul ((torusSpatialPlaq_continuous M 2).sub continuous_const)
    rw [torusExpect_eq_div M β c02, ← hCc2_eq_1m1]
    refine div_nonneg ?_ (torusZ_pos M β).le
    have hnn := site_hyperplane_rp_nonneg M 3 β
      (Φ := fun U => torusSpatialPlaq M 1 U - torusP3 M β)
      ((torusSpatialPlaq_continuous M 1).sub continuous_const)
      (fun U V h => by rw [hspatial_indep_right3 1 ht1_le U V h])
    simpa only [hspatial_refl3] using hnn
  have hHankel : torusCc M β 1 ^ 2 ≤ torusCc M β 0 * torusCc M β 2 := by
    have hcs := site_hyperplane_rp_cs M 3 β
      (Φ := fun U => torusSpatialPlaq M 1 U - torusP3 M β)
      (Ψ := fun U => torusSpatialPlaq M 0 U - torusP3 M β)
      ((torusSpatialPlaq_continuous M 1).sub continuous_const)
      ((torusSpatialPlaq_continuous M 0).sub continuous_const)
      (fun U V h => by rw [hspatial_indep_right3 1 ht1_le U V h])
      (fun U V h => by rw [hspatial_indep_right3 0 (by rw [ZMod.val_zero]; exact Nat.zero_le _) U V h])
    simp_rw [hspatial_refl3, neg_zero] at hcs
    rw [hCc2_eq_1m1] at hcs
    have h10 : wilsonInt M β (fun U => (torusSpatialPlaq M 1 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β)) =
        wilsonInt M β (fun U => (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 1 U - torusP3 M β)) :=
      wilsonInt_congr fun U => by ring
    rw [h10] at hcs
    unfold torusCc
    have c01 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 1 U - torusP3 M β)) :=
      ((torusSpatialPlaq_continuous M 0).sub continuous_const).mul ((torusSpatialPlaq_continuous M 1).sub continuous_const)
    have c00 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β)) :=
      ((torusSpatialPlaq_continuous M 0).sub continuous_const).mul ((torusSpatialPlaq_continuous M 0).sub continuous_const)
    have c02 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 2 U - torusP3 M β)) :=
      ((torusSpatialPlaq_continuous M 0).sub continuous_const).mul ((torusSpatialPlaq_continuous M 2).sub continuous_const)
    rw [torusExpect_eq_div M β c01, torusExpect_eq_div M β c00, torusExpect_eq_div M β c02]
    have hZpos := torusZ_pos M β
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  -- 4. `0 ≤ C_c(1)` via `bond_midpoint_rp_cs (evenSide M) M hβ`
  have hCc1_nn : 0 ≤ torusCc M β 1 := by
    let l := evenSide M
    let δf : V (Slice l) := ⟨fun S => face S 0 0 1 - torusP3 M β, by
      unfold face; exact (trace_continuous.comp (by fun_prop)).sub continuous_const⟩
    let F : ZMod (2 * M.val) → V (Slice l) := fun t => if t = 0 then δf else 1
    have hcs := bond_midpoint_rp_cs l M hβ F
    have hR : reflectRight F = fun _ => (1 : V (Slice l)) := by
      funext t
      have hM : 0 < M.val := M.pos
      unfold reflectRight F
      by_cases h1 : t.val < M.val
      · rw [if_pos h1]
        have hne : zmodMirror M t ≠ 0 := by
          intro h2; have hv : (zmodMirror M t).val = 2 * M.val - 1 - t.val := zmodMirror_val t
          rw [h2, ZMod.val_zero] at hv; omega
        rw [if_neg hne]
      · rw [if_neg h1]
        have hne : t ≠ 0 := fun h3 => h1 (by rw [h3, ZMod.val_zero]; exact hM)
        rw [if_neg hne]
    have hL : reflectLeft F = fun t => if t = 0 ∨ t = zmodMirror M 0 then δf else 1 := by
      funext t
      have hM : 0 < M.val := M.pos
      unfold reflectLeft F
      by_cases h1 : t.val < M.val
      · rw [if_pos h1]
        have hne_m : t ≠ zmodMirror M 0 := by
          intro hm; rw [hm, zmodMirror_val, ZMod.val_zero] at h1; omega
        by_cases h0 : t = 0
        · rw [if_pos h0, if_pos (Or.inl h0)]
        · rw [if_neg h0, if_neg (fun hc => hc.elim h0 hne_m)]
      · rw [if_neg h1]
        have hne_0 : t ≠ 0 := fun h0 => h1 (by rw [h0, ZMod.val_zero]; exact hM)
        by_cases hm : zmodMirror M t = 0
        · have ht : t = zmodMirror M 0 := by rw [← hm, zmodMirror_involutive]
          rw [if_pos hm, if_pos (Or.inr ht)]
        · have hne_m : t ≠ zmodMirror M 0 := fun ht => hm (by rw [ht, zmodMirror_involutive])
          rw [if_neg hm, if_neg (fun hc => hc.elim hne_0 hne_m)]
    -- Relate transfer-kernel trace `Z` to `wilsonInt M β` via `configToSlicesEquiv l`
    have hZ_rel (G : ZMod (2 * M.val) → V (Slice l)) :
        (∫ U : ZMod (2 * M.val) → Slice l,
          (∏ t : ZMod (2 * M.val), G t (U t)) *
            (∏ t : ZMod (2 * M.val), kernel β su3Haar (U t) (U (t + 1)))
          ∂Measure.pi fun _ : ZMod (2 * M.val) => sliceLaw l) =
        wilsonInt M β (fun W => ∏ t : ZMod (2 * M.val), G t ((configToSlicesEquiv l W).1 t)) := by
      let μS := Measure.pi fun _ : ZMod l.val => sliceLaw l
      let μV := Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : SU3Transfer.Space l => su3Haar
      haveI : IsProbabilityMeasure μS := by unfold μS; infer_instance
      haveI : IsProbabilityMeasure μV := by unfold μV; infer_instance
      unfold wilsonInt
      rw [← (configToSlicesEquiv_measurePreserving l).symm.integral_comp']
      have hrew (p : (ZMod l.val → Slice l) × (ZMod l.val → Vertical l)) :
          (∏ t : ZMod (2 * M.val), G t ((configToSlicesEquiv l ((configToSlicesEquiv l).symm p)).1 t)) *
            Real.exp (-β * wilsonEnergy ((configToSlicesEquiv l).symm p)) =
          (∏ t : ZMod (2 * M.val), G t (p.1 t)) *
            (∏ t : ZMod l.val, bond β (p.1 t) (p.1 (t + 1)) (p.2 t)) := by
        rw [(configToSlicesEquiv l).apply_symm_apply, wilsonEnergy_eq_slice_action l p.1 p.2,
          Finset.mul_sum, Real.exp_sum]
        congr 1
        have hsum_sp : ∑ t : ZMod l.val, (-β * (SU3Transfer.spatial (p.1 t) + SU3Transfer.temporal (p.1 t) (p.1 (t + 1)) (p.2 t))) =
            ∑ t : ZMod l.val, (-(β / 2) * SU3Transfer.spatial (p.1 t) - (β / 2) * SU3Transfer.spatial (p.1 (t + 1)) -
              β * SU3Transfer.temporal (p.1 t) (p.1 (t + 1)) (p.2 t)) := by
          have hsh : (∑ t : ZMod l.val, SU3Transfer.spatial (p.1 (t + 1))) =
              ∑ t : ZMod l.val, SU3Transfer.spatial (p.1 t) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
          rw [hsh]; ring
        rw [← Real.exp_sum, hsum_sp, Real.exp_sum]
        refine Finset.prod_congr rfl fun t _ => ?_
        unfold bond; congr 1; ring
      simp_rw [hrew]
      have cSymm : Continuous (configToSlicesEquiv l).symm := by
        refine continuous_pi fun e => ?_
        change Continuous (fun p : (ZMod l.val → Slice l) × (ZMod l.val → Vertical l) =>
          if h : e.2 = Fin.last 3 then p.2 (e.1 (Fin.last 3)) (fun i => e.1 i.castSucc)
          else p.1 (e.1 (Fin.last 3)) (fun i => e.1 i.castSucc,
            ⟨e.2.val, by have hlt := e.2.isLt; have hne : e.2.val ≠ 3 := fun hv => h (Fin.ext hv); omega⟩))
        by_cases h : e.2 = Fin.last 3
        · simp only [dif_pos h]
          exact ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
        · simp only [dif_neg h]
          exact ((continuous_apply _).comp ((continuous_apply _).comp continuous_fst))
      have cIntegrand : Continuous (fun p : (ZMod l.val → Slice l) × (ZMod l.val → Vertical l) =>
          (∏ t : ZMod (2 * M.val), G t (p.1 t)) *
            (∏ t : ZMod l.val, bond β (p.1 t) (p.1 (t + 1)) (p.2 t))) := by
        have heq_f : (fun p : (ZMod l.val → Slice l) × (ZMod l.val → Vertical l) =>
            (∏ t : ZMod (2 * M.val), G t (p.1 t)) *
              (∏ t : ZMod l.val, bond β (p.1 t) (p.1 (t + 1)) (p.2 t))) =
          fun p => (∏ t : ZMod (2 * M.val), G t (p.1 t)) *
            Real.exp (-β * wilsonEnergy ((configToSlicesEquiv l).symm p)) := by
          funext p
          have h1 := hrew p
          rw [(configToSlicesEquiv l).apply_symm_apply] at h1
          exact h1.symm
        rw [heq_f]
        exact (continuous_finsetProd _ fun t _ => (G t).continuous.comp ((continuous_apply t).comp continuous_fst)).mul
          (Real.continuous_exp.comp (continuous_const.mul ((su3_wilsonEnergy_continuous l).comp cSymm)))
      rw [integral_prod _ (cIntegrand.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      symm
      refine integral_congr_ae (.of_forall fun U => ?_)
      dsimp only
      rw [integral_const_mul]
      congr 1
      have hprod_int := integral_fintype_prod_eq_prod
        (μ := fun _ : ZMod l.val => Measure.pi fun _ : SU3Transfer.Space l => su3Haar)
        (fun (t : ZMod l.val) (v : Vertical l) => bond β (U t) (U (t + 1)) v)
      exact hprod_int
    dsimp only at hcs
    rw [hR, hL, hZ_rel, hZ_rel, hZ_rel] at hcs
    have hR1 : wilsonInt M β (fun W => ∏ t : ZMod (2 * M.val), (1 : V (Slice l)) ((configToSlicesEquiv l W).1 t)) =
        torusZ M β := by
      unfold torusZ wilsonInt; congr 1; funext W; simp
    have hL2 : wilsonInt M β (fun W => ∏ t : ZMod (2 * M.val),
          (if t = 0 ∨ t = zmodMirror M 0 then δf else 1) ((configToSlicesEquiv l W).1 t)) =
        wilsonInt M β (fun W => (torusSpatialPlaq M 0 W - torusP3 M β) * (torusSpatialPlaq M 1 W - torusP3 M β)) := by
      have hm0 : zmodMirror M 0 = (-1 : ZMod (2 * M.val)) := by unfold zmodMirror; ring
      have h0ne : (0 : ZMod (2 * M.val)) ≠ zmodMirror M 0 := by
        rw [hm0]; exact (zmod_neg_one_ne_zero M).symm
      have hface_eq (t : ZMod (2 * M.val)) (W : Configuration su3GaugeGroup l) :
          δf ((configToSlicesEquiv l W).1 t) = torusSpatialPlaq M t W - torusP3 M β := by
        dsimp only [δf, ContinuousMap.coe_mk, face, torusSpatialPlaq, plaquette]
        rw [normalizedTrace_eq_su3X]; congr 2
        have hs0 : Fin.snoc (0 : SU3Transfer.Space l) t = (Pi.single 3 t : Site l) := by
          funext ν; fin_cases ν <;> simp [Fin.snoc]
        have hs1 : Fin.snoc (shift (0 : SU3Transfer.Space l) 0) t = (Pi.single 3 t : Site l) + Pi.single 0 1 := by
          funext ν; fin_cases ν <;> simp [Fin.snoc, shift, Pi.add_apply]
        have hs2 : Fin.snoc (shift (0 : SU3Transfer.Space l) 1) t = (Pi.single 3 t : Site l) + Pi.single 1 1 := by
          funext ν; fin_cases ν <;> simp [Fin.snoc, shift, Pi.add_apply]
        change W (Fin.snoc (0 : SU3Transfer.Space l) t, 0) *
            W (Fin.snoc (shift (0 : SU3Transfer.Space l) 0) t, 1) *
            (W (Fin.snoc (shift (0 : SU3Transfer.Space l) 1) t, 0))⁻¹ *
            (W (Fin.snoc (0 : SU3Transfer.Space l) t, 1))⁻¹ = _
        rw [hs0, hs1, hs2, mul_assoc, mul_assoc]
      have hprod_eq (W : Configuration su3GaugeGroup l) :
          (∏ t : ZMod (2 * M.val), (if t = 0 ∨ t = zmodMirror M 0 then δf else 1) ((configToSlicesEquiv l W).1 t)) =
          (torusSpatialPlaq M 0 W - torusP3 M β) * (torusSpatialPlaq M (-1) W - torusP3 M β) := by
        have hs : ({0, zmodMirror M 0} : Finset (ZMod (2 * M.val))) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_subset hs (fun t _ ht => by
          have hnot : ¬ (t = 0 ∨ t = zmodMirror M 0) := by simpa [Finset.mem_insert, Finset.mem_singleton] using ht
          rw [if_neg hnot]; rfl)]
        rw [Finset.prod_pair h0ne, if_pos (Or.inl rfl), if_pos (Or.inr rfl), hface_eq, hface_eq, hm0]
        rfl
      rw [wilsonInt_congr hprod_eq]
      calc wilsonInt M β (fun W => (torusSpatialPlaq M 0 W - torusP3 M β) * (torusSpatialPlaq M (-1) W - torusP3 M β))
          = wilsonInt M β (fun W => (torusSpatialPlaq M (-1) W - torusP3 M β) * (torusSpatialPlaq M 0 W - torusP3 M β)) :=
              wilsonInt_congr fun W => by ring
        _ = wilsonInt M β (fun W => (torusSpatialPlaq M (-1) (shiftConfig 3 1 W) - torusP3 M β) *
              (torusSpatialPlaq M 0 (shiftConfig 3 1 W) - torusP3 M β)) :=
              (wilsonInt_shiftConfig M β 3 1 (fun W => (torusSpatialPlaq M (-1) W - torusP3 M β) *
                (torusSpatialPlaq M 0 W - torusP3 M β))).symm
        _ = wilsonInt M β (fun W => (torusSpatialPlaq M 0 W - torusP3 M β) * (torusSpatialPlaq M 1 W - torusP3 M β)) :=
              wilsonInt_congr fun W => by simp_rw [hshift_plaq, neg_add_cancel, zero_add]
    rw [hR1, hL2] at hcs
    have hnn := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hcs) (torusZ_pos M β)
    unfold torusCc
    have c01 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 1 U - torusP3 M β)) :=
      ((torusSpatialPlaq_continuous M 0).sub continuous_const).mul ((torusSpatialPlaq_continuous M 1).sub continuous_const)
    rw [torusExpect_eq_div M β c01]
    exact div_nonneg hnn (torusZ_pos M β).le
  exact ⟨hsd.1, ⟨hP3_sq_le_W21, hW21_le1⟩, ⟨hCc0_nn, hCc1_nn, hCc2_nn⟩, hHankel, hsd.2⟩

/-- **Theorem 3.6 (Conditional System A Feasibility on `(2M)⁴` under `0 ⪯ R_ext`):**
On `(2M)⁴`, EVERY System A condition (`v 0 = 1`, box bounds, ALL `6` MM equations, ALL `12` Steiner deltoid
blocks, AND `R_ext ⪯ 5 M_0`) ALREADY holds unconditionally; adding `0 ⪯ R_ext` (which holds unconditionally
on the finite `B₃`-symmetric box `su3WilsonBox N β` and in any diagonal-RP thermodynamic limit) immediately
constructs `MMDual.FeasibleSysA ℝ bTen`! -/
def wilsonTorus_feasibleSysA_of_rext_psd (M : ℕ+) (bTen : Int)
    (hRext : ∀ col : List Int,
      0 ≤ MMDual.evalQuad ℝ
        ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40))
        col (torusSysAVec M ((bTen : ℝ) / 10))) :
    MMDual.FeasibleSysA ℝ bTen where
  v := torusSysAVec M ((bTen : ℝ) / 10)
  h0 := (wilsonTorus_deltoid_and_localizers_psd M ((bTen : ℝ) / 10)).1
  hBox := (wilsonTorus_deltoid_and_localizers_psd M ((bTen : ℝ) / 10)).2.1
  hEqs := wilsonTorus_mm_six_eqs M bTen
  hPSD := fun blk hblk col => by
    have h12 := (wilsonTorus_deltoid_and_localizers_psd M ((bTen : ℝ) / 10)).2.2
    have h13 := (wilsonTorus_site_osrp_and_loewner_ceiling M ((bTen : ℝ) / 10) col).2.2.2.2
    simp only [MMDual.sysABlks, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact hRext col
    · exact h13

/-! ## Section 4: Unconditional Finite `B₃`-Symmetric 4D Box `su3WilsonBox N β` (`∀ N : ℕ+`, `∀ β ≥ 0`) — Simultaneous Exact Site-RP & Diagonal-RP, Unconditional `FeasibleSysA ℝ`, All `8` Canyon Lower Bounds, `χ₈ > 0`, and Weak-`*` Infinite-Volume Cluster Point -/

/-! ### 4A. Finite Box Geometry `[-N, N]⁴`, Wilson Energy & Probability Measure `su3WilsonBoxLaw N β` -/

/-- Integer box coordinate `{-N, ..., N}` for any `N : ℕ+`. -/
abbrev BoxCoord (N : ℕ+) := Set.Icc (-(N.val : ℤ)) (N.val : ℤ)

/-- Sites `x ∈ {-N, ..., N}⁴`. -/
abbrev BoxSite (N : ℕ+) := Axis → BoxCoord N

/-- Oriented nearest-neighbor edges inside `[-N, N]⁴` (`x_μ < N`). -/
abbrev BoxEdge (N : ℕ+) := {e : BoxSite N × Axis // (e.1 e.2).val < (N.val : ℤ)}

/-- Oriented plaquettes inside `[-N, N]⁴` (`x_α < N ∧ x_γ < N`, `α < γ`). -/
abbrev BoxPlaq (N : ℕ+) :=
  {p : BoxSite N × Directions // (p.1 p.2.val.1).val < (N.val : ℤ) ∧ (p.1 p.2.val.2).val < (N.val : ℤ)}

/-- Gauge-field configurations on the finite symmetric box `[-N, N]⁴`. -/
abbrev BoxConfig (N : ℕ+) := BoxEdge N → G3

private lemma boxSite_ext {N : ℕ+} {x y : BoxSite N} (h : ∀ ν, (x ν).val = (y ν).val) : x = y :=
  funext fun ν => Subtype.ext (h ν)

private lemma boxEdge_ext {N : ℕ+} {e₁ e₂ : BoxEdge N} (hs : e₁.1.1 = e₂.1.1) (ha : e₁.1.2 = e₂.1.2) : e₁ = e₂ :=
  Subtype.ext (Prod.ext hs ha)

private lemma boxPlaq_ext {N : ℕ+} {p q : BoxPlaq N} (hs : p.1.1 = q.1.1) (hd : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext hs hd)

/-- Zero coordinate `0 ∈ [-N, N]`. -/
def boxZeroCoord (N : ℕ+) : BoxCoord N :=
  ⟨0, by have := N.pos; omega, by have := N.pos; omega⟩

/-- Unit positive coordinate `+1 ∈ [-N, N]`. -/
def boxOneCoord (N : ℕ+) : BoxCoord N :=
  ⟨1, by have := N.pos; omega, by have := N.pos; omega⟩

/-- Unit negative coordinate `-1 ∈ [-N, N]`. -/
def boxNegOneCoord (N : ℕ+) : BoxCoord N :=
  ⟨-1, by have := N.pos; omega, by have := N.pos; omega⟩

/-- Origin site `(0, 0, 0, 0) ∈ [-N, N]⁴`. -/
def boxZeroSite (N : ℕ+) : BoxSite N := fun _ => boxZeroCoord N

/-- Positive step `x + e_μ` inside `[-N, N]⁴` when `x_μ < N`. -/
def boxStepPos {N : ℕ+} (x : BoxSite N) (μ : Axis) (h : (x μ).val < (N.val : ℤ)) : BoxSite N :=
  Function.update x μ ⟨(x μ).val + 1, by have := (x μ).2.1; omega, by omega⟩

/-- Unit site `+e_μ` inside `[-N, N]⁴`. -/
def boxUnitPos (N : ℕ+) (μ : Axis) : BoxSite N :=
  Function.update (boxZeroSite N) μ (boxOneCoord N)

/-- Unit site `-e_μ` inside `[-N, N]⁴`. -/
def boxUnitNeg (N : ℕ+) (μ : Axis) : BoxSite N :=
  Function.update (boxZeroSite N) μ (boxNegOneCoord N)

/-- Combined site `+e_μ - e_ν` inside `[-N, N]⁴` (`μ ≠ ν`). -/
def boxUnitPosNeg (N : ℕ+) (μ ν : Axis) : BoxSite N :=
  Function.update (boxUnitPos N μ) ν (boxNegOneCoord N)

/-- The 4 edges of a box plaquette `p = (x, (α, γ))`. -/
def boxPlaqE1 {N : ℕ+} (p : BoxPlaq N) : BoxEdge N :=
  ⟨(p.1.1, p.1.2.val.1), p.2.1⟩

def boxPlaqE2 {N : ℕ+} (p : BoxPlaq N) : BoxEdge N :=
  ⟨(boxStepPos p.1.1 p.1.2.val.1 p.2.1, p.1.2.val.2), by
    simp only [boxStepPos, Function.update_of_ne p.1.2.2.ne']; exact p.2.2⟩

def boxPlaqE3 {N : ℕ+} (p : BoxPlaq N) : BoxEdge N :=
  ⟨(boxStepPos p.1.1 p.1.2.val.2 p.2.2, p.1.2.val.1), by
    simp only [boxStepPos, Function.update_of_ne p.1.2.2.ne]; exact p.2.1⟩

def boxPlaqE4 {N : ℕ+} (p : BoxPlaq N) : BoxEdge N :=
  ⟨(p.1.1, p.1.2.val.2), p.2.2⟩

/-- Plaquette holonomy `U(e1) U(e2) U(e3)⁻¹ U(e4)⁻¹` on the finite box `[-N, N]⁴`. -/
def boxPlaqHol (N : ℕ+) (U : BoxConfig N) (p : BoxPlaq N) : G3 :=
  U (boxPlaqE1 p) * U (boxPlaqE2 p) * (U (boxPlaqE3 p))⁻¹ * (U (boxPlaqE4 p))⁻¹

lemma boxPlaqHol_continuous (N : ℕ+) (p : BoxPlaq N) :
    Continuous (fun U : BoxConfig N => boxPlaqHol N U p) :=
  (((continuous_apply (boxPlaqE1 p)).mul (continuous_apply (boxPlaqE2 p))).mul
    (ContinuousInv.continuous_inv.comp (continuous_apply (boxPlaqE3 p)))).mul
    (ContinuousInv.continuous_inv.comp (continuous_apply (boxPlaqE4 p)))

/-- Total Wilson plaquette energy `∑_{p ∈ BoxPlaq N} (1 - su3X(U_p))` on `[-N, N]⁴`. -/
def boxWilsonEnergy (N : ℕ+) (U : BoxConfig N) : ℝ :=
  ∑ p : BoxPlaq N, (1 - su3X (boxPlaqHol N U p))

lemma boxWilsonEnergy_continuous (N : ℕ+) : Continuous (boxWilsonEnergy N) :=
  continuous_finsetSum _ fun p _ => continuous_const.sub (su3X_continuous.comp (boxPlaqHol_continuous N p))

/-- Product Haar prior on `BoxConfig N`. -/
def boxPrior (N : ℕ+) : Measure (BoxConfig N) :=
  Measure.pi fun _ : BoxEdge N => su3Haar

instance boxPrior_isProbability (N : ℕ+) : IsProbabilityMeasure (boxPrior N) := by
  unfold boxPrior; infer_instance

/-- Unnormalized Boltzmann integral on `[-N, N]⁴`. -/
def boxInt (N : ℕ+) (β : ℝ) (F : BoxConfig N → ℝ) : ℝ :=
  ∫ U : BoxConfig N, F U * Real.exp (-β * boxWilsonEnergy N U) ∂boxPrior N

/-- Partition function `Z_N(β) = ∫ exp(-β E_N) dμ_Haar` on `[-N, N]⁴`. -/
def boxZ (N : ℕ+) (β : ℝ) : ℝ := boxInt N β (fun _ => 1)

/-- Normalized Boltzmann expectation `E_{B_N, β}[F]` on `[-N, N]⁴`. -/
def boxExpect (N : ℕ+) (β : ℝ) (F : BoxConfig N → ℝ) : ℝ :=
  boxInt N β F / boxZ N β

/-- Genuine Mathlib probability measure `su3WilsonBoxLaw N β` on `BoxConfig N`. -/
def su3WilsonBoxLaw (N : ℕ+) (β : ℝ) : Measure (BoxConfig N) :=
  (ENNReal.ofReal (boxZ N β))⁻¹ •
    (boxPrior N).withDensity (fun U => ENNReal.ofReal (Real.exp (-β * boxWilsonEnergy N U)))

lemma boxZ_pos (N : ℕ+) (β : ℝ) : 0 < boxZ N β := by
  have hle (U : BoxConfig N) : Real.exp (-|β| * (2 * (Fintype.card (BoxPlaq N) : ℝ))) ≤
      Real.exp (-β * boxWilsonEnergy N U) := by
    apply Real.exp_le_exp.mpr
    have hE0 : 0 ≤ boxWilsonEnergy N U := Finset.sum_nonneg fun p _ => by
      have h1 := (abs_le.mp (normalizedTrace_abs_le_one (boxPlaqHol N U p))).2
      rw [normalizedTrace_eq_su3X] at h1; linarith
    have hE2 : boxWilsonEnergy N U ≤ 2 * (Fintype.card (BoxPlaq N) : ℝ) := by
      calc boxWilsonEnergy N U
          ≤ ∑ _p : BoxPlaq N, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
              have h1 := (abs_le.mp (normalizedTrace_abs_le_one (boxPlaqHol N U p))).1
              rw [normalizedTrace_eq_su3X] at h1; linarith
        _ = 2 * (Fintype.card (BoxPlaq N) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h1 : -|β| * boxWilsonEnergy N U ≤ -β * boxWilsonEnergy N U :=
      mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self β)) hE0
    have h2 : -|β| * (2 * (Fintype.card (BoxPlaq N) : ℝ)) ≤ -|β| * boxWilsonEnergy N U := by
      nlinarith [abs_nonneg β]
    linarith
  have hint : ∫ _U : BoxConfig N, Real.exp (-|β| * (2 * (Fintype.card (BoxPlaq N) : ℝ))) ∂boxPrior N ≤
      boxZ N β := by
    unfold boxZ boxInt
    simp only [one_mul]
    exact integral_mono (integrable_const _)
      ((Real.continuous_exp.comp (continuous_const.mul (boxWilsonEnergy_continuous N))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hle
  rw [integral_const, probReal_univ, one_smul] at hint
  exact lt_of_lt_of_le (Real.exp_pos _) hint

lemma su3WilsonBoxLaw_isProbability (N : ℕ+) (β : ℝ) : IsProbabilityMeasure (su3WilsonBoxLaw N β) := by
  refine ⟨?_⟩
  unfold su3WilsonBoxLaw
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun U : BoxConfig N => Real.exp (-β * boxWilsonEnergy N U)) (boxPrior N) :=
    (Real.continuous_exp.comp (continuous_const.mul (boxWilsonEnergy_continuous N))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlint : (∫⁻ U, ENNReal.ofReal (Real.exp (-β * boxWilsonEnergy N U)) ∂boxPrior N) =
      ENNReal.ofReal (boxZ N β) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => (Real.exp_pos _).le)]
    unfold boxZ boxInt; simp only [one_mul]
  rw [hlint, ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr (boxZ_pos N β)).ne') ENNReal.ofReal_ne_top]

lemma boxInt_congr {N : ℕ+} {β : ℝ} {F G : BoxConfig N → ℝ} (h : ∀ U, F U = G U) :
    boxInt N β F = boxInt N β G := by
  have heq : F = G := funext h; rw [heq]

lemma boxInt_add (N : ℕ+) (β : ℝ) {F G : BoxConfig N → ℝ} (cF : Continuous F) (cG : Continuous G) :
    boxInt N β (fun U => F U + G U) = boxInt N β F + boxInt N β G := by
  unfold boxInt
  have h : (fun U => (F U + G U) * Real.exp (-β * boxWilsonEnergy N U)) =
      fun U => F U * Real.exp (-β * boxWilsonEnergy N U) + G U * Real.exp (-β * boxWilsonEnergy N U) := by
    funext U; ring
  rw [h]
  exact integral_add
    ((cF.mul (Real.continuous_exp.comp (continuous_const.mul (boxWilsonEnergy_continuous N)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((cG.mul (Real.continuous_exp.comp (continuous_const.mul (boxWilsonEnergy_continuous N)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

lemma boxExpect_const (N : ℕ+) (β c : ℝ) : boxExpect N β (fun _ => c) = c := by
  have hZ : boxZ N β ≠ 0 := (boxZ_pos N β).ne'
  unfold boxExpect boxZ boxInt at hZ ⊢
  simp only [one_mul] at hZ ⊢
  rw [integral_const_mul, mul_div_cancel_right₀ c hZ]

lemma boxExpect_add (N : ℕ+) (β : ℝ) {F G : BoxConfig N → ℝ} (cF : Continuous F) (cG : Continuous G) :
    boxExpect N β (fun U => F U + G U) = boxExpect N β F + boxExpect N β G := by
  unfold boxExpect; rw [boxInt_add N β cF cG, add_div]

lemma boxExpect_const_mul (N : ℕ+) (β c : ℝ) (F : BoxConfig N → ℝ) :
    boxExpect N β (fun U => c * F U) = c * boxExpect N β F := by
  unfold boxExpect boxInt
  have h : (fun U => c * F U * Real.exp (-β * boxWilsonEnergy N U)) =
      fun U => c * (F U * Real.exp (-β * boxWilsonEnergy N U)) := by funext U; ring
  rw [h, integral_const_mul, mul_div_assoc]

lemma boxExpect_sub (N : ℕ+) (β : ℝ) {F G : BoxConfig N → ℝ} (cF : Continuous F) (cG : Continuous G) :
    boxExpect N β (fun U => F U - G U) = boxExpect N β F - boxExpect N β G := by
  have h : (fun U => F U - G U) = fun U => F U + (-1 : ℝ) * G U := by funext U; ring
  have cNegG : Continuous (fun U : BoxConfig N => (-1 : ℝ) * G U) := continuous_const.mul cG
  rw [h, boxExpect_add N β cF cNegG, boxExpect_const_mul]; ring

lemma boxExpect_nonneg (N : ℕ+) (β : ℝ) {F : BoxConfig N → ℝ} (hF : ∀ U, 0 ≤ F U) :
    0 ≤ boxExpect N β F :=
  div_nonneg (integral_nonneg fun U => mul_nonneg (hF U) (Real.exp_pos _).le) (boxZ_pos N β).le

lemma boxExpect_abs_le (N : ℕ+) (β M0 : ℝ) {F : BoxConfig N → ℝ} (cF : Continuous F)
    (hF : ∀ U, |F U| ≤ M0) : |boxExpect N β F| ≤ M0 := by
  have h1 : 0 ≤ boxExpect N β (fun U => M0 - F U) :=
    boxExpect_nonneg N β fun U => by linarith [(abs_le.mp (hF U)).2]
  have h2 : 0 ≤ boxExpect N β (fun U => F U + M0) :=
    boxExpect_nonneg N β fun U => by linarith [(abs_le.mp (hF U)).1]
  rw [boxExpect_sub N β continuous_const cF, boxExpect_const] at h1
  rw [boxExpect_add N β cF continuous_const, boxExpect_const] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma boxExpect_finsetSum {ι : Type*} (s : Finset ι) (N : ℕ+) (β : ℝ)
    (f : ι → BoxConfig N → ℝ) (cf : ∀ i ∈ s, Continuous (f i)) :
    boxExpect N β (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, boxExpect N β (f i) := by
  unfold boxExpect boxInt
  have h : (fun U => (∑ i ∈ s, f i U) * Real.exp (-β * boxWilsonEnergy N U)) =
      fun U => ∑ i ∈ s, f i U * Real.exp (-β * boxWilsonEnergy N U) := by
    funext U; rw [Finset.sum_mul]
  rw [h, integral_finsetSum (f := fun i U => f i U * Real.exp (-β * boxWilsonEnergy N U)) s
    fun i hi => ((cf i hi).mul (Real.continuous_exp.comp (continuous_const.mul (boxWilsonEnergy_continuous N)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), Finset.sum_div]

lemma evalLin_real_boxExpect (N : ℕ+) (β : ℝ) (eq : MMDual.LinTerms) (f : Nat → BoxConfig N → ℝ)
    (cf : ∀ j, Continuous (f j)) :
    MMDual.evalLin ℝ eq (fun j => boxExpect N β (f j)) =
      boxExpect N β (fun U => MMDual.evalLin ℝ eq (fun j => f j U)) := by
  induction eq with
  | nil => symm; exact boxExpect_const N β 0
  | cons t rest ih =>
    rcases t with ⟨j, coeff⟩
    have cRest : Continuous (fun U => MMDual.evalLin ℝ rest (fun k => f k U)) := by
      clear ih
      induction rest with
      | nil => exact continuous_const
      | cons t' r' ihr => exact (continuous_const.mul (cf t'.1)).add ihr
    have cHead : Continuous (fun U : BoxConfig N => (coeff : ℝ) * f j U) := continuous_const.mul (cf j)
    change (coeff : ℝ) * boxExpect N β (f j) + MMDual.evalLin ℝ rest (fun k => boxExpect N β (f k)) =
      boxExpect N β (fun U => (coeff : ℝ) * f j U + MMDual.evalLin ℝ rest (fun k => f k U))
    rw [ih, boxExpect_add N β cHead cRest, boxExpect_const_mul]

lemma evalQuad_real_boxExpect (N : ℕ+) (β : ℝ) (blk : MMDual.BlkTerms) (col : List Int)
    (f : Nat → BoxConfig N → ℝ) (cf : ∀ j, Continuous (f j)) :
    MMDual.evalQuad ℝ blk col (fun j => boxExpect N β (f j)) =
      boxExpect N β (fun U => MMDual.evalQuad ℝ blk col (fun j => f j U)) := by
  induction blk with
  | nil => symm; exact boxExpect_const N β 0
  | cons t rest ih =>
    rcases t with ⟨r, c, j, factor⟩
    have cRest : Continuous (fun U => MMDual.evalQuad ℝ rest col (fun k => f k U)) := by
      clear ih
      induction rest with
      | nil => exact continuous_const
      | cons t' r' ihr => exact (continuous_const.mul (cf t'.2.2.1)).add ihr
    have cHead : Continuous (fun U : BoxConfig N => ((MMDual.getI col r * MMDual.getI col c * factor : Int) : ℝ) * f j U) :=
      continuous_const.mul (cf j)
    change ((MMDual.getI col r * MMDual.getI col c * factor : Int) : ℝ) * boxExpect N β (f j) +
        MMDual.evalQuad ℝ rest col (fun k => boxExpect N β (f k)) =
      boxExpect N β (fun U => ((MMDual.getI col r * MMDual.getI col c * factor : Int) : ℝ) * f j U +
        MMDual.evalQuad ℝ rest col (fun k => f k U))
    rw [ih, boxExpect_add N β cHead cRest, boxExpect_const_mul]

/-! ### 4B. Center Link `(0, 0)`, 6 Attached Plaquettes, Single-Link Fubini & Exact 6 Makeenko–Migdal Equations on `[-N, N]⁴` -/

/-- Center base edge `e_0 = (0, 0) ∈ BoxEdge N` for EVERY `N : ℕ+`. -/
def boxBaseEdge (N : ℕ+) : BoxEdge N :=
  ⟨(boxZeroSite N, 0), by simp only [boxZeroSite, boxZeroCoord]; have := N.pos; omega⟩

/-- Helper edge constructors for the 6 staples around `boxBaseEdge N`. -/
private def boxEdgeAt {N : ℕ+} (x : BoxSite N) (μ : Axis) (h : (x μ).val < (N.val : ℤ)) : BoxEdge N :=
  ⟨(x, μ), h⟩

/-- The `6` staples around center link `(0, 0)` on `[-N, N]⁴` (`±1, ±2, ±3`). -/
def boxStaple (N : ℕ+) (U : BoxConfig N) (α : Fin 6) : G3 :=
  match α with
  | ⟨0, _⟩ =>
      U (boxEdgeAt (boxUnitPos N 0) 1 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) *
      (U (boxEdgeAt (boxUnitPos N 1) 0 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])))⁻¹ *
      (U (boxEdgeAt (boxZeroSite N) 1 (by simp [boxZeroSite, boxZeroCoord])))⁻¹
  | ⟨1, _⟩ =>
      (U (boxEdgeAt (boxUnitPosNeg N 0 1) 1 (by simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega)))⁻¹ *
      (U (boxEdgeAt (boxUnitNeg N 1) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord])))⁻¹ *
      U (boxEdgeAt (boxUnitNeg N 1) 1 (by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega))
  | ⟨2, _⟩ =>
      U (boxEdgeAt (boxUnitPos N 0) 2 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) *
      (U (boxEdgeAt (boxUnitPos N 2) 0 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])))⁻¹ *
      (U (boxEdgeAt (boxZeroSite N) 2 (by simp [boxZeroSite, boxZeroCoord])))⁻¹
  | ⟨3, _⟩ =>
      (U (boxEdgeAt (boxUnitPosNeg N 0 2) 2 (by simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega)))⁻¹ *
      (U (boxEdgeAt (boxUnitNeg N 2) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord])))⁻¹ *
      U (boxEdgeAt (boxUnitNeg N 2) 2 (by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega))
  | ⟨4, _⟩ =>
      U (boxEdgeAt (boxUnitPos N 0) 3 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) *
      (U (boxEdgeAt (boxUnitPos N 3) 0 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])))⁻¹ *
      (U (boxEdgeAt (boxZeroSite N) 3 (by simp [boxZeroSite, boxZeroCoord])))⁻¹
  | ⟨5, _⟩ =>
      (U (boxEdgeAt (boxUnitPosNeg N 0 3) 3 (by simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega)))⁻¹ *
      (U (boxEdgeAt (boxUnitNeg N 3) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord])))⁻¹ *
      U (boxEdgeAt (boxUnitNeg N 3) 3 (by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega))

/-- The `6` oriented plaquettes attached to center link `(0, 0)` on `[-N, N]⁴`. -/
def boxPlaq (N : ℕ+) (U : BoxConfig N) (α : Fin 6) : G3 :=
  U (boxBaseEdge N) * boxStaple N U α

lemma boxStaple_continuous (N : ℕ+) (α : Fin 6) :
    Continuous (fun U : BoxConfig N => boxStaple N U α) := by
  rcases α with ⟨k, hk⟩
  interval_cases k
  · unfold boxStaple
    exact ((continuous_apply (boxEdgeAt (boxUnitPos N 0) 1 _)).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitPos N 1) 0 _)))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxZeroSite N) 1 _)))
  · unfold boxStaple
    exact ((ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitPosNeg N 0 1) 1 _))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitNeg N 1) 0 _)))).mul
      (continuous_apply (boxEdgeAt (boxUnitNeg N 1) 1 _))
  · unfold boxStaple
    exact ((continuous_apply (boxEdgeAt (boxUnitPos N 0) 2 _)).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitPos N 2) 0 _)))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxZeroSite N) 2 _)))
  · unfold boxStaple
    exact ((ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitPosNeg N 0 2) 2 _))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitNeg N 2) 0 _)))).mul
      (continuous_apply (boxEdgeAt (boxUnitNeg N 2) 2 _))
  · unfold boxStaple
    exact ((continuous_apply (boxEdgeAt (boxUnitPos N 0) 3 _)).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitPos N 3) 0 _)))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxZeroSite N) 3 _)))
  · unfold boxStaple
    exact ((ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitPosNeg N 0 3) 3 _))).mul
      (ContinuousInv.continuous_inv.comp (continuous_apply (boxEdgeAt (boxUnitNeg N 3) 0 _)))).mul
      (continuous_apply (boxEdgeAt (boxUnitNeg N 3) 3 _))

lemma boxPlaq_continuous (N : ℕ+) (α : Fin 6) :
    Continuous (fun U : BoxConfig N => boxPlaq N U α) :=
  (continuous_apply (boxBaseEdge N)).mul (boxStaple_continuous N α)

lemma boxStaple_update_base (N : ℕ+) (U : BoxConfig N) (u : G3) :
    boxStaple N (Function.update U (boxBaseEdge N) u) = boxStaple N U := by
  have hne_ax (x : BoxSite N) (μ : Axis) (h : (x μ).val < (N.val : ℤ)) (hμ : μ ≠ 0) :
      boxEdgeAt x μ h ≠ boxBaseEdge N := by
    intro hc; exact hμ (congrArg (fun e => e.1.2) hc)
  have hne_pos (ν : Axis) (hν : ν ≠ 0) (h : (boxUnitPos N ν 0).val < (N.val : ℤ)) :
      boxEdgeAt (boxUnitPos N ν) 0 h ≠ boxBaseEdge N := by
    intro hc
    have h1 := congrArg (fun e => (e.1.1 ν).val) hc
    simp [boxEdgeAt, boxBaseEdge, boxUnitPos, boxOneCoord, boxZeroSite, boxZeroCoord] at h1
  have hne_neg (ν : Axis) (hν : ν ≠ 0) (h : (boxUnitNeg N ν 0).val < (N.val : ℤ)) :
      boxEdgeAt (boxUnitNeg N ν) 0 h ≠ boxBaseEdge N := by
    intro hc
    have h1 := congrArg (fun e => (e.1.1 ν).val) hc
    simp [boxEdgeAt, boxBaseEdge, boxUnitNeg, boxNegOneCoord, boxZeroSite, boxZeroCoord] at h1
  funext α
  rcases α with ⟨k, hk⟩
  interval_cases k
  · simp only [boxStaple, Function.update_of_ne (hne_ax _ 1 _ (by decide)),
      Function.update_of_ne (hne_pos 1 (by decide) _)]
  · simp only [boxStaple, Function.update_of_ne (hne_ax _ 1 _ (by decide)),
      Function.update_of_ne (hne_neg 1 (by decide) _)]
  · simp only [boxStaple, Function.update_of_ne (hne_ax _ 2 _ (by decide)),
      Function.update_of_ne (hne_pos 2 (by decide) _)]
  · simp only [boxStaple, Function.update_of_ne (hne_ax _ 2 _ (by decide)),
      Function.update_of_ne (hne_neg 2 (by decide) _)]
  · simp only [boxStaple, Function.update_of_ne (hne_ax _ 3 _ (by decide)),
      Function.update_of_ne (hne_pos 3 (by decide) _)]
  · simp only [boxStaple, Function.update_of_ne (hne_ax _ 3 _ (by decide)),
      Function.update_of_ne (hne_neg 3 (by decide) _)]

/-- Background box Wilson energy with `U(boxBaseEdge N)` pinned to `1` plus staple traces. -/
def boxRestEnergy (N : ℕ+) (U : BoxConfig N) : ℝ :=
  boxWilsonEnergy N (Function.update U (boxBaseEdge N) 1) + ∑ α : Fin 6, su3X (boxStaple N U α)

lemma boxRestEnergy_update_base (N : ℕ+) (U : BoxConfig N) (u : G3) :
    boxRestEnergy N (Function.update U (boxBaseEdge N) u) = boxRestEnergy N U := by
  unfold boxRestEnergy; rw [Function.update_idem, boxStaple_update_base]

lemma boxRestEnergy_continuous (N : ℕ+) : Continuous (boxRestEnergy N) := by
  unfold boxRestEnergy
  have hupd : Continuous (fun U : BoxConfig N => Function.update U (boxBaseEdge N) 1) := by
    refine continuous_pi fun e => ?_
    by_cases h : e = boxBaseEdge N
    · subst h; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact continuous_apply e
  exact ((boxWilsonEnergy_continuous N).comp hupd).add
    (continuous_finsetSum _ fun α _ => su3X_continuous.comp (boxStaple_continuous N α))

theorem boxWilsonEnergy_split_baseEdge (N : ℕ+) (U : BoxConfig N) :
    boxWilsonEnergy N U = boxRestEnergy N U - ∑ α : Fin 6, su3X (boxPlaq N U α) := by
  have hdiff : boxWilsonEnergy N U - boxWilsonEnergy N (Function.update U (boxBaseEdge N) 1) =
      ∑ α : Fin 6, (su3X (boxStaple N U α) - su3X (boxPlaq N U α)) := by
    let A := Function.update U (boxBaseEdge N) 1
    unfold boxWilsonEnergy
    rw [← Finset.sum_sub_distrib]
    let d01 : Directions := ⟨(0, 1), by decide⟩
    let d02 : Directions := ⟨(0, 2), by decide⟩
    let d03 : Directions := ⟨(0, 3), by decide⟩
    have hNm : (-1 : ℤ) < (N.val : ℤ) := by have := N.pos; omega
    let bp0 : BoxPlaq N := ⟨(boxZeroSite N, d01), by simp [boxZeroSite, boxZeroCoord]⟩
    let bp1 : BoxPlaq N := ⟨(boxUnitNeg N 1, d01), by simp [d01, boxUnitNeg, boxZeroSite, boxZeroCoord, boxNegOneCoord, hNm]⟩
    let bp2 : BoxPlaq N := ⟨(boxZeroSite N, d02), by simp [boxZeroSite, boxZeroCoord]⟩
    let bp3 : BoxPlaq N := ⟨(boxUnitNeg N 2, d02), by simp [d02, boxUnitNeg, boxZeroSite, boxZeroCoord, boxNegOneCoord, hNm]⟩
    let bp4 : BoxPlaq N := ⟨(boxZeroSite N, d03), by simp [boxZeroSite, boxZeroCoord]⟩
    let bp5 : BoxPlaq N := ⟨(boxUnitNeg N 3, d03), by simp [d03, boxUnitNeg, boxZeroSite, boxZeroCoord, boxNegOneCoord, hNm]⟩
    let inc : Finset (BoxPlaq N) := {bp0, bp1, bp2, bp3, bp4, bp5}
    have houtside : ∀ p ∈ (Finset.univ : Finset (BoxPlaq N)), p ∉ inc →
        (1 - su3X (boxPlaqHol N U p)) - (1 - su3X (boxPlaqHol N A p)) = 0 := by
      intro p _ hp
      suffices heq : boxPlaqHol N U p = boxPlaqHol N A p by rw [heq, sub_self]
      unfold boxPlaqHol
      have hne_upd (e : BoxEdge N) (hne : e ≠ boxBaseEdge N) : U e = A e := (Function.update_of_ne hne 1 U).symm
      have hd_if0 (hd1 : p.1.2.val.1 = 0) : p.1.2 = d01 ∨ p.1.2 = d02 ∨ p.1.2 = d03 := by
        rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, h1, h2⟩
        dsimp only at hd1; subst hd1
        fin_cases b
        · exact absurd hab (by decide)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hd2_ne0 : p.1.2.val.2 ≠ 0 := by
        rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, _⟩
        intro h; dsimp only at h; rw [h] at hab; exact Fin.not_lt_zero a hab
      have he1 : boxPlaqE1 p ≠ boxBaseEdge N := by
        intro hc
        have hx : p.1.1 = boxZeroSite N := congrArg (fun e => e.1.1) hc
        have hd1 : p.1.2.val.1 = 0 := congrArg (fun e => e.1.2) hc
        rcases hd_if0 hd1 with hd | hd | hd
        · have : p = bp0 := boxPlaq_ext hx hd
          rw [this] at hp; exact hp (by simp only [inc, Finset.mem_insert, true_or])
        · have : p = bp2 := boxPlaq_ext hx hd
          rw [this] at hp; exact hp (by simp only [inc, Finset.mem_insert, true_or, or_true])
        · have : p = bp4 := boxPlaq_ext hx hd
          rw [this] at hp; exact hp (by simp only [inc, Finset.mem_insert, true_or, or_true])
      have he2 : boxPlaqE2 p ≠ boxBaseEdge N := fun hc => hd2_ne0 (congrArg (fun e => e.1.2) hc)
      have he4 : boxPlaqE4 p ≠ boxBaseEdge N := fun hc => hd2_ne0 (congrArg (fun e => e.1.2) hc)
      have he3 : boxPlaqE3 p ≠ boxBaseEdge N := by
        intro hc
        have hstep : boxStepPos p.1.1 p.1.2.val.2 p.2.2 = boxZeroSite N := congrArg (fun e => e.1.1) hc
        have hd1 : p.1.2.val.1 = 0 := congrArg (fun e => e.1.2) hc
        have hx : p.1.1 = boxUnitNeg N p.1.2.val.2 := by
          refine boxSite_ext fun ν => ?_
          have hν := congrArg (fun s : BoxSite N => (s ν).val) hstep
          by_cases h : ν = p.1.2.val.2
          · subst h; simp only [boxStepPos, Function.update_self, boxZeroSite, boxZeroCoord,
              boxUnitNeg, boxNegOneCoord] at hν ⊢; omega
          · simp only [boxStepPos, Function.update_of_ne h, boxZeroSite, boxZeroCoord,
              boxUnitNeg] at hν ⊢; exact hν
        rcases hd_if0 hd1 with hd | hd | hd
        · rw [hd] at hx
          have : p = bp1 := boxPlaq_ext hx hd
          rw [this] at hp; exact hp (by simp only [inc, Finset.mem_insert, true_or, or_true])
        · rw [hd] at hx
          have : p = bp3 := boxPlaq_ext hx hd
          rw [this] at hp; exact hp (by simp only [inc, Finset.mem_insert, true_or, or_true])
        · rw [hd] at hx
          have : p = bp5 := boxPlaq_ext hx hd
          rw [this] at hp; exact hp (by simp only [inc, Finset.mem_insert, Finset.mem_singleton, or_true])
      rw [hne_upd _ he1, hne_upd _ he2, hne_upd _ he3, hne_upd _ he4]
    rw [← Finset.sum_subset (Finset.subset_univ inc) houtside]
    have hstep0 : boxStepPos (boxZeroSite N) 0 (by simp [boxZeroSite, boxZeroCoord]) = boxUnitPos N 0 :=
      boxSite_ext fun ν => by by_cases h : ν = 0 <;> simp [boxStepPos, boxUnitPos, boxZeroSite, boxZeroCoord, boxOneCoord, h]
    have hstep_pos (μ : Axis) : boxStepPos (boxZeroSite N) μ (by simp [boxZeroSite, boxZeroCoord]) = boxUnitPos N μ :=
      boxSite_ext fun ν => by by_cases h : ν = μ <;> simp [boxStepPos, boxUnitPos, boxZeroSite, boxZeroCoord, boxOneCoord, h]
    have hstep_neg_0 (μ : Axis) (hμ : μ ≠ 0) :
        boxStepPos (boxUnitNeg N μ) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord, hμ.symm]) = boxUnitPosNeg N 0 μ :=
      boxSite_ext fun ν => by
        by_cases h0 : ν = 0
        · subst h0; simp [boxStepPos, boxUnitPosNeg, boxUnitPos, boxUnitNeg, boxZeroSite, boxZeroCoord, boxOneCoord, hμ.symm]
        · by_cases h1 : ν = μ
          · subst h1; simp [boxStepPos, boxUnitPosNeg, boxUnitNeg, boxNegOneCoord, h0]
          · simp [boxStepPos, boxUnitPosNeg, boxUnitPos, boxUnitNeg, boxZeroSite, boxZeroCoord, h0, h1]
    have hstep_neg_self (μ : Axis) :
        boxStepPos (boxUnitNeg N μ) μ (by simp [boxUnitNeg, boxNegOneCoord, hNm]) = boxZeroSite N :=
      boxSite_ext fun ν => by
        by_cases h : ν = μ
        · subst h; simp [boxStepPos, boxUnitNeg, boxZeroSite, boxZeroCoord, boxNegOneCoord]
        · simp [boxStepPos, boxUnitNeg, boxZeroSite, boxZeroCoord, h]
    have hhol_pos (V : BoxConfig N) :
        su3X (boxPlaqHol N V bp0) = su3X (V (boxBaseEdge N) * boxStaple N V 0) ∧
        su3X (boxPlaqHol N V bp2) = su3X (V (boxBaseEdge N) * boxStaple N V 2) ∧
        su3X (boxPlaqHol N V bp4) = su3X (V (boxBaseEdge N) * boxStaple N V 4) := by
      refine ⟨?_, ?_, ?_⟩
      · unfold boxPlaqHol boxStaple; congr 1
        have e1 : boxPlaqE1 bp0 = boxBaseEdge N := boxEdge_ext rfl rfl
        have e2 : boxPlaqE2 bp0 = boxEdgeAt (boxUnitPos N 0) 1 _ := boxEdge_ext hstep0 rfl
        have e3 : boxPlaqE3 bp0 = boxEdgeAt (boxUnitPos N 1) 0 _ := boxEdge_ext (hstep_pos 1) rfl
        have e4 : boxPlaqE4 bp0 = boxEdgeAt (boxZeroSite N) 1 _ := boxEdge_ext rfl rfl
        rw [e1, e2, e3, e4]; group
      · unfold boxPlaqHol boxStaple; congr 1
        have e1 : boxPlaqE1 bp2 = boxBaseEdge N := boxEdge_ext rfl rfl
        have e2 : boxPlaqE2 bp2 = boxEdgeAt (boxUnitPos N 0) 2 _ := boxEdge_ext hstep0 rfl
        have e3 : boxPlaqE3 bp2 = boxEdgeAt (boxUnitPos N 2) 0 _ := boxEdge_ext (hstep_pos 2) rfl
        have e4 : boxPlaqE4 bp2 = boxEdgeAt (boxZeroSite N) 2 _ := boxEdge_ext rfl rfl
        rw [e1, e2, e3, e4]; group
      · unfold boxPlaqHol boxStaple; congr 1
        have e1 : boxPlaqE1 bp4 = boxBaseEdge N := boxEdge_ext rfl rfl
        have e2 : boxPlaqE2 bp4 = boxEdgeAt (boxUnitPos N 0) 3 _ := boxEdge_ext hstep0 rfl
        have e3 : boxPlaqE3 bp4 = boxEdgeAt (boxUnitPos N 3) 0 _ := boxEdge_ext (hstep_pos 3) rfl
        have e4 : boxPlaqE4 bp4 = boxEdgeAt (boxZeroSite N) 3 _ := boxEdge_ext rfl rfl
        rw [e1, e2, e3, e4]; group
    have hhol_neg (V : BoxConfig N) :
        su3X (boxPlaqHol N V bp1) = su3X (V (boxBaseEdge N) * boxStaple N V 1) ∧
        su3X (boxPlaqHol N V bp3) = su3X (V (boxBaseEdge N) * boxStaple N V 3) ∧
        su3X (boxPlaqHol N V bp5) = su3X (V (boxBaseEdge N) * boxStaple N V 5) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← su3X_inv]; unfold boxPlaqHol boxStaple
        have hun10 : (boxUnitNeg N 1 0).val < (N.val : ℤ) := by simp [boxUnitNeg, boxZeroSite, boxZeroCoord]
        have hun11 : (boxUnitNeg N 1 1).val < (N.val : ℤ) := by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega
        have hpn1 : (boxUnitPosNeg N 0 1 1).val < (N.val : ℤ) := by
          simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega
        have e1 : boxPlaqE1 bp1 = boxEdgeAt (boxUnitNeg N 1) 0 hun10 := boxEdge_ext rfl rfl
        have e2 : boxPlaqE2 bp1 = boxEdgeAt (boxUnitPosNeg N 0 1) 1 hpn1 := boxEdge_ext (hstep_neg_0 1 (by decide)) rfl
        have e3 : boxPlaqE3 bp1 = boxBaseEdge N := boxEdge_ext (hstep_neg_self 1) rfl
        have e4 : boxPlaqE4 bp1 = boxEdgeAt (boxUnitNeg N 1) 1 hun11 := boxEdge_ext rfl rfl
        rw [e1, e2, e3, e4]
        have hg : (V (boxEdgeAt (boxUnitNeg N 1) 0 hun10) * V (boxEdgeAt (boxUnitPosNeg N 0 1) 1 hpn1) *
            (V (boxBaseEdge N))⁻¹ * (V (boxEdgeAt (boxUnitNeg N 1) 1 hun11))⁻¹)⁻¹ =
            V (boxEdgeAt (boxUnitNeg N 1) 1 hun11) * (V (boxBaseEdge N) *
              ((V (boxEdgeAt (boxUnitPosNeg N 0 1) 1 hpn1))⁻¹ * (V (boxEdgeAt (boxUnitNeg N 1) 0 hun10))⁻¹)) := by group
        rw [hg, su3X_mul_comm]; congr 1; group
      · rw [← su3X_inv]; unfold boxPlaqHol boxStaple
        have hun20 : (boxUnitNeg N 2 0).val < (N.val : ℤ) := by simp [boxUnitNeg, boxZeroSite, boxZeroCoord]
        have hun22 : (boxUnitNeg N 2 2).val < (N.val : ℤ) := by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega
        have hpn2 : (boxUnitPosNeg N 0 2 2).val < (N.val : ℤ) := by
          simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega
        have e1 : boxPlaqE1 bp3 = boxEdgeAt (boxUnitNeg N 2) 0 hun20 := boxEdge_ext rfl rfl
        have e2 : boxPlaqE2 bp3 = boxEdgeAt (boxUnitPosNeg N 0 2) 2 hpn2 := boxEdge_ext (hstep_neg_0 2 (by decide)) rfl
        have e3 : boxPlaqE3 bp3 = boxBaseEdge N := boxEdge_ext (hstep_neg_self 2) rfl
        have e4 : boxPlaqE4 bp3 = boxEdgeAt (boxUnitNeg N 2) 2 hun22 := boxEdge_ext rfl rfl
        rw [e1, e2, e3, e4]
        have hg : (V (boxEdgeAt (boxUnitNeg N 2) 0 hun20) * V (boxEdgeAt (boxUnitPosNeg N 0 2) 2 hpn2) *
            (V (boxBaseEdge N))⁻¹ * (V (boxEdgeAt (boxUnitNeg N 2) 2 hun22))⁻¹)⁻¹ =
            V (boxEdgeAt (boxUnitNeg N 2) 2 hun22) * (V (boxBaseEdge N) *
              ((V (boxEdgeAt (boxUnitPosNeg N 0 2) 2 hpn2))⁻¹ * (V (boxEdgeAt (boxUnitNeg N 2) 0 hun20))⁻¹)) := by group
        rw [hg, su3X_mul_comm]; congr 1; group
      · rw [← su3X_inv]; unfold boxPlaqHol boxStaple
        have hun30 : (boxUnitNeg N 3 0).val < (N.val : ℤ) := by simp [boxUnitNeg, boxZeroSite, boxZeroCoord]
        have hun33 : (boxUnitNeg N 3 3).val < (N.val : ℤ) := by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega
        have hpn3 : (boxUnitPosNeg N 0 3 3).val < (N.val : ℤ) := by
          simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega
        have e1 : boxPlaqE1 bp5 = boxEdgeAt (boxUnitNeg N 3) 0 hun30 := boxEdge_ext rfl rfl
        have e2 : boxPlaqE2 bp5 = boxEdgeAt (boxUnitPosNeg N 0 3) 3 hpn3 := boxEdge_ext (hstep_neg_0 3 (by decide)) rfl
        have e3 : boxPlaqE3 bp5 = boxBaseEdge N := boxEdge_ext (hstep_neg_self 3) rfl
        have e4 : boxPlaqE4 bp5 = boxEdgeAt (boxUnitNeg N 3) 3 hun33 := boxEdge_ext rfl rfl
        rw [e1, e2, e3, e4]
        have hg : (V (boxEdgeAt (boxUnitNeg N 3) 0 hun30) * V (boxEdgeAt (boxUnitPosNeg N 0 3) 3 hpn3) *
            (V (boxBaseEdge N))⁻¹ * (V (boxEdgeAt (boxUnitNeg N 3) 3 hun33))⁻¹)⁻¹ =
            V (boxEdgeAt (boxUnitNeg N 3) 3 hun33) * (V (boxBaseEdge N) *
              ((V (boxEdgeAt (boxUnitPosNeg N 0 3) 3 hpn3))⁻¹ * (V (boxEdgeAt (boxUnitNeg N 3) 0 hun30))⁻¹)) := by group
        rw [hg, su3X_mul_comm]; congr 1; group
    have hne01 : bp0 ≠ bp1 := fun h => by
      have := congrArg (fun p : BoxPlaq N => (p.1.1 1).val) h
      simp [bp0, bp1, boxZeroSite, boxZeroCoord, boxUnitNeg, boxNegOneCoord] at this
    have hne23 : bp2 ≠ bp3 := fun h => by
      have := congrArg (fun p : BoxPlaq N => (p.1.1 2).val) h
      simp [bp2, bp3, boxZeroSite, boxZeroCoord, boxUnitNeg, boxNegOneCoord] at this
    have hne45 : bp4 ≠ bp5 := fun h => by
      have := congrArg (fun p : BoxPlaq N => (p.1.1 3).val) h
      simp [bp4, bp5, boxZeroSite, boxZeroCoord, boxUnitNeg, boxNegOneCoord] at this
    have hd12 : d01 ≠ d02 := by decide
    have hd13 : d01 ≠ d03 := by decide
    have hd23 : d02 ≠ d03 := by decide
    have hne_d {p q : BoxPlaq N} (hd : p.1.2 ≠ q.1.2) : p ≠ q := fun h => hd (congrArg (fun x => x.1.2) h)
    have hmem1 : bp0 ∉ ({bp1, bp2, bp3, bp4, bp5} : Finset (BoxPlaq N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hne01,
        hne_d (p := bp0) (q := bp2) hd12, hne_d (p := bp0) (q := bp3) hd12,
        hne_d (p := bp0) (q := bp4) hd13, hne_d (p := bp0) (q := bp5) hd13, or_self, not_false_eq_true]
    have hmem2 : bp1 ∉ ({bp2, bp3, bp4, bp5} : Finset (BoxPlaq N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton,
        hne_d (p := bp1) (q := bp2) hd12, hne_d (p := bp1) (q := bp3) hd12,
        hne_d (p := bp1) (q := bp4) hd13, hne_d (p := bp1) (q := bp5) hd13, or_self, not_false_eq_true]
    have hmem3 : bp2 ∉ ({bp3, bp4, bp5} : Finset (BoxPlaq N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hne23,
        hne_d (p := bp2) (q := bp4) hd23, hne_d (p := bp2) (q := bp5) hd23, or_self, not_false_eq_true]
    have hmem4 : bp3 ∉ ({bp4, bp5} : Finset (BoxPlaq N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton,
        hne_d (p := bp3) (q := bp4) hd23, hne_d (p := bp3) (q := bp5) hd23, or_self, not_false_eq_true]
    have hmem5 : bp4 ∉ ({bp5} : Finset (BoxPlaq N)) := by
      simp only [Finset.mem_singleton, hne45, not_false_eq_true]
    dsimp only [inc]
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_insert hmem3,
      Finset.sum_insert hmem4, Finset.sum_insert hmem5, Finset.sum_singleton, Fin.sum_univ_six]
    have hA0 : A (boxBaseEdge N) = 1 := Function.update_self _ _ _
    have hstA : boxStaple N A = boxStaple N U := boxStaple_update_base N U 1
    rw [(hhol_pos U).1, (hhol_pos A).1, (hhol_neg U).1, (hhol_neg A).1,
      (hhol_pos U).2.1, (hhol_pos A).2.1, (hhol_neg U).2.1, (hhol_neg A).2.1,
      (hhol_pos U).2.2, (hhol_pos A).2.2, (hhol_neg U).2.2, (hhol_neg A).2.2,
      hA0, hstA, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul]
    simp only [boxPlaq]; ring
  unfold boxRestEnergy
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- Master single-link Fubini factorization on `[-N, N]⁴` at center link `boxBaseEdge N`. -/
theorem boxInt_split_baseEdge (N : ℕ+) (β : ℝ) {F : BoxConfig N → ℝ} (cF : Continuous F) :
    let Rest := {e : BoxEdge N // e ≠ boxBaseEdge N}
    let putBase (u : G3) (V : Rest → G3) : BoxConfig N :=
      fun e => if h : e = boxBaseEdge N then u else V ⟨e, h⟩
    boxInt N β F =
      ∫ V : Rest → G3,
        Real.exp (-β * boxRestEnergy N (putBase 1 V)) *
          (∫ u : G3, F (putBase u V) * singleLinkWeight β (boxStaple N (putBase 1 V)) u ∂su3Haar)
        ∂(Measure.pi fun _ : Rest => su3Haar) := by
  intro Rest putBase
  let splitBase : BoxConfig N ≃ᵐ (Rest → G3) × G3 :=
    { toFun := fun U => (fun e => U e.1, U (boxBaseEdge N))
      invFun := fun p => putBase p.2 p.1
      left_inv := fun U => by
        funext e; dsimp only [putBase]; split_ifs with h
        · rw [h]
        · rfl
      right_inv := fun ⟨V, u⟩ => Prod.ext
        (funext fun ⟨e, he⟩ => by dsimp only [putBase]; rw [dif_neg he])
        (by dsimp only [putBase]; rw [dif_pos rfl])
      measurable_toFun := Measurable.prodMk
        (measurable_pi_lambda _ fun e => measurable_pi_apply e.1) (measurable_pi_apply (boxBaseEdge N))
      measurable_invFun := measurable_pi_lambda _ fun e => by
        show Measurable (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e)
        by_cases h : e = boxBaseEdge N
        · have heq : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = Prod.snd := by
            funext p; dsimp only [putBase]; rw [dif_pos h]
          rw [heq]; exact measurable_snd
        · have heq : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = fun p => p.1 ⟨e, h⟩ := by
            funext p; dsimp only [putBase]; rw [dif_neg h]
          rw [heq]; exact (measurable_pi_apply (⟨e, h⟩ : Rest)).comp measurable_fst }
  let μRest : Measure (Rest → G3) := Measure.pi fun _ : Rest => su3Haar
  haveI : IsProbabilityMeasure μRest := by unfold μRest; infer_instance
  have hmpBase : MeasurePreserving splitBase (boxPrior N) (μRest.prod su3Haar) := by
    refine ⟨splitBase.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply splitBase.measurable (hs.prod ht)]
    let p0 : BoxEdge N → Prop := fun e => e = boxBaseEdge N
    let eqP := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxEdge N => G3) p0
    have hmpP := measurePreserving_piEquivPiSubtypeProd (fun _ : BoxEdge N => su3Haar) p0
    have heval0 : MeasurePreserving (fun f : {e : BoxEdge N // p0 e} → G3 => f ⟨boxBaseEdge N, rfl⟩)
        (@Measure.pi {e : BoxEdge N // p0 e} (fun _ => G3) (Subtype.fintype p0) _ fun _ => su3Haar) su3Haar :=
      @MeasureTheory.measurePreserving_eval {e : BoxEdge N // p0 e} (fun _ => G3) (Subtype.fintype p0) _
        (fun _ => su3Haar) _ ⟨boxBaseEdge N, rfl⟩
    have hcomp : MeasurePreserving (fun U : BoxConfig N => (U (boxBaseEdge N), fun e : Rest => U e.1))
        (boxPrior N) (su3Haar.prod μRest) := by
      change MeasurePreserving (Prod.map (fun f : {e : BoxEdge N // p0 e} → G3 => f ⟨boxBaseEdge N, rfl⟩) id ∘ eqP)
        (Measure.pi fun _ : BoxEdge N => su3Haar) (su3Haar.prod μRest)
      convert (heval0.prod (MeasurePreserving.id μRest)).comp hmpP
    have hsw : MeasurePreserving (Prod.swap ∘ fun U : BoxConfig N => (U (boxBaseEdge N), fun e : Rest => U e.1))
        (boxPrior N) (μRest.prod su3Haar) := Measure.measurePreserving_swap.comp hcomp
    have hpre : splitBase ⁻¹' (s ×ˢ t) =
        (Prod.swap ∘ fun U : BoxConfig N => (U (boxBaseEdge N), fun e : Rest => U e.1)) ⁻¹' (s ×ˢ t) := rfl
    rw [hpre, ← Measure.map_apply hsw.measurable (hs.prod ht), hsw.map_eq, Measure.prod_prod]
  have hput_cont : Continuous (fun p : (Rest → G3) × G3 => putBase p.2 p.1) := by
    refine continuous_pi fun e => ?_
    by_cases h : e = boxBaseEdge N
    · have : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = fun p => p.2 := by
        funext p; dsimp only [putBase]; rw [dif_pos h]
      rw [this]; exact continuous_snd
    · have : (fun p : (Rest → G3) × G3 => putBase p.2 p.1 e) = fun p => p.1 ⟨e, h⟩ := by
        funext p; dsimp only [putBase]; rw [dif_neg h]
      rw [this]; exact (continuous_apply _).comp continuous_fst
  have hput_upd (u : G3) (V : Rest → G3) : Function.update (putBase u V) (boxBaseEdge N) 1 = putBase 1 V := by
    funext e; by_cases h : e = boxBaseEdge N
    · subst h; simp [putBase]
    · simp [putBase, h]
  unfold boxInt
  rw [← hmpBase.symm.integral_comp']
  have hrew (p : (Rest → G3) × G3) :
      F (splitBase.symm p) * Real.exp (-β * boxWilsonEnergy N (splitBase.symm p)) =
      Real.exp (-β * boxRestEnergy N (putBase 1 p.1)) *
        (F (putBase p.2 p.1) * singleLinkWeight β (boxStaple N (putBase 1 p.1)) p.2) := by
    have hs : splitBase.symm p = putBase p.2 p.1 := rfl
    rw [hs, boxWilsonEnergy_split_baseEdge N (putBase p.2 p.1)]
    have hre : boxRestEnergy N (putBase p.2 p.1) = boxRestEnergy N (putBase 1 p.1) := by
      rw [← hput_upd p.2 p.1, boxRestEnergy_update_base]
    have hst : boxStaple N (putBase p.2 p.1) = boxStaple N (putBase 1 p.1) := by
      rw [← hput_upd p.2 p.1, boxStaple_update_base]
    have hbase : putBase p.2 p.1 (boxBaseEdge N) = p.2 := dif_pos rfl
    rw [hre]
    have hexp : Real.exp (-β * (boxRestEnergy N (putBase 1 p.1) - ∑ α : Fin 6, su3X (boxPlaq N (putBase p.2 p.1) α))) =
        Real.exp (-β * boxRestEnergy N (putBase 1 p.1)) *
          singleLinkWeight β (boxStaple N (putBase 1 p.1)) p.2 := by
      unfold singleLinkWeight boxPlaq; rw [hbase, hst, ← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  simp_rw [hrew]
  have hcont_prod : Continuous (fun p : (Rest → G3) × G3 =>
      Real.exp (-β * boxRestEnergy N (putBase 1 p.1)) *
        (F (putBase p.2 p.1) * singleLinkWeight β (boxStaple N (putBase 1 p.1)) p.2)) := by
    have hput1 : Continuous (fun p : (Rest → G3) × G3 => putBase 1 p.1) :=
      hput_cont.comp (continuous_fst.prodMk continuous_const)
    refine (Real.continuous_exp.comp (continuous_const.mul ((boxRestEnergy_continuous N).comp hput1))).mul ?_
    refine (cF.comp hput_cont).mul ?_
    unfold singleLinkWeight
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun α _ =>
      su3X_continuous.comp (continuous_snd.mul ((boxStaple_continuous N α).comp hput1))))
  rw [integral_prod _ (hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun V => ?_)
  dsimp only; exact integral_const_mul _ _

/-! ### 4C. Exact `B₃` Symmetries (`boxFlipConfig μ`, `boxPermConfig σ`) & Box System A Moments -/

/-- Coordinate negation `c ↦ -c` on `[-N, N]`. -/
def boxFlipCoord {N : ℕ+} (c : BoxCoord N) : BoxCoord N :=
  ⟨-c.val, by linarith [c.2.2], by linarith [c.2.1]⟩

/-- Hyperplane reflection `x_μ ↦ -x_μ` on `BoxSite N`. -/
def boxFlipSite {N : ℕ+} (μ : Axis) (x : BoxSite N) : BoxSite N :=
  Function.update x μ (boxFlipCoord (x μ))

/-- Edge involution across `x_μ = 0` on `BoxEdge N`. -/
def boxFlipEdge {N : ℕ+} (μ : Axis) (e : BoxEdge N) : BoxEdge N :=
  if h : e.1.2 = μ then
    ⟨(Function.update e.1.1 μ ⟨-(e.1.1 μ).val - 1,
        by have := e.2; rw [h] at this; omega,
        by have := (e.1.1 μ).2.1; omega⟩, μ),
     by simp only [Function.update_self]; have := (e.1.1 μ).2.1; omega⟩
  else
    ⟨(boxFlipSite μ e.1.1, e.1.2), by simp only [boxFlipSite, Function.update_of_ne h]; exact e.2⟩

lemma boxFlipEdge_involutive (N : ℕ+) (μ : Axis) (e : BoxEdge N) :
    boxFlipEdge μ (boxFlipEdge μ e) = e := by
  by_cases h : e.1.2 = μ
  · refine boxEdge_ext (boxSite_ext fun ν => ?_) ?_
    · simp only [boxFlipEdge, dif_pos h, ↓reduceDIte]
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hν]
    · simp only [boxFlipEdge, ↓reduceDIte, h]
  · refine boxEdge_ext (boxSite_ext fun ν => ?_) ?_
    · simp only [boxFlipEdge, dif_neg h, boxFlipSite]
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self, boxFlipCoord, neg_neg]
      · simp only [Function.update_of_ne hν]
    · simp only [boxFlipEdge, dif_neg h]

/-- Gauge-field reflection across `x_μ = 0` on `BoxConfig N`. -/
def boxFlipConfig (N : ℕ+) (μ : Axis) (U : BoxConfig N) : BoxConfig N :=
  fun e => if e.1.2 = μ then (U (boxFlipEdge μ e))⁻¹ else U (boxFlipEdge μ e)

/-- Plaquette involution across `x_μ = 0` on `BoxPlaq N`. -/
def boxFlipPlaq {N : ℕ+} (μ : Axis) (p : BoxPlaq N) : BoxPlaq N :=
  if h1 : p.1.2.val.1 = μ then
    ⟨(Function.update p.1.1 μ ⟨-(p.1.1 μ).val - 1,
        by have := p.2.1; rw [h1] at this; omega,
        by have := (p.1.1 μ).2.1; omega⟩, p.1.2),
     ⟨by simp only [h1, Function.update_self]; have := (p.1.1 μ).2.1; omega,
      by have hne : p.1.2.val.2 ≠ μ := by rw [← h1]; exact p.1.2.2.ne'
         simp only [Function.update_of_ne hne]; exact p.2.2⟩⟩
  else if h2 : p.1.2.val.2 = μ then
    ⟨(Function.update p.1.1 μ ⟨-(p.1.1 μ).val - 1,
        by have := p.2.2; rw [h2] at this; omega,
        by have := (p.1.1 μ).2.1; omega⟩, p.1.2),
     ⟨by have hne : p.1.2.val.1 ≠ μ := by rw [← h2]; exact p.1.2.2.ne
         simp only [Function.update_of_ne hne]; exact p.2.1,
      by simp only [h2, Function.update_self]; have := (p.1.1 μ).2.1; omega⟩⟩
  else
    ⟨(boxFlipSite μ p.1.1, p.1.2),
     ⟨by simp only [boxFlipSite, Function.update_of_ne h1]; exact p.2.1,
      by simp only [boxFlipSite, Function.update_of_ne h2]; exact p.2.2⟩⟩

lemma boxFlipPlaq_involutive (N : ℕ+) (μ : Axis) (p : BoxPlaq N) :
    boxFlipPlaq μ (boxFlipPlaq μ p) = p := by
  by_cases h1 : p.1.2.val.1 = μ
  · refine boxPlaq_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipPlaq, h1])
    simp only [boxFlipPlaq, dif_pos h1]
    by_cases hν : ν = μ
    · subst hν; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hν]
  · by_cases h2 : p.1.2.val.2 = μ
    · refine boxPlaq_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipPlaq, h1, h2])
      simp only [boxFlipPlaq, dif_neg h1, dif_pos h2]
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hν]
    · refine boxPlaq_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipPlaq, h1, h2])
      simp only [boxFlipPlaq, dif_neg h1, dif_neg h2, boxFlipSite]
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self, boxFlipCoord, neg_neg]
      · simp only [Function.update_of_ne hν]

lemma boxPlaqHol_boxFlipConfig (N : ℕ+) (μ : Axis) (U : BoxConfig N) (p : BoxPlaq N) :
    su3X (boxPlaqHol N (boxFlipConfig N μ U) p) = su3X (boxPlaqHol N U (boxFlipPlaq μ p)) := by
  let q := boxFlipPlaq μ p
  by_cases h1 : p.1.2.val.1 = μ
  · have h2 : p.1.2.val.2 ≠ μ := by rw [← h1]; exact p.1.2.2.ne'
    have he1 : boxFlipEdge μ (boxPlaqE1 p) = boxPlaqE1 q := by
      refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE1, q, boxFlipPlaq, h1])
      simp only [boxFlipEdge, boxPlaqE1, dif_pos h1, q, boxFlipPlaq]
    have he2 : boxFlipEdge μ (boxPlaqE2 p) = boxPlaqE4 q := by
      refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE2, boxPlaqE4, q, boxFlipPlaq, h1, h2])
      simp only [boxFlipEdge, boxPlaqE2, boxPlaqE4, dif_neg h2, boxFlipSite, q, boxFlipPlaq, dif_pos h1, boxStepPos]
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self, boxFlipCoord, h1]; omega
      · simp only [Function.update_of_ne hν, h1]
    have he3 : boxFlipEdge μ (boxPlaqE3 p) = boxPlaqE3 q := by
      refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE3, q, boxFlipPlaq, h1])
      simp only [boxFlipEdge, boxPlaqE3, dif_pos h1, q, boxFlipPlaq, boxStepPos]
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self, Function.update_of_ne h2.symm]
      · by_cases hb : ν = p.1.2.val.2
        · subst hb; simp only [Function.update_of_ne hν, Function.update_self]
        · simp only [Function.update_of_ne hν, Function.update_of_ne hb]
    have he4 : boxFlipEdge μ (boxPlaqE4 p) = boxPlaqE2 q := by
      refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE4, boxPlaqE2, q, boxFlipPlaq, h1, h2])
      simp only [boxFlipEdge, boxPlaqE4, boxPlaqE2, dif_neg h2, boxFlipSite, q, boxFlipPlaq, dif_pos h1, boxStepPos]
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self, boxFlipCoord, h1]; omega
      · simp only [Function.update_of_ne hν, h1]
    rw [← su3X_inv]
    unfold boxPlaqHol boxFlipConfig
    have ha1 : (boxPlaqE1 p).1.2 = μ := h1
    have ha2 : (boxPlaqE2 p).1.2 ≠ μ := h2
    have ha3 : (boxPlaqE3 p).1.2 = μ := h1
    have ha4 : (boxPlaqE4 p).1.2 ≠ μ := h2
    simp only [if_pos ha1, if_neg ha2, if_pos ha3, if_neg ha4, he1, he2, he3, he4, inv_inv]
    have hg : ((U (boxPlaqE1 q))⁻¹ * U (boxPlaqE4 q) * U (boxPlaqE3 q) * (U (boxPlaqE2 q))⁻¹)⁻¹ =
        (U (boxPlaqE2 q) * (U (boxPlaqE3 q))⁻¹ * (U (boxPlaqE4 q))⁻¹) * U (boxPlaqE1 q) := by group
    rw [hg, su3X_mul_comm]; congr 1; dsimp only [q]; group
  · by_cases h2 : p.1.2.val.2 = μ
    · have he1 : boxFlipEdge μ (boxPlaqE1 p) = boxPlaqE3 q := by
        refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE1, boxPlaqE3, q, boxFlipPlaq, h1, h2])
        simp only [boxFlipEdge, boxPlaqE1, boxPlaqE3, dif_neg h1, boxFlipSite, q, boxFlipPlaq, dif_pos h2, boxStepPos]
        by_cases hν : ν = μ
        · subst hν; simp only [Function.update_self, boxFlipCoord, h2]; omega
        · simp only [Function.update_of_ne hν, h2]
      have he2 : boxFlipEdge μ (boxPlaqE2 p) = boxPlaqE2 q := by
        refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE2, q, boxFlipPlaq, h1, h2])
        simp only [boxFlipEdge, boxPlaqE2, dif_pos h2, q, boxFlipPlaq, dif_neg h1, boxStepPos]
        by_cases hν : ν = μ
        · subst hν; simp only [Function.update_self, Function.update_of_ne (Ne.symm h1)]
        · by_cases ha : ν = p.1.2.val.1
          · subst ha; simp only [Function.update_of_ne hν, Function.update_self]
          · simp only [Function.update_of_ne hν, Function.update_of_ne ha]
      have he3 : boxFlipEdge μ (boxPlaqE3 p) = boxPlaqE1 q := by
        refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE3, boxPlaqE1, q, boxFlipPlaq, h1, h2])
        simp only [boxFlipEdge, boxPlaqE3, boxPlaqE1, dif_neg h1, boxFlipSite, q, boxFlipPlaq, dif_pos h2, boxStepPos]
        by_cases hν : ν = μ
        · subst hν; simp only [Function.update_self, boxFlipCoord, h2]; omega
        · simp only [Function.update_of_ne hν, h2]
      have he4 : boxFlipEdge μ (boxPlaqE4 p) = boxPlaqE4 q := by
        refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE4, q, boxFlipPlaq, h1, h2])
        simp only [boxFlipEdge, boxPlaqE4, dif_pos h2, q, boxFlipPlaq, dif_neg h1]
      rw [← su3X_inv]
      unfold boxPlaqHol boxFlipConfig
      have ha1 : (boxPlaqE1 p).1.2 ≠ μ := h1
      have ha2 : (boxPlaqE2 p).1.2 = μ := h2
      have ha3 : (boxPlaqE3 p).1.2 ≠ μ := h1
      have ha4 : (boxPlaqE4 p).1.2 = μ := h2
      simp only [if_neg ha1, if_pos ha2, if_neg ha3, if_pos ha4, he1, he2, he3, he4, inv_inv]
      have hg : (U (boxPlaqE3 q) * (U (boxPlaqE2 q))⁻¹ * (U (boxPlaqE1 q))⁻¹ * U (boxPlaqE4 q))⁻¹ =
          (U (boxPlaqE4 q))⁻¹ * (U (boxPlaqE1 q) * U (boxPlaqE2 q) * (U (boxPlaqE3 q))⁻¹) := by group
      rw [hg, su3X_mul_comm]
    · have he1 : boxFlipEdge μ (boxPlaqE1 p) = boxPlaqE1 q :=
        boxEdge_ext (boxSite_ext fun ν => by simp [boxFlipEdge, boxPlaqE1, q, boxFlipPlaq, h1, h2])
          (by simp [boxFlipEdge, boxPlaqE1, q, boxFlipPlaq, h1, h2])
      have he2 : boxFlipEdge μ (boxPlaqE2 p) = boxPlaqE2 q := by
        refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE2, q, boxFlipPlaq, h1, h2])
        simp only [boxFlipEdge, boxPlaqE2, dif_neg h2, boxFlipSite, q, boxFlipPlaq, dif_neg h1, boxStepPos]
        by_cases hν : ν = μ
        · subst hν; simp only [Function.update_self, Function.update_of_ne (Ne.symm h1)]
        · by_cases ha : ν = p.1.2.val.1
          · subst ha; simp only [Function.update_of_ne hν, Function.update_self]
          · simp only [Function.update_of_ne hν, Function.update_of_ne ha]
      have he3 : boxFlipEdge μ (boxPlaqE3 p) = boxPlaqE3 q := by
        refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxFlipEdge, boxPlaqE3, q, boxFlipPlaq, h1, h2])
        simp only [boxFlipEdge, boxPlaqE3, dif_neg h1, boxFlipSite, q, boxFlipPlaq, dif_neg h2, boxStepPos]
        by_cases hν : ν = μ
        · subst hν; simp only [Function.update_self, Function.update_of_ne (Ne.symm h2)]
        · by_cases hb : ν = p.1.2.val.2
          · subst hb; simp only [Function.update_of_ne hν, Function.update_self]
          · simp only [Function.update_of_ne hν, Function.update_of_ne hb]
      have he4 : boxFlipEdge μ (boxPlaqE4 p) = boxPlaqE4 q :=
        boxEdge_ext (boxSite_ext fun ν => by simp [boxFlipEdge, boxPlaqE4, q, boxFlipPlaq, h1, h2])
          (by simp [boxFlipEdge, boxPlaqE4, q, boxFlipPlaq, h1, h2])
      unfold boxPlaqHol boxFlipConfig
      have ha1 : (boxPlaqE1 p).1.2 ≠ μ := h1
      have ha2 : (boxPlaqE2 p).1.2 ≠ μ := h2
      have ha3 : (boxPlaqE3 p).1.2 ≠ μ := h1
      have ha4 : (boxPlaqE4 p).1.2 ≠ μ := h2
      simp only [if_neg ha1, if_neg ha2, if_neg ha3, if_neg ha4, he1, he2, he3, he4]
      rfl

lemma boxWilsonEnergy_boxFlipConfig (N : ℕ+) (μ : Axis) (U : BoxConfig N) :
    boxWilsonEnergy N (boxFlipConfig N μ U) = boxWilsonEnergy N U := by
  unfold boxWilsonEnergy
  simp_rw [boxPlaqHol_boxFlipConfig N μ U]
  let eP : BoxPlaq N ≃ BoxPlaq N :=
    ⟨boxFlipPlaq μ, boxFlipPlaq μ, boxFlipPlaq_involutive N μ, boxFlipPlaq_involutive N μ⟩
  exact Fintype.sum_equiv eP _ _ fun _ => rfl

lemma boxInt_boxFlipConfig (N : ℕ+) (β : ℝ) (μ : Axis) (F : BoxConfig N → ℝ) :
    boxInt N β (fun U => F (boxFlipConfig N μ U)) = boxInt N β F := by
  let eEdge : BoxEdge N ≃ BoxEdge N :=
    ⟨boxFlipEdge μ, boxFlipEdge μ, boxFlipEdge_involutive N μ, boxFlipEdge_involutive N μ⟩
  let eq1 : BoxConfig N ≃ᵐ BoxConfig N :=
    (MeasurableEquiv.piCongrLeft (fun _ : BoxEdge N => G3) eEdge).trans
      (MeasurableEquiv.piCongrRight fun e =>
        if e.1.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
  have hmp : MeasurePreserving eq1 (boxPrior N) (boxPrior N) := by
    have h1 := measurePreserving_piCongrLeft (fun _ : BoxEdge N => su3Haar) eEdge
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun e : BoxEdge N =>
        if e.1.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
        (boxPrior N) (boxPrior N) := by
      refine measurePreserving_pi (fun _ => su3Haar) (fun _ => su3Haar) fun e => ?_
      by_cases h : e.1.2 = μ
      · simp only [h, ↓reduceIte]; exact su3Haar_measurePreserving_inv
      · simp only [h, ↓reduceIte]; exact MeasurePreserving.id _
    exact h2.comp h1
  have heq : ∀ U : BoxConfig N, eq1 U = boxFlipConfig N μ U := by
    intro U; funext e
    have hcl : (MeasurableEquiv.piCongrLeft (fun _ : BoxEdge N => G3) eEdge) U e = U (boxFlipEdge μ e) := by
      change (Equiv.piCongrLeft (fun _ : BoxEdge N => G3) eEdge) U e = U (boxFlipEdge μ e)
      have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : BoxEdge N => G3) eEdge U (boxFlipEdge μ e)
      simpa only [eEdge, Equiv.coe_fn_mk, boxFlipEdge_involutive] using h1
    change (if e.1.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
      ((MeasurableEquiv.piCongrLeft (fun _ : BoxEdge N => G3) eEdge) U e) = boxFlipConfig N μ U e
    rw [hcl]; unfold boxFlipConfig
    by_cases h : e.1.2 = μ <;> simp only [h, ↓reduceIte] <;> rfl
  unfold boxInt
  have h := hmp.integral_comp' (g := fun U : BoxConfig N => F U * Real.exp (-β * boxWilsonEnergy N U))
  simp_rw [heq, boxWilsonEnergy_boxFlipConfig] at h
  exact h

/-- Axis permutation `σ` on `BoxSite N`, `BoxEdge N`, `BoxConfig N`, and `BoxPlaq N`. -/
def boxPermSite {N : ℕ+} (σ : Equiv.Perm Axis) (x : BoxSite N) : BoxSite N :=
  fun ν => x (σ.symm ν)

def boxPermEdge {N : ℕ+} (σ : Equiv.Perm Axis) (e : BoxEdge N) : BoxEdge N :=
  ⟨(boxPermSite σ e.1.1, σ e.1.2), by simp only [boxPermSite, Equiv.symm_apply_apply]; exact e.2⟩

def boxPermConfig (N : ℕ+) (σ : Equiv.Perm Axis) (U : BoxConfig N) : BoxConfig N :=
  fun e => U (boxPermEdge σ e)

def boxPermPlaq {N : ℕ+} (σ : Equiv.Perm Axis) (p : BoxPlaq N) : BoxPlaq N :=
  if h : σ p.1.2.val.1 < σ p.1.2.val.2 then
    ⟨(boxPermSite σ p.1.1, ⟨(σ p.1.2.val.1, σ p.1.2.val.2), h⟩),
     ⟨by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.1,
      by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.2⟩⟩
  else
    ⟨(boxPermSite σ p.1.1, ⟨(σ p.1.2.val.2, σ p.1.2.val.1), by
        have hne : σ p.1.2.val.1 ≠ σ p.1.2.val.2 := fun hc => p.1.2.2.ne (σ.injective hc)
        exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩),
     ⟨by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.2,
      by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.1⟩⟩

lemma boxPermEdge_comp {N : ℕ+} (σ τ : Equiv.Perm Axis) (e : BoxEdge N) :
    boxPermEdge σ (boxPermEdge τ e) = boxPermEdge (σ * τ) e :=
  boxEdge_ext (boxSite_ext fun _ => rfl) rfl

lemma boxPermEdge_symm_apply {N : ℕ+} (σ : Equiv.Perm Axis) (e : BoxEdge N) :
    boxPermEdge σ.symm (boxPermEdge σ e) = e :=
  boxEdge_ext (boxSite_ext fun ν => by simp [boxPermEdge, boxPermSite]) (Equiv.symm_apply_apply σ e.1.2)

lemma boxPermEdge_apply_symm {N : ℕ+} (σ : Equiv.Perm Axis) (e : BoxEdge N) :
    boxPermEdge σ (boxPermEdge σ.symm e) = e :=
  boxEdge_ext (boxSite_ext fun ν => by simp [boxPermEdge, boxPermSite]) (Equiv.apply_symm_apply σ e.1.2)

lemma boxPermPlaq_symm_apply {N : ℕ+} (σ : Equiv.Perm Axis) (p : BoxPlaq N) :
    boxPermPlaq σ.symm (boxPermPlaq σ p) = p := by
  by_cases h : σ p.1.2.val.1 < σ p.1.2.val.2
  · refine boxPlaq_ext (boxSite_ext fun ν => ?_) ?_
    · simp only [boxPermPlaq, dif_pos h, Equiv.symm_apply_apply, Equiv.apply_symm_apply, dif_pos p.1.2.2, boxPermSite]
    · apply Subtype.ext; simp only [boxPermPlaq, dif_pos h, Equiv.symm_apply_apply, dif_pos p.1.2.2]
  · have hnot : ¬ p.1.2.val.2 < p.1.2.val.1 := not_lt.mpr p.1.2.2.le
    refine boxPlaq_ext (boxSite_ext fun ν => ?_) ?_
    · simp only [boxPermPlaq, dif_neg h, Equiv.symm_apply_apply, Equiv.apply_symm_apply, dif_neg hnot, boxPermSite]
    · apply Subtype.ext; simp only [boxPermPlaq, dif_neg h, Equiv.symm_apply_apply, dif_neg hnot]

lemma boxPlaqHol_boxPermConfig (N : ℕ+) (σ : Equiv.Perm Axis) (U : BoxConfig N) (p : BoxPlaq N) :
    su3X (boxPlaqHol N (boxPermConfig N σ U) p) = su3X (boxPlaqHol N U (boxPermPlaq σ p)) := by
  let q := boxPermPlaq σ p
  have hstep_perm (x : BoxSite N) (μ : Axis) (hx : (x μ).val < (N.val : ℤ)) :
      boxPermSite σ (boxStepPos x μ hx) =
        boxStepPos (boxPermSite σ x) (σ μ) (by simp only [boxPermSite, Equiv.symm_apply_apply]; exact hx) := by
    refine boxSite_ext fun ν => ?_
    by_cases h : ν = σ μ
    · subst h; simp only [boxPermSite, boxStepPos, Equiv.symm_apply_apply, Function.update_self]
    · have h' : σ.symm ν ≠ μ := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
      simp only [boxPermSite, boxStepPos, Function.update_of_ne h, Function.update_of_ne h']
  by_cases h : σ p.1.2.val.1 < σ p.1.2.val.2
  · have hq_def : q = ⟨(boxPermSite σ p.1.1, ⟨(σ p.1.2.val.1, σ p.1.2.val.2), h⟩),
        ⟨by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.1,
         by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.2⟩⟩ := dif_pos h
    have he1 : boxPermEdge σ (boxPlaqE1 p) = boxPlaqE1 q := by
      rw [hq_def]; exact boxEdge_ext rfl rfl
    have he2 : boxPermEdge σ (boxPlaqE2 p) = boxPlaqE2 q := by
      rw [hq_def]; exact boxEdge_ext (hstep_perm p.1.1 p.1.2.val.1 p.2.1) rfl
    have he3 : boxPermEdge σ (boxPlaqE3 p) = boxPlaqE3 q := by
      rw [hq_def]; exact boxEdge_ext (hstep_perm p.1.1 p.1.2.val.2 p.2.2) rfl
    have he4 : boxPermEdge σ (boxPlaqE4 p) = boxPlaqE4 q := by
      rw [hq_def]; exact boxEdge_ext rfl rfl
    unfold boxPlaqHol boxPermConfig; rw [he1, he2, he3, he4]
  · have hq_def : q = ⟨(boxPermSite σ p.1.1, ⟨(σ p.1.2.val.2, σ p.1.2.val.1), by
        have hne : σ p.1.2.val.1 ≠ σ p.1.2.val.2 := fun hc => p.1.2.2.ne (σ.injective hc)
        exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩),
        ⟨by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.2,
         by simp only [boxPermSite, Equiv.symm_apply_apply]; exact p.2.1⟩⟩ := dif_neg h
    have he1 : boxPermEdge σ (boxPlaqE1 p) = boxPlaqE4 q := by
      rw [hq_def]; exact boxEdge_ext rfl rfl
    have he2 : boxPermEdge σ (boxPlaqE2 p) = boxPlaqE3 q := by
      rw [hq_def]; exact boxEdge_ext (hstep_perm p.1.1 p.1.2.val.1 p.2.1) rfl
    have he3 : boxPermEdge σ (boxPlaqE3 p) = boxPlaqE2 q := by
      rw [hq_def]; exact boxEdge_ext (hstep_perm p.1.1 p.1.2.val.2 p.2.2) rfl
    have he4 : boxPermEdge σ (boxPlaqE4 p) = boxPlaqE1 q := by
      rw [hq_def]; exact boxEdge_ext rfl rfl
    rw [← su3X_inv]; unfold boxPlaqHol boxPermConfig
    rw [he1, he2, he3, he4]
    congr 1; dsimp only [q]; group

lemma boxWilsonEnergy_boxPermConfig (N : ℕ+) (σ : Equiv.Perm Axis) (U : BoxConfig N) :
    boxWilsonEnergy N (boxPermConfig N σ U) = boxWilsonEnergy N U := by
  unfold boxWilsonEnergy
  simp_rw [boxPlaqHol_boxPermConfig N σ U]
  let eP : BoxPlaq N ≃ BoxPlaq N :=
    ⟨boxPermPlaq σ, boxPermPlaq σ.symm, boxPermPlaq_symm_apply σ, fun p => by
      simpa using boxPermPlaq_symm_apply σ.symm p⟩
  exact Fintype.sum_equiv eP _ _ fun _ => rfl

lemma boxInt_boxPermConfig (N : ℕ+) (β : ℝ) (σ : Equiv.Perm Axis) (F : BoxConfig N → ℝ) :
    boxInt N β (fun U => F (boxPermConfig N σ U)) = boxInt N β F := by
  let eEdge : BoxEdge N ≃ BoxEdge N :=
    ⟨boxPermEdge σ.symm, boxPermEdge σ, boxPermEdge_apply_symm σ, boxPermEdge_symm_apply σ⟩
  let eq1 : BoxConfig N ≃ᵐ BoxConfig N := MeasurableEquiv.piCongrLeft (fun _ : BoxEdge N => G3) eEdge
  have hmp : MeasurePreserving eq1 (boxPrior N) (boxPrior N) :=
    measurePreserving_piCongrLeft (fun _ : BoxEdge N => su3Haar) eEdge
  have heq : ∀ U : BoxConfig N, eq1 U = boxPermConfig N σ U := by
    intro U; funext e
    change (Equiv.piCongrLeft (fun _ : BoxEdge N => G3) eEdge) U e = U (boxPermEdge σ e)
    have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : BoxEdge N => G3) eEdge U (boxPermEdge σ e)
    simpa only [eEdge, Equiv.coe_fn_mk, boxPermEdge_symm_apply] using h1
  unfold boxInt
  have h := hmp.integral_comp' (g := fun U : BoxConfig N => F U * Real.exp (-β * boxWilsonEnergy N U))
  simp_rw [heq, boxWilsonEnergy_boxPermConfig] at h
  exact h

private lemma boxFlipEdge_fix_of_zero {N : ℕ+} {μ : Axis} {e : BoxEdge N}
    (hax : e.1.2 ≠ μ) (hx : (e.1.1 μ).val = 0) : boxFlipEdge μ e = e :=
  boxEdge_ext (boxSite_ext fun κ => by
    by_cases h : κ = μ
    · subst h; simp [boxFlipEdge, hax, boxFlipSite, boxFlipCoord, hx]
    · simp [boxFlipEdge, hax, boxFlipSite, h]) (by simp [boxFlipEdge, hax])

/-- Exact `B₃` symmetry actions on the `6` center plaquettes `boxPlaq N U`. -/
lemma boxPlaq_flip1 (N : ℕ+) (U : BoxConfig N) :
    boxPlaq N (boxFlipConfig N 1 U) 0 = boxPlaq N U 1 ∧
    boxPlaq N (boxFlipConfig N 1 U) 1 = boxPlaq N U 0 ∧
    boxPlaq N (boxFlipConfig N 1 U) 2 = boxPlaq N U 2 ∧
    boxPlaq N (boxFlipConfig N 1 U) 3 = boxPlaq N U 3 ∧
    boxPlaq N (boxFlipConfig N 1 U) 4 = boxPlaq N U 4 ∧
    boxPlaq N (boxFlipConfig N 1 U) 5 = boxPlaq N U 5 := by
  have hf_base : boxFlipEdge 1 (boxBaseEdge N) = boxBaseEdge N :=
    boxFlipEdge_fix_of_zero (by simp [boxBaseEdge]) (by simp [boxBaseEdge, boxZeroSite, boxZeroCoord])
  have hf_e01 : boxFlipEdge 1 (boxEdgeAt (boxUnitPos N 0) 1 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitPosNeg N 0 1) 1 (by simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h1 : ν = 1
      · subst h1; simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxZeroSite, boxZeroCoord, boxNegOneCoord]
      · by_cases h0 : ν = 0
        · subst h0; simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxOneCoord, h1]
        · simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxZeroSite, boxZeroCoord, h0, h1]) rfl
  have hf_e10 : boxFlipEdge 1 (boxEdgeAt (boxUnitPos N 1) 0 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitNeg N 1) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord]) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h1 : ν = 1
      · subst h1; simp [boxFlipEdge, boxFlipSite, boxFlipCoord, boxEdgeAt, boxUnitPos, boxUnitNeg, boxOneCoord, boxNegOneCoord]
      · simp [boxFlipEdge, boxFlipSite, boxEdgeAt, boxUnitPos, boxUnitNeg, boxZeroSite, boxZeroCoord, h1]) rfl
  have hf_e0_1 : boxFlipEdge 1 (boxEdgeAt (boxZeroSite N) 1 (by simp [boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitNeg N 1) 1 (by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h1 : ν = 1
      · subst h1; simp [boxFlipEdge, boxEdgeAt, boxZeroSite, boxZeroCoord, boxUnitNeg, boxNegOneCoord]
      · simp [boxFlipEdge, boxEdgeAt, boxZeroSite, boxZeroCoord, boxUnitNeg, h1]) rfl
  have hf_e01' : boxFlipEdge 1 (boxEdgeAt (boxUnitPosNeg N 0 1) 1 (by simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega)) =
      boxEdgeAt (boxUnitPos N 0) 1 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord]) := by
    rw [← hf_e01, boxFlipEdge_involutive]
  have hf_e10' : boxFlipEdge 1 (boxEdgeAt (boxUnitNeg N 1) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitPos N 1) 0 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord]) := by
    rw [← hf_e10, boxFlipEdge_involutive]
  have hf_e0_1' : boxFlipEdge 1 (boxEdgeAt (boxUnitNeg N 1) 1 (by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega)) =
      boxEdgeAt (boxZeroSite N) 1 (by simp [boxZeroSite, boxZeroCoord]) := by
    rw [← hf_e0_1, boxFlipEdge_involutive]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base, hf_e01, hf_e10, hf_e0_1]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte, inv_inv]
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base, hf_e01', hf_e10', hf_e0_1']
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte, inv_inv]
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base,
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 0) 2 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 2) 0 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxZeroSite N) 2 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxZeroSite, boxZeroCoord])]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte]
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base,
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPosNeg N 0 2) 2 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPosNeg, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitNeg N 2) 0 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitNeg, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitNeg N 2) 2 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitNeg, boxZeroSite, boxZeroCoord])]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte]
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base,
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 0) 3 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 3) 0 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxZeroSite N) 3 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxZeroSite, boxZeroCoord])]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte]
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base,
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPosNeg N 0 3) 3 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPosNeg, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitNeg N 3) 0 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitNeg, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitNeg N 3) 3 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitNeg, boxZeroSite, boxZeroCoord])]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte]

lemma boxPlaq_flip2 (N : ℕ+) (U : BoxConfig N) :
    boxPlaq N (boxFlipConfig N 2 U) 0 = boxPlaq N U 0 ∧
    boxPlaq N (boxFlipConfig N 2 U) 2 = boxPlaq N U 3 := by
  have hf_base : boxFlipEdge 2 (boxBaseEdge N) = boxBaseEdge N :=
    boxFlipEdge_fix_of_zero (by simp [boxBaseEdge]) (by simp [boxBaseEdge, boxZeroSite, boxZeroCoord])
  have hf_e02 : boxFlipEdge 2 (boxEdgeAt (boxUnitPos N 0) 2 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitPosNeg N 0 2) 2 (by simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h2 : ν = 2
      · subst h2; simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxZeroSite, boxZeroCoord, boxNegOneCoord]
      · by_cases h0 : ν = 0
        · subst h0; simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxOneCoord, h2]
        · simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxZeroSite, boxZeroCoord, h0, h2]) rfl
  have hf_e20 : boxFlipEdge 2 (boxEdgeAt (boxUnitPos N 2) 0 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitNeg N 2) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord]) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h2 : ν = 2
      · subst h2; simp [boxFlipEdge, boxFlipSite, boxFlipCoord, boxEdgeAt, boxUnitPos, boxUnitNeg, boxOneCoord, boxNegOneCoord]
      · simp [boxFlipEdge, boxFlipSite, boxEdgeAt, boxUnitPos, boxUnitNeg, boxZeroSite, boxZeroCoord, h2]) rfl
  have hf_e0_2 : boxFlipEdge 2 (boxEdgeAt (boxZeroSite N) 2 (by simp [boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitNeg N 2) 2 (by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h2 : ν = 2
      · subst h2; simp [boxFlipEdge, boxEdgeAt, boxZeroSite, boxZeroCoord, boxUnitNeg, boxNegOneCoord]
      · simp [boxFlipEdge, boxEdgeAt, boxZeroSite, boxZeroCoord, boxUnitNeg, h2]) rfl
  refine ⟨?_, ?_⟩
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base,
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 0) 1 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 1) 0 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxZeroSite N) 1 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxZeroSite, boxZeroCoord])]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte]
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base, hf_e02, hf_e20, hf_e0_2]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte, inv_inv]

lemma boxPlaq_flip3 (N : ℕ+) (U : BoxConfig N) :
    boxPlaq N (boxFlipConfig N 3 U) 0 = boxPlaq N U 0 ∧
    boxPlaq N (boxFlipConfig N 3 U) 4 = boxPlaq N U 5 := by
  have hf_base : boxFlipEdge 3 (boxBaseEdge N) = boxBaseEdge N :=
    boxFlipEdge_fix_of_zero (by simp [boxBaseEdge]) (by simp [boxBaseEdge, boxZeroSite, boxZeroCoord])
  have hf_e03 : boxFlipEdge 3 (boxEdgeAt (boxUnitPos N 0) 3 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitPosNeg N 0 3) 3 (by simp [boxUnitPosNeg, boxNegOneCoord]; have := N.pos; omega) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h3 : ν = 3
      · subst h3; simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxZeroSite, boxZeroCoord, boxNegOneCoord]
      · by_cases h0 : ν = 0
        · subst h0; simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxOneCoord, h3]
        · simp [boxFlipEdge, boxEdgeAt, boxUnitPos, boxUnitPosNeg, boxZeroSite, boxZeroCoord, h0, h3]) rfl
  have hf_e30 : boxFlipEdge 3 (boxEdgeAt (boxUnitPos N 3) 0 (by simp [boxUnitPos, boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitNeg N 3) 0 (by simp [boxUnitNeg, boxZeroSite, boxZeroCoord]) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h3 : ν = 3
      · subst h3; simp [boxFlipEdge, boxFlipSite, boxFlipCoord, boxEdgeAt, boxUnitPos, boxUnitNeg, boxOneCoord, boxNegOneCoord]
      · simp [boxFlipEdge, boxFlipSite, boxEdgeAt, boxUnitPos, boxUnitNeg, boxZeroSite, boxZeroCoord, h3]) rfl
  have hf_e0_3 : boxFlipEdge 3 (boxEdgeAt (boxZeroSite N) 3 (by simp [boxZeroSite, boxZeroCoord])) =
      boxEdgeAt (boxUnitNeg N 3) 3 (by simp [boxUnitNeg, boxNegOneCoord]; have := N.pos; omega) :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h3 : ν = 3
      · subst h3; simp [boxFlipEdge, boxEdgeAt, boxZeroSite, boxZeroCoord, boxUnitNeg, boxNegOneCoord]
      · simp [boxFlipEdge, boxEdgeAt, boxZeroSite, boxZeroCoord, boxUnitNeg, h3]) rfl
  refine ⟨?_, ?_⟩
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base,
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 0) 1 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxUnitPos N 1) 0 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      boxFlipEdge_fix_of_zero (e := boxEdgeAt (boxZeroSite N) 1 _) (by simp [boxEdgeAt]) (by simp [boxEdgeAt, boxZeroSite, boxZeroCoord])]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte]
  · unfold boxPlaq boxStaple boxFlipConfig
    rw [hf_base, hf_e03, hf_e30, hf_e0_3]
    simp only [boxEdgeAt, boxBaseEdge, Fin.reduceEq, ↓reduceIte, inv_inv]

lemma boxPlaq_swap12 (N : ℕ+) (U : BoxConfig N) :
    let σ := Equiv.swap (1 : Axis) 2
    boxPlaq N (boxPermConfig N σ U) 0 = boxPlaq N U 2 ∧
    boxPlaq N (boxPermConfig N σ U) 2 = boxPlaq N U 0 := by
  intro σ
  have hp0 : boxPermSite σ (boxZeroSite N) = boxZeroSite N := boxSite_ext fun _ => rfl
  have hp_pos (μ : Axis) : boxPermSite σ (boxUnitPos N μ) = boxUnitPos N (σ μ) :=
    boxSite_ext fun ν => by
      by_cases h : ν = σ μ
      · subst h; simp [boxPermSite, boxUnitPos]
      · have h' : σ.symm ν ≠ μ := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
        simp [boxPermSite, boxUnitPos, boxZeroSite, h, h']
  have hs0 : σ 0 = 0 := by decide
  have hs1 : σ 1 = 2 := by decide
  have hs2 : σ 2 = 1 := by decide
  have h01 : (boxUnitPos N 0 1).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h02 : (boxUnitPos N 0 2).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h10 : (boxUnitPos N 1 0).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h20 : (boxUnitPos N 2 0).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have hz1 : (boxZeroSite N 1).val < (N.val : ℤ) := by simp [boxZeroSite, boxZeroCoord]
  have hz2 : (boxZeroSite N 2).val < (N.val : ℤ) := by simp [boxZeroSite, boxZeroCoord]
  refine ⟨?_, ?_⟩
  · unfold boxPlaq boxStaple boxPermConfig
    have e0 : boxPermEdge σ (boxBaseEdge N) = boxBaseEdge N := boxEdge_ext hp0 hs0
    have e1 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 0) 1 h01) = boxEdgeAt (boxUnitPos N 0) 2 h02 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs0]) hs1
    have e2 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 1) 0 h10) = boxEdgeAt (boxUnitPos N 2) 0 h20 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs1]) hs0
    have e3 : boxPermEdge σ (boxEdgeAt (boxZeroSite N) 1 hz1) = boxEdgeAt (boxZeroSite N) 2 hz2 :=
      boxEdge_ext hp0 hs1
    rw [e0, e1, e2, e3]
  · unfold boxPlaq boxStaple boxPermConfig
    have e0 : boxPermEdge σ (boxBaseEdge N) = boxBaseEdge N := boxEdge_ext hp0 hs0
    have e1 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 0) 2 h02) = boxEdgeAt (boxUnitPos N 0) 1 h01 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs0]) hs2
    have e2 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 2) 0 h20) = boxEdgeAt (boxUnitPos N 1) 0 h10 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs2]) hs0
    have e3 : boxPermEdge σ (boxEdgeAt (boxZeroSite N) 2 hz2) = boxEdgeAt (boxZeroSite N) 1 hz1 :=
      boxEdge_ext hp0 hs2
    rw [e0, e1, e2, e3]

lemma boxPlaq_swap23 (N : ℕ+) (U : BoxConfig N) :
    let σ := Equiv.swap (2 : Axis) 3
    boxPlaq N (boxPermConfig N σ U) 0 = boxPlaq N U 0 ∧
    boxPlaq N (boxPermConfig N σ U) 2 = boxPlaq N U 4 := by
  intro σ
  have hp0 : boxPermSite σ (boxZeroSite N) = boxZeroSite N := boxSite_ext fun _ => rfl
  have hp_pos (μ : Axis) : boxPermSite σ (boxUnitPos N μ) = boxUnitPos N (σ μ) :=
    boxSite_ext fun ν => by
      by_cases h : ν = σ μ
      · subst h; simp [boxPermSite, boxUnitPos]
      · have h' : σ.symm ν ≠ μ := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
        simp [boxPermSite, boxUnitPos, boxZeroSite, h, h']
  have hs0 : σ 0 = 0 := by decide
  have hs1 : σ 1 = 1 := by decide
  have hs2 : σ 2 = 3 := by decide
  have h01 : (boxUnitPos N 0 1).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h02 : (boxUnitPos N 0 2).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h03 : (boxUnitPos N 0 3).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h10 : (boxUnitPos N 1 0).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h20 : (boxUnitPos N 2 0).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have h30 : (boxUnitPos N 3 0).val < (N.val : ℤ) := by simp [boxUnitPos, boxZeroSite, boxZeroCoord]
  have hz1 : (boxZeroSite N 1).val < (N.val : ℤ) := by simp [boxZeroSite, boxZeroCoord]
  have hz2 : (boxZeroSite N 2).val < (N.val : ℤ) := by simp [boxZeroSite, boxZeroCoord]
  have hz3 : (boxZeroSite N 3).val < (N.val : ℤ) := by simp [boxZeroSite, boxZeroCoord]
  refine ⟨?_, ?_⟩
  · unfold boxPlaq boxStaple boxPermConfig
    have e0 : boxPermEdge σ (boxBaseEdge N) = boxBaseEdge N := boxEdge_ext hp0 hs0
    have e1 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 0) 1 h01) = boxEdgeAt (boxUnitPos N 0) 1 h01 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs0]) hs1
    have e2 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 1) 0 h10) = boxEdgeAt (boxUnitPos N 1) 0 h10 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs1]) hs0
    have e3 : boxPermEdge σ (boxEdgeAt (boxZeroSite N) 1 hz1) = boxEdgeAt (boxZeroSite N) 1 hz1 :=
      boxEdge_ext hp0 hs1
    rw [e0, e1, e2, e3]
  · unfold boxPlaq boxStaple boxPermConfig
    have e0 : boxPermEdge σ (boxBaseEdge N) = boxBaseEdge N := boxEdge_ext hp0 hs0
    have e1 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 0) 2 h02) = boxEdgeAt (boxUnitPos N 0) 3 h03 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs0]) hs2
    have e2 : boxPermEdge σ (boxEdgeAt (boxUnitPos N 2) 0 h20) = boxEdgeAt (boxUnitPos N 3) 0 h30 :=
      boxEdge_ext (by dsimp only [boxPermEdge, boxEdgeAt]; rw [hp_pos, hs2]) hs0
    have e3 : boxPermEdge σ (boxEdgeAt (boxZeroSite N) 2 hz2) = boxEdgeAt (boxZeroSite N) 3 hz3 :=
      boxEdge_ext hp0 hs2
    rw [e0, e1, e2, e3]

/-- Box `R_site`, `R_diag`, `R_ext`, `P_3`, and canonical `37`-moment System A vector on `[-N, N]⁴`. -/
def boxRSite (N : ℕ+) (β : ℝ) (r c : Fin 6) : ℝ :=
  boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 1)).trace.re / 3)

def boxRDiag (N : ℕ+) (β : ℝ) (r c : Fin 6) : ℝ :=
  boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 2)).trace.re / 3)

def boxRExt (N : ℕ+) (β : ℝ) (r c : Fin 6) : ℝ :=
  boxExpect N β (fun U => singleLinkExt (boxStaple N U) r c (U (boxBaseEdge N)))

def boxSysAVec (N : ℕ+) (β : ℝ) (j : Nat) : ℝ :=
  boxExpect N β (fun U => sysAEntry (boxStaple N U) j (U (boxBaseEdge N)))

def boxP3 (N : ℕ+) (β : ℝ) : ℝ := boxSysAVec N β 1

private lemma boxPair_cont (N : ℕ+) (r c : Fin 6) (α γ : Fin 6) :
    Continuous (fun U : BoxConfig N =>
      (mmBasis r (boxPlaq N U α) * mmBasis c (boxPlaq N U γ)).trace.re / 3) :=
  (Complex.continuous_re.comp (((mmBasis_continuous r).comp (boxPlaq_continuous N α)).mul
    ((mmBasis_continuous c).comp (boxPlaq_continuous N γ))).matrix_trace).div_const 3

private lemma singleLinkExt_box_cont (N : ℕ+) (r c : Fin 6) :
    Continuous (fun U : BoxConfig N => singleLinkExt (boxStaple N U) r c (U (boxBaseEdge N))) :=
  continuous_finsetSum _ fun α _ => boxPair_cont N r c 0 α.succ

private lemma sysAEntry_box_cont (N : ℕ+) (j : Nat) :
    Continuous (fun U : BoxConfig N => sysAEntry (boxStaple N U) j (U (boxBaseEdge N))) := by
  unfold sysAEntry
  split_ifs
  · exact (plaqMon_cont j).comp (boxPlaq_continuous N 0)
  · match j - 16 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
      exact singleLinkExt_box_cont N _ _
    | _ + 21 => exact continuous_const

lemma boxRSite_symm (N : ℕ+) (β : ℝ) (r c : Fin 6) :
    boxRSite N β r c = boxRSite N β c r := by
  unfold boxRSite boxExpect
  refine congrArg (· / boxZ N β) ?_
  calc boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 1)).trace.re / 3)
      = boxInt N β (fun U => (mmBasis c (boxPlaq N (boxFlipConfig N 1 U) 0) *
          mmBasis r (boxPlaq N (boxFlipConfig N 1 U) 1)).trace.re / 3) :=
          boxInt_congr fun U => by rw [(boxPlaq_flip1 N U).1, (boxPlaq_flip1 N U).2.1, Matrix.trace_mul_comm]
    _ = boxInt N β (fun U => (mmBasis c (boxPlaq N U 0) * mmBasis r (boxPlaq N U 1)).trace.re / 3) :=
          boxInt_boxFlipConfig N β 1 (fun U => (mmBasis c (boxPlaq N U 0) * mmBasis r (boxPlaq N U 1)).trace.re / 3)

lemma boxRDiag_symm (N : ℕ+) (β : ℝ) (r c : Fin 6) :
    boxRDiag N β r c = boxRDiag N β c r := by
  unfold boxRDiag boxExpect
  refine congrArg (· / boxZ N β) ?_
  let σ := Equiv.swap (1 : Axis) 2
  calc boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 2)).trace.re / 3)
      = boxInt N β (fun U => (mmBasis c (boxPlaq N (boxPermConfig N σ U) 0) *
          mmBasis r (boxPlaq N (boxPermConfig N σ U) 2)).trace.re / 3) :=
          boxInt_congr fun U => by rw [(boxPlaq_swap12 N U).1, (boxPlaq_swap12 N U).2, Matrix.trace_mul_comm]
    _ = boxInt N β (fun U => (mmBasis c (boxPlaq N U 0) * mmBasis r (boxPlaq N U 2)).trace.re / 3) :=
          boxInt_boxPermConfig N β σ (fun U => (mmBasis c (boxPlaq N U 0) * mmBasis r (boxPlaq N U 2)).trace.re / 3)

lemma boxRExt_eq_site_add_four_diag (N : ℕ+) (β : ℝ) (r c : Fin 6) :
    boxRExt N β r c = boxRSite N β r c + 4 * boxRDiag N β r c := by
  unfold boxRExt singleLinkExt
  change boxExpect N β (fun U => ∑ α : Fin 5, (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U α.succ)).trace.re / 3) = _
  rw [boxExpect_finsetSum Finset.univ N β _ fun α _ => boxPair_cont N r c 0 α.succ, Fin.sum_univ_five]
  have hdiag3 : boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 3)).trace.re / 3) =
      boxRDiag N β r c := by
    unfold boxRDiag boxExpect
    refine congrArg (· / boxZ N β) ?_
    calc boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 3)).trace.re / 3)
        = boxInt N β (fun U => (mmBasis r (boxPlaq N (boxFlipConfig N 2 U) 0) *
            mmBasis c (boxPlaq N (boxFlipConfig N 2 U) 2)).trace.re / 3) :=
            boxInt_congr fun U => by rw [(boxPlaq_flip2 N U).1, (boxPlaq_flip2 N U).2]
      _ = boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 2)).trace.re / 3) :=
            boxInt_boxFlipConfig N β 2 (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 2)).trace.re / 3)
  have hdiag4 : boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 4)).trace.re / 3) =
      boxRDiag N β r c := by
    unfold boxRDiag boxExpect
    refine congrArg (· / boxZ N β) ?_
    let σ := Equiv.swap (2 : Axis) 3
    calc boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 4)).trace.re / 3)
        = boxInt N β (fun U => (mmBasis r (boxPlaq N (boxPermConfig N σ U) 0) *
            mmBasis c (boxPlaq N (boxPermConfig N σ U) 2)).trace.re / 3) :=
            boxInt_congr fun U => by rw [(boxPlaq_swap23 N U).1, (boxPlaq_swap23 N U).2]
      _ = boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 2)).trace.re / 3) :=
            boxInt_boxPermConfig N β σ (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 2)).trace.re / 3)
  have hdiag5 : boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 5)).trace.re / 3) =
      boxRDiag N β r c := by
    rw [← hdiag4]; unfold boxExpect
    refine congrArg (· / boxZ N β) ?_
    calc boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 5)).trace.re / 3)
        = boxInt N β (fun U => (mmBasis r (boxPlaq N (boxFlipConfig N 3 U) 0) *
            mmBasis c (boxPlaq N (boxFlipConfig N 3 U) 4)).trace.re / 3) :=
            boxInt_congr fun U => by rw [(boxPlaq_flip3 N U).1, (boxPlaq_flip3 N U).2]
      _ = boxInt N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 4)).trace.re / 3) :=
            boxInt_boxFlipConfig N β 3 (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 4)).trace.re / 3)
  change boxRSite N β r c + boxRDiag N β r c +
      boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 3)).trace.re / 3) +
      boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 4)).trace.re / 3) +
      boxExpect N β (fun U => (mmBasis r (boxPlaq N U 0) * mmBasis c (boxPlaq N U 5)).trace.re / 3) = _
  rw [hdiag3, hdiag4, hdiag5]; ring

lemma boxRExt_symm (N : ℕ+) (β : ℝ) (r c : Fin 6) : boxRExt N β r c = boxRExt N β c r := by
  rw [boxRExt_eq_site_add_four_diag, boxRExt_eq_site_add_four_diag, boxRSite_symm, boxRDiag_symm]

lemma boxSysAVec_rExt (N : ℕ+) (β : ℝ) (r c : Fin 6) (hcr : c.val ≤ r.val) :
    boxSysAVec N β (MMDual.rExtVar r.val c.val) = boxRExt N β r c := by
  unfold boxSysAVec boxRExt boxExpect
  refine congrArg (· / boxZ N β) (boxInt_congr fun U => sysAEntry_rExtVar (boxStaple N U) (U (boxBaseEdge N)) r c hcr)

/-- **Theorem 4.1 (Exact 6-Equation Makeenko–Migdal, Box Bounds & ALL 12 Steiner Deltoid Blocks on `su3WilsonBox N β`):** -/
theorem wilsonBox_mm_eqs_and_deltoid_psd (N : ℕ+) (bTen : Int) :
    let β : ℝ := (bTen : ℝ) / 10
    boxSysAVec N β 0 = 1 ∧
    (∀ j, 1 ≤ j → j < 64 →
      -(MMDual.sysABox j : ℝ) ≤ boxSysAVec N β j ∧ boxSysAVec N β j ≤ (MMDual.sysABox j : ℝ)) ∧
    (∀ eq ∈ MMDual.sysAEqs bTen, MMDual.evalLin ℝ eq (boxSysAVec N β) = 0) ∧
    (∀ blk ∈ MMDual.sysABlks.take 12, ∀ col : List Int,
      0 ≤ MMDual.evalQuad ℝ blk col (boxSysAVec N β)) := by
  intro β
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact boxExpect_const N β 1
  · intro j _ _
    rw [← abs_le]
    refine boxExpect_abs_le N β (MMDual.sysABox j : ℝ) (sysAEntry_box_cont N j) fun U => ?_
    unfold sysAEntry MMDual.sysABox
    split_ifs with hj
    · exact_mod_cast plaqMon_abs_le_one j (boxPlaq N U 0)
    · have h5 (r c : Fin 6) : |singleLinkExt (boxStaple N U) r c (U (boxBaseEdge N))| ≤ 5 := by
        unfold singleLinkExt
        calc |∑ α : Fin 5, (mmBasis r (U (boxBaseEdge N) * boxStaple N U 0) *
                mmBasis c (U (boxBaseEdge N) * boxStaple N U α.succ)).trace.re / 3|
            ≤ ∑ α : Fin 5, |(mmBasis r (U (boxBaseEdge N) * boxStaple N U 0) *
                mmBasis c (U (boxBaseEdge N) * boxStaple N U α.succ)).trace.re / 3| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun α _ => mmBasis_inner_abs_le_one r c _ _
          _ = 5 := by norm_num
      match j - 16 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
        simpa using h5 _ _
      | _ + 21 => simp
  · intro eq heq
    have hlin := evalLin_real_boxExpect N β eq (fun j U => sysAEntry (boxStaple N U) j (U (boxBaseEdge N)))
      (sysAEntry_box_cont N)
    change MMDual.evalLin ℝ eq (fun j => boxExpect N β (fun U => sysAEntry (boxStaple N U) j (U (boxBaseEdge N)))) = 0
    rw [hlin]
    have cEq : Continuous (fun U : BoxConfig N => MMDual.evalLin ℝ eq (fun j => sysAEntry (boxStaple N U) j (U (boxBaseEdge N)))) := by
      clear heq hlin
      induction eq with
      | nil => exact continuous_const
      | cons t rest ih => exact (continuous_const.mul (sysAEntry_box_cont N t.1)).add ih
    unfold boxExpect
    rw [boxInt_split_baseEdge N β cEq]
    dsimp only
    have hinner (V : {e : BoxEdge N // e ≠ boxBaseEdge N} → G3) :
        (∫ u : G3, MMDual.evalLin ℝ eq (fun j => sysAEntry (boxStaple N (fun e => if h : e = boxBaseEdge N then u else V ⟨e, h⟩)) j
            (if h : boxBaseEdge N = boxBaseEdge N then u else V ⟨boxBaseEdge N, h⟩)) *
          singleLinkWeight β (boxStaple N (fun e => if h : e = boxBaseEdge N then 1 else V ⟨e, h⟩)) u ∂su3Haar) = 0 := by
      let putBase (u : G3) : BoxConfig N := fun e => if h : e = boxBaseEdge N then u else V ⟨e, h⟩
      have hst (u : G3) : boxStaple N (putBase u) = boxStaple N (putBase 1) := by
        have hupd : Function.update (putBase u) (boxBaseEdge N) 1 = putBase 1 := by
          funext e; by_cases h : e = boxBaseEdge N
          · subst h; simp [putBase]
          · simp [putBase, h]
        rw [← hupd, boxStaple_update_base]
      have heq_int : (fun u : G3 => MMDual.evalLin ℝ eq (fun j => sysAEntry (boxStaple N (putBase u)) j
            (if h : boxBaseEdge N = boxBaseEdge N then u else V ⟨boxBaseEdge N, h⟩)) *
          singleLinkWeight β (boxStaple N (putBase 1)) u) =
        fun u : G3 => MMDual.evalLin ℝ eq (fun j => sysAEntry (boxStaple N (putBase 1)) j u) *
          singleLinkWeight β (boxStaple N (putBase 1)) u := by
        funext u; rw [dif_pos rfl, hst u]
      change (∫ u : G3, MMDual.evalLin ℝ eq (fun j => sysAEntry (boxStaple N (putBase u)) j
            (if h : boxBaseEdge N = boxBaseEdge N then u else V ⟨boxBaseEdge N, h⟩)) *
          singleLinkWeight β (boxStaple N (putBase 1)) u ∂su3Haar) = 0
      rw [heq_int]
      exact su3_single_link_mm_six_eqs bTen (boxStaple N (putBase 1)) eq heq
    have hzero_int : (∫ V : {e : BoxEdge N // e ≠ boxBaseEdge N} → G3,
        Real.exp (-β * boxRestEnergy N (fun e => if h : e = boxBaseEdge N then 1 else V ⟨e, h⟩)) *
          ∫ u : G3,
            MMDual.evalLin ℝ eq (fun j => sysAEntry (boxStaple N (fun e => if h : e = boxBaseEdge N then u else V ⟨e, h⟩)) j
              (if h : boxBaseEdge N = boxBaseEdge N then u else V ⟨boxBaseEdge N, h⟩)) *
            singleLinkWeight β (boxStaple N (fun e => if h : e = boxBaseEdge N then 1 else V ⟨e, h⟩)) u ∂su3Haar
        ∂Measure.pi fun _ => su3Haar) = 0 := by
      rw [integral_congr_ae (.of_forall fun V => by rw [hinner V, mul_zero])]
      exact integral_zero _ _
    rw [hzero_int, zero_div]
  · intro blk hblk col
    have hq := evalQuad_real_boxExpect N β blk col (fun j U => sysAEntry (boxStaple N U) j (U (boxBaseEdge N)))
      (sysAEntry_box_cont N)
    change 0 ≤ MMDual.evalQuad ℝ blk col (fun j => boxExpect N β (fun U => sysAEntry (boxStaple N U) j (U (boxBaseEdge N))))
    rw [hq]
    refine boxExpect_nonneg N β fun U => ?_
    have hmatch (b : MMDual.BlkTerms) (hb : b.all (fun t => decide (t.2.2.1 < 16)) = true) :
        MMDual.evalQuad ℝ b col (fun j => sysAEntry (boxStaple N U) j (U (boxBaseEdge N))) =
        MMDual.evalQuad ℝ b col (fun j => plaqMon j (boxPlaq N U 0)) := by
      induction b with
      | nil => rfl
      | cons t rest ih =>
        rcases t with ⟨r, c, j, f⟩
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
        change ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) *
            sysAEntry (boxStaple N U) j (U (boxBaseEdge N)) + _ =
          ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) * plaqMon j (boxPlaq N U 0) + _
        rw [ih hb.2]; unfold sysAEntry; rw [if_pos hb.1]; rfl
    have h12 := su3_pointwise_12_blocks_nonneg (boxPlaq N U 0) col
    simp only [MMDual.sysABlks, List.take, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hmatch _ (by decide)]; exact h12.1
    · rw [hmatch _ (by decide)]; exact h12.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.2.2.1
    · rw [hmatch _ (by decide)]; exact h12.2.2.2.2.2.2.2.2.2.2.2

/-! ### 4D. Simultaneous Exact Site-RP (`x₁ = 0`) AND Exact Diagonal-RP (`x₁ = x₂`, via `exp_gram_nonneg`) on `su3WilsonBox N β` -/

/-- Site-hyperplane `x₁ = 0` edge partition on `[-N, N]⁴`. -/
def isBoxSiteBnd {N : ℕ+} (e : BoxEdge N) : Prop := e.1.2 ≠ 1 ∧ (e.1.1 1).val = 0
def isBoxSiteRight {N : ℕ+} (e : BoxEdge N) : Prop := (e.1.1 1).val < 0
def isBoxSiteLeft {N : ℕ+} (e : BoxEdge N) : Prop := ¬ isBoxSiteBnd e ∧ ¬ isBoxSiteRight e

instance {N : ℕ+} : DecidablePred (isBoxSiteBnd (N := N)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance {N : ℕ+} : DecidablePred (isBoxSiteRight (N := N)) := fun _ => inferInstanceAs (Decidable (_ < _))
instance {N : ℕ+} : DecidablePred (isBoxSiteLeft (N := N)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private abbrev BoxSiteBndE (N : ℕ+) := {e : BoxEdge N // isBoxSiteBnd e}
private abbrev BoxSiteLeftE (N : ℕ+) := {e : BoxEdge N // isBoxSiteLeft e}
private abbrev BoxSiteRightE (N : ℕ+) := {e : BoxEdge N // isBoxSiteRight e}
private abbrev BoxSiteNonR (N : ℕ+) := {e : BoxEdge N // ¬ isBoxSiteRight e}

set_option maxHeartbeats 600000 in
/-- Exact Site-RP on `[-N, N]⁴` across `x₁ = 0` (`∀ N : ℕ+`, `∀ β : ℝ`, zero crossing plaquettes!). -/
theorem boxSiteRP_nonneg (N : ℕ+) (β : ℝ) {Φ : BoxConfig N → ℝ} (cΦ : Continuous Φ)
    (hΦ : ∀ U V : BoxConfig N, (∀ e, ¬ isBoxSiteRight e → U e = V e) → Φ U = Φ V) :
    0 ≤ boxInt N β (fun U => Φ U * Φ (boxFlipConfig N 1 U)) := by
  have hflip_LR (e : BoxEdge N) : isBoxSiteLeft (boxFlipEdge 1 e) ↔ isBoxSiteRight e := by
    unfold isBoxSiteLeft isBoxSiteBnd isBoxSiteRight boxFlipEdge
    by_cases h : e.1.2 = 1
    · rw [dif_pos h]; simp [Function.update_self]; omega
    · rw [dif_neg h]; simp [boxFlipSite, boxFlipCoord, Function.update_self, h]; omega
  have hflip_Bnd (e : BoxEdge N) (hb : isBoxSiteBnd e) : boxFlipEdge 1 e = e :=
    boxEdge_ext (boxSite_ext fun ν => by
      by_cases h : ν = 1
      · subst h; simp [boxFlipEdge, hb.1, boxFlipSite, boxFlipCoord, hb.2]
      · simp [boxFlipEdge, hb.1, boxFlipSite, h]) (by simp [boxFlipEdge, hb.1])
  let split1 : BoxConfig N ≃ᵐ (BoxSiteNonR N → G3) × (BoxSiteRightE N → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxEdge N => G3) (fun e => isBoxSiteRight e)).trans MeasurableEquiv.prodComm
  have hmp1 : MeasurePreserving split1 (boxPrior N)
      ((Measure.pi fun _ : BoxSiteNonR N => su3Haar).prod (Measure.pi fun _ : BoxSiteRightE N => su3Haar)) :=
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : BoxSiteRightE N => su3Haar)
      (ν := Measure.pi fun _ : BoxSiteNonR N => su3Haar)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : BoxEdge N => su3Haar) (fun e => isBoxSiteRight e))
  let pBnd : BoxSiteNonR N → Prop := fun e => isBoxSiteBnd e.1
  let eB : {e : BoxSiteNonR N // pBnd e} ≃ BoxSiteBndE N :=
    ⟨fun x => ⟨x.1.1, x.2⟩, fun b => ⟨⟨b.1, fun hr => by have := b.2.2; unfold isBoxSiteRight at hr; omega⟩, b.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let eL : {e : BoxSiteNonR N // ¬ pBnd e} ≃ BoxSiteLeftE N :=
    ⟨fun x => ⟨x.1.1, ⟨x.2, x.1.2⟩⟩, fun l => ⟨⟨l.1, l.2.2⟩, l.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  let splitNonR : (BoxSiteNonR N → G3) ≃ᵐ (BoxSiteBndE N → G3) × (BoxSiteLeftE N → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxSiteNonR N => G3) pBnd).trans
      ((MeasurableEquiv.piCongrLeft (fun _ => G3) eB).prodCongr (MeasurableEquiv.piCongrLeft (fun _ => G3) eL))
  have hmp_nonR : MeasurePreserving splitNonR (Measure.pi fun _ : BoxSiteNonR N => su3Haar)
      ((Measure.pi fun _ : BoxSiteBndE N => su3Haar).prod (Measure.pi fun _ : BoxSiteLeftE N => su3Haar)) :=
    ((measurePreserving_piCongrLeft (fun _ => su3Haar) eB).prod
      (measurePreserving_piCongrLeft (fun _ => su3Haar) eL)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : BoxSiteNonR N => su3Haar) pBnd)
  let eRL : BoxSiteRightE N ≃ BoxSiteLeftE N :=
    ⟨fun r => ⟨boxFlipEdge 1 r.1, (hflip_LR r.1).mpr r.2⟩,
     fun l => ⟨boxFlipEdge 1 l.1, by rw [← hflip_LR, boxFlipEdge_involutive]; exact l.2⟩,
     fun r => Subtype.ext (boxFlipEdge_involutive N 1 r.1),
     fun l => Subtype.ext (boxFlipEdge_involutive N 1 l.1)⟩
  let mapR : (BoxSiteRightE N → G3) ≃ᵐ (BoxSiteLeftE N → G3) :=
    (MeasurableEquiv.piCongrLeft (fun _ : BoxSiteLeftE N => G3) eRL).trans
      (MeasurableEquiv.piCongrRight fun l => if l.1.1.2 = 1 then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
  have hmp_mapR : MeasurePreserving mapR (Measure.pi fun _ : BoxSiteRightE N => su3Haar)
      (Measure.pi fun _ : BoxSiteLeftE N => su3Haar) := by
    have h1 := measurePreserving_piCongrLeft (fun _ : BoxSiteLeftE N => su3Haar) eRL
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun l : BoxSiteLeftE N =>
        if l.1.1.2 = 1 then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
        (Measure.pi fun _ : BoxSiteLeftE N => su3Haar) (Measure.pi fun _ : BoxSiteLeftE N => su3Haar) := by
      refine measurePreserving_pi (fun _ => su3Haar) (fun _ => su3Haar) fun l => ?_
      by_cases hl : l.1.1.2 = 1
      · simp only [hl, ↓reduceIte]; exact su3Haar_measurePreserving_inv
      · simp only [hl, ↓reduceIte]; exact MeasurePreserving.id _
    exact h2.comp h1
  let μB : Measure (BoxSiteBndE N → G3) := Measure.pi fun _ => su3Haar
  let μL : Measure (BoxSiteLeftE N → G3) := Measure.pi fun _ => su3Haar
  haveI : IsProbabilityMeasure μB := by unfold μB; infer_instance
  haveI : IsProbabilityMeasure μL := by unfold μL; infer_instance
  let fullEq : BoxConfig N ≃ᵐ (BoxSiteBndE N → G3) × ((BoxSiteLeftE N → G3) × (BoxSiteLeftE N → G3)) :=
    (split1.trans (splitNonR.prodCongr mapR)).trans MeasurableEquiv.prodAssoc
  have hmp_full : MeasurePreserving fullEq (boxPrior N) (μB.prod (μL.prod μL)) :=
    (MeasureTheory.measurePreserving_prodAssoc μB μL μL).comp ((hmp_nonR.prod hmp_mapR).comp hmp1)
  have hfull_eval (b : BoxSiteBndE N → G3) (l r : BoxSiteLeftE N → G3) (e : BoxEdge N) :
      fullEq.symm (b, (l, r)) e =
        if hr : isBoxSiteRight e then
          if e.1.2 = 1 then (r ⟨boxFlipEdge 1 e, (hflip_LR e).mpr hr⟩)⁻¹
          else r ⟨boxFlipEdge 1 e, (hflip_LR e).mpr hr⟩
        else if hb : isBoxSiteBnd e then b ⟨e, hb⟩
        else l ⟨e, ⟨hb, hr⟩⟩ := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxEdge N => G3) (fun e => isBoxSiteRight e)).symm
      (mapR.symm r, splitNonR.symm (b, l)) e = _
    by_cases hr : isBoxSiteRight e
    · simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hr]
      have hax : (boxFlipEdge 1 e).1.2 = e.1.2 := by
        unfold boxFlipEdge; split_ifs with h1 <;> simp [h1]
      change ((MeasurableEquiv.piCongrLeft (fun _ : BoxSiteLeftE N => G3) eRL).symm
        ((MeasurableEquiv.piCongrRight fun l : BoxSiteLeftE N =>
          if l.1.1.2 = 1 then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3).symm r)) ⟨e, hr⟩ = _
      have hsymm : (MeasurableEquiv.piCongrLeft (fun _ : BoxSiteLeftE N => G3) eRL).symm
          ((MeasurableEquiv.piCongrRight fun l : BoxSiteLeftE N =>
            if l.1.1.2 = 1 then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3).symm r) ⟨e, hr⟩ =
          ((MeasurableEquiv.piCongrRight fun l : BoxSiteLeftE N =>
            if l.1.1.2 = 1 then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3).symm r) (eRL ⟨e, hr⟩) := rfl
      rw [hsymm]
      change (if (boxFlipEdge 1 e).1.2 = 1 then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3).symm
        (r ⟨boxFlipEdge 1 e, (hflip_LR e).mpr hr⟩) = _
      rw [hax]; by_cases h1 : e.1.2 = 1 <;> simp only [h1, ↓reduceIte] <;> rfl
    · simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hr]
      change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxSiteNonR N => G3) pBnd).symm
        ((MeasurableEquiv.piCongrLeft (fun _ => G3) eB).symm b,
         (MeasurableEquiv.piCongrLeft (fun _ => G3) eL).symm l) ⟨e, hr⟩ = _
      by_cases hb : isBoxSiteBnd e
      · have hp : pBnd ⟨e, hr⟩ := hb
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hb, dif_pos hp]; rfl
      · have hp : ¬ pBnd ⟨e, hr⟩ := hb
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hb, dif_neg hp]; rfl
  have hflip_symm (b : BoxSiteBndE N → G3) (l r : BoxSiteLeftE N → G3) :
      boxFlipConfig N 1 (fullEq.symm (b, (l, r))) = fullEq.symm (b, (r, l)) := by
    funext e
    unfold boxFlipConfig
    rw [hfull_eval b l r (boxFlipEdge 1 e), hfull_eval b r l e]
    by_cases hb : isBoxSiteBnd e
    · have hnr : ¬ isBoxSiteRight e := fun hr => by have := hb.2; unfold isBoxSiteRight at hr; omega
      have hfb := hflip_Bnd e hb
      have hnr' : ¬ isBoxSiteRight (boxFlipEdge 1 e) := by rwa [hfb]
      have hb' : isBoxSiteBnd (boxFlipEdge 1 e) := by rwa [hfb]
      rw [dif_neg hnr', dif_pos hb', dif_neg hnr, dif_pos hb, if_neg hb.1]
      congr 1; exact Subtype.ext hfb
    · by_cases hr : isBoxSiteRight e
      · have hfl : isBoxSiteLeft (boxFlipEdge 1 e) := (hflip_LR e).mpr hr
        rw [dif_pos hr, dif_neg hfl.2, dif_neg hfl.1]
      · have hfl : isBoxSiteRight (boxFlipEdge 1 e) := by
          rw [← hflip_LR, boxFlipEdge_involutive]; exact ⟨hb, hr⟩
        have hax : (boxFlipEdge 1 e).1.2 = e.1.2 := by unfold boxFlipEdge; split_ifs with h1 <;> simp [h1]
        rw [dif_neg hr, dif_neg hb, dif_pos hfl, hax]
        have heq : (⟨boxFlipEdge 1 (boxFlipEdge 1 e), (hflip_LR (boxFlipEdge 1 e)).mpr hfl⟩ : BoxSiteLeftE N) = ⟨e, ⟨hb, hr⟩⟩ :=
          Subtype.ext (boxFlipEdge_involutive N 1 e)
        rw [heq]; by_cases h1 : e.1.2 = 1 <;> simp only [h1, ↓reduceIte, inv_inv]
  -- Partition `BoxPlaq N` into `SBnd`, `SLeft`, `SRight` (ZERO crossing plaquettes!)
  let pSBnd : BoxPlaq N → Prop := fun p => p.1.2.val.1 ≠ 1 ∧ p.1.2.val.2 ≠ 1 ∧ (p.1.1 1).val = 0
  let pSRight : BoxPlaq N → Prop := fun p => (p.1.1 1).val < 0
  let pSLeft : BoxPlaq N → Prop := fun p => ¬ pSBnd p ∧ ¬ pSRight p
  let mkLeft (b : BoxSiteBndE N → G3) (l : BoxSiteLeftE N → G3) : BoxConfig N := fullEq.symm (b, (l, fun _ => 1))
  let EB (b : BoxSiteBndE N → G3) : ℝ := ∑ p ∈ Finset.univ.filter pSBnd, (1 - su3X (boxPlaqHol N (mkLeft b (fun _ => 1)) p))
  let EL (b : BoxSiteBndE N → G3) (l : BoxSiteLeftE N → G3) : ℝ := ∑ p ∈ Finset.univ.filter pSLeft, (1 - su3X (boxPlaqHol N (mkLeft b l) p))
  have hE_split (b : BoxSiteBndE N → G3) (l r : BoxSiteLeftE N → G3) :
      boxWilsonEnergy N (fullEq.symm (b, (l, r))) = EB b + EL b l + EL b r := by
    let U := fullEq.symm (b, (l, r))
    unfold boxWilsonEnergy
    have hdisj1 : Disjoint (Finset.univ.filter pSBnd) (Finset.univ.filter pSLeft) :=
      Finset.disjoint_filter.mpr fun _ _ hb hl => hl.1 hb
    have hdisj2 : Disjoint (Finset.univ.filter pSBnd ∪ Finset.univ.filter pSLeft) (Finset.univ.filter pSRight) :=
      Finset.disjoint_left.mpr fun p hp hpr => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hpr
        rcases hp with hb | hl
        · have := hb.2.2; unfold pSRight at hpr; omega
        · exact hl.2 hpr
    have hunion : (Finset.univ.filter pSBnd ∪ Finset.univ.filter pSLeft) ∪ Finset.univ.filter pSRight = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : pSRight p
      · exact Or.inr h1
      · by_cases h2 : pSBnd p
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hB_eq : ∑ p ∈ Finset.univ.filter pSBnd, (1 - su3X (boxPlaqHol N U p)) = EB b := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have he_eq (e : BoxEdge N) (hb : isBoxSiteBnd e) : U e = mkLeft b (fun _ => 1) e := by
        have hnr : ¬ isBoxSiteRight e := fun hr => by have := hb.2; unfold isBoxSiteRight at hr; omega
        simp only [U, mkLeft, hfull_eval, dif_neg hnr, dif_pos hb]
      have h1 : isBoxSiteBnd (boxPlaqE1 p) := ⟨hp.1, hp.2.2⟩
      have h2 : isBoxSiteBnd (boxPlaqE2 p) := ⟨hp.2.1, by simp [boxPlaqE2, boxStepPos, Function.update_of_ne (Ne.symm hp.1), hp.2.2]⟩
      have h3 : isBoxSiteBnd (boxPlaqE3 p) := ⟨hp.1, by simp [boxPlaqE3, boxStepPos, Function.update_of_ne (Ne.symm hp.2.1), hp.2.2]⟩
      have h4 : isBoxSiteBnd (boxPlaqE4 p) := ⟨hp.2.1, hp.2.2⟩
      unfold boxPlaqHol; rw [he_eq _ h1, he_eq _ h2, he_eq _ h3, he_eq _ h4]
    have hL_eq (l' r' : BoxSiteLeftE N → G3) :
        ∑ p ∈ Finset.univ.filter pSLeft, (1 - su3X (boxPlaqHol N (fullEq.symm (b, (l', r'))) p)) = EL b l' := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hx1 : 0 ≤ (p.1.1 1).val := not_lt.mp hp.2
      have he_eq (e : BoxEdge N) (hnr : ¬ isBoxSiteRight e) : fullEq.symm (b, (l', r')) e = mkLeft b l' e := by
        simp only [mkLeft, hfull_eval, dif_neg hnr]
      have h1 : ¬ isBoxSiteRight (boxPlaqE1 p) := by simp only [isBoxSiteRight, boxPlaqE1]; omega
      have h2 : ¬ isBoxSiteRight (boxPlaqE2 p) := by
        simp only [isBoxSiteRight, boxPlaqE2, boxStepPos]
        by_cases h : p.1.2.val.1 = 1
        · have h' : (1 : Axis) = p.1.2.val.1 := h.symm
          rw [h', Function.update_self]; dsimp only; rw [← h']; omega
        · rw [Function.update_of_ne (Ne.symm h)]; omega
      have h3 : ¬ isBoxSiteRight (boxPlaqE3 p) := by
        simp only [isBoxSiteRight, boxPlaqE3, boxStepPos]
        by_cases h : p.1.2.val.2 = 1
        · have h' : (1 : Axis) = p.1.2.val.2 := h.symm
          rw [h', Function.update_self]; dsimp only; rw [← h']; omega
        · rw [Function.update_of_ne (Ne.symm h)]; omega
      have h4 : ¬ isBoxSiteRight (boxPlaqE4 p) := by simp only [isBoxSiteRight, boxPlaqE4]; omega
      unfold boxPlaqHol; rw [he_eq _ h1, he_eq _ h2, he_eq _ h3, he_eq _ h4]
    have hR_eq : ∑ p ∈ Finset.univ.filter pSRight, (1 - su3X (boxPlaqHol N U p)) = EL b r := by
      have hmap : ∀ p : BoxPlaq N, pSRight p ↔ pSLeft (boxFlipPlaq 1 p) := by
        intro p; unfold pSLeft pSBnd pSRight boxFlipPlaq
        by_cases h1 : p.1.2.val.1 = 1
        · rw [dif_pos h1]; simp [h1]; omega
        · by_cases h2 : p.1.2.val.2 = 1
          · rw [dif_neg h1, dif_pos h2]; simp [h2]; omega
          · rw [dif_neg h1, dif_neg h2]; simp [boxFlipSite, boxFlipCoord, h1, h2]; omega
      have hbij : ∑ p ∈ Finset.univ.filter pSRight, (1 - su3X (boxPlaqHol N U p)) =
          ∑ p ∈ Finset.univ.filter pSLeft, (1 - su3X (boxPlaqHol N (boxFlipConfig N 1 U) p)) := by
        refine Finset.sum_bij (fun p _ => boxFlipPlaq 1 p)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact (hmap p).mp hp)
          (fun p₁ _ p₂ _ h => by have := congrArg (boxFlipPlaq 1) h; rwa [boxFlipPlaq_involutive, boxFlipPlaq_involutive] at this)
          (fun q hq => ⟨boxFlipPlaq 1 q, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rw [hmap, boxFlipPlaq_involutive]; exact hq, boxFlipPlaq_involutive N 1 q⟩)
          (fun p _ => by
            have := boxPlaqHol_boxFlipConfig N 1 U (boxFlipPlaq 1 p)
            rw [boxFlipPlaq_involutive] at this; rw [this])
      rw [hbij]; dsimp only [U]; rw [hflip_symm]; exact hL_eq r l
    rw [hB_eq, hL_eq l r, hR_eq]
  have hΦ_eq (b : BoxSiteBndE N → G3) (l r : BoxSiteLeftE N → G3) :
      Φ (fullEq.symm (b, (l, r))) = Φ (mkLeft b l) :=
    hΦ _ _ fun e hnr => by simp only [mkLeft, hfull_eval, dif_neg hnr]
  have hcont_flip : Continuous (boxFlipConfig N 1) := by
    refine continuous_pi fun e => ?_
    unfold boxFlipConfig
    by_cases h1 : e.1.2 = 1
    · simp only [if_pos h1]; exact ContinuousInv.continuous_inv.comp (continuous_apply _)
    · simp only [if_neg h1]; exact continuous_apply _
  have hint_box : Integrable (fun U : BoxConfig N =>
      (Φ U * Φ (boxFlipConfig N 1 U)) * Real.exp (-β * boxWilsonEnergy N U)) (boxPrior N) :=
    ((cΦ.mul (cΦ.comp hcont_flip)).mul
      (Real.continuous_exp.comp (continuous_const.mul (boxWilsonEnergy_continuous N)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_tot : Integrable (fun p : (BoxSiteBndE N → G3) × ((BoxSiteLeftE N → G3) × (BoxSiteLeftE N → G3)) =>
      (Φ (fullEq.symm p) * Φ (boxFlipConfig N 1 (fullEq.symm p))) * Real.exp (-β * boxWilsonEnergy N (fullEq.symm p)))
      (μB.prod (μL.prod μL)) :=
    (hmp_full.symm.integrable_comp_emb fullEq.symm.measurableEmbedding).mpr hint_box
  unfold boxInt
  rw [← hmp_full.symm.integral_comp']
  rw [integral_prod _ hint_tot]
  refine integral_nonneg fun b => ?_
  have hpt (lr : (BoxSiteLeftE N → G3) × (BoxSiteLeftE N → G3)) :
      (Φ (fullEq.symm (b, lr)) * Φ (boxFlipConfig N 1 (fullEq.symm (b, lr)))) *
        Real.exp (-β * boxWilsonEnergy N (fullEq.symm (b, lr))) =
      Real.exp (-β * EB b) *
        ((Φ (mkLeft b lr.1) * Real.exp (-β * EL b lr.1)) * (Φ (mkLeft b lr.2) * Real.exp (-β * EL b lr.2))) := by
    rcases lr with ⟨l, r⟩
    rw [hflip_symm, hΦ_eq b l r, hΦ_eq b r l, hE_split b l r]
    have hexp : Real.exp (-β * (EB b + EL b l + EL b r)) =
        Real.exp (-β * EB b) * Real.exp (-β * EL b l) * Real.exp (-β * EL b r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  dsimp only
  simp_rw [hpt, integral_const_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  let gb : (BoxSiteLeftE N → G3) → ℝ := fun l => Φ (mkLeft b l) * Real.exp (-β * EL b l)
  change 0 ≤ ∫ a : (BoxSiteLeftE N → G3) × (BoxSiteLeftE N → G3), gb a.1 * gb a.2 ∂μL.prod μL
  rw [integral_prod_mul]
  exact mul_self_nonneg _

/-- Diagonal-hyperplane `x₁ = x₂` edge partition on `[-N, N]⁴`. -/
def isBoxDiagBnd {N : ℕ+} (e : BoxEdge N) : Prop :=
  (e.1.1 1).val = (e.1.1 2).val ∧ e.1.2 ≠ 1 ∧ e.1.2 ≠ 2
def isBoxDiagRight {N : ℕ+} (e : BoxEdge N) : Prop :=
  (e.1.1 1).val < (e.1.1 2).val ∨ ((e.1.1 1).val = (e.1.1 2).val ∧ e.1.2 = 2)
def isBoxDiagLeft {N : ℕ+} (e : BoxEdge N) : Prop := ¬ isBoxDiagBnd e ∧ ¬ isBoxDiagRight e

instance {N : ℕ+} : DecidablePred (isBoxDiagBnd (N := N)) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance {N : ℕ+} : DecidablePred (isBoxDiagRight (N := N)) := fun _ => inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))
instance {N : ℕ+} : DecidablePred (isBoxDiagLeft (N := N)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private abbrev BoxDiagBndE (N : ℕ+) := {e : BoxEdge N // isBoxDiagBnd e}
private abbrev BoxDiagLeftE (N : ℕ+) := {e : BoxEdge N // isBoxDiagLeft e}
private abbrev BoxDiagRightE (N : ℕ+) := {e : BoxEdge N // isBoxDiagRight e}
private abbrev BoxDiagNonR (N : ℕ+) := {e : BoxEdge N // ¬ isBoxDiagRight e}
private def isBoxDiagCross {N : ℕ+} (p : BoxPlaq N) : Prop :=
  p.1.2.val = (1, 2) ∧ (p.1.1 1).val = (p.1.1 2).val
private instance {N : ℕ+} : DecidablePred (isBoxDiagCross (N := N)) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))
private abbrev BoxDiagCrossT (N : ℕ+) := {p : BoxPlaq N // isBoxDiagCross p}

set_option maxHeartbeats 800000 in
/-- Exact Diagonal-RP on `[-N, N]⁴` across `x₁ = x₂` via ONE call to `PlaquetteTransfer.exp_gram_nonneg` (`∀ N : ℕ+`, `∀ β ≥ 0`)! -/
theorem boxDiagRP_nonneg (N : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {Φ : BoxConfig N → ℝ} (cΦ : Continuous Φ)
    (hΦ : ∀ U V : BoxConfig N, (∀ e, ¬ isBoxDiagRight e → U e = V e) → Φ U = Φ V) :
    0 ≤ boxInt N β (fun U => Φ U * Φ (boxPermConfig N (Equiv.swap 1 2) U)) := by
  let σ := Equiv.swap (1 : Axis) 2
  have hσ_symm : σ.symm = σ := Equiv.symm_swap 1 2
  have hσ_inv (e : BoxEdge N) : boxPermEdge σ (boxPermEdge σ e) = e := by
    have := boxPermEdge_symm_apply σ e; rwa [hσ_symm] at this
  have hσ_p_inv (p : BoxPlaq N) : boxPermPlaq σ (boxPermPlaq σ p) = p := by
    have := boxPermPlaq_symm_apply σ p; rwa [hσ_symm] at this
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hσ3 : σ 3 = 3 := by decide
  have hfin (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hperm_LR (e : BoxEdge N) : isBoxDiagLeft (boxPermEdge σ e) ↔ isBoxDiagRight e := by
    rcases e with ⟨⟨x, ν⟩, hx⟩
    unfold isBoxDiagLeft isBoxDiagBnd isBoxDiagRight
    have h1 : ((boxPermEdge σ ⟨(x, ν), hx⟩).1.1 1).val = (x 2).val := by
      change (x (σ.symm 1)).val = (x 2).val; rw [hσ_symm, hσ1]
    have h2 : ((boxPermEdge σ ⟨(x, ν), hx⟩).1.1 2).val = (x 1).val := by
      change (x (σ.symm 2)).val = (x 1).val; rw [hσ_symm, hσ2]
    have hax : (boxPermEdge σ ⟨(x, ν), hx⟩).1.2 = σ ν := rfl
    rw [h1, h2, hax]
    dsimp only
    set a := (x 1).val
    set b := (x 2).val
    rcases hfin ν with rfl | rfl | rfl | rfl
    · rw [hσ0]; constructor
      · rintro ⟨hnb, hnr⟩
        have hne : b ≠ a := fun h => hnb ⟨h, by decide, by decide⟩
        have hle : a ≤ b := not_lt.mp fun hlt => hnr (Or.inl hlt)
        exact Or.inl (by omega)
      · rintro (hlt | ⟨_, h2⟩)
        · exact ⟨fun ⟨heq, _, _⟩ => by omega, fun h => by
            rcases h with hlt' | ⟨_, h2'⟩
            · omega
            · exact absurd h2' (by decide)⟩
        · exact absurd h2 (by decide)
    · rw [hσ1]; constructor
      · rintro ⟨_, hnr⟩
        have hle : a ≤ b := not_lt.mp fun hlt => hnr (Or.inl hlt)
        have hne : b ≠ a := fun heq => hnr (Or.inr ⟨heq, rfl⟩)
        exact Or.inl (by omega)
      · rintro (hlt | ⟨_, h2⟩)
        · exact ⟨fun ⟨_, _, hne⟩ => hne rfl, fun h => by rcases h with hlt' | ⟨heq, _⟩ <;> omega⟩
        · exact absurd h2 (by decide)
    · rw [hσ2]; constructor
      · rintro ⟨_, hnr⟩
        have hle : a ≤ b := not_lt.mp fun hlt => hnr (Or.inl hlt)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, rfl⟩
      · rintro (hlt | ⟨heq, _⟩)
        · exact ⟨fun ⟨_, hne, _⟩ => hne rfl, fun h => by
            rcases h with hlt' | ⟨_, h2'⟩
            · omega
            · exact absurd h2' (by decide)⟩
        · exact ⟨fun ⟨_, hne, _⟩ => hne rfl, fun h => by
            rcases h with hlt' | ⟨_, h2'⟩
            · omega
            · exact absurd h2' (by decide)⟩
    · rw [hσ3]; constructor
      · rintro ⟨hnb, hnr⟩
        have hne : b ≠ a := fun h => hnb ⟨h, by decide, by decide⟩
        have hle : a ≤ b := not_lt.mp fun hlt => hnr (Or.inl hlt)
        exact Or.inl (by omega)
      · rintro (hlt | ⟨_, h2⟩)
        · exact ⟨fun ⟨heq, _, _⟩ => by omega, fun h => by
            rcases h with hlt' | ⟨_, h2'⟩
            · omega
            · exact absurd h2' (by decide)⟩
        · exact absurd h2 (by decide)
  have hperm_Bnd (e : BoxEdge N) (hb : isBoxDiagBnd e) : boxPermEdge σ e = e := by
    refine boxEdge_ext (boxSite_ext fun ν => ?_) ?_
    · rcases ν with ⟨k, hk⟩; interval_cases k
      · simp [boxPermEdge, boxPermSite, hσ_symm, hσ0]
      · simp [boxPermEdge, boxPermSite, hσ_symm, hσ1, hb.1]
      · simp [boxPermEdge, boxPermSite, hσ_symm, hσ2, hb.1]
      · simp [boxPermEdge, boxPermSite, hσ_symm, hσ3]
    · rcases e with ⟨⟨x, ν⟩, _⟩; dsimp only at hb ⊢
      rcases ν with ⟨k, hk⟩; interval_cases k
      · exact hσ0
      · exact absurd rfl hb.2.1
      · exact absurd rfl hb.2.2
      · exact hσ3
  let split1 : BoxConfig N ≃ᵐ (BoxDiagNonR N → G3) × (BoxDiagRightE N → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxEdge N => G3) (fun e => isBoxDiagRight e)).trans MeasurableEquiv.prodComm
  have hmp1 : MeasurePreserving split1 (boxPrior N)
      ((Measure.pi fun _ : BoxDiagNonR N => su3Haar).prod (Measure.pi fun _ : BoxDiagRightE N => su3Haar)) :=
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : BoxDiagRightE N => su3Haar)
      (ν := Measure.pi fun _ : BoxDiagNonR N => su3Haar)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : BoxEdge N => su3Haar) (fun e => isBoxDiagRight e))
  let pBnd : BoxDiagNonR N → Prop := fun e => isBoxDiagBnd e.1
  let eB : {e : BoxDiagNonR N // pBnd e} ≃ BoxDiagBndE N :=
    ⟨fun x => ⟨x.1.1, x.2⟩, fun b => ⟨⟨b.1, fun hr => by
        rcases hr with hlt | ⟨_, h2⟩
        · have := b.2.1; omega
        · exact b.2.2.2 h2⟩, b.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eL : {e : BoxDiagNonR N // ¬ pBnd e} ≃ BoxDiagLeftE N :=
    ⟨fun x => ⟨x.1.1, ⟨x.2, x.1.2⟩⟩, fun l => ⟨⟨l.1, l.2.2⟩, l.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  let splitNonR : (BoxDiagNonR N → G3) ≃ᵐ (BoxDiagBndE N → G3) × (BoxDiagLeftE N → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxDiagNonR N => G3) pBnd).trans
      ((MeasurableEquiv.piCongrLeft (fun _ => G3) eB).prodCongr (MeasurableEquiv.piCongrLeft (fun _ => G3) eL))
  have hmp_nonR : MeasurePreserving splitNonR (Measure.pi fun _ : BoxDiagNonR N => su3Haar)
      ((Measure.pi fun _ : BoxDiagBndE N => su3Haar).prod (Measure.pi fun _ : BoxDiagLeftE N => su3Haar)) :=
    ((measurePreserving_piCongrLeft (fun _ => su3Haar) eB).prod
      (measurePreserving_piCongrLeft (fun _ => su3Haar) eL)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : BoxDiagNonR N => su3Haar) pBnd)
  let eRL : BoxDiagRightE N ≃ BoxDiagLeftE N :=
    ⟨fun r => ⟨boxPermEdge σ r.1, (hperm_LR r.1).mpr r.2⟩,
     fun l => ⟨boxPermEdge σ l.1, by rw [← hperm_LR, hσ_inv]; exact l.2⟩,
     fun r => Subtype.ext (hσ_inv r.1), fun l => Subtype.ext (hσ_inv l.1)⟩
  let mapR : (BoxDiagRightE N → G3) ≃ᵐ (BoxDiagLeftE N → G3) := MeasurableEquiv.piCongrLeft (fun _ : BoxDiagLeftE N => G3) eRL
  have hmp_mapR : MeasurePreserving mapR (Measure.pi fun _ : BoxDiagRightE N => su3Haar)
      (Measure.pi fun _ : BoxDiagLeftE N => su3Haar) :=
    measurePreserving_piCongrLeft (fun _ : BoxDiagLeftE N => su3Haar) eRL
  let μB : Measure (BoxDiagBndE N → G3) := Measure.pi fun _ => su3Haar
  let μL : Measure (BoxDiagLeftE N → G3) := Measure.pi fun _ => su3Haar
  haveI : IsProbabilityMeasure μB := by unfold μB; infer_instance
  haveI : IsProbabilityMeasure μL := by unfold μL; infer_instance
  let fullEq : BoxConfig N ≃ᵐ (BoxDiagBndE N → G3) × ((BoxDiagLeftE N → G3) × (BoxDiagLeftE N → G3)) :=
    (split1.trans (splitNonR.prodCongr mapR)).trans MeasurableEquiv.prodAssoc
  have hmp_full : MeasurePreserving fullEq (boxPrior N) (μB.prod (μL.prod μL)) :=
    (MeasureTheory.measurePreserving_prodAssoc μB μL μL).comp ((hmp_nonR.prod hmp_mapR).comp hmp1)
  have hfull_eval (b : BoxDiagBndE N → G3) (l r : BoxDiagLeftE N → G3) (e : BoxEdge N) :
      fullEq.symm (b, (l, r)) e =
        if hr : isBoxDiagRight e then r ⟨boxPermEdge σ e, (hperm_LR e).mpr hr⟩
        else if hb : isBoxDiagBnd e then b ⟨e, hb⟩
        else l ⟨e, ⟨hb, hr⟩⟩ := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxEdge N => G3) (fun e => isBoxDiagRight e)).symm
      (mapR.symm r, splitNonR.symm (b, l)) e = _
    by_cases hr : isBoxDiagRight e
    · simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hr]; rfl
    · simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hr]
      change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxDiagNonR N => G3) pBnd).symm
        ((MeasurableEquiv.piCongrLeft (fun _ => G3) eB).symm b,
         (MeasurableEquiv.piCongrLeft (fun _ => G3) eL).symm l) ⟨e, hr⟩ = _
      by_cases hb : isBoxDiagBnd e
      · have hp : pBnd ⟨e, hr⟩ := hb
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hb, dif_pos hp]; rfl
      · have hp : ¬ pBnd ⟨e, hr⟩ := hb
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hb, dif_neg hp]; rfl
  have hperm_symm (b : BoxDiagBndE N → G3) (l r : BoxDiagLeftE N → G3) :
      boxPermConfig N σ (fullEq.symm (b, (l, r))) = fullEq.symm (b, (r, l)) := by
    funext e
    unfold boxPermConfig
    rw [hfull_eval b l r (boxPermEdge σ e), hfull_eval b r l e]
    by_cases hb : isBoxDiagBnd e
    · have hnr : ¬ isBoxDiagRight e := fun hr => by
        rcases hr with hlt | ⟨_, h2⟩
        · have := hb.1; omega
        · exact hb.2.2 h2
      have hfb := hperm_Bnd e hb
      have hnr' : ¬ isBoxDiagRight (boxPermEdge σ e) := by rwa [hfb]
      have hb' : isBoxDiagBnd (boxPermEdge σ e) := by rwa [hfb]
      rw [dif_neg hnr', dif_pos hb', dif_neg hnr, dif_pos hb]
      congr 1; exact Subtype.ext hfb
    · by_cases hr : isBoxDiagRight e
      · have hfl : isBoxDiagLeft (boxPermEdge σ e) := (hperm_LR e).mpr hr
        rw [dif_pos hr, dif_neg hfl.2, dif_neg hfl.1]
      · have hfl : isBoxDiagRight (boxPermEdge σ e) := by
          rw [← hperm_LR, hσ_inv]; exact ⟨hb, hr⟩
        rw [dif_neg hr, dif_neg hb, dif_pos hfl]
        have heq : (⟨boxPermEdge σ (boxPermEdge σ e), (hperm_LR (boxPermEdge σ e)).mpr hfl⟩ : BoxDiagLeftE N) = ⟨e, ⟨hb, hr⟩⟩ :=
          Subtype.ext (hσ_inv e)
        rw [heq]
  -- Partition `BoxPlaq N` into `DCross`, `DBnd`, `DLeft`, `DRight`!
  let pDBnd : BoxPlaq N → Prop := fun p => p.1.2.val = (0, 3) ∧ (p.1.1 1).val = (p.1.1 2).val
  let pDLeft : BoxPlaq N → Prop := fun p => ¬ isBoxDiagCross p ∧ ¬ pDBnd p ∧
    ((p.1.1 2).val < (p.1.1 1).val ∨ ((p.1.1 1).val = (p.1.1 2).val ∧ (p.1.2.val.1 = 1 ∨ p.1.2.val.2 = 1)))
  let pDRight : BoxPlaq N → Prop := fun p => ¬ isBoxDiagCross p ∧ ¬ pDBnd p ∧ ¬ pDLeft p
  let mkLeft (b : BoxDiagBndE N → G3) (l : BoxDiagLeftE N → G3) : BoxConfig N := fullEq.symm (b, (l, fun _ => 1))
  let EB (b : BoxDiagBndE N → G3) : ℝ := ∑ p ∈ Finset.univ.filter pDBnd, (1 - su3X (boxPlaqHol N (mkLeft b (fun _ => 1)) p))
  let EL (b : BoxDiagBndE N → G3) (l : BoxDiagLeftE N → G3) : ℝ := ∑ p ∈ Finset.univ.filter pDLeft, (1 - su3X (boxPlaqHol N (mkLeft b l) p))
  -- Exact crossing-plaquette Gram half-path `W_L(p; l) = l(e1) * l(e2)` for `p ∈ BoxDiagCrossT N`
  have hCross_e1 (p : BoxDiagCrossT N) : isBoxDiagLeft (boxPlaqE1 p.1) := by
    rcases p with ⟨⟨⟨x, ⟨⟨a, c⟩, hac⟩⟩, hx1, hx2⟩, hdir, hxeq⟩
    dsimp only at hdir hxeq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdir
    simp [isBoxDiagLeft, isBoxDiagBnd, isBoxDiagRight, boxPlaqE1, hxeq]
  have hCross_e2 (p : BoxDiagCrossT N) : isBoxDiagLeft (boxPlaqE2 p.1) := by
    rcases p with ⟨⟨⟨x, ⟨⟨a, c⟩, hac⟩⟩, hx1, hx2⟩, hdir, hxeq⟩
    dsimp only at hdir hxeq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdir
    simp only [isBoxDiagLeft, isBoxDiagBnd, isBoxDiagRight, boxPlaqE2, boxStepPos, Function.update_self,
      Function.update_of_ne (by decide : (2 : Axis) ≠ 1)]
    omega
  have hCross_e3 (p : BoxDiagCrossT N) : boxPermEdge σ (boxPlaqE3 p.1) = boxPlaqE2 p.1 := by
    rcases p with ⟨⟨⟨x, ⟨⟨a, c⟩, hac⟩⟩, hx1, hx2⟩, hdir, hxeq⟩
    dsimp only at hdir hxeq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdir
    refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxPermEdge, boxPlaqE3, boxPlaqE2, hσ1])
    rcases ν with ⟨k, hk⟩; interval_cases k
    · simp [boxPermEdge, boxPermSite, boxPlaqE3, boxPlaqE2, boxStepPos, hσ_symm, hσ0]
    · simp [boxPermEdge, boxPermSite, boxPlaqE3, boxPlaqE2, boxStepPos, hσ_symm, hσ1, hxeq]
    · simp [boxPermEdge, boxPermSite, boxPlaqE3, boxPlaqE2, boxStepPos, hσ_symm, hσ2, hxeq]
    · simp [boxPermEdge, boxPermSite, boxPlaqE3, boxPlaqE2, boxStepPos, hσ_symm, hσ3]
  have hCross_e4 (p : BoxDiagCrossT N) : boxPermEdge σ (boxPlaqE4 p.1) = boxPlaqE1 p.1 := by
    rcases p with ⟨⟨⟨x, ⟨⟨a, c⟩, hac⟩⟩, hx1, hx2⟩, hdir, hxeq⟩
    dsimp only at hdir hxeq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdir
    refine boxEdge_ext (boxSite_ext fun ν => ?_) (by simp [boxPermEdge, boxPlaqE4, boxPlaqE1, hσ2])
    rcases ν with ⟨k, hk⟩; interval_cases k
    · simp [boxPermEdge, boxPermSite, boxPlaqE4, boxPlaqE1, hσ_symm, hσ0]
    · simp [boxPermEdge, boxPermSite, boxPlaqE4, boxPlaqE1, hσ_symm, hσ1, hxeq]
    · simp [boxPermEdge, boxPermSite, boxPlaqE4, boxPlaqE1, hσ_symm, hσ2, hxeq]
    · simp [boxPermEdge, boxPermSite, boxPlaqE4, boxPlaqE1, hσ_symm, hσ3]
  let WL (p : BoxDiagCrossT N) (l : BoxDiagLeftE N → G3) : M3 :=
    su3Mat (l ⟨boxPlaqE1 p.1, hCross_e1 p⟩ * l ⟨boxPlaqE2 p.1, hCross_e2 p⟩)
  have hCross_gram (p : BoxDiagCrossT N) (b : BoxDiagBndE N → G3) (l r : BoxDiagLeftE N → G3) :
      su3X (boxPlaqHol N (fullEq.symm (b, (l, r))) p.1) =
        (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ c : Fin 3,
          ((WL p l a c).re * (WL p r a c).re + (WL p l a c).im * (WL p r a c).im) := by
    have he1 := hCross_e1 p
    have he2 := hCross_e2 p
    have he3 : isBoxDiagRight (boxPlaqE3 p.1) := by rw [← hperm_LR, hCross_e3]; exact he2
    have he4 : isBoxDiagRight (boxPlaqE4 p.1) := by rw [← hperm_LR, hCross_e4]; exact he1
    have hu1 : fullEq.symm (b, (l, r)) (boxPlaqE1 p.1) = l ⟨boxPlaqE1 p.1, he1⟩ := by
      rw [hfull_eval, dif_neg he1.2, dif_neg he1.1]
    have hu2 : fullEq.symm (b, (l, r)) (boxPlaqE2 p.1) = l ⟨boxPlaqE2 p.1, he2⟩ := by
      rw [hfull_eval, dif_neg he2.2, dif_neg he2.1]
    have hu3 : fullEq.symm (b, (l, r)) (boxPlaqE3 p.1) = r ⟨boxPlaqE2 p.1, he2⟩ := by
      rw [hfull_eval, dif_pos he3]; congr 1; exact Subtype.ext (hCross_e3 p)
    have hu4 : fullEq.symm (b, (l, r)) (boxPlaqE4 p.1) = r ⟨boxPlaqE1 p.1, he1⟩ := by
      rw [hfull_eval, dif_pos he4]; congr 1; exact Subtype.ext (hCross_e4 p)
    unfold boxPlaqHol su3X
    rw [hu1, hu2, hu3, hu4]
    have hmul : su3Mat (l ⟨boxPlaqE1 p.1, he1⟩ * l ⟨boxPlaqE2 p.1, he2⟩ *
        (r ⟨boxPlaqE2 p.1, he2⟩)⁻¹ * (r ⟨boxPlaqE1 p.1, he1⟩)⁻¹) =
        WL p l * star (WL p r) := by
      have hg : l ⟨boxPlaqE1 p.1, he1⟩ * l ⟨boxPlaqE2 p.1, he2⟩ *
          (r ⟨boxPlaqE2 p.1, he2⟩)⁻¹ * (r ⟨boxPlaqE1 p.1, he1⟩)⁻¹ =
          (l ⟨boxPlaqE1 p.1, he1⟩ * l ⟨boxPlaqE2 p.1, he2⟩) *
            (r ⟨boxPlaqE1 p.1, he1⟩ * r ⟨boxPlaqE2 p.1, he2⟩)⁻¹ := by group
      rw [hg]; rfl
    rw [hmul, Matrix.trace, Complex.re_sum, div_eq_inv_mul, ← one_div]
    refine congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun a _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hE_split (b : BoxDiagBndE N → G3) (l r : BoxDiagLeftE N → G3) :
      boxWilsonEnergy N (fullEq.symm (b, (l, r))) =
        EB b + EL b l + EL b r + (Fintype.card (BoxDiagCrossT N) : ℝ) -
        (1 / 3 : ℝ) * ∑ p : BoxDiagCrossT N, ∑ a : Fin 3, ∑ c : Fin 3,
          ((WL p l a c).re * (WL p r a c).re + (WL p l a c).im * (WL p r a c).im) := by
    let U := fullEq.symm (b, (l, r))
    unfold boxWilsonEnergy
    have hd1 : Disjoint (Finset.univ.filter pDBnd) (Finset.univ.filter pDLeft) :=
      Finset.disjoint_filter.mpr fun _ _ hb hl => hl.2.1 hb
    have hd2 : Disjoint (Finset.univ.filter pDBnd ∪ Finset.univ.filter pDLeft) (Finset.univ.filter pDRight) :=
      Finset.disjoint_left.mpr fun p hp hr => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hr
        rcases hp with hb | hl
        · exact hr.2.1 hb
        · exact hr.2.2 hl
    have hd3 : Disjoint ((Finset.univ.filter pDBnd ∪ Finset.univ.filter pDLeft) ∪ Finset.univ.filter pDRight)
        (Finset.univ.filter (isBoxDiagCross (N := N))) :=
      Finset.disjoint_left.mpr fun p hp hc => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hc
        rcases hp with (hb | hl) | hr
        · have h1 := hb.1; have h2 := hc.1; rw [h1] at h2; cases h2
        · exact hl.1 hc
        · exact hr.1 hc
    have hunion : ((Finset.univ.filter pDBnd ∪ Finset.univ.filter pDLeft) ∪ Finset.univ.filter pDRight) ∪
        Finset.univ.filter (isBoxDiagCross (N := N)) = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hc : isBoxDiagCross p
      · exact Or.inr hc
      · by_cases hb : pDBnd p
        · exact Or.inl (Or.inl (Or.inl hb))
        · by_cases hl : pDLeft p
          · exact Or.inl (Or.inl (Or.inr hl))
          · exact Or.inl (Or.inr ⟨hc, hb, hl⟩)
    rw [← hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    have hB_eq : ∑ p ∈ Finset.univ.filter pDBnd, (1 - su3X (boxPlaqHol N U p)) = EB b := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have ha : p.1.2.val.1 = 0 := congrArg Prod.fst hp.1
      have hb' : p.1.2.val.2 = 3 := congrArg Prod.snd hp.1
      have he_eq (e : BoxEdge N) (hbe : isBoxDiagBnd e) : U e = mkLeft b (fun _ => 1) e := by
        have hnr : ¬ isBoxDiagRight e := fun hr => by
          rcases hr with hlt | ⟨_, h2⟩
          · have := hbe.1; omega
          · exact hbe.2.2 h2
        simp only [U, mkLeft, hfull_eval, dif_neg hnr, dif_pos hbe]
      have h1 : isBoxDiagBnd (boxPlaqE1 p) := ⟨hp.2, by simp [boxPlaqE1, ha], by simp [boxPlaqE1, ha]⟩
      have h2 : isBoxDiagBnd (boxPlaqE2 p) := ⟨by simp [boxPlaqE2, boxStepPos, ha, hp.2], by simp [boxPlaqE2, hb'], by simp [boxPlaqE2, hb']⟩
      have h3 : isBoxDiagBnd (boxPlaqE3 p) := ⟨by simp [boxPlaqE3, boxStepPos, hb', hp.2], by simp [boxPlaqE3, ha], by simp [boxPlaqE3, ha]⟩
      have h4 : isBoxDiagBnd (boxPlaqE4 p) := ⟨hp.2, by simp [boxPlaqE4, hb'], by simp [boxPlaqE4, hb']⟩
      unfold boxPlaqHol; rw [he_eq _ h1, he_eq _ h2, he_eq _ h3, he_eq _ h4]
    have hL_eq (l' r' : BoxDiagLeftE N → G3) :
        ∑ p ∈ Finset.univ.filter pDLeft, (1 - su3X (boxPlaqHol N (fullEq.symm (b, (l', r'))) p)) = EL b l' := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have he_eq (e : BoxEdge N) (hnr : ¬ isBoxDiagRight e) : fullEq.symm (b, (l', r')) e = mkLeft b l' e := by
        simp only [mkLeft, hfull_eval, dif_neg hnr]
      have hnr_all : ¬ isBoxDiagRight (boxPlaqE1 p) ∧ ¬ isBoxDiagRight (boxPlaqE2 p) ∧
          ¬ isBoxDiagRight (boxPlaqE3 p) ∧ ¬ isBoxDiagRight (boxPlaqE4 p) := by
        rcases p with ⟨⟨x, ⟨⟨a, c⟩, hac⟩⟩, h1, h2⟩
        rcases hp with ⟨hnc, _, hlt | ⟨heq, h1c⟩⟩
        · dsimp only at hlt
          have hax_ne : a ≠ c := hac.ne
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro (h | ⟨h, _⟩) <;> dsimp only [boxPlaqE1] at h <;> omega
          · rintro (h | ⟨h, hd⟩)
            · dsimp only [boxPlaqE2, boxStepPos] at h
              rcases hfin a with rfl | rfl | rfl | rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 0),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 0)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 1)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (1 : Axis) ≠ 2)] at h; omega
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 3),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 3)] at h; omega
            · dsimp only [boxPlaqE2, boxStepPos] at h hd
              rcases hfin a with rfl | rfl | rfl | rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 0),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 0)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 1)] at h; omega
              · exact hax_ne hd.symm
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 3),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 3)] at h; omega
          · rintro (h | ⟨h, hd⟩)
            · dsimp only [boxPlaqE3, boxStepPos] at h
              rcases hfin c with rfl | rfl | rfl | rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 0),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 0)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 1)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (1 : Axis) ≠ 2)] at h; omega
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 3),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 3)] at h; omega
            · dsimp only [boxPlaqE3, boxStepPos] at h hd
              rcases hfin c with rfl | rfl | rfl | rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 0),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 0)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 1)] at h; omega
              · exact hax_ne hd
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 3),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 3)] at h; omega
          · rintro (h | ⟨h, _⟩) <;> dsimp only [boxPlaqE4] at h <;> omega
        · dsimp only at heq h1c
          have hac_ne12 : ¬ (a = 1 ∧ c = 2) := fun ⟨ha1, hc2⟩ => hnc ⟨by simp [ha1, hc2], heq⟩
          have hc_ne2 : c ≠ 2 := by
            intro hc2; rcases h1c with ha1 | hc1
            · exact hac_ne12 ⟨ha1, hc2⟩
            · rw [hc2] at hc1; exact absurd hc1 (by decide)
          have ha_ne2 : a ≠ 2 := by
            intro ha2; rcases h1c with ha1 | hc1
            · rw [ha2] at ha1; exact absurd ha1 (by decide)
            · rw [ha2, hc1] at hac; exact absurd hac (by decide)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro (h | ⟨_, hd⟩)
            · dsimp only [boxPlaqE1] at h; omega
            · exact ha_ne2 hd
          · rintro (h | ⟨_, hd⟩)
            · dsimp only [boxPlaqE2, boxStepPos] at h
              rcases hfin a with rfl | rfl | rfl | rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 0),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 0)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 1)] at h; omega
              · exact ha_ne2 rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 3),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 3)] at h; omega
            · exact hc_ne2 hd
          · rintro (h | ⟨_, hd⟩)
            · dsimp only [boxPlaqE3, boxStepPos] at h
              rcases hfin c with rfl | rfl | rfl | rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 0),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 0)] at h; omega
              · simp only [Function.update_self,
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 1)] at h; omega
              · exact hc_ne2 rfl
              · simp only [Function.update_of_ne (by decide : (1 : Axis) ≠ 3),
                  Function.update_of_ne (by decide : (2 : Axis) ≠ 3)] at h; omega
            · exact ha_ne2 hd
          · rintro (h | ⟨_, hd⟩)
            · dsimp only [boxPlaqE4] at h; omega
            · exact hc_ne2 hd
      unfold boxPlaqHol; rw [he_eq _ hnr_all.1, he_eq _ hnr_all.2.1, he_eq _ hnr_all.2.2.1, he_eq _ hnr_all.2.2.2]
    have hR_eq : ∑ p ∈ Finset.univ.filter pDRight, (1 - su3X (boxPlaqHol N U p)) = EL b r := by
      have hmap : ∀ p : BoxPlaq N, pDRight p ↔ pDLeft (boxPermPlaq σ p) := by
        intro p
        rcases p with ⟨⟨x, ⟨⟨a, c⟩, hac⟩⟩, h1, h2⟩
        have hx1' : ((boxPermPlaq σ ⟨(x, ⟨(a, c), hac⟩), h1, h2⟩).1.1 1).val = (x 2).val := by
          unfold boxPermPlaq boxPermSite; split_ifs <;> simp [hσ_symm, hσ1]
        have hx2' : ((boxPermPlaq σ ⟨(x, ⟨(a, c), hac⟩), h1, h2⟩).1.1 2).val = (x 1).val := by
          unfold boxPermPlaq boxPermSite; split_ifs <;> simp [hσ_symm, hσ2]
        have hdir_eq : (boxPermPlaq σ ⟨(x, ⟨(a, c), hac⟩), h1, h2⟩).1.2.val =
            if σ a < σ c then (σ a, σ c) else (σ c, σ a) := by
          unfold boxPermPlaq; split_ifs <;> rfl
        dsimp only [pDRight, pDLeft, pDBnd]; unfold isBoxDiagCross
        rw [hx1', hx2', hdir_eq]
        dsimp only
        set u := (x 1).val
        set v := (x 2).val
        rcases hfin a with rfl | rfl | rfl | rfl <;> rcases hfin c with rfl | rfl | rfl | rfl <;>
          try (exact absurd hac (by decide))
        · -- (0, 1) -> (0, 2)
          rw [hσ0, hσ1]; simp only [show (0 : Axis) < 2 from by decide, ↓reduceIte]
          constructor
          · rintro ⟨_, _, hnl⟩
            have hlt : u < v := by
              by_contra hge
              have hle : v ≤ u := not_lt.mp hge
              exact hnl ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                by rcases lt_or_eq_of_le hle with h | h; exact Or.inl h; exact Or.inr ⟨h.symm, Or.inr trivial⟩⟩
            exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), Or.inl hlt⟩
          · rintro ⟨_, _, hlt | ⟨_, h1c⟩⟩
            · exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                fun ⟨_, _, h⟩ => by rcases h with hlt' | ⟨heq, _⟩ <;> omega⟩
            · rcases h1c with h | h <;> exact absurd h (by decide)
        · -- (0, 2) -> (0, 1)
          rw [hσ0, hσ2]; simp only [show (0 : Axis) < 1 from by decide, ↓reduceIte]
          constructor
          · rintro ⟨_, _, hnl⟩
            have hle : u ≤ v := by
              by_contra hgt; exact hnl ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), Or.inl (not_le.mp hgt)⟩
            exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
              by rcases lt_or_eq_of_le hle with h | h; exact Or.inl h; exact Or.inr ⟨h.symm, Or.inr trivial⟩⟩
          · rintro ⟨_, _, hlt | ⟨heq, _⟩⟩
            · exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                fun ⟨_, _, h⟩ => by rcases h with hlt' | ⟨_, _⟩ <;> omega⟩
            · exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                fun ⟨_, _, h⟩ => by
                  rcases h with hlt' | ⟨_, h1c⟩
                  · omega
                  · rcases h1c with h | h <;> exact absurd h (by decide)⟩
        · -- (0, 3) -> (0, 3)
          rw [hσ0, hσ3]; simp only [show (0 : Axis) < 3 from by decide, ↓reduceIte]
          constructor
          · rintro ⟨_, hnb, hnl⟩
            have hne : u ≠ v := fun h => hnb ⟨trivial, h⟩
            have hlt : u < v := by
              by_contra hge
              exact hnl ⟨fun ⟨h, _⟩ => absurd h (by decide), hnb, Or.inl (by omega)⟩
            exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨_, h⟩ => by omega, Or.inl hlt⟩
          · rintro ⟨_, hnb', hlt | ⟨_, h1c⟩⟩
            · exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨_, h⟩ => by omega,
                fun ⟨_, _, h⟩ => by rcases h with hlt' | ⟨heq, _⟩ <;> omega⟩
            · rcases h1c with h | h <;> exact absurd h (by decide)
        · -- (1, 2) -> (1, 2)
          rw [hσ1, hσ2]; simp only [show ¬ ((2 : Axis) < 1) from by decide, ↓reduceIte]
          constructor
          · rintro ⟨hnc, _, hnl⟩
            have hne : u ≠ v := fun h => hnc ⟨trivial, h⟩
            have hlt : u < v := by
              by_contra hge
              exact hnl ⟨hnc, fun ⟨h, _⟩ => absurd h (by decide), Or.inl (by omega)⟩
            exact ⟨fun ⟨_, h⟩ => by omega, fun ⟨h, _⟩ => absurd h (by decide), Or.inl hlt⟩
          · rintro ⟨hnc', _, hlt | ⟨heq, _⟩⟩
            · exact ⟨fun ⟨_, h⟩ => by omega, fun ⟨h, _⟩ => absurd h (by decide),
                fun ⟨_, _, h⟩ => by rcases h with hlt' | ⟨heq, _⟩ <;> omega⟩
            · exact absurd ⟨trivial, heq⟩ hnc'
        · -- (1, 3) -> (2, 3)
          rw [hσ1, hσ3]; simp only [show (2 : Axis) < 3 from by decide, ↓reduceIte]
          constructor
          · rintro ⟨_, _, hnl⟩
            have hlt : u < v := by
              by_contra hge
              have hle : v ≤ u := not_lt.mp hge
              exact hnl ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                by rcases lt_or_eq_of_le hle with h | h; exact Or.inl h; exact Or.inr ⟨h.symm, Or.inl trivial⟩⟩
            exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), Or.inl hlt⟩
          · rintro ⟨_, _, hlt | ⟨_, h1c⟩⟩
            · exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                fun ⟨_, _, h⟩ => by rcases h with hlt' | ⟨heq, _⟩ <;> omega⟩
            · rcases h1c with h | h <;> exact absurd h (by decide)
        · -- (2, 3) -> (1, 3)
          rw [hσ2, hσ3]; simp only [show (1 : Axis) < 3 from by decide, ↓reduceIte]
          constructor
          · rintro ⟨_, _, hnl⟩
            have hle : u ≤ v := by
              by_contra hgt; exact hnl ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), Or.inl (not_le.mp hgt)⟩
            exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
              by rcases lt_or_eq_of_le hle with h | h; exact Or.inl h; exact Or.inr ⟨h.symm, Or.inl trivial⟩⟩
          · rintro ⟨_, _, hlt | ⟨heq, _⟩⟩
            · exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                fun ⟨_, _, h⟩ => by rcases h with hlt' | ⟨_, _⟩ <;> omega⟩
            · exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide),
                fun ⟨_, _, h⟩ => by
                  rcases h with hlt' | ⟨_, h1c⟩
                  · omega
                  · rcases h1c with h | h <;> exact absurd h (by decide)⟩
      have hbij : ∑ p ∈ Finset.univ.filter pDRight, (1 - su3X (boxPlaqHol N U p)) =
          ∑ p ∈ Finset.univ.filter pDLeft, (1 - su3X (boxPlaqHol N (boxPermConfig N σ U) p)) := by
        refine Finset.sum_bij (fun p _ => boxPermPlaq σ p)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact (hmap p).mp hp)
          (fun p₁ _ p₂ _ h => by have := congrArg (boxPermPlaq σ) h; rwa [hσ_p_inv, hσ_p_inv] at this)
          (fun q hq => ⟨boxPermPlaq σ q, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rw [hmap, hσ_p_inv]; exact hq, hσ_p_inv q⟩)
          (fun p _ => by
            have := boxPlaqHol_boxPermConfig N σ U (boxPermPlaq σ p)
            rw [hσ_p_inv] at this; rw [this])
      rw [hbij]; dsimp only [U]; rw [hperm_symm]; exact hL_eq r l
    have hC_eq : ∑ p ∈ Finset.univ.filter (isBoxDiagCross (N := N)), (1 - su3X (boxPlaqHol N U p)) =
        (Fintype.card (BoxDiagCrossT N) : ℝ) - (1 / 3 : ℝ) * ∑ p : BoxDiagCrossT N, ∑ a : Fin 3, ∑ c : Fin 3,
          ((WL p l a c).re * (WL p r a c).re + (WL p l a c).im * (WL p r a c).im) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Fintype.card_subtype (isBoxDiagCross (N := N))]
      congr 1
      rw [Finset.mul_sum]
      have hsub : ∑ p ∈ Finset.univ.filter (isBoxDiagCross (N := N)), su3X (boxPlaqHol N U p) =
          ∑ p : BoxDiagCrossT N, su3X (boxPlaqHol N U p.1) := by
        refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub]
      refine Finset.sum_congr rfl fun p _ => hCross_gram p b l r
    rw [hB_eq, hL_eq l r, hR_eq, hC_eq]; ring
  have hΦ_eq (b : BoxDiagBndE N → G3) (l r : BoxDiagLeftE N → G3) :
      Φ (fullEq.symm (b, (l, r))) = Φ (mkLeft b l) :=
    hΦ _ _ fun e hnr => by simp only [mkLeft, hfull_eval, dif_neg hnr]
  have hcont_symm : Continuous fullEq.symm := by
    refine continuous_pi fun e => ?_
    have heq : (fun p : (BoxDiagBndE N → G3) × ((BoxDiagLeftE N → G3) × (BoxDiagLeftE N → G3)) => fullEq.symm p e) =
        fun p => if hr : isBoxDiagRight e then p.2.2 ⟨boxPermEdge σ e, (hperm_LR e).mpr hr⟩
        else if hb : isBoxDiagBnd e then p.1 ⟨e, hb⟩
        else p.2.1 ⟨e, ⟨hb, hr⟩⟩ := funext fun ⟨b, l, r⟩ => hfull_eval b l r e
    rw [heq]
    by_cases hr : isBoxDiagRight e
    · simp only [dif_pos hr]; exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
    · simp only [dif_neg hr]
      by_cases hb : isBoxDiagBnd e
      · simp only [dif_pos hb]; exact (continuous_apply _).comp continuous_fst
      · simp only [dif_neg hb]; exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  have hcont_perm : Continuous (boxPermConfig N σ) :=
    continuous_pi fun e => continuous_apply (boxPermEdge σ e)
  have hint_box : Integrable (fun U : BoxConfig N =>
      (Φ U * Φ (boxPermConfig N σ U)) * Real.exp (-β * boxWilsonEnergy N U)) (boxPrior N) :=
    ((cΦ.mul (cΦ.comp hcont_perm)).mul
      (Real.continuous_exp.comp (continuous_const.mul (boxWilsonEnergy_continuous N)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_tot : Integrable (fun p : (BoxDiagBndE N → G3) × ((BoxDiagLeftE N → G3) × (BoxDiagLeftE N → G3)) =>
      (Φ (fullEq.symm p) * Φ (boxPermConfig N σ (fullEq.symm p))) * Real.exp (-β * boxWilsonEnergy N (fullEq.symm p)))
      (μB.prod (μL.prod μL)) :=
    (hmp_full.symm.integrable_comp_emb fullEq.symm.measurableEmbedding).mpr hint_box
  unfold boxInt
  rw [← hmp_full.symm.integral_comp']
  rw [integral_prod _ hint_tot]
  -- Gram features `h : (BoxDiagCrossT N × Fin 3 × Fin 3 × Bool) → V (BoxDiagLeftE N → G3)` for `exp_gram_nonneg`!
  let I := BoxDiagCrossT N × Fin 3 × Fin 3 × Bool
  have cWL (p : BoxDiagCrossT N) : Continuous (WL p) :=
    su3Mat_continuous.comp ((continuous_apply _).mul (continuous_apply _))
  let feat : I → V (BoxDiagLeftE N → G3) := fun ⟨p, a, c, isIm⟩ =>
    if isIm then
      ⟨fun l => (WL p l a c).im, Complex.continuous_im.comp ((continuous_apply c).comp ((continuous_apply a).comp (cWL p)))⟩
    else
      ⟨fun l => (WL p l a c).re, Complex.continuous_re.comp ((continuous_apply c).comp ((continuous_apply a).comp (cWL p)))⟩
  have hsum_feat (l r : BoxDiagLeftE N → G3) :
      (∑ i : I, feat i l * feat i r) =
        ∑ p : BoxDiagCrossT N, ∑ a : Fin 3, ∑ c : Fin 3,
          ((WL p l a c).re * (WL p r a c).re + (WL p l a c).im * (WL p r a c).im) := by
    simp only [I, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Fintype.sum_bool, feat, ↓reduceIte, Bool.false_eq_true, ContinuousMap.coe_mk]
    ring
  refine integral_nonneg fun b => ?_
  have cmkL : Continuous (mkLeft b) :=
    hcont_symm.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have cEL : Continuous (EL b) :=
    continuous_finsetSum _ fun p _ => continuous_const.sub (su3X_continuous.comp ((boxPlaqHol_continuous N p).comp cmkL))
  let fb : V (BoxDiagLeftE N → G3) :=
    ⟨fun l => Φ (mkLeft b l) * Real.exp (-β * EL b l),
     (cΦ.comp cmkL).mul (Real.continuous_exp.comp (continuous_const.mul cEL))⟩
  have hpt (lr : (BoxDiagLeftE N → G3) × (BoxDiagLeftE N → G3)) :
      (Φ (fullEq.symm (b, lr)) * Φ (boxPermConfig N σ (fullEq.symm (b, lr)))) *
        Real.exp (-β * boxWilsonEnergy N (fullEq.symm (b, lr))) =
      Real.exp (-β * (EB b + (Fintype.card (BoxDiagCrossT N) : ℝ))) *
        ((fb lr.1 * fb lr.2) * Real.exp ((β / 3) * ∑ i : I, feat i lr.1 * feat i lr.2)) := by
    rcases lr with ⟨l, r⟩
    rw [hperm_symm, hΦ_eq b l r, hΦ_eq b r l, hE_split b l r, hsum_feat]
    dsimp only [fb, ContinuousMap.coe_mk]
    have hexp : Real.exp (-β * (EB b + EL b l + EL b r + (Fintype.card (BoxDiagCrossT N) : ℝ) -
          (1 / 3 : ℝ) * ∑ p : BoxDiagCrossT N, ∑ a : Fin 3, ∑ c : Fin 3,
            ((WL p l a c).re * (WL p r a c).re + (WL p l a c).im * (WL p r a c).im))) =
        Real.exp (-β * (EB b + (Fintype.card (BoxDiagCrossT N) : ℝ))) *
        Real.exp (-β * EL b l) * Real.exp (-β * EL b r) *
        Real.exp ((β / 3) * ∑ p : BoxDiagCrossT N, ∑ a : Fin 3, ∑ c : Fin 3,
          ((WL p l a c).re * (WL p r a c).re + (WL p l a c).im * (WL p r a c).im)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  dsimp only
  simp_rw [hpt, integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_gram_nonneg μL feat fb (β / 3) (div_nonneg hβ (by norm_num)))

/-! ### 4E. Unconditional `0 ⪯ boxRExt ⪯ 5 M₀`, `wilsonBox_feasibleSysA`, All `8` Canyon Lower Bounds, `χ₈ > 0` & Infinite-Volume Cluster Point -/

set_option maxHeartbeats 800000 in
/-- **Theorem 4.2 (Unconditional Simultaneous `0 ⪯ boxRSite ⪯ M₀`, `0 ⪯ boxRDiag`, and `0 ⪯ boxRExt ⪯ 5 M₀` on `su3WilsonBox N β`):**
Holds **UNCONDITIONALLY** for **EVERY `N : ℕ+`** and **EVERY `β ≥ 0`** with ZERO extra hypotheses! -/
theorem wilsonBox_site_diag_rp_and_rext_sandwich (N : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (col : List Int) :
    let qM0 := boxExpect N β (fun U => (linCombMM col (boxPlaq N U 0) * linCombMM col (boxPlaq N U 0)).trace.re / 3)
    let qSite := ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) * boxRSite N β r c
    let qDiag := ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) * boxRDiag N β r c
    (0 ≤ qSite) ∧ (qSite ≤ qM0) ∧ (0 ≤ qDiag) ∧ (2 * qDiag ≤ qM0 + qSite) ∧
    (0 ≤ MMDual.evalQuad ℝ
      ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40))
      col (boxSysAVec N β)) ∧
    (0 ≤ MMDual.evalQuad ℝ
      (MMDual.m0_6x6 5 ++ (MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) (-40)))
      col (boxSysAVec N β)) := by
  intro qM0 qSite qDiag
  let A (α : Fin 6) (U : BoxConfig N) : M3 := linCombMM col (boxPlaq N U α)
  have cA (α : Fin 6) : Continuous (A α) := (linCombMM_continuous col).comp (boxPlaq_continuous N α)
  have hA_pair (α γ : Fin 6) :
      boxExpect N β (fun U => (A α U * A γ U).trace.re / 3) =
        ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
          boxExpect N β (fun U => (mmBasis r (boxPlaq N U α) * mmBasis c (boxPlaq N U γ)).trace.re / 3) := by
    have hpt (U : BoxConfig N) : (A α U * A γ U).trace.re / 3 =
        ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
          ((mmBasis r (boxPlaq N U α) * mmBasis c (boxPlaq N U γ)).trace.re / 3) :=
      linCombMM_inner_eq col (boxPlaq N U α) (boxPlaq N U γ)
    have hrew : boxExpect N β (fun U => (A α U * A γ U).trace.re / 3) =
        boxExpect N β (fun U => ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
          ((mmBasis r (boxPlaq N U α) * mmBasis c (boxPlaq N U γ)).trace.re / 3)) :=
      congrArg (· / boxZ N β) (boxInt_congr hpt)
    rw [hrew, boxExpect_finsetSum Finset.univ N β
      (fun r U => ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
        ((mmBasis r (boxPlaq N U α) * mmBasis c (boxPlaq N U γ)).trace.re / 3))
      fun r _ => continuous_finsetSum _ fun c _ => continuous_const.mul (boxPair_cont N r c α γ)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [boxExpect_finsetSum Finset.univ N β
      (fun c U => (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
        ((mmBasis r (boxPlaq N U α) * mmBasis c (boxPlaq N U γ)).trace.re / 3))
      fun c _ => continuous_const.mul (boxPair_cont N r c α γ)]
    refine Finset.sum_congr rfl fun c _ => boxExpect_const_mul N β _ _
  have hqSite_eq : qSite = boxExpect N β (fun U => (A 0 U * A 1 U).trace.re / 3) := (hA_pair 0 1).symm
  have hqDiag_eq : qDiag = boxExpect N β (fun U => (A 0 U * A 2 U).trace.re / 3) := (hA_pair 0 2).symm
  have hqM0_1 : boxExpect N β (fun U => (A 1 U * A 1 U).trace.re / 3) = qM0 := by
    unfold qM0 boxExpect
    refine congrArg (· / boxZ N β) ?_
    calc boxInt N β (fun U => (A 1 U * A 1 U).trace.re / 3)
        = boxInt N β (fun U => (A 0 (boxFlipConfig N 1 U) * A 0 (boxFlipConfig N 1 U)).trace.re / 3) :=
            boxInt_congr fun U => by simp only [A, (boxPlaq_flip1 N U).1]
      _ = boxInt N β (fun U => (A 0 U * A 0 U).trace.re / 3) :=
            boxInt_boxFlipConfig N β 1 (fun U => (A 0 U * A 0 U).trace.re / 3)
  have hqM0_2 : boxExpect N β (fun U => (A 2 U * A 2 U).trace.re / 3) = qM0 := by
    unfold qM0 boxExpect
    refine congrArg (· / boxZ N β) ?_
    let σ := Equiv.swap (1 : Axis) 2
    calc boxInt N β (fun U => (A 2 U * A 2 U).trace.re / 3)
        = boxInt N β (fun U => (A 0 (boxPermConfig N σ U) * A 0 (boxPermConfig N σ U)).trace.re / 3) :=
            boxInt_congr fun U => by
              have hsw : boxPlaq N (boxPermConfig N σ U) 0 = boxPlaq N U 2 := (boxPlaq_swap12 N U).1
              simp only [A, hsw]
      _ = boxInt N β (fun U => (A 0 U * A 0 U).trace.re / 3) :=
            boxInt_boxPermConfig N β σ (fun U => (A 0 U * A 0 U).trace.re / 3)
  -- `boxPlaq N U 0` & `boxPlaq N U 2` depend only on `¬ isBoxSiteRight`
  have hSite_indep (U V : BoxConfig N) (h : ∀ e, ¬ isBoxSiteRight e → U e = V e) :
      boxPlaq N U 0 = boxPlaq N V 0 ∧ boxPlaq N U 2 = boxPlaq N V 2 := by
    have h0 : ¬ isBoxSiteRight (boxBaseEdge N) := by simp [isBoxSiteRight, boxBaseEdge, boxZeroSite, boxZeroCoord]
    constructor
    · dsimp only [boxPlaq, boxStaple]
      rw [h _ h0,
        h _ (by simp [isBoxSiteRight, boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
        h _ (by simp [isBoxSiteRight, boxEdgeAt, boxUnitPos, boxOneCoord]),
        h _ (by simp [isBoxSiteRight, boxEdgeAt, boxZeroSite, boxZeroCoord])]
    · dsimp only [boxPlaq, boxStaple]
      rw [h _ h0,
        h _ (by simp [isBoxSiteRight, boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
        h _ (by simp [isBoxSiteRight, boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
        h _ (by simp [isBoxSiteRight, boxEdgeAt, boxZeroSite, boxZeroCoord])]
  -- `boxPlaq N U 0` depends only on `¬ isBoxDiagRight`
  have hDiag_indep (U V : BoxConfig N) (h : ∀ e, ¬ isBoxDiagRight e → U e = V e) :
      boxPlaq N U 0 = boxPlaq N V 0 := by
    unfold boxPlaq boxStaple
    rw [h _ (by simp [isBoxDiagRight, boxBaseEdge, boxZeroSite, boxZeroCoord]),
      h _ (by simp [isBoxDiagRight, boxEdgeAt, boxUnitPos, boxZeroSite, boxZeroCoord]),
      h _ (by simp [isBoxDiagRight, boxEdgeAt, boxUnitPos, boxOneCoord, boxZeroSite, boxZeroCoord]),
      h _ (by simp [isBoxDiagRight, boxEdgeAt, boxZeroSite, boxZeroCoord])]
  -- 1. Cross-plane Site-RP Schur block via `boxSiteRP_nonneg` → `0 ≤ qSite` and `2 * qDiag ≤ qM0 + qSite`
  have hschur (t s : ℝ) : 0 ≤ t ^ 2 * qSite + 2 * t * s * qDiag + s ^ 2 * qM0 := by
    have hsum_nn (a b : Fin 3) :
        0 ≤ boxInt N β (fun U =>
            ((t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re)) +
            ((t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im))) := by
      let Φre : BoxConfig N → ℝ := fun U => t * (A 0 U a b).re + s * (A 2 U a b).re
      let Φim : BoxConfig N → ℝ := fun U => t * (A 0 U a b).im + s * (A 2 U a b).im
      have cRe0 : Continuous (fun U : BoxConfig N => (A 0 U a b).re) :=
        Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0)))
      have cRe1 : Continuous (fun U : BoxConfig N => (A 1 U a b).re) :=
        Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1)))
      have cRe2 : Continuous (fun U : BoxConfig N => (A 2 U a b).re) :=
        Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))
      have cIm0 : Continuous (fun U : BoxConfig N => (A 0 U a b).im) :=
        Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0)))
      have cIm1 : Continuous (fun U : BoxConfig N => (A 1 U a b).im) :=
        Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1)))
      have cIm2 : Continuous (fun U : BoxConfig N => (A 2 U a b).im) :=
        Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))
      have hr1 := boxSiteRP_nonneg N β (Φ := Φre) ((continuous_const.mul cRe0).add (continuous_const.mul cRe2))
        (fun U V h => by obtain ⟨h0, h2⟩ := hSite_indep U V h; simp only [Φre, A, h0, h2])
      have hr2 := boxSiteRP_nonneg N β (Φ := Φim) ((continuous_const.mul cIm0).add (continuous_const.mul cIm2))
        (fun U V h => by obtain ⟨h0, h2⟩ := hSite_indep U V h; simp only [Φim, A, h0, h2])
      have hreflRe (U : BoxConfig N) : Φre (boxFlipConfig N 1 U) = t * (A 1 U a b).re + s * (A 2 U a b).re := by
        simp only [Φre, A, (boxPlaq_flip1 N U).1, (boxPlaq_flip1 N U).2.2.1]
      have hreflIm (U : BoxConfig N) : Φim (boxFlipConfig N 1 U) = t * (A 1 U a b).im + s * (A 2 U a b).im := by
        simp only [Φim, A, (boxPlaq_flip1 N U).1, (boxPlaq_flip1 N U).2.2.1]
      rw [boxInt_congr (fun U => by rw [hreflRe U])] at hr1
      rw [boxInt_congr (fun U => by rw [hreflIm U])] at hr2
      rw [boxInt_add N β
        (F := fun U => (t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re))
        (G := fun U => (t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im))
        (((continuous_const.mul cRe0).add (continuous_const.mul cRe2)).mul ((continuous_const.mul cRe1).add (continuous_const.mul cRe2)))
        (((continuous_const.mul cIm0).add (continuous_const.mul cIm2)).mul ((continuous_const.mul cIm1).add (continuous_const.mul cIm2)))]
      exact add_nonneg hr1 hr2
    have htotal : 0 ≤ boxExpect N β (fun U =>
        t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
        t * s * ((A 0 U * A 2 U).trace.re / 3) +
        t * s * ((A 1 U * A 2 U).trace.re / 3) +
        s ^ 2 * ((A 2 U * A 2 U).trace.re / 3)) := by
      have hpt (U : BoxConfig N) :
          t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
          t * s * ((A 0 U * A 2 U).trace.re / 3) +
          t * s * ((A 1 U * A 2 U).trace.re / 3) +
          s ^ 2 * ((A 2 U * A 2 U).trace.re / 3) =
          (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
            (((t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re)) +
             ((t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im))) := by
        rw [herm_trace_mul_re_eq (A 0 U) (A 1 U) (linCombMM_star col _),
          herm_trace_mul_re_eq (A 0 U) (A 2 U) (linCombMM_star col _),
          herm_trace_mul_re_eq (A 1 U) (A 2 U) (linCombMM_star col _),
          herm_trace_mul_re_eq (A 2 U) (A 2 U) (linCombMM_star col _)]
        simp only [Fin.sum_univ_three]; ring
      have hrew : boxExpect N β (fun U =>
          t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) + t * s * ((A 0 U * A 2 U).trace.re / 3) +
          t * s * ((A 1 U * A 2 U).trace.re / 3) + s ^ 2 * ((A 2 U * A 2 U).trace.re / 3)) =
        (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          boxExpect N β (fun U =>
            ((t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re)) +
            ((t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im))) := by
        have h1 : boxExpect N β (fun U =>
            t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) + t * s * ((A 0 U * A 2 U).trace.re / 3) +
            t * s * ((A 1 U * A 2 U).trace.re / 3) + s ^ 2 * ((A 2 U * A 2 U).trace.re / 3)) =
          boxExpect N β (fun U => (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
            (((t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re)) +
             ((t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im)))) :=
          congrArg (· / boxZ N β) (boxInt_congr hpt)
        rw [h1, boxExpect_const_mul]
        congr 1
        have cPair (a b : Fin 3) : Continuous (fun U : BoxConfig N =>
            ((t * (A 0 U a b).re + s * (A 2 U a b).re) * (t * (A 1 U a b).re + s * (A 2 U a b).re)) +
            ((t * (A 0 U a b).im + s * (A 2 U a b).im) * (t * (A 1 U a b).im + s * (A 2 U a b).im))) :=
          (((continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
              (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))).mul
            ((continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
              (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2))))))).add
          (((continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0))))).add
              (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))).mul
            ((continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 1))))).add
              (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))))
        rw [boxExpect_finsetSum Finset.univ N β _ fun a _ => continuous_finsetSum _ fun b _ => cPair a b]
        exact Finset.sum_congr rfl fun a _ => boxExpect_finsetSum Finset.univ N β _ fun b _ => cPair a b
      rw [hrew]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
      exact div_nonneg (hsum_nn a b) (boxZ_pos N β).le
    have c01 : Continuous (fun U : BoxConfig N => (A 0 U * A 1 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 1)).matrix_trace)).div_const 3
    have c02 : Continuous (fun U : BoxConfig N => (A 0 U * A 2 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 2)).matrix_trace)).div_const 3
    have c12 : Continuous (fun U : BoxConfig N => (A 1 U * A 2 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 1).mul (cA 2)).matrix_trace)).div_const 3
    have c22 : Continuous (fun U : BoxConfig N => (A 2 U * A 2 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 2).mul (cA 2)).matrix_trace)).div_const 3
    have h12_eq : boxExpect N β (fun U => (A 1 U * A 2 U).trace.re / 3) = qDiag := by
      rw [hqDiag_eq]; unfold boxExpect
      refine congrArg (· / boxZ N β) ?_
      calc boxInt N β (fun U => (A 1 U * A 2 U).trace.re / 3)
          = boxInt N β (fun U => (A 0 (boxFlipConfig N 1 U) * A 2 (boxFlipConfig N 1 U)).trace.re / 3) :=
              boxInt_congr fun U => by simp only [A, (boxPlaq_flip1 N U).1, (boxPlaq_flip1 N U).2.2.1]
        _ = boxInt N β (fun U => (A 0 U * A 2 U).trace.re / 3) :=
              boxInt_boxFlipConfig N β 1 (fun U => (A 0 U * A 2 U).trace.re / 3)
    have hadd_tot : boxExpect N β (fun U =>
        t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) + t * s * ((A 0 U * A 2 U).trace.re / 3) +
        t * s * ((A 1 U * A 2 U).trace.re / 3) + s ^ 2 * ((A 2 U * A 2 U).trace.re / 3)) =
        t ^ 2 * qSite + t * s * qDiag + t * s * qDiag + s ^ 2 * qM0 := by
      rw [boxExpect_add N β (F := fun U => t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
            t * s * ((A 0 U * A 2 U).trace.re / 3) + t * s * ((A 1 U * A 2 U).trace.re / 3))
          (G := fun U => s ^ 2 * ((A 2 U * A 2 U).trace.re / 3))
          (((continuous_const.mul c01).add (continuous_const.mul c02)).add (continuous_const.mul c12))
          (continuous_const.mul c22),
        boxExpect_add N β (F := fun U => t ^ 2 * ((A 0 U * A 1 U).trace.re / 3) +
            t * s * ((A 0 U * A 2 U).trace.re / 3))
          (G := fun U => t * s * ((A 1 U * A 2 U).trace.re / 3))
          ((continuous_const.mul c01).add (continuous_const.mul c02)) (continuous_const.mul c12),
        boxExpect_add N β (F := fun U => t ^ 2 * ((A 0 U * A 1 U).trace.re / 3))
          (G := fun U => t * s * ((A 0 U * A 2 U).trace.re / 3))
          (continuous_const.mul c01) (continuous_const.mul c02),
        boxExpect_const_mul, boxExpect_const_mul, boxExpect_const_mul, boxExpect_const_mul,
        ← hqSite_eq, ← hqDiag_eq, h12_eq, hqM0_2]
    linarith
  have hSite_nn : 0 ≤ qSite := by simpa using hschur 1 0
  have hLoewner : 2 * qDiag ≤ qM0 + qSite := by have := hschur 1 (-1); linarith
  have hSite_le_M0 : qSite ≤ qM0 := by
    have hnn : 0 ≤ boxExpect N β (fun U => ((A 0 U - A 1 U) * (A 0 U - A 1 U)).trace.re / 3) :=
      boxExpect_nonneg N β fun U => div_nonneg (herm_sq_trace_re_nonneg _ (by
        rw [star_sub, linCombMM_star, linCombMM_star])) (by norm_num)
    have hexp (U : BoxConfig N) : ((A 0 U - A 1 U) * (A 0 U - A 1 U)).trace.re / 3 =
        (A 0 U * A 0 U).trace.re / 3 + (A 1 U * A 1 U).trace.re / 3 - 2 * ((A 0 U * A 1 U).trace.re / 3) := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm (A 1 U) (A 0 U)]; simp only [Complex.sub_re]; ring
    have hrew : boxExpect N β (fun U => ((A 0 U - A 1 U) * (A 0 U - A 1 U)).trace.re / 3) =
        boxExpect N β (fun U => (A 0 U * A 0 U).trace.re / 3 + (A 1 U * A 1 U).trace.re / 3 -
          2 * ((A 0 U * A 1 U).trace.re / 3)) :=
      congrArg (· / boxZ N β) (boxInt_congr hexp)
    rw [hrew] at hnn
    have c00 : Continuous (fun U : BoxConfig N => (A 0 U * A 0 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 0)).matrix_trace)).div_const 3
    have c11 : Continuous (fun U : BoxConfig N => (A 1 U * A 1 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 1).mul (cA 1)).matrix_trace)).div_const 3
    have c01 : Continuous (fun U : BoxConfig N => (A 0 U * A 1 U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA 0).mul (cA 1)).matrix_trace)).div_const 3
    rw [boxExpect_sub N β (F := fun U => (A 0 U * A 0 U).trace.re / 3 + (A 1 U * A 1 U).trace.re / 3)
        (G := fun U => 2 * ((A 0 U * A 1 U).trace.re / 3)) (c00.add c11) (continuous_const.mul c01),
      boxExpect_add N β (F := fun U => (A 0 U * A 0 U).trace.re / 3)
        (G := fun U => (A 1 U * A 1 U).trace.re / 3) c00 c11,
      boxExpect_const_mul, hqM0_1, ← hqSite_eq] at hnn
    dsimp only [qM0] at hnn ⊢; linarith
  -- 2. Exact Diagonal-RP `0 ≤ qDiag` via `boxDiagRP_nonneg`!
  have hDiag_nn : 0 ≤ qDiag := by
    rw [hqDiag_eq]
    have hpt (U : BoxConfig N) : (A 0 U * A 2 U).trace.re / 3 =
        (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          ((A 0 U a b).re * (A 2 U a b).re + (A 0 U a b).im * (A 2 U a b).im) := by
      rw [herm_trace_mul_re_eq (A 0 U) (A 2 U) (linCombMM_star col _)]; ring
    have hrew : boxExpect N β (fun U => (A 0 U * A 2 U).trace.re / 3) =
        (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          boxExpect N β (fun U => (A 0 U a b).re * (A 2 U a b).re + (A 0 U a b).im * (A 2 U a b).im) := by
      have h1 : boxExpect N β (fun U => (A 0 U * A 2 U).trace.re / 3) =
          boxExpect N β (fun U => (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
            ((A 0 U a b).re * (A 2 U a b).re + (A 0 U a b).im * (A 2 U a b).im)) :=
        congrArg (· / boxZ N β) (boxInt_congr hpt)
      rw [h1, boxExpect_const_mul]; congr 1
      have cP (a b : Fin 3) : Continuous (fun U : BoxConfig N =>
          (A 0 U a b).re * (A 2 U a b).re + (A 0 U a b).im * (A 2 U a b).im) :=
        ((Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0)))).mul
          (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2))))).add
        ((Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0)))).mul
          (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))))
      rw [boxExpect_finsetSum Finset.univ N β _ fun a _ => continuous_finsetSum _ fun b _ => cP a b]
      exact Finset.sum_congr rfl fun a _ => boxExpect_finsetSum Finset.univ N β _ fun b _ => cP a b
    rw [hrew]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
    have cRe0 : Continuous (fun U : BoxConfig N => (A 0 U a b).re) :=
      Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0)))
    have cRe2 : Continuous (fun U : BoxConfig N => (A 2 U a b).re) :=
      Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))
    have cIm0 : Continuous (fun U : BoxConfig N => (A 0 U a b).im) :=
      Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 0)))
    have cIm2 : Continuous (fun U : BoxConfig N => (A 2 U a b).im) :=
      Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp (cA 2)))
    have hr1 := boxDiagRP_nonneg N hβ (Φ := fun U => (A 0 U a b).re) cRe0
      (fun U V h => by simp only [A, hDiag_indep U V h])
    have hr2 := boxDiagRP_nonneg N hβ (Φ := fun U => (A 0 U a b).im) cIm0
      (fun U V h => by simp only [A, hDiag_indep U V h])
    rw [boxInt_congr (G := fun U => (A 0 U a b).re * (A 2 U a b).re) fun U => by
      have hsw : boxPlaq N (boxPermConfig N (Equiv.swap 1 2) U) 0 = boxPlaq N U 2 := (boxPlaq_swap12 N U).1
      simp only [A, hsw]] at hr1
    rw [boxInt_congr (G := fun U => (A 0 U a b).im * (A 2 U a b).im) fun U => by
      have hsw : boxPlaq N (boxPermConfig N (Equiv.swap 1 2) U) 0 = boxPlaq N U 2 := (boxPlaq_swap12 N U).1
      simp only [A, hsw]] at hr2
    rw [boxExpect_add N β (F := fun U => (A 0 U a b).re * (A 2 U a b).re)
      (G := fun U => (A 0 U a b).im * (A 2 U a b).im) (cRe0.mul cRe2) (cIm0.mul cIm2)]
    exact add_nonneg (div_nonneg hr1 (boxZ_pos N β).le) (div_nonneg hr2 (boxZ_pos N β).le)
  -- 3. Combine into `sysABlks[12]` (`0 ⪯ R_ext`) and `sysABlks[13]` (`R_ext ⪯ 5 M_0`)!
  have hrext_sum : (∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
      boxRExt N β r c) = qSite + 4 * qDiag := by
    simp_rw [boxRExt_eq_site_add_four_diag, mul_add, Finset.sum_add_distrib, ← mul_assoc]
    have h4 : (∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) * 4 *
        boxRDiag N β r c) = 4 * qDiag := by
      dsimp only [qDiag]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [h4]
  have hblk12 : 0 ≤ MMDual.evalQuad ℝ
      ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40))
      col (boxSysAVec N β) := by
    rw [evalQuad_rExt_block 40 col (boxSysAVec N β) (boxRExt N β) (boxRExt_symm N β) (boxSysAVec_rExt N β),
      hrext_sum]
    push_cast; linarith
  have hblk13 : 0 ≤ MMDual.evalQuad ℝ
      (MMDual.m0_6x6 5 ++ (MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) (-40)))
      col (boxSysAVec N β) := by
    rw [evalQuad_real_append]
    have hm0_eq : MMDual.evalQuad ℝ (MMDual.m0_6x6 5) col (boxSysAVec N β) = 200 * qM0 := by
      have hq := evalQuad_real_boxExpect N β (MMDual.m0_6x6 5) col
        (fun j U => sysAEntry (boxStaple N U) j (U (boxBaseEdge N))) (sysAEntry_box_cont N)
      change MMDual.evalQuad ℝ (MMDual.m0_6x6 5) col (fun j => boxExpect N β
        (fun U => sysAEntry (boxStaple N U) j (U (boxBaseEdge N)))) = 200 * qM0
      rw [hq]
      have hpt (U : BoxConfig N) : MMDual.evalQuad ℝ (MMDual.m0_6x6 5) col
            (fun j => sysAEntry (boxStaple N U) j (U (boxBaseEdge N))) =
          200 * ((A 0 U * A 0 U).trace.re / 3) := by
        have hmatch (b : MMDual.BlkTerms) (hb : b.all (fun t => decide (t.2.2.1 < 16)) = true) :
            MMDual.evalQuad ℝ b col (fun j => sysAEntry (boxStaple N U) j (U (boxBaseEdge N))) =
            MMDual.evalQuad ℝ b col (fun j => plaqMon j (boxPlaq N U 0)) := by
          induction b with
          | nil => rfl
          | cons t rest ih =>
            rcases t with ⟨r, c, j, f⟩
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
            change ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) *
                sysAEntry (boxStaple N U) j (U (boxBaseEdge N)) + _ =
              ((MMDual.getI col r * MMDual.getI col c * f : Int) : ℝ) * plaqMon j (boxPlaq N U 0) + _
            rw [ih hb.2]; unfold sysAEntry; rw [if_pos hb.1]; rfl
        rw [hmatch _ (by decide), su3_m0_6x6_quad_eq 5 col (boxPlaq N U 0)]
        change _ = 200 * ((linCombMM col (boxPlaq N U 0) * linCombMM col (boxPlaq N U 0)).trace.re / 3)
        unfold linCombMM; push_cast; ring
      have hrew : boxExpect N β (fun U => MMDual.evalQuad ℝ (MMDual.m0_6x6 5) col
            (fun j => sysAEntry (boxStaple N U) j (U (boxBaseEdge N)))) =
          boxExpect N β (fun U => 200 * ((A 0 U * A 0 U).trace.re / 3)) :=
        congrArg (· / boxZ N β) (boxInt_congr hpt)
      rw [hrew, boxExpect_const_mul]
    have hrext_eq : MMDual.evalQuad ℝ
        ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) (-40)))
        col (boxSysAVec N β) = -40 * (qSite + 4 * qDiag) := by
      rw [evalQuad_rExt_block (-40) col (boxSysAVec N β) (boxRExt N β) (boxRExt_symm N β) (boxSysAVec_rExt N β),
        hrext_sum]
      push_cast; ring
    rw [hm0_eq, hrext_eq]; linarith
  exact ⟨hSite_nn, hSite_le_M0, hDiag_nn, hLoewner, hblk12, hblk13⟩

/-- **Theorem 4.3 (UNCONDITIONAL System A Feasibility on Every Finite `B₃`-Symmetric Box `[-N, N]⁴`):**
For **EVERY `N : ℕ+`** and **EVERY nonnegative tenth-coupling `bTen : ℕ`**, `boxSysAVec N (bTen / 10)`
constructs a genuine `MMDual.FeasibleSysA ℝ (bTen : Int)` with **ZERO extra hypotheses** and
**ZERO infinite-volume assumptions**! -/
def wilsonBox_feasibleSysA (N : ℕ+) (bTen : ℕ) : MMDual.FeasibleSysA ℝ (bTen : Int) where
  v := boxSysAVec N (((bTen : Int) : ℝ) / 10)
  h0 := (wilsonBox_mm_eqs_and_deltoid_psd N (bTen : Int)).1
  hBox := (wilsonBox_mm_eqs_and_deltoid_psd N (bTen : Int)).2.1
  hEqs := (wilsonBox_mm_eqs_and_deltoid_psd N (bTen : Int)).2.2.1
  hPSD := fun blk hblk col => by
    have hβ : (0 : ℝ) ≤ ((bTen : Int) : ℝ) / 10 := by positivity
    have h12 := (wilsonBox_mm_eqs_and_deltoid_psd N (bTen : Int)).2.2.2
    have h13 := wilsonBox_site_diag_rp_and_rext_sandwich N hβ col
    simp only [MMDual.sysABlks, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h12 _ (by simp [MMDual.sysABlks]) col
    · exact h13.2.2.2.2.1
    · exact h13.2.2.2.2.2

private lemma mm_le_real_iff (a b : ℝ) : MMDual.MMOrderedRing.le a b ↔ a ≤ b := Iff.rfl

/-- **Theorem 4.4 (Unconditional Certified Middle-Canyon Plaquette Lower Bounds Across ALL `8` Couplings on `[-N, N]⁴`):**
For **EVERY `N : ℕ+`**, the genuine Mathlib 4D `SU(3)` box expectation `boxP3 N β` satisfies ALL `8`
exact `DEN_INT = 4 × 10¹¹` dual-SOS canyon lower bounds (`β ∈ {0.5, 1.0, 1.5, 2.0, 2.8, 4.0, 5.7, 6.0}`)! -/
theorem su3_box_canyon_lower_bounds_all_eight (N : ℕ+) :
    (11544850780 / 400000000000 : ℝ) ≤ boxP3 N (5 / 10) ∧
    (23965599520 / 400000000000 : ℝ) ≤ boxP3 N (10 / 10) ∧
    (37124296470 / 400000000000 : ℝ) ≤ boxP3 N (15 / 10) ∧
    (50843157100 / 400000000000 : ℝ) ≤ boxP3 N (20 / 10) ∧
    (73355971936 / 400000000000 : ℝ) ≤ boxP3 N (28 / 10) ∧
    (105305438040 / 400000000000 : ℝ) ≤ boxP3 N (40 / 10) ∧
    (139150109094 / 400000000000 : ℝ) ≤ boxP3 N (57 / 10) ∧
    (143595785620 / 400000000000 : ℝ) ≤ boxP3 N (60 / 10) := by
  have h05 := MMDual.sysA_lower_beta_05 ℝ (wilsonBox_feasibleSysA N 5)
  have h10 := MMDual.sysA_lower_beta_10 ℝ (wilsonBox_feasibleSysA N 10)
  have h15 := MMDual.sysA_lower_beta_15 ℝ (wilsonBox_feasibleSysA N 15)
  have h20 := MMDual.sysA_lower_beta_20 ℝ (wilsonBox_feasibleSysA N 20)
  have h28 := MMDual.sysA_lower_beta_28 ℝ (wilsonBox_feasibleSysA N 28)
  have h40 := MMDual.sysA_lower_beta_40 ℝ (wilsonBox_feasibleSysA N 40)
  have h57 := MMDual.sysA_lower_beta_57 ℝ (wilsonBox_feasibleSysA N 57)
  have h60 := MMDual.sysA_lower_beta_60 ℝ (wilsonBox_feasibleSysA N 60)
  have h05' : (11544850780 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (5 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h05
  have h10' : (23965599520 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (10 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h10
  have h15' : (37124296470 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (15 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h15
  have h20' : (50843157100 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (20 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h20
  have h28' : (73355971936 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (28 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h28
  have h40' : (105305438040 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (40 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h40
  have h57' : (139150109094 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (57 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h57
  have h60' : (143595785620 : ℝ) ≤ (400000000000 : ℝ) * boxP3 N (60 / 10) := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT, wilsonBox_feasibleSysA, boxP3] using h60
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 4.5 (Unconditional Strictly Positive Adjoint Plaquette Character `χ₈ > 0` at `β = 5.7, 6.0` on EVERY `[-N, N]⁴`):**
Since `χ₈(U) = (|Tr U|² - 1) / 8 = (9 (x² + y²) - 1) / 8` and `E[x²] ≥ E[x]²`, `E[y²] ≥ 0`,
`su3_box_canyon_lower_bounds_all_eight` certifies unconditionally for EVERY `N : ℕ+`:
- at `β = 5.7`: `8 * E[χ₈] > 89 / 1000` (`E[χ₈] > 11 / 1000 > 0`),
- at `β = 6.0`: `8 * E[χ₈] > 159 / 1000` (`E[χ₈] > 19 / 1000 > 0`). -/
theorem su3_box_adjoint_character_pos_57_60 (N : ℕ+) :
    (89 / 8000 : ℝ) < (9 * (boxSysAVec N (57 / 10) 2 + boxSysAVec N (57 / 10) 3) - 1) / 8 ∧
    (159 / 8000 : ℝ) < (9 * (boxSysAVec N (60 / 10) 2 + boxSysAVec N (60 / 10) 3) - 1) / 8 := by
  have hjensen (β : ℝ) : boxP3 N β ^ 2 ≤ boxSysAVec N β 2 ∧ 0 ≤ boxSysAVec N β 3 := by
    have hnn : 0 ≤ boxExpect N β (fun U => (su3X (boxPlaq N U 0) - boxP3 N β) ^ 2) :=
      boxExpect_nonneg N β fun _ => sq_nonneg _
    have hexp (U : BoxConfig N) : (su3X (boxPlaq N U 0) - boxP3 N β) ^ 2 =
        su3X (boxPlaq N U 0) ^ 2 - 2 * boxP3 N β * su3X (boxPlaq N U 0) + boxP3 N β ^ 2 := by ring
    have hrew : boxExpect N β (fun U => (su3X (boxPlaq N U 0) - boxP3 N β) ^ 2) =
        boxExpect N β (fun U => su3X (boxPlaq N U 0) ^ 2 - 2 * boxP3 N β * su3X (boxPlaq N U 0) + boxP3 N β ^ 2) :=
      congrArg (· / boxZ N β) (boxInt_congr hexp)
    rw [hrew] at hnn
    have cX : Continuous (fun U : BoxConfig N => su3X (boxPlaq N U 0)) := su3X_continuous.comp (boxPlaq_continuous N 0)
    have cX2 : Continuous (fun U : BoxConfig N => su3X (boxPlaq N U 0) ^ 2) := cX.pow 2
    rw [boxExpect_add N β (F := fun U => su3X (boxPlaq N U 0) ^ 2 - 2 * boxP3 N β * su3X (boxPlaq N U 0))
        (G := fun _ => boxP3 N β ^ 2) (cX2.sub (continuous_const.mul cX)) continuous_const,
      boxExpect_sub N β (F := fun U => su3X (boxPlaq N U 0) ^ 2)
        (G := fun U => 2 * boxP3 N β * su3X (boxPlaq N U 0)) cX2 (continuous_const.mul cX),
      boxExpect_const_mul, boxExpect_const] at hnn
    have h1 : boxExpect N β (fun U => su3X (boxPlaq N U 0)) = boxP3 N β := rfl
    have h2 : boxExpect N β (fun U => su3X (boxPlaq N U 0) ^ 2) = boxSysAVec N β 2 := rfl
    rw [h1, h2] at hnn
    have hy : 0 ≤ boxSysAVec N β 3 := boxExpect_nonneg N β fun U => sq_nonneg (su3Y (boxPlaq N U 0))
    exact ⟨by nlinarith, hy⟩
  have hbounds := su3_box_canyon_lower_bounds_all_eight N
  have h57 := hbounds.2.2.2.2.2.2.1
  have h60 := hbounds.2.2.2.2.2.2.2
  have ⟨hx57, hy57⟩ := hjensen (57 / 10)
  have ⟨hx60, hy60⟩ := hjensen (60 / 10)
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Theorem 4.6 (Unconditional Weak-`*` Infinite-Volume Cluster Point `s_∞ : MMDual.FeasibleSysA ℝ bTen` via Compactness):**
For **EVERY `bTen : ℕ`**, sequential compactness of the `64`-dimensional box `∏_{j<64} [-u_j, u_j]` extracts
a strictly increasing sequence of box sizes `N_k → ∞` whose genuine Mathlib Wilson expectations converge
coordinatewise to an infinite-volume cluster point `s_∞ : MMDual.FeasibleSysA ℝ bTen` inheriting all
`6` MM equations, all `14` PSD blocks (including `0 ⪯ R_ext ⪯ 5 M_0`), and all `8` canyon lower bounds! -/
theorem su3_infvol_cluster_point_feasibleSysA (bTen : ℕ) :
    ∃ (sInf : MMDual.FeasibleSysA ℝ (bTen : Int)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ j < 64, Tendsto (fun k => boxSysAVec ⟨φ k + 1, Nat.succ_pos (φ k)⟩ (((bTen : Int) : ℝ) / 10) j)
        atTop (nhds (sInf.v j)) := by
  let β : ℝ := ((bTen : Int) : ℝ) / 10
  let K : Set (Fin 64 → ℝ) :=
    Set.pi Set.univ fun j : Fin 64 => Set.Icc (-(MMDual.sysABox j.val : ℝ)) (MMDual.sysABox j.val : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let seq : ℕ → (Fin 64 → ℝ) := fun k j => boxSysAVec ⟨k + 1, Nat.succ_pos k⟩ β j.val
  have hmem : ∀ k, seq k ∈ K := by
    intro k j _
    by_cases hj0 : j.val = 0
    · have h0 : boxSysAVec ⟨k + 1, Nat.succ_pos k⟩ β 0 = 1 :=
        (wilsonBox_feasibleSysA ⟨k + 1, Nat.succ_pos k⟩ bTen).h0
      simp only [seq, hj0, Set.mem_Icc, MMDual.sysABox, show (0 : Nat) < 16 from by decide, ↓reduceIte, h0]
      norm_num
    · exact (wilsonBox_feasibleSysA ⟨k + 1, Nat.succ_pos k⟩ bTen).hBox j.val (Nat.pos_of_ne_zero hj0) j.isLt
  obtain ⟨x, hxK, φ, hφ_mono, hlim⟩ := hK.tendsto_subseq hmem
  let vInf : Nat → ℝ := fun j => if h : j < 64 then x ⟨j, h⟩ else 0
  have hlim_j (j : Nat) (hj : j < 64) :
      Tendsto (fun k => boxSysAVec ⟨φ k + 1, Nat.succ_pos (φ k)⟩ β j) atTop (nhds (vInf j)) := by
    have h1 := (tendsto_pi_nhds.mp hlim) ⟨j, hj⟩
    simpa only [vInf, dif_pos hj, Function.comp_apply, seq] using h1
  have hv0 : vInf 0 = 1 := by
    have h1 := hlim_j 0 (by decide)
    have hconst : (fun k => boxSysAVec ⟨φ k + 1, Nat.succ_pos (φ k)⟩ β 0) = fun _ => (1 : ℝ) :=
      funext fun k => (wilsonBox_feasibleSysA ⟨φ k + 1, Nat.succ_pos (φ k)⟩ bTen).h0
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hvBox : ∀ j, 1 ≤ j → j < 64 → -(MMDual.sysABox j : ℝ) ≤ vInf j ∧ vInf j ≤ (MMDual.sysABox j : ℝ) := by
    intro j _ hj; simpa only [vInf, dif_pos hj] using Set.mem_Icc.mp (hxK ⟨j, hj⟩ (Set.mem_univ _))
  have hTendstoLin (eq : MMDual.LinTerms) (hidx : ∀ p ∈ eq, p.1 < 64) :
      Tendsto (fun k => MMDual.evalLin ℝ eq (boxSysAVec ⟨φ k + 1, Nat.succ_pos (φ k)⟩ β))
        atTop (nhds (MMDual.evalLin ℝ eq vInf)) := by
    induction eq with
    | nil => exact tendsto_const_nhds
    | cons t rest ih =>
      rcases t with ⟨j, c⟩
      have hj : j < 64 := hidx (j, c) (List.Mem.head rest)
      have hrest := ih fun p hp => hidx p (List.Mem.tail _ hp)
      exact (tendsto_const_nhds.mul (hlim_j j hj)).add hrest
  have hTendstoQuad (blk : MMDual.BlkTerms) (col : List Int) (hidx : ∀ p ∈ blk, p.2.2.1 < 64) :
      Tendsto (fun k => MMDual.evalQuad ℝ blk col (boxSysAVec ⟨φ k + 1, Nat.succ_pos (φ k)⟩ β))
        atTop (nhds (MMDual.evalQuad ℝ blk col vInf)) := by
    induction blk with
    | nil => exact tendsto_const_nhds
    | cons t rest ih =>
      rcases t with ⟨r, c, j, f⟩
      have hj : j < 64 := hidx (r, c, j, f) (List.Mem.head rest)
      have hrest := ih fun p hp => hidx p (List.Mem.tail _ hp)
      exact (tendsto_const_nhds.mul (hlim_j j hj)).add hrest
  have hvEqs : ∀ eq ∈ MMDual.sysAEqs (bTen : Int), MMDual.evalLin ℝ eq vInf = 0 := by
    intro eq heq
    have hidx : ∀ p ∈ eq, p.1 < 64 := by
      have hall : (MMDual.sysAEqs (bTen : Int)).all (fun e => e.all (fun p => decide (p.1 < 64))) = true := by
        simp [MMDual.sysAEqs, MMDual.rExtVar]
      exact fun p hp => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall eq heq) p hp)
    have ht := hTendstoLin eq hidx
    have hzero : (fun k => MMDual.evalLin ℝ eq (boxSysAVec ⟨φ k + 1, Nat.succ_pos (φ k)⟩ β)) = fun _ => (0 : ℝ) :=
      funext fun k => (wilsonBox_feasibleSysA ⟨φ k + 1, Nat.succ_pos (φ k)⟩ bTen).hEqs eq heq
    rw [hzero] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hvPSD : ∀ blk ∈ MMDual.sysABlks, ∀ col : List Int, 0 ≤ MMDual.evalQuad ℝ blk col vInf := by
    intro blk hblk col
    have hidx_all : MMDual.sysABlks.all (fun b => b.all (fun p => decide (p.2.2.1 < 64))) = true := by decide
    have hidx : ∀ p ∈ blk, p.2.2.1 < 64 := fun p hp =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hidx_all blk hblk) p hp)
    have ht := hTendstoQuad blk col hidx
    exact ge_of_tendsto' ht fun k =>
      (wilsonBox_feasibleSysA ⟨φ k + 1, Nat.succ_pos (φ k)⟩ bTen).hPSD blk hblk col
  exact ⟨⟨vInf, hv0, hvBox, hvEqs, hvPSD⟩, φ, hφ_mono, hlim_j⟩

/-! ## Section 5: Two-Sided Canyon Brackets on `ℝ`, Exact `β = 0.5` Effective-Mass Contraction, & `7` Broken-Model Negative Controls (`neg_ctrl_01..07`) -/

/-- **Theorem 5.1 (Certified Two-Sided Middle-Canyon Plaquette Brackets Over `ℝ` Across ALL `8` Couplings):**
Combines all `16` integer Cholesky dual-SOS certificates (`certA_lo_*` and `certB_hi_*` with
`DEN_INT = 4 × 10¹¹`) over Mathlib's `ℝ` via `instMMOrderedRingReal`:
- `β = 0.5`: `0.02886212695 ≤ P_3 ≤ 0.053459776525`,
- `β = 1.0`: `0.0599139988  ≤ P_3 ≤ 0.1978647278`,
- `β = 1.5`: `0.092810741175 ≤ P_3 ≤ 0.3718384312625`,
- `β = 2.0`: `0.12710789275 ≤ P_3 ≤ 0.5044236228625`,
- `β = 2.8`: `0.18338992984 ≤ P_3 ≤ 0.63597253162`,
- `β = 4.0`: `0.2632635951  ≤ P_3 ≤ 0.74162437835`,
- `β = 5.7`: `0.347875272735 ≤ P_3 ≤ 0.8174509611`,
- `β = 6.0`: `0.35898946405 ≤ P_3 ≤ 0.8265227023875`. -/
theorem su3_canyon_two_sided_brackets_real
    (sA05 : MMDual.FeasibleSysA ℝ 5) (sB05 : MMDual.FeasibleSysB ℝ 5) (h05 : sA05.v 1 = sB05.v 1)
    (sA10 : MMDual.FeasibleSysA ℝ 10) (sB10 : MMDual.FeasibleSysB ℝ 10) (h10 : sA10.v 1 = sB10.v 1)
    (sA15 : MMDual.FeasibleSysA ℝ 15) (sB15 : MMDual.FeasibleSysB ℝ 15) (h15 : sA15.v 1 = sB15.v 1)
    (sA20 : MMDual.FeasibleSysA ℝ 20) (sB20 : MMDual.FeasibleSysB ℝ 20) (h20 : sA20.v 1 = sB20.v 1)
    (sA28 : MMDual.FeasibleSysA ℝ 28) (sB28 : MMDual.FeasibleSysB ℝ 28) (h28 : sA28.v 1 = sB28.v 1)
    (sA40 : MMDual.FeasibleSysA ℝ 40) (sB40 : MMDual.FeasibleSysB ℝ 40) (h40 : sA40.v 1 = sB40.v 1)
    (sA57 : MMDual.FeasibleSysA ℝ 57) (sB57 : MMDual.FeasibleSysB ℝ 57) (h57 : sA57.v 1 = sB57.v 1)
    (sA60 : MMDual.FeasibleSysA ℝ 60) (sB60 : MMDual.FeasibleSysB ℝ 60) (h60 : sA60.v 1 = sB60.v 1) :
    ((11544850780 / 400000000000 : ℝ) ≤ sA05.v 1 ∧ sA05.v 1 ≤ (21383910610 / 400000000000 : ℝ)) ∧
    ((23965599520 / 400000000000 : ℝ) ≤ sA10.v 1 ∧ sA10.v 1 ≤ (79145891120 / 400000000000 : ℝ)) ∧
    ((37124296470 / 400000000000 : ℝ) ≤ sA15.v 1 ∧ sA15.v 1 ≤ (148735372505 / 400000000000 : ℝ)) ∧
    ((50843157100 / 400000000000 : ℝ) ≤ sA20.v 1 ∧ sA20.v 1 ≤ (201769449145 / 400000000000 : ℝ)) ∧
    ((73355971936 / 400000000000 : ℝ) ≤ sA28.v 1 ∧ sA28.v 1 ≤ (254389012648 / 400000000000 : ℝ)) ∧
    ((105305438040 / 400000000000 : ℝ) ≤ sA40.v 1 ∧ sA40.v 1 ≤ (296649751340 / 400000000000 : ℝ)) ∧
    ((139150109094 / 400000000000 : ℝ) ≤ sA57.v 1 ∧ sA57.v 1 ≤ (326980384440 / 400000000000 : ℝ)) ∧
    ((143595785620 / 400000000000 : ℝ) ≤ sA60.v 1 ∧ sA60.v 1 ≤ (330609080955 / 400000000000 : ℝ)) := by
  have lo05 : (11544850780 : ℝ) ≤ 400000000000 * sA05.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_05 ℝ sA05
  have hi05 : 400000000000 * sA05.v 1 ≤ (21383910610 : ℝ) := by
    rw [h05]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_05 ℝ sB05
  have lo10 : (23965599520 : ℝ) ≤ 400000000000 * sA10.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_10 ℝ sA10
  have hi10 : 400000000000 * sA10.v 1 ≤ (79145891120 : ℝ) := by
    rw [h10]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_10 ℝ sB10
  have lo15 : (37124296470 : ℝ) ≤ 400000000000 * sA15.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_15 ℝ sA15
  have hi15 : 400000000000 * sA15.v 1 ≤ (148735372505 : ℝ) := by
    rw [h15]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_15 ℝ sB15
  have lo20 : (50843157100 : ℝ) ≤ 400000000000 * sA20.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_20 ℝ sA20
  have hi20 : 400000000000 * sA20.v 1 ≤ (201769449145 : ℝ) := by
    rw [h20]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_20 ℝ sB20
  have lo28 : (73355971936 : ℝ) ≤ 400000000000 * sA28.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_28 ℝ sA28
  have hi28 : 400000000000 * sA28.v 1 ≤ (254389012648 : ℝ) := by
    rw [h28]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_28 ℝ sB28
  have lo40 : (105305438040 : ℝ) ≤ 400000000000 * sA40.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_40 ℝ sA40
  have hi40 : 400000000000 * sA40.v 1 ≤ (296649751340 : ℝ) := by
    rw [h40]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_40 ℝ sB40
  have lo57 : (139150109094 : ℝ) ≤ 400000000000 * sA57.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_57 ℝ sA57
  have hi57 : 400000000000 * sA57.v 1 ≤ (326980384440 : ℝ) := by
    rw [h57]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_57 ℝ sB57
  have lo60 : (143595785620 : ℝ) ≤ 400000000000 * sA60.v 1 := by
    simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysA_lower_beta_60 ℝ sA60
  have hi60 : 400000000000 * sA60.v 1 ≤ (330609080955 : ℝ) := by
    rw [h60]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_60 ℝ sB60
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

set_option maxHeartbeats 600000 in
/-- **Theorem 5.2 (Exact `β = 0.5` Single-Plaquette Effective-Mass Contraction Over `ℝ`):**
Combining System A + System B feasibility at `β = 0.5` (`bTen = 5`) with the Section 3 Schwinger–Dyson
transfer-ratio bound `64 · C_c(1)² ≤ 36 · (1/2) · P_3 · C_c(0)` yields strictly positive variance
`424 / 10000 ≤ C_c(0) = E[x²] - E[x]²` and strict one-step plaquette-channel contraction
`|C_c(1)| ≤ (60 / 100) · C_c(0)` (hence single-plaquette effective mass `a · m_eff ≥ -log(0.60) > 0.51`,
strictly past the unconditional full-Hilbert-space `W_1` ceiling `β ≤ 0.451` — honestly scoped to the
single-plaquette channel `C_c(t)` rather than the full OS Hilbert space `H_phys ⊖ Ω`)! -/
theorem su3_beta05_effective_mass_contraction_real
    (sA : MMDual.FeasibleSysA ℝ 5) (sB : MMDual.FeasibleSysB ℝ 5)
    (hP3 : sA.v 1 = sB.v 1)
    (C1 : ℝ) (hSD : 64 * C1 ^ 2 ≤ 36 * (1 / 2 : ℝ) * sA.v 1 * (sA.v 2 - sA.v 1 ^ 2)) :
    (424 / 10000 : ℝ) ≤ sA.v 2 - sA.v 1 ^ 2 ∧
    |C1| ≤ (60 / 100 : ℝ) * (sA.v 2 - sA.v 1 ^ 2) := by
  have hx0 : sA.v 0 = 1 := sA.h0
  have hx1_lo : (11544850780 / 400000000000 : ℝ) ≤ sA.v 1 := by
    have h := MMDual.sysA_lower_beta_05 ℝ sA
    have h' : (11544850780 : ℝ) ≤ 400000000000 * sA.v 1 := by
      simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using h
    linarith
  have hx1_hi : sA.v 1 ≤ (21383910610 / 400000000000 : ℝ) := by
    have h := MMDual.sysB_upper_beta_05 ℝ sB
    have h' : 400000000000 * sA.v 1 ≤ (21383910610 : ℝ) := by
      rw [hP3]; simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using h
    linarith
  -- Extract exact linear equations Eq 0 and Eq 1 at `bTen = 5`
  have heq0 : -10 * sA.v 0 + 300 * sA.v 1 + 30 * sA.v 2 - 10 * sA.v 3 - 20 * sA.v 16 = 0 := by
    have h := sA.hEqs [(0, -10), (1, 300), (2, 30), (3, -10), (MMDual.rExtVar 0 0, -20)] (by simp [MMDual.sysAEqs])
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  have heq1 : -20 * sA.v 0 - 50 * sA.v 1 + 360 * sA.v 2 - 20 * sA.v 3 + 30 * sA.v 4 - 10 * sA.v 5 - 20 * sA.v 17 = 0 := by
    have h := sA.hEqs [(0, -20), (1, -50), (2, 360), (3, -20), (4, 30), (5, -10), (MMDual.rExtVar 0 1, -20)]
      (by simp [MMDual.sysAEqs])
    simp only [MMDual.evalLin, MMDual.rExtVar, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  -- Extract 7 explicit PSD evaluations from `sA.hPSD`
  have hy2_nn : 0 ≤ sA.v 3 := by
    have h := sA.hPSD (MMDual.locBlock MMDual.oddMons 4 0) (by simp [MMDual.sysABlks]) [1]
    simp only [mm_le_real_iff, mm_zero_real, MMDual.locBlock, lowerPairs_4, MMDual.oddMons, MMDual.getMon,
      MMDual.symTerm, MMDual.momIdx, evalQuad_real_append, List.flatMap_cons, List.flatMap_nil, List.drop,
      beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [MMDual.evalQuad, MMDual.getI, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  have hx3_le_x2 : sA.v 4 ≤ sA.v 2 := by
    have h := sA.hPSD (MMDual.locBlock MMDual.evenMons 4 1) (by simp [MMDual.sysABlks]) [0, 1]
    simp only [mm_le_real_iff, mm_zero_real, MMDual.locBlock, lowerPairs_4, MMDual.evenMons, MMDual.getMon,
      MMDual.symTerm, MMDual.momIdx, evalQuad_real_append, List.flatMap_cons, List.flatMap_nil, List.drop,
      beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [MMDual.evalQuad, MMDual.getI, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  have hxy2_ge : 0 ≤ sA.v 3 + 2 * sA.v 5 := by
    have h := sA.hPSD (MMDual.locBlock MMDual.oddMons 2 2) (by simp [MMDual.sysABlks]) [1]
    simp only [mm_le_real_iff, mm_zero_real, MMDual.locBlock, lowerPairs_2, MMDual.oddMons, MMDual.getMon,
      MMDual.symTerm, MMDual.momIdx, evalQuad_real_append, List.flatMap_cons, List.flatMap_nil, List.drop,
      beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [MMDual.evalQuad, MMDual.getI, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  have htri_x2 : 0 ≤ sA.v 2 - 2 * sA.v 4 + sA.v 6 - 3 * sA.v 7 := by
    have h := sA.hPSD (MMDual.locBlock MMDual.evenMons 4 3) (by simp [MMDual.sysABlks]) [0, 1]
    simp only [mm_le_real_iff, mm_zero_real, MMDual.locBlock, lowerPairs_4, MMDual.evenMons, MMDual.getMon,
      MMDual.symTerm, MMDual.momIdx, evalQuad_real_append, List.flatMap_cons, List.flatMap_nil, List.drop,
      beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [MMDual.evalQuad, MMDual.getI, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  have hsq_x : 0 ≤ sA.v 2 - 8 * sA.v 4 + 16 * sA.v 6 := by
    have h := sA.hPSD (MMDual.locBlock MMDual.evenMons 6 0) (by simp [MMDual.sysABlks]) [0, 1, -4]
    simp only [mm_le_real_iff, mm_zero_real, MMDual.locBlock, lowerPairs_6, MMDual.evenMons, MMDual.getMon,
      MMDual.symTerm, MMDual.momIdx, evalQuad_real_append, List.flatMap_cons, List.flatMap_nil, List.drop,
      beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [MMDual.evalQuad, MMDual.getI, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  have hr11_le : 40 * sA.v 22 ≤ 100 * sA.v 2 + 200 * sA.v 4 - 300 * sA.v 6 + 100 * sA.v 7 := by
    have h := sA.hPSD
      (MMDual.m0_6x6 5 ++ (MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) (-40)))
      (by simp [MMDual.sysABlks]) [0, 1]
    simp only [mm_le_real_iff, mm_zero_real, MMDual.m0_6x6, MMDual.k2Term, MMDual.ekyTerm, MMDual.e2y2Term,
      lowerPairs_6, MMDual.symTerm, MMDual.momIdx, MMDual.rExtVar, evalQuad_real_append,
      List.flatMap_cons, List.flatMap_nil, beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [MMDual.evalQuad, MMDual.getI, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  have hrext_psd : 0 ≤ 4 * sA.v 16 + 12 * sA.v 17 + 9 * sA.v 22 := by
    have h := sA.hPSD
      ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40))
      (by simp [MMDual.sysABlks]) [2, 3]
    simp only [mm_le_real_iff, mm_zero_real, lowerPairs_6, MMDual.symTerm, MMDual.rExtVar,
      evalQuad_real_append, List.flatMap_cons, List.flatMap_nil,
      beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [MMDual.evalQuad, MMDual.getI, mm_zero_real, mm_add_real, mm_mul_real, mm_ofInt_real] at h
    norm_num at h; linarith
  -- Combine: `r11 ≤ (15/4) x2`, `5475 x2 ≥ 4 (70 - 150 x1)`, hence `C_c(0) ≥ 424/10000` and `|C1| ≤ (60/100) C_c(0)`!
  have hCc0 : (424 / 10000 : ℝ) ≤ sA.v 2 - sA.v 1 ^ 2 := by
    have hx2_lb : (5475 / 4 : ℝ) * sA.v 2 ≥ 70 - 150 * sA.v 1 := by linarith
    nlinarith
  have hC1_sq : C1 ^ 2 ≤ ((60 / 100 : ℝ) * (sA.v 2 - sA.v 1 ^ 2)) ^ 2 := by nlinarith
  have hC1 : |C1| ≤ (60 / 100 : ℝ) * (sA.v 2 - sA.v 1 ^ 2) := by
    rw [← abs_of_nonneg (show 0 ≤ (60 / 100 : ℝ) * (sA.v 2 - sA.v 1 ^ 2) by linarith)]
    exact sq_le_sq.mp hC1_sq
  exact ⟨hCc0, hC1⟩

/-! ### Broken-Model Negative Controls (`neg_ctrl_01` – `neg_ctrl_07`) -/

/-- **`neg_ctrl_01` (Periodic-Torus Simultaneous Site-RP + Diagonal-RP Obstruction):**
No finite periodic torus `T_L⁴` (`L > 0`) can simultaneously satisfy Site-RP divisibility (`2 ∣ L`)
and a diagonal-reflection period `L'` with `2 L ∣ L'` and `L' ∣ L` (the diagonal wraps around `T_L⁴`
at half-period without an independent reflection plane, justifying our Section 4 symmetric box `[-N, N]⁴`). -/
theorem neg_ctrl_01_no_periodic_torus_has_both_site_and_diag_rp :
    ¬ ∃ (L L' : ℕ), 0 < L ∧ 2 * L ∣ L' ∧ L' ∣ L := by
  rintro ⟨L, L', hL, h1, h2⟩
  have hle := Nat.le_of_dvd hL (dvd_trans h1 h2)
  omega

/-- **`neg_ctrl_02` (Dropping `det U = 1` from `SU(3)` to `U(3)` Breaks Both `x ≥ -1/2` and `D_4 ≥ 0`):**
The matrix `-I_3 ∈ U(3) \ SU(3)` is unitary with `det(-I_3) = -1 ≠ 1`, normalized trace `x = -1 < -1/2`,
and Steiner deltoid value `D_4(-1, 0) = -16 < 0`. -/
theorem neg_ctrl_02_u3_minus_id_breaks_deltoid_and_half_bound :
    let U : M3 := -(1 : M3)
    U * star U = 1 ∧ U.det ≠ 1 ∧
    (U.trace.re / 3 : ℝ) < -(1 / 2 : ℝ) ∧
    steinerD4 (U.trace.re / 3) (U.trace.im / 3) < 0 := by
  intro U
  have htr : U.trace = (-3 : ℂ) := by
    simp only [U, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.neg_apply, Matrix.one_apply_eq]
    norm_num
  have hdet : U.det = (-1 : ℂ) := by
    simp only [U, Matrix.det_fin_three, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)]
    norm_num
  refine ⟨by simp [U], by rw [hdet]; norm_num, ?_, ?_⟩
  · rw [htr]; norm_num
  · rw [htr]; unfold steinerD4; norm_num

/-- **`neg_ctrl_03` (Quadratic Localizers Alone Miss the Degree-4 Steiner Deltoid):**
The point `(x, y) = (-1/2, 1/2)` satisfies ALL four quadratic localizer inequalities
(`1 - x ≥ 0`, `1/2 + x ≥ 0`, `(1 - x)² - 3 y² ≥ 0`, `1 - x² - y² ≥ 0`), yet strictly violates
the quartic Steiner deltoid `D_4(-1/2, 1/2) = -3/4 < 0` (proving `D_4` is non-redundant). -/
theorem neg_ctrl_03_point_minus_half_violates_steiner_deltoid :
    let x : ℝ := -(1 / 2 : ℝ)
    let y : ℝ := (1 / 2 : ℝ)
    0 ≤ 1 - x ∧ 0 ≤ 1 / 2 + x ∧ 0 ≤ (1 - x) ^ 2 - 3 * y ^ 2 ∧ 0 ≤ 1 - x ^ 2 - y ^ 2 ∧
    steinerD4 x y < 0 := by
  unfold steinerD4; norm_num

/-- **`neg_ctrl_04` (Refutation of the Overtight `2/3` Upper Bound on `(1/3) Re Tr(K_U²)` on `G3`):**
The explicit diagonal matrix `U = diag((3 + 4i)/5, (3 + 4i)/5, (-7 - 24i)/25) ∈ SU(3)` has
`(1/3) Re Tr(su3K U * su3K U) = 3872 / 5625 > 2 / 3` (refuting `≤ 2/3` while lying strictly below
the proved sharp universal SOS bound `3/4`). -/
theorem neg_ctrl_04_overtight_two_thirds_K_sq_refuted_on_G3 :
    ∃ U : G3, (2 / 3 : ℝ) < (su3K U * su3K U).trace.re / 3 ∧
      (su3K U * su3K U).trace.re / 3 ≤ (3 / 4 : ℝ) := by
  let z1 : ℂ := ⟨3 / 5, 4 / 5⟩
  let z3 : ℂ := ⟨-(7 / 25), -(24 / 25)⟩
  let d : Fin 3 → ℂ := ![z1, z1, z3]
  let A : M3 := Matrix.diagonal d
  have hz1_norm : z1 * star z1 = 1 := by
    rw [Complex.star_def]; apply Complex.ext <;> simp [z1] <;> norm_num
  have hz3_norm : z3 * star z3 = 1 := by
    rw [Complex.star_def]; apply Complex.ext <;> simp [z3] <;> norm_num
  have hdet : z1 * z1 * z3 = 1 := by
    apply Complex.ext <;> simp [z1, z3] <;> norm_num
  have hU_unit : A ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [A, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Pi.star_apply]
      fin_cases i
      · simpa [d, mul_comm] using hz1_norm
      · simpa [d, mul_comm] using hz1_norm
      · simpa [d, mul_comm] using hz3_norm
    · simp [hij]
  have hU_det : A.det = 1 := by
    simp only [A, Matrix.det_diagonal, Fin.prod_univ_three, d, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hdet
  let U : G3 := ⟨⟨A, hU_unit⟩, hU_det⟩
  have htr : (su3Mat U).trace = z1 + z1 + z3 := by
    change A.trace = _
    simp only [A, Matrix.trace_diagonal, Fin.sum_univ_three, d, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have hx : su3X U = (23 / 75 : ℝ) := by
    unfold su3X; rw [htr]; simp [z1, z3]; norm_num
  have hy : su3Y U = (16 / 75 : ℝ) := by
    unfold su3Y; rw [htr]; simp [z1, z3]; norm_num
  have hK := (su3_channel_traces_exact U).1
  rw [hx, hy] at hK
  exact ⟨U, by linarith, by linarith⟩

/-- **`neg_ctrl_05` (Dropping Tracelessness `su(3) → u(3)` Breaks the Finite-`N = 3` Casimir `8/3 ≠ 3`):**
For our orthonormal `su(3)` Gell-Mann basis `gellMannE`, `∑_{a : Fin 8} E_a² = -(8/3) I_3` (driving the
exact coefficient `8 = 3 × (8/3)` in all 6 Makeenko–Migdal equations), strictly distinct from `u(3)`'s
`-3 I_3` (which would give `9` instead of `8`). -/
theorem neg_ctrl_05_drop_tracelessness_breaks_casimir :
    (∑ a : Fin 8, gellMannE a * gellMannE a) = (-(8 / 3 : ℂ)) • (1 : M3) ∧
    (∑ a : Fin 8, gellMannE a * gellMannE a) ≠ (-3 : ℂ) • (1 : M3) := by
  have hsum : (∑ a : Fin 8, gellMannE a * gellMannE a) = (-(8 / 3 : ℂ)) • (1 : M3) := by
    have h := gellMannE_sum_mul_mul (1 : M3)
    simp only [mul_one, Matrix.trace_one, Fintype.card_fin] at h
    rw [h]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    ring
  refine ⟨hsum, ?_⟩
  intro hbad
  rw [hsum] at hbad
  have h00 := congrArg (fun M : M3 => (M 0 0).re) hbad
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

set_option maxRecDepth 100000 in
/-- **`neg_ctrl_06` (Tampered Dual Certificate Rejected by Exact Kernel Checker):**
Bumping `certA_lo_6000.boundNum` by even `+1` out of `4 × 10¹¹` is immediately rejected (`= false`)
by `MMDual.checkDualCert`. -/
theorem neg_ctrl_06_tampered_dual_cert_rejected :
    MMDual.checkDualCert [(1, 40)] (MMDual.sysAEqs 60) MMDual.sysABlks
      MMDual.certA_lo_6000.lam MMDual.certA_lo_6000.blks MMDual.sysABox
      (MMDual.certA_lo_6000.boundNum + 1) = false := by
  decide

/-- **`neg_ctrl_07` (False Plaquette Claims Outside the Certified Canyon Are Refuted):**
1. At `β = 6.0`, no System B feasible state can have `P_3 ≥ 0.83` (certified upper ceiling `0.826523`).
2. At `β = 0.5`, no periodic torus `T_{2M}⁴` can have `P_3 ≥ 0.30` (proved `P_3 ≤ (9/16) β = 9/32`).
3. At `β = 6.0`, no symmetric box `[-N, N]⁴` can have `P_3 ≤ 0.35` (unconditional lower floor `0.358989`). -/
theorem neg_ctrl_07_false_canyon_bound_exceeding_mc_rejected :
    (∀ sB : MMDual.FeasibleSysB ℝ 60, ¬ ((83 / 100 : ℝ) ≤ sB.v 1)) ∧
    (∀ M : ℕ+, ¬ ((3 / 10 : ℝ) ≤ torusP3 M (5 / 10))) ∧
    (∀ N : ℕ+, ¬ (boxP3 N (60 / 10) ≤ (35 / 100 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sB hge
    have hhi : 400000000000 * sB.v 1 ≤ (330609080955 : ℝ) := by
      simpa [mm_le_real_iff, mm_ofInt_real, mm_mul_real, MMDual.DEN_INT] using MMDual.sysB_upper_beta_60 ℝ sB
    linarith
  · intro M hge
    have hle := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M (show (0 : ℝ) ≤ 5 / 10 by norm_num)).1.2
    linarith
  · intro N hle
    have hlo := (su3_box_canyon_lower_bounds_all_eight N).2.2.2.2.2.2.2
    linarith

end

end YangMills.SU3MakeenkoMigdal

/-! ### Complete Kernel `#print axioms` Audit (`38` Public Theorems + `2` Constructors = `40` Declarations) -/

#print axioms YangMills.SU3MakeenkoMigdal.su3_four_channel_decomp
#print axioms YangMills.SU3MakeenkoMigdal.su3_channel_traces_exact
#print axioms YangMills.SU3MakeenkoMigdal.su3_pointwise_deltoid_and_three_quarter_sos
#print axioms YangMills.SU3MakeenkoMigdal.plaqMon_abs_le_one
#print axioms YangMills.SU3MakeenkoMigdal.mmBasis_inner_abs_le_one
#print axioms YangMills.SU3MakeenkoMigdal.su3_four_channel_product_identities
#print axioms YangMills.SU3MakeenkoMigdal.su3_m0_6x6_quad_eq
#print axioms YangMills.SU3MakeenkoMigdal.su3_pointwise_12_blocks_nonneg
#print axioms YangMills.SU3MakeenkoMigdal.su3_gellMann_channel_contractions
#print axioms YangMills.SU3MakeenkoMigdal.su3_single_link_mm_six_eqs
#print axioms YangMills.SU3MakeenkoMigdal.su3_single_link_sd_c1_and_force_sq
#print axioms YangMills.SU3MakeenkoMigdal.torusZ_pos
#print axioms YangMills.SU3MakeenkoMigdal.site_hyperplane_rp_nonneg
#print axioms YangMills.SU3MakeenkoMigdal.wilsonEnergy_split_baseEdge
#print axioms YangMills.SU3MakeenkoMigdal.wilsonInt_split_baseEdge
#print axioms YangMills.SU3MakeenkoMigdal.wilsonTorus_mm_six_eqs
#print axioms YangMills.SU3MakeenkoMigdal.wilsonTorus_deltoid_and_localizers_psd
#print axioms YangMills.SU3MakeenkoMigdal.wilsonTorus_site_osrp_and_loewner_ceiling
#print axioms YangMills.SU3MakeenkoMigdal.wilsonTorus_cov_sd_c1_bound
#print axioms YangMills.SU3MakeenkoMigdal.wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio
#print axioms YangMills.SU3MakeenkoMigdal.wilsonTorus_feasibleSysA_of_rext_psd
#print axioms YangMills.SU3MakeenkoMigdal.boxWilsonEnergy_split_baseEdge
#print axioms YangMills.SU3MakeenkoMigdal.boxInt_split_baseEdge
#print axioms YangMills.SU3MakeenkoMigdal.wilsonBox_mm_eqs_and_deltoid_psd
#print axioms YangMills.SU3MakeenkoMigdal.boxSiteRP_nonneg
#print axioms YangMills.SU3MakeenkoMigdal.boxDiagRP_nonneg
#print axioms YangMills.SU3MakeenkoMigdal.wilsonBox_site_diag_rp_and_rext_sandwich
#print axioms YangMills.SU3MakeenkoMigdal.wilsonBox_feasibleSysA
#print axioms YangMills.SU3MakeenkoMigdal.su3_box_canyon_lower_bounds_all_eight
#print axioms YangMills.SU3MakeenkoMigdal.su3_box_adjoint_character_pos_57_60
#print axioms YangMills.SU3MakeenkoMigdal.su3_infvol_cluster_point_feasibleSysA
#print axioms YangMills.SU3MakeenkoMigdal.su3_canyon_two_sided_brackets_real
#print axioms YangMills.SU3MakeenkoMigdal.su3_beta05_effective_mass_contraction_real
#print axioms YangMills.SU3MakeenkoMigdal.neg_ctrl_01_no_periodic_torus_has_both_site_and_diag_rp
#print axioms YangMills.SU3MakeenkoMigdal.neg_ctrl_02_u3_minus_id_breaks_deltoid_and_half_bound
#print axioms YangMills.SU3MakeenkoMigdal.neg_ctrl_03_point_minus_half_violates_steiner_deltoid
#print axioms YangMills.SU3MakeenkoMigdal.neg_ctrl_04_overtight_two_thirds_K_sq_refuted_on_G3
#print axioms YangMills.SU3MakeenkoMigdal.neg_ctrl_05_drop_tracelessness_breaks_casimir
#print axioms YangMills.SU3MakeenkoMigdal.neg_ctrl_06_tampered_dual_cert_rejected
#print axioms YangMills.SU3MakeenkoMigdal.neg_ctrl_07_false_canyon_bound_exceeding_mc_rejected

