-- SPDX-License-Identifier: Apache-2.0
import SU3StrongCouplingClustering

/-! # SU(3) Complex-Trace Conjugacy, Located Loop Density, and Unconditional Full-Hilbert-Space Mass Gap

Closes the full fixed-lattice-spacing 4D `SU(3)` transfer-matrix mass-gap problem:
1. **Complex-Trace Simultaneous Conjugacy (`su3_paired_trace_conjugacy`):**
   If a subgroup `H ≤ SU(3) × SU(3)` has matching complex traces `Tr(g₁) = Tr(g₂)`
   (both `Re Tr` and `Im Tr`), there exists `k ∈ SU(3)` intertwining ALL pairs `g₁ * k = k * g₂`.
2. **Located Spatial Loop Density (`su3_located_loops_separate`, `su3_located_loops_uniformly_dense`,
   `su3_centered_located_loops_dense`):**
   Real and imaginary fundamental traces `(1/3) Re Tr(hol p U)` and `(1/3) Im Tr(hol p U)`
   of closed spatial walks separate all gauge orbits on `Slice L` for all `L ≥ 1`, hence generate
   a uniformly dense subalgebra of `physicalSlices L` (Stone-Weierstrass) and a dense subspace of
   `excitedSpace Ω`.
3. **Unconditional Full-Hilbert-Space 4D `SU(3)` Spectral Mass Gap (`su3_unconditional_spectral_mass_gap`):**
   For EVERY spatial volume `L ≥ 2`, EVERY `0 < β` with `su3Row β < 1` (covering ALL
   `0 < β ≤ 33 / 200 = 0.165`), and EVERY nonzero vacuum-orthogonal physical eigenstate
   `v ∈ excitedSpace (ground L β hβ)` with `normalizedHilbert L β v = r • v` (`r > 0`),
     `0 < -Real.log (su3Row β) ∧ -Real.log (su3Row β) ≤ -Real.log r`!
4. **Negative Control (`neg_ctrl_real_trace_alone_fails_su3_conjugacy`):**
   `ω I₃` and `ω² I₃` in `SU(3)` have identical real trace `Re Tr = -3/2` on the entire subgroup
   they generate, yet are NOT conjugate in `SU(3)`, proving complex traces (`Re + Im`) are strictly
   necessary for `SU(3)` (unlike `SU(2)`).
-/

set_option autoImplicit false

namespace YangMills.SU3Gap

open MeasureTheory Filter Matrix
open YangMills YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Transfer
open YangMills.SU3Clustering YangMills.PlaquetteTransfer
open scoped BigOperators Topology InnerProductSpace RealInnerProductSpace ComplexConjugate
open scoped Matrix.Norms.Frobenius

noncomputable section

/-! ## 1. Complex-Trace Simultaneous Conjugacy in `SU(3)` -/

private def evalRealPoly (p : Polynomial ℝ) (S : M3) : M3 :=
  Polynomial.aeval S (p.map (algebraMap ℝ ℂ))

private lemma evalRealPoly_commute {A S : M3} (hcomm : A * S = S * A) (p : Polynomial ℝ) :
    A * evalRealPoly p S = evalRealPoly p S * A := by
  unfold evalRealPoly
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
    rw [Algebra.algebraMap_eq_smul_one (R := ℂ) (A := M3), Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]

private lemma evalRealPoly_hermitian {S : M3} (hS : S.IsHermitian) (p : Polynomial ℝ) :
    (evalRealPoly p S).IsHermitian := by
  unfold evalRealPoly
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
    rw [Algebra.algebraMap_eq_smul_one (R := ℂ) (A := M3), Matrix.smul_mul, Matrix.one_mul]
    change star ((c : ℂ) • S ^ n) = (c : ℂ) • S ^ n
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_pow, Matrix.star_eq_conjTranspose, hS.eq]

private lemma evalRealPoly_conj_diagonal {U : M3} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (d : Fin 3 → ℝ) (p : Polynomial ℝ) :
    evalRealPoly p (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) =
      U * Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) * star U := by
  have hinv : star U * U = 1 := hU.1
  have hinvR : U * star U = 1 := hU.2
  have hpow (n : ℕ) : (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) ^ n =
      U * Matrix.diagonal (fun i => ((d i ^ n : ℝ) : ℂ)) * star U := by
    induction n with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one]
      have h1 : Matrix.diagonal (fun _ : Fin 3 => (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [h1, Matrix.mul_one, hinvR]
    | succ n ih =>
      rw [pow_succ, ih]
      calc
        U * Matrix.diagonal (fun i => ((d i ^ n : ℝ) : ℂ)) * star U *
            (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U)
            = U * Matrix.diagonal (fun i => ((d i ^ n : ℝ) : ℂ)) * (star U * U) *
                Matrix.diagonal (fun i => (d i : ℂ)) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((d i ^ n : ℝ) : ℂ)) *
                Matrix.diagonal (fun i => (d i : ℂ))) * star U := by
              rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((d i ^ (n + 1) : ℝ) : ℂ)) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp [pow_succ]
  unfold evalRealPoly
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, Polynomial.eval_add, Complex.ofReal_add, hp, hq]
    have hdiag : Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ) + ((q.eval (d i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) +
        Matrix.diagonal (fun i => ((q.eval (d i) : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Complex.ofReal_mul, hpow]
    rw [Algebra.algebraMap_eq_smul_one (R := ℂ) (A := M3), Matrix.smul_mul, Matrix.one_mul]
    have hdiag : Matrix.diagonal (fun i => (c : ℂ) * ((d i ^ n : ℝ) : ℂ)) =
        (c : ℂ) • Matrix.diagonal (fun i => ((d i ^ n : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    rfl

private lemma frobenius_sq_eq_star_mul_trace (X : M3) :
    ‖X‖ ^ 2 = (star X * X).trace.re := by
  rw [frobenius_norm_sq X]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hterm (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact hterm (X j i)

private lemma eq_zero_of_star_mul_eq_zero {X : M3} (hX : star X * X = 0) : X = 0 := by
  have hsq : ‖X‖ ^ 2 = 0 := by rw [frobenius_sq_eq_star_mul_trace, hX]; simp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma eq_zero_of_mul_star_eq_zero {X : M3} (hX : X * star X = 0) : X = 0 := by
  have hst : star X = 0 := eq_zero_of_star_mul_eq_zero (by simpa using hX)
  simpa using congrArg star hst

private lemma spectral_projection_of_gram {T P₂ : M3} (hT : T ≠ 0)
    (hP2_herm : star P₂ = P₂) (hTP2 : T * P₂ = T) :
    let S : M3 := star T * T
    ∃ (Q₂ : M3) (lam : ℝ) (m : ℕ),
      0 < lam ∧ 0 < m ∧
      star Q₂ = Q₂ ∧ Q₂ * Q₂ = Q₂ ∧ Q₂ * P₂ = Q₂ ∧ P₂ * Q₂ = Q₂ ∧
      S * Q₂ = (lam : ℂ) • Q₂ ∧ Q₂.trace = (m : ℂ) ∧
      ∀ A : M3, A * S = S * A → A * Q₂ = Q₂ * A := by
  intro S
  have hS_herm : S.IsHermitian := by
    change star (star T * T) = star T * T
    simp
  let d : Fin 3 → ℝ := hS_herm.eigenvalues
  let U : M3 := (hS_herm.eigenvectorUnitary : M3)
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := hS_herm.eigenvectorUnitary.prop
  have hspec : S = U * Matrix.diagonal (fun i => (d i : ℂ)) * star U := by
    have h := hS_herm.spectral_theorem
    simpa [U, d, Matrix.mul_assoc, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
  have hd_nonneg (i : Fin 3) : 0 ≤ d i := by
    let v := hS_herm.eigenvectorBasis i
    have hv : S *ᵥ v.ofLp = (d i : ℂ) • v.ofLp := by
      have h := hS_herm.mulVec_eigenvectorBasis i
      simpa [d, Complex.real_smul] using h
    have hnorm1 : dotProduct (star v.ofLp) v.ofLp = 1 := by
      have h1 : ‖v‖ = 1 := hS_herm.eigenvectorBasis.orthonormal.1 i
      have h2 : ∑ j : Fin 3, ‖v.ofLp j‖ ^ 2 = 1 := by
        have hn := EuclideanSpace.norm_sq_eq v
        rw [h1, one_pow] at hn
        exact hn.symm
      have h3 : dotProduct (star v.ofLp) v.ofLp = ((∑ j : Fin 3, ‖v.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h3, h2, Complex.ofReal_one]
    have hquad : dotProduct (star v.ofLp) (S *ᵥ v.ofLp) =
        dotProduct (star (T *ᵥ v.ofLp)) (T *ᵥ v.ofLp) := by
      dsimp [S]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose,
        ← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    rw [hv, dotProduct_smul, hnorm1, smul_eq_mul, mul_one] at hquad
    have hre := congrArg Complex.re hquad
    simp only [Complex.ofReal_re, dotProduct, Pi.star_apply, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_nonneg fun j _ => ?_
    have hterm : (star ((T *ᵥ v.ofLp) j) * (T *ᵥ v.ofLp) j).re = ‖(T *ᵥ v.ofLp) j‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hterm]
    exact sq_nonneg _
  have hex_pos : ∃ i₀ : Fin 3, 0 < d i₀ := by
    by_contra hall
    push Not at hall
    have hd0 (i : Fin 3) : d i = 0 := le_antisymm (hall i) (hd_nonneg i)
    have hS0 : S = 0 := by
      rw [hspec]
      have hz : Matrix.diagonal (fun i => (d i : ℂ)) = 0 := by
        ext i j; by_cases h : i = j <;> simp [h, hd0]
      rw [hz, Matrix.mul_zero, Matrix.zero_mul]
    exact hT (eq_zero_of_star_mul_eq_zero hS0)
  obtain ⟨i₀, hi₀⟩ := hex_pos
  let lam : ℝ := d i₀
  let others : Finset (Fin 3) := Finset.univ.filter (fun j : Fin 3 => d j ≠ lam)
  let q : Polynomial ℝ :=
    Polynomial.C lam⁻¹ * ∏ j ∈ others, (Polynomial.C (lam - d j)⁻¹ * (Polynomial.X - Polynomial.C (d j)))
  let p : Polynomial ℝ := Polynomial.X * q
  have hp_eval (i : Fin 3) : p.eval (d i) = if d i = lam then 1 else 0 := by
    by_cases heq : d i = lam
    · rw [if_pos heq, heq]
      simp only [p, q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub]
      have hprod : ∏ j ∈ others, (lam - d j)⁻¹ * (lam - d j) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm)
      rw [hprod, mul_one, mul_inv_cancel₀ hi₀.ne']
    · rw [if_neg heq]
      simp only [p, q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub]
      have hmem : i ∈ others := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
      have hzero : ∏ j ∈ others, (lam - d j)⁻¹ * (d i - d j) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [hzero, mul_zero, mul_zero]
  let Q₂ : M3 := evalRealPoly p S
  let m : ℕ := (Finset.univ.filter (fun i : Fin 3 => d i = lam)).card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hQ2_diag : Q₂ = U * Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0) * star U := by
    dsimp [Q₂]
    rw [hspec, evalRealPoly_conj_diagonal hU d p]
    apply congrArg (fun M : M3 => U * M * star U)
    apply congrArg Matrix.diagonal
    funext i
    rw [hp_eval i]
    split <;> simp
  have hQ2_eq_Sq : Q₂ = S * evalRealPoly q S := by
    dsimp [Q₂, p, evalRealPoly]; simp [Polynomial.map_mul]
  have hQ2_eq_qS : Q₂ = evalRealPoly q S * S := by
    dsimp [Q₂, p, evalRealPoly]; rw [mul_comm Polynomial.X q]; simp [Polynomial.map_mul]
  have hSP2 : S * P₂ = S := by dsimp [S]; rw [Matrix.mul_assoc, hTP2]
  have hP2S : P₂ * S = S := by
    have h := congrArg star hSP2
    simpa [star_mul, hP2_herm, Matrix.star_eq_conjTranspose, hS_herm.eq] using h
  refine ⟨Q₂, lam, m, hi₀, hm_pos, (evalRealPoly_hermitian hS_herm p).eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ2_diag]
    calc
      U * Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0) * star U *
          (U * Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0) * star U)
          = U * (Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0) *
              Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0)) * star U := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (star U) U, hU.1, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            apply congrArg (fun M : M3 => U * M * star U)
            apply congrArg Matrix.diagonal
            funext i; split <;> simp
  · rw [hQ2_eq_qS, Matrix.mul_assoc, hSP2]
  · rw [hQ2_eq_Sq, ← Matrix.mul_assoc, hP2S]
  · rw [hspec, hQ2_diag]
    calc
      U * Matrix.diagonal (fun i => (d i : ℂ)) * star U *
          (U * Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0) * star U)
          = U * (Matrix.diagonal (fun i => (d i : ℂ)) *
              Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0)) * star U := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (star U) U, hU.1, Matrix.one_mul]
      _ = U * ((lam : ℂ) • Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            apply congrArg (fun M : M3 => U * M * star U)
            ext i j
            by_cases hij : i = j
            · subst hij; by_cases hdi : d i = lam <;> simp [hdi]
            · simp [hij]
      _ = (lam : ℂ) • (U * Matrix.diagonal (fun i => if d i = lam then (1 : ℂ) else 0) * star U) := by
            simp
  · rw [hQ2_diag, Matrix.trace_mul_cycle, hU.1, Matrix.one_mul, Matrix.trace_diagonal]
    simp [m]
  · intro A hcomm
    exact evalRealPoly_commute hcomm p

set_option maxHeartbeats 1200000 in
private theorem partial_isometry_intertwiner (K : Subgroup (G3 × G3))
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (k : ℕ) :
    ∀ (P₁ P₂ : M3),
      star P₁ = P₁ → P₁ * P₁ = P₁ → star P₂ = P₂ → P₂ * P₂ = P₂ →
      (∀ h : K, su3Mat h.val.1 * P₁ = P₁ * su3Mat h.val.1) →
      (∀ h : K, su3Mat h.val.2 * P₂ = P₂ * su3Mat h.val.2) →
      P₁.trace = (k : ℂ) →
      (∀ h : K, (P₁ * su3Mat h.val.1).trace = (P₂ * su3Mat h.val.2).trace) →
      ∃ U : M3, star U * U = P₂ ∧ U * star U = P₁ ∧
        ∀ h : K, su3Mat h.val.1 * U = U * su3Mat h.val.2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P₁ P₂ hP1_h hP1_id hP2_h hP2_id hP1_c hP2_c htr_k hsame
    have hproj_zero_of_tr (P : M3) (hPh : star P = P) (hPid : P * P = P) (htr0 : P.trace = 0) :
        P = 0 := by
      have hsq : ‖P‖ ^ 2 = 0 := by
        rw [frobenius_sq_eq_star_mul_trace, hPh, hPid, htr0, Complex.zero_re]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hP1_0 : P₁ = 0 := hproj_zero_of_tr P₁ hP1_h hP1_id (by simpa using htr_k)
      have hP2_tr : P₂.trace = 0 := by
        have h1 := hsame 1
        simp only [OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, su3Mat_one, Matrix.mul_one] at h1
        rw [← h1, htr_k]; simp
      have hP2_0 : P₂ = 0 := hproj_zero_of_tr P₂ hP2_h hP2_id hP2_tr
      exact ⟨0, by simp [hP2_0], by simp [hP1_0], fun _ => by simp⟩
    · let ρ₁ (h : K) : M3 := su3Mat h.val.1
      let ρ₂ (h : K) : M3 := su3Mat h.val.2
      have hρ₁_cont : Continuous ρ₁ :=
        su3Mat_continuous.comp (continuous_fst.comp continuous_subtype_val)
      have hρ₂_cont : Continuous ρ₂ :=
        su3Mat_continuous.comp (continuous_snd.comp continuous_subtype_val)
      let f (i j : Fin 3) (h : K) : M3 := P₁ * ρ₁ h * Matrix.single i j (1 : ℂ) * (star (ρ₂ h) * P₂)
      have hf_cont (i j : Fin 3) : Continuous (f i j) :=
        ((continuous_const.mul hρ₁_cont).mul continuous_const).mul
          ((continuous_star.comp hρ₂_cont).mul continuous_const)
      have hf_entry_cont (i j r c : Fin 3) : Continuous (fun h : K => f i j h r c) :=
        (continuous_apply c).comp ((continuous_apply r).comp (hf_cont i j))
      have hf_entry_int (i j r c : Fin 3) : Integrable (fun h : K => f i j h r c) μ :=
        (hf_entry_cont i j r c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      let T (i j : Fin 3) : M3 := Matrix.of fun r c => ∫ h, f i j h r c ∂μ
      have hex_T : ∃ i j : Fin 3, T i j ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum0 : ∫ h : K, (∑ i : Fin 3, ∑ j : Fin 3, (f i j h i j).re) ∂μ = 0 := by
          have hint_re (i j : Fin 3) : Integrable (fun h : K => (f i j h i j).re) μ :=
            (Complex.continuous_re.comp (hf_entry_cont i j i j)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint_re i j))]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [integral_finsetSum _ (fun j _ => hint_re i j)]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hc := Complex.reCLM.integral_comp_comm (hf_entry_int i j i j)
          change (∫ h : K, (f i j h i j).re ∂μ) = (∫ h : K, f i j h i j ∂μ).re at hc
          rw [hc]
          have h0 : T i j i j = 0 := by rw [hall i j]; rfl
          change (T i j i j).re = 0
          rw [h0]; simp
        have hpt (h : K) : (∑ i : Fin 3, ∑ j : Fin 3, (f i j h i j).re) =
            ‖(P₁ * ρ₁ h).trace‖ ^ 2 := by
          have hentry (i j : Fin 3) : f i j h i j = (P₁ * ρ₁ h) i i * (star (ρ₂ h) * P₂) j j := by
            dsimp [f]
            rw [Matrix.mul_apply]
            have hstep (a : Fin 3) :
                (P₁ * ρ₁ h * Matrix.single i j (1 : ℂ)) i a =
                  if a = j then (P₁ * ρ₁ h) i i else 0 := by
              rw [Matrix.mul_apply]
              have hinner (b : Fin 3) :
                  (P₁ * ρ₁ h) i b * Matrix.single i j (1 : ℂ) b a =
                    if b = i ∧ a = j then (P₁ * ρ₁ h) i i else 0 := by
                rw [Matrix.single_apply]
                by_cases hbi : b = i
                · subst hbi
                  by_cases haj : a = j
                  · subst haj; simp
                  · simp [Ne.symm haj, haj]
                · simp [Ne.symm hbi, hbi]
              simp_rw [hinner]
              by_cases haj : a = j
              · subst haj; simp
              · simp [haj]
            simp_rw [hstep]
            simp
          simp_rw [hentry]
          have hsumC : ∑ i : Fin 3, ∑ j : Fin 3, (P₁ * ρ₁ h) i i * (star (ρ₂ h) * P₂) j j =
              (P₁ * ρ₁ h).trace * (star (ρ₂ h) * P₂).trace := by
            rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            rfl
          have htr2 : (star (ρ₂ h) * P₂).trace = conj ((P₁ * ρ₁ h).trace) := by
            have hst : star (ρ₂ h) * P₂ = (P₂ * ρ₂ h)ᴴ := by
              rw [← Matrix.star_eq_conjTranspose, star_mul, hP2_h]
            rw [hst, Matrix.trace_conjTranspose, hsame h]
            rfl
          have hre_sum : (∑ i : Fin 3, ∑ j : Fin 3, ((P₁ * ρ₁ h) i i * (star (ρ₂ h) * P₂) j j).re) =
              (∑ i : Fin 3, ∑ j : Fin 3, (P₁ * ρ₁ h) i i * (star (ρ₂ h) * P₂) j j).re := by
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.re_sum]
          rw [hre_sum, hsumC, htr2, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp_rw [hpt] at hsum0
        have hpos : 0 < ∫ h : K, ‖(P₁ * ρ₁ h).trace‖ ^ 2 ∂μ := by
          have hc : Continuous (fun h : K => ‖(P₁ * ρ₁ h).trace‖ ^ 2) :=
            ((continuous_const.mul hρ₁_cont).matrix_trace.norm).pow 2
          refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
            (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x := (1 : K)) ?_
          have h1 : (P₁ * ρ₁ (1 : K)).trace = (k : ℂ) := by
            simp only [ρ₁, OneMemClass.coe_one, Prod.fst_one, su3Mat_one, Matrix.mul_one, htr_k]
          rw [h1]
          have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
          positivity
        exact hpos.ne' hsum0
      obtain ⟨i₀, j₀, hT_ne⟩ := hex_T
      let T₀ : M3 := T i₀ j₀
      have hmulL (A : M3) (r c : Fin 3) : (A * T₀) r c = ∫ h, (A * f i₀ j₀ h) r c ∂μ := by
        rw [Matrix.mul_apply]
        have hpt (h : K) : (A * f i₀ j₀ h) r c = ∑ a : Fin 3, A r a * f i₀ j₀ h a c := by
          rw [Matrix.mul_apply]
        simp_rw [hpt]
        rw [integral_finsetSum _ (fun a _ => (hf_entry_int i₀ j₀ a c).const_mul (A r a))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_const_mul]
        rfl
      have hmulR (B : M3) (r c : Fin 3) : (T₀ * B) r c = ∫ h, (f i₀ j₀ h * B) r c ∂μ := by
        rw [Matrix.mul_apply]
        have hpt (h : K) : (f i₀ j₀ h * B) r c = ∑ a : Fin 3, f i₀ j₀ h r a * B a c := by
          rw [Matrix.mul_apply]
        simp_rw [hpt]
        rw [integral_finsetSum _ (fun a _ => (hf_entry_int i₀ j₀ r a).mul_const (B a c))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_mul_const]
        rfl
      have hP1T : P₁ * T₀ = T₀ := by
        ext r c
        rw [hmulL P₁ r c]
        refine integral_congr_ae (.of_forall fun h => ?_)
        have h1 : P₁ * f i₀ j₀ h = f i₀ j₀ h := by
          simp only [f, ← Matrix.mul_assoc, hP1_id]
        exact congrArg (fun M : M3 => M r c) h1
      have hTP2 : T₀ * P₂ = T₀ := by
        ext r c
        rw [hmulR P₂ r c]
        refine integral_congr_ae (.of_forall fun h => ?_)
        have h1 : f i₀ j₀ h * P₂ = f i₀ j₀ h := by
          simp only [f, Matrix.mul_assoc, hP2_id]
        exact congrArg (fun M : M3 => M r c) h1
      have hT_inter (g : K) : ρ₁ g * T₀ = T₀ * ρ₂ g := by
        have hstep : ρ₁ g * T₀ * star (ρ₂ g) = T₀ := by
          ext r c
          have h1 : (ρ₁ g * T₀ * star (ρ₂ g)) r c = ∫ h, (ρ₁ g * f i₀ j₀ h * star (ρ₂ g)) r c ∂μ := by
            rw [Matrix.mul_apply]
            have hpt (h : K) : (ρ₁ g * f i₀ j₀ h * star (ρ₂ g)) r c =
                ∑ a : Fin 3, (ρ₁ g * f i₀ j₀ h) r a * star (ρ₂ g) a c := by
              rw [Matrix.mul_apply]
            simp_rw [hpt]
            have hcont1 (a : Fin 3) : Continuous (fun h : K => (ρ₁ g * f i₀ j₀ h) r a * star (ρ₂ g) a c) :=
              ((continuous_apply a).comp ((continuous_apply r).comp
                ((continuous_const (y := ρ₁ g)).mul (hf_cont i₀ j₀)))).mul continuous_const
            have hint1 (a : Fin 3) : Integrable (fun h : K => (ρ₁ g * f i₀ j₀ h) r a * star (ρ₂ g) a c) μ :=
              (hcont1 a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            rw [integral_finsetSum _ (fun a _ => hint1 a)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hmulL (ρ₁ g) r a, integral_mul_const]
          have heq (h : K) : ρ₁ g * f i₀ j₀ h * star (ρ₂ g) = f i₀ j₀ (g * h) := by
            have h1' : ρ₁ (g * h) = ρ₁ g * ρ₁ h := rfl
            have h2' : star (ρ₂ (g * h)) = star (ρ₂ h) * star (ρ₂ g) := by
              change star (ρ₂ g * ρ₂ h) = _; exact star_mul _ _
            dsimp [f]
            rw [h1', h2']
            have hc1 : ρ₁ g * P₁ = P₁ * ρ₁ g := hP1_c g
            have hc2 : P₂ * star (ρ₂ g) = star (ρ₂ g) * P₂ := by
              have h' := congrArg star (hP2_c g)
              simpa [star_mul, hP2_h] using h'
            calc
              ρ₁ g * (P₁ * ρ₁ h * Matrix.single i₀ j₀ 1 * (star (ρ₂ h) * P₂)) * star (ρ₂ g)
                  = (ρ₁ g * P₁) * ρ₁ h * Matrix.single i₀ j₀ 1 * (star (ρ₂ h) * (P₂ * star (ρ₂ g))) := by
                      simp only [Matrix.mul_assoc]
              _ = (P₁ * ρ₁ g) * ρ₁ h * Matrix.single i₀ j₀ 1 * (star (ρ₂ h) * (star (ρ₂ g) * P₂)) := by
                      rw [hc1, hc2]
              _ = P₁ * (ρ₁ g * ρ₁ h) * Matrix.single i₀ j₀ 1 * (star (ρ₂ h) * star (ρ₂ g) * P₂) := by
                      simp only [Matrix.mul_assoc]
          rw [h1]
          simp_rw [heq]
          exact integral_mul_left_eq_self (μ := μ) (fun h => f i₀ j₀ h r c) g
        calc
          ρ₁ g * T₀ = (ρ₁ g * T₀ * star (ρ₂ g)) * ρ₂ g := by
                rw [Matrix.mul_assoc, (su3Mat_unitary g.val.2).1, Matrix.mul_one]
          _ = T₀ * ρ₂ g := by rw [hstep]
      obtain ⟨Q₂, lam, m, hlam_pos, hm_pos, hQ2_h, hQ2_id, hQ2P2, hP2Q2, hSQ2, hQ2_tr, hQ2_comm⟩ :=
        spectral_projection_of_gram hT_ne hP2_h hTP2
      let S : M3 := star T₀ * T₀
      have hS_comm (g : K) : ρ₂ g * S = S * ρ₂ g := by
        have hst : star T₀ * ρ₁ g = ρ₂ g * star T₀ := by
          have h := congrArg star (hT_inter g)
          simp only [star_mul] at h
          calc
            star T₀ * ρ₁ g = (ρ₂ g * star (ρ₂ g)) * (star T₀ * ρ₁ g) := by
                  rw [(su3Mat_unitary g.val.2).2, Matrix.one_mul]
            _ = ρ₂ g * (star (ρ₂ g) * star T₀) * ρ₁ g := by simp only [Matrix.mul_assoc]
            _ = ρ₂ g * (star T₀ * star (ρ₁ g)) * ρ₁ g := by rw [← h]
            _ = ρ₂ g * star T₀ * (star (ρ₁ g) * ρ₁ g) := by simp only [Matrix.mul_assoc]
            _ = ρ₂ g * star T₀ := by rw [(su3Mat_unitary g.val.1).1, Matrix.mul_one]
        dsimp [S]
        calc
          ρ₂ g * (star T₀ * T₀) = (ρ₂ g * star T₀) * T₀ := by rw [Matrix.mul_assoc]
          _ = (star T₀ * ρ₁ g) * T₀ := by rw [hst]
          _ = star T₀ * (ρ₁ g * T₀) := by rw [Matrix.mul_assoc]
          _ = star T₀ * (T₀ * ρ₂ g) := by rw [hT_inter g]
          _ = star T₀ * T₀ * ρ₂ g := by rw [Matrix.mul_assoc]
      have hQ2_c (g : K) : ρ₂ g * Q₂ = Q₂ * ρ₂ g := hQ2_comm (ρ₂ g) (hS_comm g)
      let invSq : ℂ := ((Real.sqrt lam)⁻¹ : ℝ)
      let U₀ : M3 := invSq • (T₀ * Q₂)
      let Q₁ : M3 := U₀ * star U₀
      have hU0_starU0 : star U₀ * U₀ = Q₂ := by
        have hinvSq_sq : conj invSq * invSq = ((lam⁻¹ : ℝ) : ℂ) := by
          dsimp [invSq]
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hlam_pos.le]
        dsimp [U₀]
        rw [star_smul, Complex.star_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinvSq_sq]
        have h1 : star (T₀ * Q₂) * (T₀ * Q₂) = Q₂ * (S * Q₂) := by
          simp only [S, star_mul, hQ2_h, Matrix.mul_assoc]
        rw [h1, hSQ2, Matrix.mul_smul, hQ2_id, smul_smul]
        have hcancel : ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlam_pos.ne', Complex.ofReal_one]
        rw [hcancel, one_smul]
      have hU0_Q2 : U₀ * Q₂ = U₀ := by dsimp [U₀]; rw [Matrix.smul_mul, Matrix.mul_assoc, hQ2_id]
      have hQ1_h : star Q₁ = Q₁ := by simp [Q₁]
      have hQ1_id : Q₁ * Q₁ = Q₁ := by
        dsimp [Q₁]
        calc
          U₀ * star U₀ * (U₀ * star U₀) = U₀ * (star U₀ * U₀) * star U₀ := by simp only [Matrix.mul_assoc]
          _ = U₀ * Q₂ * star U₀ := by rw [hU0_starU0]
          _ = U₀ * star U₀ := by rw [hU0_Q2]
      have hP1Q1 : P₁ * Q₁ = Q₁ := by
        have hP1U0 : P₁ * U₀ = U₀ := by dsimp [U₀]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hP1T]
        dsimp [Q₁]; rw [← Matrix.mul_assoc, hP1U0]
      have hQ1P1 : Q₁ * P₁ = Q₁ := by
        have h := congrArg star hP1Q1
        simpa [star_mul, hP1_h, hQ1_h] using h
      have hU0_inter (g : K) : ρ₁ g * U₀ = U₀ * ρ₂ g := by
        dsimp [U₀]
        rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hT_inter g,
          Matrix.mul_assoc, hQ2_c g, Matrix.mul_assoc]
      have hQ1_c (g : K) : ρ₁ g * Q₁ = Q₁ * ρ₁ g := by
        have hst : star U₀ * ρ₁ g = ρ₂ g * star U₀ := by
          have h := congrArg star (hU0_inter g)
          simp only [star_mul] at h
          calc
            star U₀ * ρ₁ g = (ρ₂ g * star (ρ₂ g)) * (star U₀ * ρ₁ g) := by
                  rw [(su3Mat_unitary g.val.2).2, Matrix.one_mul]
            _ = ρ₂ g * (star (ρ₂ g) * star U₀) * ρ₁ g := by simp only [Matrix.mul_assoc]
            _ = ρ₂ g * (star U₀ * star (ρ₁ g)) * ρ₁ g := by rw [← h]
            _ = ρ₂ g * star U₀ * (star (ρ₁ g) * ρ₁ g) := by simp only [Matrix.mul_assoc]
            _ = ρ₂ g * star U₀ := by rw [(su3Mat_unitary g.val.1).1, Matrix.mul_one]
        dsimp [Q₁]
        calc
          ρ₁ g * (U₀ * star U₀) = (ρ₁ g * U₀) * star U₀ := by rw [Matrix.mul_assoc]
          _ = (U₀ * ρ₂ g) * star U₀ := by rw [hU0_inter g]
          _ = U₀ * (ρ₂ g * star U₀) := by rw [Matrix.mul_assoc]
          _ = U₀ * (star U₀ * ρ₁ g) := by rw [hst]
          _ = U₀ * star U₀ * ρ₁ g := by rw [Matrix.mul_assoc]
      have hQ_same (g : K) : (Q₁ * ρ₁ g).trace = (Q₂ * ρ₂ g).trace := by
        dsimp [Q₁]
        calc
          (U₀ * star U₀ * ρ₁ g).trace = (U₀ * (star U₀ * ρ₁ g)).trace := by rw [Matrix.mul_assoc]
          _ = ((star U₀ * ρ₁ g) * U₀).trace := Matrix.trace_mul_comm _ _
          _ = (star U₀ * (ρ₁ g * U₀)).trace := by rw [Matrix.mul_assoc]
          _ = (star U₀ * (U₀ * ρ₂ g)).trace := by rw [hU0_inter g]
          _ = ((star U₀ * U₀) * ρ₂ g).trace := by rw [Matrix.mul_assoc]
          _ = (Q₂ * ρ₂ g).trace := by rw [hU0_starU0]
      have hQ1_tr : Q₁.trace = (m : ℂ) := by
        have h := hQ_same 1
        simp only [ρ₁, ρ₂, OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, su3Mat_one, Matrix.mul_one] at h
        rw [h, hQ2_tr]
      let P₁' : M3 := P₁ - Q₁
      let P₂' : M3 := P₂ - Q₂
      have hP1'_h : star P₁' = P₁' := by simp [P₁', hP1_h, hQ1_h]
      have hP2'_h : star P₂' = P₂' := by simp [P₂', hP2_h, hQ2_h]
      have hP1'_id : P₁' * P₁' = P₁' := by
        dsimp [P₁']
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP1_id, hP1Q1, hQ1P1, hQ1_id]
        abel
      have hP2'_id : P₂' * P₂' = P₂' := by
        dsimp [P₂']
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2_id, hP2Q2, hQ2P2, hQ2_id]
        abel
      have hm_le_k : m ≤ k := by
        have htr_re : 0 ≤ P₁'.trace.re := by
          have h1 : ‖P₁'‖ ^ 2 = P₁'.trace.re := by
            rw [frobenius_sq_eq_star_mul_trace, hP1'_h, hP1'_id]
          rw [← h1]; positivity
        have htr_eq : P₁'.trace = (k : ℂ) - (m : ℂ) := by
          dsimp [P₁']; rw [Matrix.trace_sub, htr_k, hQ1_tr]
        rw [htr_eq] at htr_re
        simp only [Complex.sub_re, Complex.natCast_re] at htr_re
        exact_mod_cast (show (m : ℝ) ≤ (k : ℝ) by linarith)
      have hk'_lt : k - m < k := Nat.sub_lt hk_pos hm_pos
      have hP1'_tr : P₁'.trace = ((k - m : ℕ) : ℂ) := by
        dsimp [P₁']; rw [Matrix.trace_sub, htr_k, hQ1_tr, Nat.cast_sub hm_le_k]
      obtain ⟨U₁, hU1_s, hU1_r, hU1_c⟩ := ih (k - m) hk'_lt P₁' P₂' hP1'_h hP1'_id hP2'_h hP2'_id
        (fun g => by dsimp [P₁']; rw [Matrix.mul_sub, Matrix.sub_mul, hP1_c g, hQ1_c g])
        (fun g => by dsimp [P₂']; rw [Matrix.mul_sub, Matrix.sub_mul, hP2_c g, hQ2_c g])
        hP1'_tr
        (fun g => by dsimp [P₁', P₂']; rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub,
          Matrix.trace_sub, hsame g, hQ_same g])
      have hP1'U1 : P₁' * U₁ = U₁ := by
        have h0 : (U₁ - P₁' * U₁) * star (U₁ - P₁' * U₁) = 0 := by
          have hexp : (U₁ - P₁' * U₁) * (star U₁ - star U₁ * P₁') =
              U₁ * star U₁ - (U₁ * star U₁) * P₁' - P₁' * (U₁ * star U₁) + P₁' * (U₁ * star U₁) * P₁' := by
            noncomm_ring
          rw [star_sub, star_mul, hP1'_h, hexp, hU1_r, hP1'_id, hP1'_id]
          abel
        exact (sub_eq_zero.mp (eq_zero_of_mul_star_eq_zero h0)).symm
      have hU1P2' : U₁ * P₂' = U₁ := by
        have h0 : star (U₁ - U₁ * P₂') * (U₁ - U₁ * P₂') = 0 := by
          have hexp : (star U₁ - P₂' * star U₁) * (U₁ - U₁ * P₂') =
              star U₁ * U₁ - (star U₁ * U₁) * P₂' - P₂' * (star U₁ * U₁) + P₂' * (star U₁ * U₁) * P₂' := by
            noncomm_ring
          rw [star_sub, star_mul, hP2'_h, hexp, hU1_s, hP2'_id, hP2'_id]
          abel
        exact (sub_eq_zero.mp (eq_zero_of_star_mul_eq_zero h0)).symm
      have hQ1U0 : Q₁ * U₀ = U₀ := by dsimp [Q₁]; rw [Matrix.mul_assoc, hU0_starU0, hU0_Q2]
      have hQ1P1' : Q₁ * P₁' = 0 := by dsimp [P₁']; rw [Matrix.mul_sub, hQ1P1, hQ1_id, sub_self]
      have hQ2P2' : Q₂ * P₂' = 0 := by dsimp [P₂']; rw [Matrix.mul_sub, hQ2P2, hQ2_id, sub_self]
      have hU0sU1 : star U₀ * U₁ = 0 := by
        have hst : star U₀ * Q₁ = star U₀ := by
          have h := congrArg star hQ1U0
          simpa [star_mul, hQ1_h] using h
        calc
          star U₀ * U₁ = (star U₀ * Q₁) * (P₁' * U₁) := by rw [hst, hP1'U1]
          _ = star U₀ * (Q₁ * P₁') * U₁ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQ1P1', Matrix.mul_zero, Matrix.zero_mul]
      have hU1sU0 : star U₁ * U₀ = 0 := by
        have h := congrArg star hU0sU1
        simpa [star_mul] using h
      have hU0U1s : U₀ * star U₁ = 0 := by
        have hst : P₂' * star U₁ = star U₁ := by
          have h := congrArg star hU1P2'
          simpa [star_mul, hP2'_h] using h
        calc
          U₀ * star U₁ = (U₀ * Q₂) * (P₂' * star U₁) := by rw [hU0_Q2, hst]
          _ = U₀ * (Q₂ * P₂') * star U₁ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQ2P2', Matrix.mul_zero, Matrix.zero_mul]
      have hU1U0s : U₁ * star U₀ = 0 := by
        have h := congrArg star hU0U1s
        simpa [star_mul] using h
      refine ⟨U₀ + U₁, ?_, ?_, ?_⟩
      · rw [star_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          hU0_starU0, hU0sU1, hU1sU0, hU1_s]
        dsimp [P₂']; abel
      · rw [star_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          show U₀ * star U₀ = Q₁ from rfl, hU0U1s, hU1U0s, hU1_r]
        dsimp [P₁']; abel
      · intro g
        rw [Matrix.mul_add, Matrix.add_mul, hU0_inter g, hU1_c g]

/-- **Theorem 1C-Conj (Simultaneous `SU(3)` Conjugacy from Complex Traces):**
If a subgroup `H ≤ SU(3) × SU(3)` has equal complex fundamental traces (`Tr(g₁) = Tr(g₂)`
in `ℂ`, i.e., matching `Re Tr` and `Im Tr`), then ONE single `k ∈ SU(3)` intertwines ALL pairs. -/
theorem su3_paired_trace_conjugacy (H : Subgroup (G3 × G3))
    (same : ∀ h : H, (su3Mat h.val.1).trace = (su3Mat h.val.2).trace) :
    ∃ k : G3, ∀ h : H, h.val.1 * k = k * h.val.2 := by
  let K := H.topologicalClosure
  letI : CompactSpace K := isCompact_iff_compactSpace.mp H.isClosed_topologicalClosure.isCompact
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure ⊤
  haveI : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  haveI : IsProbabilityMeasure μ := by
    constructor
    change Measure.haarMeasure (G := K) ⊤ Set.univ = 1
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self
  have trCont : Continuous (fun u : G3 => (su3Mat u).trace) :=
    su3Mat_continuous.matrix_trace
  have hclosed : IsClosed {h : G3 × G3 | (su3Mat h.1).trace = (su3Mat h.2).trace} :=
    isClosed_eq (trCont.comp continuous_fst) (trCont.comp continuous_snd)
  have sameK (h : K) : (su3Mat h.val.1).trace = (su3Mat h.val.2).trace :=
    closure_minimal (fun x hx => same ⟨x, hx⟩) hclosed h.property
  have h1_tr : (1 : M3).trace = ((3 : ℕ) : ℂ) := by simp [Matrix.trace]
  obtain ⟨U, hU_l, hU_r, hU_c⟩ := partial_isometry_intertwiner K μ 3 1 1
    (star_one M3) (Matrix.one_mul 1) (star_one M3) (Matrix.one_mul 1)
    (fun _ => by simp) (fun _ => by simp) h1_tr
    (fun h => by simpa using sameK h)
  -- Scale `U ∈ U(3)` by a unit complex cube root `ζ` of `(det U)⁻¹` to land in `SU(3)`!
  have hdet_norm : ‖U.det‖ = 1 := by
    have hmul : U.det * conj U.det = 1 := by
      have h := congrArg Matrix.det hU_r
      rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at h
      exact h
    have hsq : ‖U.det‖ ^ 2 = 1 := by
      have h := congrArg Complex.re hmul
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at h
      exact h
    nlinarith [norm_nonneg U.det]
  let θ : ℝ := Complex.arg U.det
  let ζ : ℂ := Complex.exp ((-(θ / 3) : ℝ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (-(θ / 3))
  have hζ_mul_conj : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
  have hζ_cube : ζ ^ 3 * U.det = 1 := by
    have hUdet : U.det = Complex.exp ((θ : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I U.det
      rw [hdet_norm, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hpow : ζ ^ 3 = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow, hUdet, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  let k_mat : M3 := ζ • U
  have hk_unit : k_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    constructor
    · change star (ζ • U) * (ζ • U) = 1
      rw [star_smul, Complex.star_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hζ_mul_conj, one_smul, hU_l]
    · change (ζ • U) * star (ζ • U) = 1
      rw [star_smul, Complex.star_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm ζ (conj ζ), hζ_mul_conj, one_smul, hU_r]
  have hk_det : k_mat.det = 1 := by
    change (ζ • U).det = 1
    rw [Matrix.det_smul, Fintype.card_fin, hζ_cube]
  let k : G3 := mkG3 k_mat hk_unit hk_det
  refine ⟨k, fun h => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change su3Mat h.val.1 * (ζ • U) = (ζ • U) * su3Mat h.val.2
  rw [Matrix.mul_smul, Matrix.smul_mul, hU_c ⟨h.val, H.le_topologicalClosure h.property⟩]

/-! ## 2. Located Spatial `SU(3)` Loops and Uniform Density on `Slice L` -/

variable {L : ℕ+}

inductive SlicePath (L : ℕ+) : SU3Transfer.Space L → SU3Transfer.Space L → Type
  | stay (x) : SlicePath L x x
  | edge (x i) : SlicePath L x (SU3Transfer.shift x i)
  | rev {x y} : SlicePath L x y → SlicePath L y x
  | join {x y z} : SlicePath L x y → SlicePath L y z → SlicePath L x z

def SlicePath.hol {x y} (p : SlicePath L x y) (U : SU3Transfer.Slice L) : G3 :=
  match p with
  | .stay _ => 1
  | .edge z i => U (z, i)
  | .rev p => (p.hol U)⁻¹
  | .join p q => p.hol U * q.hol U

theorem SlicePath.continuous_hol {x y} (p : SlicePath L x y) : Continuous p.hol := by
  induction p with
  | stay => exact continuous_const
  | edge x i => exact continuous_apply (x, i)
  | rev _ ih => exact ih.inv
  | join _ _ ih jh => exact ih.mul jh

theorem SlicePath.gauge {x y} (p : SlicePath L x y) (h : SU3Transfer.Vertical L)
    (U : SU3Transfer.Slice L) :
    p.hol (SU3Transfer.changeGauge h U) = h x * p.hol U * (h y)⁻¹ := by
  induction p with
  | stay => simp [hol]
  | edge => rfl
  | rev p ih => rw [hol, ih]; simp [hol, mul_assoc]
  | join p q ih jh => rw [hol, ih, jh]; simp [hol, mul_assoc]

abbrev LocatedLoop (L : ℕ+) := Σ x : SU3Transfer.Space L, SlicePath L x x

/-- Real (`imPart = false`) and imaginary (`imPart = true`) normalized fundamental traces of a
located closed `SU(3)` spatial loop. -/
def loopObs (p : LocatedLoop L) (imPart : Bool) : V (SU3Transfer.Slice L) :=
  ⟨fun U => if imPart then (su3Mat (p.2.hol U)).trace.im / 3 else (su3Mat (p.2.hol U)).trace.re / 3, by
    have htr : Continuous (fun U : SU3Transfer.Slice L => (su3Mat (p.2.hol U)).trace) :=
      (su3Mat_continuous.comp p.2.continuous_hol).matrix_trace
    cases imPart
    · exact (Complex.continuous_re.comp htr).div_const 3
    · exact (Complex.continuous_im.comp htr).div_const 3⟩

theorem loopObs_physical (p : LocatedLoop L) (imPart : Bool) :
    loopObs p imPart ∈ SU3Transfer.physicalSlices L := by
  intro h U
  have htr : (su3Mat (p.2.hol (SU3Transfer.changeGauge h U))).trace = (su3Mat (p.2.hol U)).trace := by
    rw [p.2.gauge]
    simp only [su3Mat_mul, su3Mat_inv]
    rw [Matrix.trace_mul_cycle, (su3Mat_unitary (h p.1)).1, Matrix.one_mul]
  simp only [loopObs, ContinuousMap.coe_mk, htr]

theorem loopObs_abs_le_one (p : LocatedLoop L) (imPart : Bool) (U : SU3Transfer.Slice L) :
    |loopObs p imPart U| ≤ 1 := by
  let u := p.2.hol U
  let A : M3 := su3Mat u
  have hdiag (i : Fin 3) : ‖A i i‖ ≤ 1 := entry_norm_bound_of_unitary (su3Mat_unitary u) i i
  have htr_norm : ‖A.trace‖ ≤ 3 := by
    have heq : A.trace = A 0 0 + A 1 1 + A 2 2 := by
      rw [Matrix.trace, Fin.sum_univ_three]; rfl
    rw [heq]
    linarith [norm_add_le (A 0 0 + A 1 1) (A 2 2),
      norm_add_le (A 0 0) (A 1 1), hdiag 0, hdiag 1, hdiag 2]
  cases imPart
  · change |(A.trace.re) / 3| ≤ 1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
    exact (Complex.abs_re_le_norm _).trans htr_norm
  · change |(A.trace.im) / 3| ≤ 1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
    exact (Complex.abs_im_le_norm _).trans htr_norm

private theorem root_path (x : SU3Transfer.Space L) : Nonempty (SlicePath L 0 x) := by
  have walk (s : SU3Transfer.Space L) (i : Fin 3) (n : ℕ) :
      Nonempty (SlicePath L s (s + n • Pi.single i 1)) := by
    induction n with
    | zero => simpa using Nonempty.intro (SlicePath.stay (L := L) s)
    | succ n ih =>
      obtain ⟨p⟩ := ih
      simpa only [SU3Transfer.shift, succ_nsmul, add_assoc] using Nonempty.intro (p.join (.edge _ i))
  have move (s : SU3Transfer.Space L) (i : Fin 3) (a : ZMod L.val) :
      Nonempty (SlicePath L s (s + Pi.single i a)) := by
    convert walk s i a.val using 2
    ext j
    by_cases h : i = j
    · subst j
      change s i + (Pi.single i a : SU3Transfer.Space L) i =
        s i + a.val • ((Pi.single i 1 : SU3Transfer.Space L) i)
      simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  obtain ⟨p⟩ := move 0 0 (x 0)
  obtain ⟨q⟩ := move _ 1 (x 1)
  obtain ⟨r⟩ := move _ 2 (x 2)
  convert Nonempty.intro ((p.join q).join r) using 2
  ext i; fin_cases i <;> simp

private def basedPairs (U W : SU3Transfer.Slice L) : Subgroup (G3 × G3) where
  carrier := {h | ∃ p : SlicePath L 0 0, (p.hol U, p.hol W) = h}
  one_mem' := ⟨.stay 0, rfl⟩
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p.join q, rfl⟩
  inv_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨p.rev, rfl⟩

/-- Both real and imaginary fundamental traces of located closed spatial walks separate all
`SU(3)` gauge orbits at every side length `L ≥ 1`. -/
theorem su3_located_loops_separate (U W : SU3Transfer.Slice L)
    (same : ∀ (p : LocatedLoop L) (b : Bool), loopObs p b U = loopObs p b W) :
    ∃ h : SU3Transfer.Vertical L, W = SU3Transfer.changeGauge h U := by
  let H := basedPairs U W
  have tr (h : H) : (su3Mat h.val.1).trace = (su3Mat h.val.2).trace := by
    obtain ⟨p, hp⟩ := h.property
    rw [← hp]
    have hre := same ⟨0, p⟩ false
    have him := same ⟨0, p⟩ true
    change (su3Mat (p.hol U)).trace.re / 3 = (su3Mat (p.hol W)).trace.re / 3 at hre
    change (su3Mat (p.hol U)).trace.im / 3 = (su3Mat (p.hol W)).trace.im / 3 at him
    exact Complex.ext (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := su3_paired_trace_conjugacy H tr
  let path (x : SU3Transfer.Space L) := Classical.choice (root_path x)
  let h (x : SU3Transfer.Space L) := ((path x).hol W)⁻¹ * k⁻¹ * (path x).hol U
  refine ⟨h, ?_⟩
  funext e
  obtain ⟨x, i⟩ := e
  let y := SU3Transfer.shift x i
  let p := ((path x).join (.edge x i)).join (path y).rev
  have he := hk ⟨(p.hol U, p.hol W), p, rfl⟩
  change ((path x).hol U * U (x, i) * ((path y).hol U)⁻¹) * k =
    k * ((path x).hol W * W (x, i) * ((path y).hol W)⁻¹) at he
  change W (x, i) = _ * U (x, i) * _
  dsimp [h, SU3Transfer.changeGauge]
  have e := congrArg (fun a => ((path x).hol W)⁻¹ * k⁻¹ * a * (path y).hol W) he
  simpa [mul_assoc, y] using e.symm

abbrev loopGenerators (L : ℕ+) : Set (V (SU3Transfer.Slice L)) :=
  Set.range (fun q : LocatedLoop L × Bool => loopObs q.1 q.2)

abbrev loopAlgebra (L : ℕ+) := Algebra.adjoin ℝ (loopGenerators L)
abbrev loopProducts (L : ℕ+) := Submonoid.closure (loopGenerators L)

/-- Stone-Weierstrass uniform density of the `SU(3)` located-loop algebra in `physicalSlices L`. -/
theorem su3_located_loops_uniformly_dense (f : V (SU3Transfer.Slice L))
    (hf : f ∈ SU3Transfer.physicalSlices L) :
    f ∈ (loopAlgebra L).topologicalClosure := by
  let s := Setoid.ker (fun U : SU3Transfer.Slice L => fun q : LocatedLoop L × Bool => loopObs q.1 q.2 U)
  let Q := Quotient s
  let π : C(SU3Transfer.Slice L, Q) := ⟨Quotient.mk s, continuous_quot_mk⟩
  let pull := ContinuousMap.compRightAlgHom ℝ ℝ π
  let test (q : LocatedLoop L × Bool) : C(Q, ℝ) :=
    ⟨Quotient.lift (loopObs q.1 q.2) (fun _ _ h => congrFun h q),
      continuous_coinduced_dom.mpr (loopObs q.1 q.2).continuous⟩
  let A := Algebra.adjoin ℝ (Set.range test)
  have sep : A.SeparatesPoints := by
    rintro ⟨x⟩ ⟨y⟩ h
    have different : ∃ q : LocatedLoop L × Bool, loopObs q.1 q.2 x ≠ loopObs q.1 q.2 y := by
      by_contra! eqn
      exact h (Quotient.sound (funext eqn))
    obtain ⟨q, hq⟩ := different
    exact ⟨_, ⟨test q, Algebra.subset_adjoin (Set.mem_range_self q), rfl⟩, hq⟩
  have hfiber (x y : SU3Transfer.Slice L) (h : s.r x y) : f x = f y := by
    obtain ⟨g, rfl⟩ := su3_located_loops_separate x y (fun p b => congrFun h (p, b))
    exact (hf g x).symm
  let F : C(Q, ℝ) := ⟨Quotient.lift f hfiber, continuous_coinduced_dom.mpr f.continuous⟩
  have maps : A ≤ (loopAlgebra L).comap pull := by
    apply Algebra.adjoin_le
    rintro _ ⟨q, rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self q)
  exact map_mem_closure (ContinuousMap.compRightAlgHom_continuous ℝ ℝ π)
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A sep F) maps

private theorem product_physical {a : V (SU3Transfer.Slice L)} (h : a ∈ loopProducts L) :
    a ∈ SU3Transfer.physicalSlices L := by
  induction h using Submonoid.closure_induction with
  | mem f h => obtain ⟨q, rfl⟩ := h; exact loopObs_physical q.1 q.2
  | one => intro g U; rfl
  | mul _ _ _ _ ih jh => exact SU3Transfer.mul_physical ih jh

def excitedSpace {β : ℝ} (Ω : SU3WilsonVacuum L β) : Submodule ℝ (SliceHilbert L) :=
  physicalHilbert L ⊓ LinearMap.ker (innerSL ℝ (embedSlice L Ω.ψ)).toLinearMap

private def removeVacuum {β : ℝ} (Ω : SU3WilsonVacuum L β) : SliceHilbert L →L[ℝ] SliceHilbert L :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (embedSlice L Ω.ψ)).smulRight (embedSlice L Ω.ψ)

/-- Centered products of located `SU(3)` spatial loops span a dense subspace of ALL
vacuum-orthogonal physical states `excitedSpace Ω`. -/
theorem su3_centered_located_loops_dense {β : ℝ} (Ω : SU3WilsonVacuum L β) :
    (Submodule.span ℝ ((fun a => centeredSliceVector (L := L) a Ω) ''
      (loopProducts L : Set (V (SU3Transfer.Slice L))))).topologicalClosure =
      excitedSpace Ω := by
  let J := embedSlice L
  let p := J Ω.ψ
  let P := removeVacuum Ω
  let B := (P.comp J).comp (ContinuousLinearMap.mul ℝ _ Ω.ψ)
  let V₀ := Submodule.span ℝ ((fun a => centeredSliceVector (L := L) a Ω) ''
    (loopProducts L : Set (V (SU3Transfer.Slice L))))
  have eqB (a : V (SU3Transfer.Slice L)) : B a = centeredSliceVector a Ω := by
    change P (J (Ω.ψ * a)) = P (J (a * Ω.ψ))
    rw [mul_comm]
  have hp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖p‖ = 1 from Ω.normalized, one_pow]
  have lift (f : V (SU3Transfer.Slice L)) (hf : f ∈ SU3Transfer.physicalSlices L) :
      J f ∈ physicalHilbert L :=
    ((SU3Transfer.physicalSlices L).map J.toLinearMap).le_topologicalClosure ⟨f, hf, rfl⟩
  have Pphy (v : SliceHilbert L) (hv : v ∈ physicalHilbert L) : P v ∈ excitedSpace Ω := by
    change v - ⟪p, v⟫_ℝ • p ∈ excitedSpace Ω
    constructor
    · exact (physicalHilbert L).sub_mem hv ((physicalHilbert L).smul_mem _ (lift Ω.ψ Ω.physical))
    · change ⟪p, v - ⟪p, v⟫_ℝ • p⟫_ℝ = 0
      rw [inner_sub_right, real_inner_smul_right, hp, mul_one, sub_self]
  apply le_antisymm
  · apply V₀.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact Pphy _ (lift (a * Ω.ψ) (SU3Transfer.mul_physical (product_physical ha) Ω.physical))
    · exact (Submodule.isClosed_topologicalClosure _).inter (innerSL ℝ p).isClosed_ker
  · intro v hv
    have map_words : (loopAlgebra L).toSubmodule ≤ V₀.comap B.toLinearMap := by
      rw [show (loopAlgebra L).toSubmodule = _ from Algebra.adjoin_eq_span ℝ (loopGenerators L),
        Submodule.span_le]
      intro a ha
      change B a ∈ V₀
      rw [eqB]
      exact Submodule.subset_span ⟨a, ha, rfl⟩
    have fromObs (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) :
        B a ∈ V₀.topologicalClosure :=
      map_mem_closure B.continuous (su3_located_loops_uniformly_dense a ha) map_words
    have covered (f : V (SU3Transfer.Slice L)) (hf : f ∈ SU3Transfer.physicalSlices L) :
        P (J f) ∈ V₀.topologicalClosure := by
      let a : V (SU3Transfer.Slice L) :=
        ⟨fun x => f x / Ω.ψ x, f.continuous.div Ω.ψ.continuous (fun x => (Ω.positive x).ne')⟩
      have ha : a ∈ SU3Transfer.physicalSlices L := fun h x => by
        change f (SU3Transfer.changeGauge h x) / Ω.ψ (SU3Transfer.changeGauge h x) = f x / Ω.ψ x
        rw [hf h x, Ω.physical h x]
      have cancel : Ω.ψ * a = f := ContinuousMap.ext fun x => by
        change Ω.ψ x * (f x / Ω.ψ x) = f x; field_simp [(Ω.positive x).ne']
      have e := fromObs a ha
      change P (J (Ω.ψ * a)) ∈ _ at e
      rwa [cancel] at e
    have live : P v ∈ V₀.topologicalClosure :=
      closure_minimal (s := (((SU3Transfer.physicalSlices L).map J.toLinearMap) : Set _))
        (t := P ⁻¹' (V₀.topologicalClosure : Set _))
        (by rintro _ ⟨f, hf, rfl⟩; exact covered f hf)
        (V₀.isClosed_topologicalClosure.preimage P.continuous) hv.1
    change v - ⟪p, v⟫_ℝ • p ∈ _ at live
    simpa only [show ⟪p, v⟫_ℝ = 0 from hv.2, zero_smul, sub_zero] using live

/-! ## 3. Unconditional Full-Hilbert-Space 4D `SU(3)` Spectral Mass Gap -/

private theorem loopProduct_bounded_oscillation (a : V (SU3Transfer.Slice L)) (ha : a ∈ loopProducts L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U W : SU3Transfer.Slice L,
      |a U - a W| ≤ ∑ e : SU3Transfer.Space L × Fin 3, B * linkDist (U e) (W e) := by
  -- Every finite product of `loopObs` is bounded in `[-1, 1]`, hence has oscillation `≤ 2`
  -- whenever `U ≠ W`, i.e., `≤ ∑ e, 2 * linkDist (U e) (W e)`!
  have habs : ∀ U : SU3Transfer.Slice L, |a U| ≤ 1 := by
    induction ha using Submonoid.closure_induction with
    | mem f hf =>
      obtain ⟨q, rfl⟩ := hf
      exact loopObs_abs_le_one q.1 q.2
    | one => intro U; simp
    | mul f g _ _ ih jh =>
      intro U
      change |f U * g U| ≤ 1
      rw [abs_mul]
      exact (mul_le_mul (ih U) (jh U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨2, by norm_num, fun U W => ?_⟩
  by_cases hUW : U = W
  · subst hUW
    simp [linkDist]
  · have hex : ∃ e : SU3Transfer.Space L × Fin 3, U e ≠ W e := by
      by_contra hall
      push Not at hall
      exact hUW (funext hall)
    obtain ⟨e₀, he₀⟩ := hex
    have hdiff : |a U - a W| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [habs U, habs W])
    have hsingle : (2 : ℝ) ≤ ∑ e : SU3Transfer.Space L × Fin 3, 2 * linkDist (U e) (W e) := by
      calc
        (2 : ℝ) = 2 * linkDist (U e₀) (W e₀) := by simp [linkDist, he₀]
        _ ≤ ∑ e : SU3Transfer.Space L × Fin 3, 2 * linkDist (U e) (W e) :=
              Finset.single_le_sum (f := fun e => 2 * linkDist (U e) (W e))
                (fun e _ => mul_nonneg (by norm_num) (by unfold linkDist; split <;> norm_num))
                (Finset.mem_univ e₀)
    exact hdiff.trans hsingle

private theorem invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hs : S.IsSymmetric) (v z : H) (r q C : ℝ)
    (hq : 0 < q) (hr : q < r) (eigen : S v = r • v)
    (decay : ∀ n : ℕ, ⟪z, (S ^ (n + n)) z⟫_ℝ ≤ C * q ^ (n + n)) : ⟪v, z⟫_ℝ = 0 := by
  have hr₀ := hq.trans hr
  have eigpow (n : ℕ) : (S ^ n) v = r ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, eigen, smul_smul, pow_succ]
  have sym (n : ℕ) : (S ^ n).IsSymmetric := by
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      calc
        ⟪(S ^ (n + 1)) x, y⟫_ℝ = ⟪S ((S ^ n) x), y⟫_ℝ := by rw [pow_succ', mul_apply_eq_comp]
        _ = ⟪(S ^ n) x, S y⟫_ℝ := hs _ _
        _ = ⟪x, (S ^ n) (S y)⟫_ℝ := ih _ _
        _ = _ := by rw [pow_succ]; rfl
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
      _ = _ := by rw [pow_add]; rfl
    rw [← sq, ← sq, sq_abs, mul_pow, mul_pow, autocorr] at hsq
    have upper := mul_le_mul_of_nonneg_left (decay n) (sq_nonneg ‖v‖)
    have ht := hsq.trans upper
    rw [pow_add, ← sq] at ht
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, div_pow, div_pow, ← mul_div_assoc,
      le_div_iff₀ (sq_pos_of_pos (pow_pos hr₀ n))]
    nlinarith only [ht]
  have ratio : (q / r) ^ 2 < 1 := by
    have h₁ := (div_lt_one hr₀).mpr hr
    nlinarith [div_pos hq hr₀, mul_pos (sub_pos.mpr h₁) (show 0 < 1 + q / r by positivity)]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ratio).const_mul (‖v‖ ^ 2 * C)
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds lim small
  simpa using (show ⟪v, z⟫_ℝ = 0 by nlinarith [sq_nonneg ⟪v, z⟫_ℝ])

/-- **GRAND THEOREM (Unconditional Volume-Uniform Full-Hilbert-Space 4D `SU(3)` Mass Gap at Fixed Spacing):**
For EVERY spatial volume `L ≥ 2`, EVERY coupling `0 < β` with `su3Row β < 1`
(unconditionally covering ALL `0 < β ≤ 33 / 200 = 0.165`), and EVERY nonzero vacuum-orthogonal
physical eigenstate `v ∈ excitedSpace (ground L β hβ)` of the actual 4D `SU(3)` Wilson transfer
operator (`normalizedHilbert L β v = r • v`, `r > 0`), its transfer-matrix energy `-Real.log r`
obeys the uniform-in-`L` positive mass gap:
  `0 < -Real.log (su3Row β) ∧ -Real.log (su3Row β) ≤ -Real.log r`! -/
theorem su3_unconditional_spectral_mass_gap {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hrow : su3Row β < 1)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3Row β) ∧ -Real.log (su3Row β) ≤ -Real.log r := by
  let Ω := ground L β hβ
  let q := su3Row β
  have hq0 : 0 < q := by unfold q su3Row; positivity
  have hmass_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hrow)
  suffices hle : -Real.log q ≤ -Real.log r from ⟨hmass_pos, hle⟩
  by_contra hbad
  push Not at hbad
  have habove : q < r := by
    have hlog : Real.log q < Real.log r := by linarith
    exact (Real.log_lt_log_iff hq0 hr).mp hlog
  let S := normalizedHilbert L β
  have hsym : S.IsSymmetric := by
    intro x y
    change ⟪‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β x, y⟫_ℝ =
      ⟪x, ‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β y⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
    exact congrArg (‖hilbertTransfer L β‖⁻¹ * ·) (hilbertTransfer_symmetric β x y)
  have hzero (a : V (SU3Transfer.Slice L)) (ha : a ∈ loopProducts L) :
      ⟪v, centeredSliceVector a Ω⟫_ℝ = 0 := by
    obtain ⟨B, hB, hosc⟩ := loopProduct_bounded_oscillation a ha
    let C : ℝ := (∑ _e : SU3Transfer.Space L × Fin 3, B) * B / (1 - q)
    apply invisible_above_rate S hsym v _ r q C hq0 habove eig
    intro n
    have hlim := centeredSliceVector_tendsto a β hβ Ω (n + n)
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop (max 1 (n + n))] with k hk
    have hbound := su3_rect_slice_clustering hL hβ.le hrow hB a (fun _ => B)
      (fun _ => hB) (fun _ => le_rfl) hosc (n + n) k
      (le_trans (le_max_left 1 (n + n)) hk) (le_trans (le_max_right 1 (n + n)) hk)
    exact (le_abs_self _).trans hbound
  have htotal : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← su3_centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact hzero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (htotal hv))

/-- Explicit numerical specialization at `β ∈ (0, 33 / 200]` (`0 < β ≤ 0.165`),
for EVERY spatial size `L ≥ 2` and EVERY excited physical eigenstate. -/
theorem su3_unconditional_spectral_mass_gap_at_0165 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 33 / 200)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3Row β) ∧ -Real.log (su3Row β) ≤ -Real.log r :=
  su3_unconditional_spectral_mass_gap hL hβ (su3Row_lt_one_of_le_0165 hβ.le hβmax) v hv hne r hr eig

/-! ## 4. Broken-Model Negative Control -/

/-- Negative control: Real fundamental trace `Re Tr` ALONE does NOT force simultaneous `SU(3)`
conjugacy! The cyclic subgroup generated by `(ω I₃, ω⁻¹ I₃) ∈ SU(3) × SU(3)` has identical
`Re Tr` on EVERY element, yet NO `k ∈ SU(3)` intertwines `ω I₃` and `ω⁻¹ I₃`. -/
theorem neg_ctrl_real_trace_alone_fails_su3_conjugacy :
    let H : Subgroup (G3 × G3) := Subgroup.zpowers (omegaG, omegaG⁻¹)
    (∀ h : H, (su3Mat h.val.1).trace.re = (su3Mat h.val.2).trace.re) ∧
    ¬ ∃ k : G3, ∀ h : H, h.val.1 * k = k * h.val.2 := by
  intro H
  constructor
  · rintro ⟨x, hx⟩
    rw [Subgroup.mem_zpowers_iff] at hx
    obtain ⟨n, rfl⟩ := hx
    have h1 : ((omegaG, omegaG⁻¹) ^ n).2 = (((omegaG, omegaG⁻¹) ^ n).1)⁻¹ := by
      change (omegaG⁻¹) ^ n = (omegaG ^ n)⁻¹
      exact _root_.inv_zpow omegaG n
    rw [h1]
    have htr := SU3Transfer.trace_inv ((omegaG, omegaG⁻¹) ^ n).1
    change (su3Mat (((omegaG, omegaG⁻¹) ^ n).1)⁻¹).trace.re / 3 =
      (su3Mat ((omegaG, omegaG⁻¹) ^ n).1).trace.re / 3 at htr
    linarith
  · rintro ⟨k, hk⟩
    have hmem : (omegaG, omegaG⁻¹) ∈ H := Subgroup.mem_zpowers (omegaG, omegaG⁻¹)
    have heq := hk ⟨(omegaG, omegaG⁻¹), hmem⟩
    have hmat : su3Mat (omegaG * k) = su3Mat (k * omegaG⁻¹) := congrArg su3Mat heq
    have hl : su3Mat (omegaG * k) = omega • su3Mat k := by
      change (omega • (1 : M3)) * su3Mat k = _; simp
    have hr : su3Mat (k * omegaG⁻¹) = conj omega • su3Mat k := by
      change su3Mat k * star (omega • (1 : M3)) = _
      simp [star_smul]
    rw [hl, hr] at hmat
    have hne : omega ≠ conj omega := by
      intro h
      have him := congrArg Complex.im h
      simp [omega] at him
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hk0 : su3Mat k = 0 := by
      ext i j
      have hij := congrArg (fun A : M3 => A i j) hmat
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      have hfac : (omega - conj omega) * su3Mat k i j = 0 := by linear_combination hij
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    have hdet : (su3Mat k).det = 1 := su3Mat_det k
    rw [hk0, Matrix.det_zero] at hdet
    exact zero_ne_one hdet

#print axioms su3_paired_trace_conjugacy
#print axioms su3_located_loops_separate
#print axioms su3_located_loops_uniformly_dense
#print axioms su3_centered_located_loops_dense
#print axioms su3_unconditional_spectral_mass_gap
#print axioms su3_unconditional_spectral_mass_gap_at_0165
#print axioms neg_ctrl_real_trace_alone_fails_su3_conjugacy

end
end YangMills.SU3Gap
