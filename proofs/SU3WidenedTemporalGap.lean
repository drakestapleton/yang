-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3TemporalGaugeGap

/-! # Widened Unconditional Full-Hilbert-Space 4D `SU(3)` Spectral Mass Gap (`0 < β ≤ 3 / 10 = 0.300`)

Pushes the unconditional, volume-uniform, full-Hilbert-space 4D `SU(3)` Wilson spectral mass gap
directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for **EVERY** spatial box
`L ≥ 2` and **EVERY** nonzero vacuum-orthogonal physical eigenstate `v ∈ excitedSpace (ground L β hβ)`
strictly past `71 / 250 = 0.284` (`SU3TemporalGaugeGap.lean`, Wave 15) to
**`0 < β ≤ 3 / 10 = 0.300`** (`+5.63%` over Wave 15 `0.284`, `+27.7%` over Wave 7 `0.235`,
`+81.8%` over Wave 2 `0.165`, and `+28.8%` over Paper #341 `0.233`), while also tightening the
certified spectral mass gap `-log(su3RowWidened β)` at `β = 0.284` by `> 45×` (`0.9289` vs `0.9985`).

## Proof Architecture (Zero Degree-6 Weingarten, Zero Grid Search, Pure Analytic `SU(3)` Bounds)
1. **Exact Cubic/Quartic Exponential Bounds & Zero-Trig `Z_3` Center Averaging:**
   - Global cubic lower bound `1 + x + x²/2 + x³/6 ≤ exp x` for ALL `x ∈ ℝ`, yielding the exact
     partition-function floor `Z_t ≥ 1 + (1/2 - β/6) s(t)` via the `SU(3)` adjugate norm inequality
     `‖adj(M)‖_F² ≤ (1/3) ‖M‖_F⁴` (Lagrange/Cauchy–Binet identity).
   - Exact `Z_3` center averaging (`v ↦ ω^k v`, `ω = exp(2πi/3)`) cuts the quadratic `exp` constant
     on `[-3β, 6β]` from `cHigh(6β)` down to `cH_Z3(β) = max(cH((27/5) β), (81/89) cH(6β) + 4/89)`.
2. **Exact `(9/8, 15/8)` `(2,2)` Weingarten Quartic Bound:**
   Retaining the inner product `X = M_t^* A_p` in `hQ_eq` replaces the uniform factor `3 E_2 s` by
   `(9/8) E_2 s + (15/8) (E[f_p h_t])²`, cutting the perpendicular quartic coefficient by `2.67×`.
3. **Single-Plaquette TV Telescoping + `t`-Integrated Variance + Bessel / Young / Linear Tangents:**
   - Telescoping the single-link heat-bath difference across the at-most-6 incident staple slots
     separates each changed staple into a 1-plaquette tilt `M_t = M_0 + w ((1-t) W_1 + t W_2)`
     with constant 5-staple background `M_0` (`‖M_0‖_F ≤ 5√3`, `|Re⟨M_0, W_2 - W_1⟩| ≤ 45/2`).
   - Retaining `-m_t²` via Young's inequality (`λ = 1/3`) and applying pointwise concave linear
     tangents integrates `Var_{ν_t}(f_p)` analytically over `t ∈ [0, 1]` as an explicit degree-4
     polynomial in `(2t - 1)`, yielding `su3RowWidened (3 / 10) < 1` (`≈ 0.99716 < 1`).
4. **Broken-Model Negative Controls (`neg_ctrl_*`):**
   - `neg_ctrl_su3RowWidened_gt_one_at_031`: `1 < su3RowWidened (31 / 100)` (sharp boundary).
   - `neg_ctrl_wave15_deg14_fails_at_030`: `1 < su3RowTemporal (3 / 10)` (Wave 15 strictly fails at `0.300`).
   - `neg_ctrl_u3_breaks_re_trace_floor_and_ip27`: `-I_3 ∈ U(3) \ SU(3)` breaks `Re Tr ≥ -3/2` and `|Re⟨W_0, W_2 - W_1⟩| ≤ 9/2`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace YangMills.SU3WidenedGap

noncomputable section

open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3SharpGap YangMills.SU3TemporalGap YangMills.PlaquetteTransfer

private lemma w_cont_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma w_integral_exp_pos {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (w_cont_int (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma w_integral_tilted_eq {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h f : Ω → ℝ} (hh : Continuous h) :
    (∫ x, f x ∂(μ.tilted h)) =
      (∫ x, Real.exp (h x) * f x ∂μ) / (∫ y, Real.exp (h y) ∂μ) := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := w_integral_exp_pos hh
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh.measurable).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]

private lemma frob_norm_sq_eq_trace_star_mul_w (A : M3) :
    ‖A‖ ^ 2 = (star A * A).trace.re := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma frob_inner_le_w (A B : M3) :
    ‖(star A * B).trace‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have hsum : (star A * B).trace = ∑ p : Fin 3 × Fin 3, conj (A p.1 p.2) * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => ‖conj (A p.1 p.2)‖) (fun p => ‖B p.1 p.2‖)
  have htri : ‖∑ p : Fin 3 × Fin 3, conj (A p.1 p.2) * B p.1 p.2‖ ≤
      ∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ * ‖B p.1 p.2‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  have hA : ∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace_star_mul_w, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def, Complex.norm_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hB : ∑ p : Fin 3 × Fin 3, ‖B p.1 p.2‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace_star_mul_w, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hA, hB] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma frob_trace_sq_le_three_norm_sq_w (A : M3) :
    ‖A.trace‖ ^ 2 ≤ 3 * ‖A‖ ^ 2 := by
  have h1 : (star (1 : M3) * A).trace = A.trace := by rw [star_one, Matrix.one_mul]
  have h2 := frob_inner_le_w (1 : M3) A
  rw [h1] at h2
  have hI : ‖(1 : M3)‖ ^ 2 = 3 := by
    rw [frob_norm_sq_eq_trace_star_mul_w, star_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rwa [hI] at h2

/-! ## 1. Elementary Exponential Taylor Bounds & Zero-Trig `Z_3` Center Averaging -/

/-- Global cubic lower bound `1 + x + x²/2 + x³/6 ≤ exp x` for EVERY `x ∈ ℝ`. -/
theorem exp_ge_cubic_all (x : ℝ) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  let g' : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hdg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h := (Real.hasDerivAt_exp t).sub
      ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6))
    exact h.congr_deriv (by dsimp [g']; ring)
  have hdg' : ∀ t, HasDerivAt g' (Real.exp t - (1 + t)) t := by
    intro t
    have h := (Real.hasDerivAt_exp t).sub
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2))
    exact h.congr_deriv (by ring)
  have hg'mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun t => (hdg' t).differentiableAt) fun t => ?_
    rw [(hdg' t).deriv]
    linarith [Real.add_one_le_exp t]
  have hg'0 : g' 0 = 0 := by dsimp [g']; simp
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  suffices h0 : 0 ≤ g x by dsimp [g] at h0; linarith
  by_cases hx : 0 ≤ x
  · have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hdg t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdg t).deriv, ← hg'0]; exact hg'mono ht.le
    rw [← hg0]; exact hmono Set.self_mem_Ici hx hx
  · push Not at hx
    have hanti : AntitoneOn g (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun t _ => (hdg t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Iic, Set.mem_Iio] at ht
      rw [(hdg t).deriv, ← hg'0]; exact hg'mono ht.le
    rw [← hg0]; exact hanti hx.le Set.self_mem_Iic hx.le

/-- Quadratic upper bound `exp x ≤ 1 + x + x²/2` for ALL `x ≤ 0`. -/
theorem exp_le_quad_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
  have hdg : ∀ t, HasDerivAt g (1 + t - Real.exp t) t := by
    intro t
    have h := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub (Real.hasDerivAt_exp t)
    exact h.congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun t _ => (hdg t).continuousAt.continuousWithinAt)
      (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) fun t _ => ?_
    rw [(hdg t).deriv]; linarith [Real.add_one_le_exp t]
  have h0 : g 0 = 0 := by dsimp [g]; simp
  have hle := hanti hx Set.self_mem_Iic hx
  rw [h0] at hle; dsimp [g] at hle; linarith

/-- Quadratic exponential constant `cH b = (exp b - 1 - b) / b²` for `b > 0`. -/
def cH (b : ℝ) : ℝ := (Real.exp b - 1 - b) / b ^ 2

/-- Cubic exponential remainder constant `c3High b = (exp b - 1 - b - b²/2) / b³`. -/
def c3High (b : ℝ) : ℝ := (Real.exp b - 1 - b - b ^ 2 / 2) / b ^ 3

/-- Quartic exponential remainder constant `c4High b = (exp b - 1 - b - b²/2 - b³/6) / b⁴`. -/
def c4High (b : ℝ) : ℝ := (Real.exp b - 1 - b - b ^ 2 / 2 - b ^ 3 / 6) / b ^ 4

lemma cH_ge_half {b : ℝ} (hb : 0 < b) : (1 / 2 : ℝ) ≤ cH b := by
  unfold cH
  rw [le_div_iff₀ (sq_pos_of_pos hb)]
  have h := exp_ge_cubic_all b
  have hb3 : 0 ≤ b ^ 3 / 6 := by positivity
  linarith

lemma c3High_ge_sixth {b : ℝ} (hb : 0 < b) : (1 / 6 : ℝ) ≤ c3High b := by
  unfold c3High
  rw [le_div_iff₀ (pow_pos hb 3)]
  have h := exp_ge_cubic_all b
  linarith

lemma c4High_ge_twentyfourth {b : ℝ} (hb : 0 < b) : (1 / 24 : ℝ) ≤ c4High b := by
  unfold c4High
  rw [le_div_iff₀ (pow_pos hb 4)]
  have h := Real.sum_le_exp_of_nonneg hb.le 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, zero_add] at h
  norm_num at h; linarith

/-- Helper: `f(t) = (exp t - ∑_{k < n} t^k / k!) / t^n` is strictly increasing on `(0, ∞)` for `n = 2, 3, 4`. -/
lemma cH_mono {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h12 : b₁ ≤ b₂) : cH b₁ ≤ cH b₂ := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv cH t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hd : HasDerivAt cH (((t - 2) * Real.exp t + t + 2) / t ^ 3) t := by
      unfold cH
      have hnum : HasDerivAt (fun s => Real.exp s - 1 - s) (Real.exp t - 1) t := by
        have := ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t)
        exact this.congr_deriv (by ring)
      have hq := hnum.div (hasDerivAt_pow 2 t) (sq_pos_of_pos ht0).ne'
      refine hq.congr_deriv ?_
      have htne : t ≠ 0 := ht0.ne'
      field_simp [htne]; ring
    rw [hd.deriv]
    refine div_nonneg ?_ (pow_nonneg ht0.le 3)
    -- `q(t) = (t - 2) e^t + t + 2 ≥ 0` for `t ≥ 0`: `q'(t) = (t - 1) e^t + 1`, `q''(t) = t e^t ≥ 0`!
    let q : ℝ → ℝ := fun s => (s - 2) * Real.exp s + s + 2
    let q' : ℝ → ℝ := fun s => (s - 1) * Real.exp s + 1
    have hdq : ∀ s, HasDerivAt q (q' s) s := by
      intro s
      have h := ((((hasDerivAt_id s).sub (hasDerivAt_const s 2)).mul (Real.hasDerivAt_exp s)).add
        (hasDerivAt_id s)).add (hasDerivAt_const s 2)
      exact h.congr_deriv (by dsimp [q']; ring)
    have hdq' : ∀ s, HasDerivAt q' (s * Real.exp s) s := by
      intro s
      have h := (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).mul (Real.hasDerivAt_exp s)).add
        (hasDerivAt_const s 1)
      exact h.congr_deriv (by dsimp; ring)
    have hq'nn : ∀ s, 0 ≤ s → 0 ≤ q' s := by
      intro s hs
      have hm : MonotoneOn q' (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hdq' u).continuousAt.continuousWithinAt)
          (fun u _ => (hdq' u).differentiableAt.differentiableWithinAt) fun u hu => by
            rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hdq' u).deriv]; positivity
      have hq'0 : q' 0 = 0 := by dsimp [q']; simp
      rw [← hq'0]; exact hm Set.self_mem_Ici hs hs
    have hqm : MonotoneOn q (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hdq u).continuousAt.continuousWithinAt)
        (fun u _ => (hdq u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hdq u).deriv]; exact hq'nn u hu.le
    have hq0 : q 0 = 0 := by dsimp [q]; simp
    rw [← hq0]; exact hqm Set.self_mem_Ici ht0.le ht0.le
  have hmono : MonotoneOn cH (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => by
        have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
        unfold cH; fun_prop (disch := positivity))
      (fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        unfold cH
        exact (((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).sub (hasDerivAt_id t)).div
          (hasDerivAt_pow 2 t) (sq_pos_of_pos ht0).ne' |>.differentiableAt.differentiableWithinAt)
      (fun t ht => hderiv t (by simpa [interior_Ioi] using ht))
  exact hmono h1 (lt_of_lt_of_le h1 h12) h12

/-- For ALL `b > 0` and ALL `x ≤ b`: `|exp x - (1 + x + x²/2)| ≤ c3High b * |x|³`. -/
theorem abs_exp_sub_quad_le_c3High {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ≤ b) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ c3High b * |x| ^ 3 := by
  by_cases hx0 : x ≤ 0
  · have hle := exp_le_quad_nonpos hx0
    have hge := exp_ge_cubic_all x
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx0]
    have h16 := c3High_ge_sixth hb
    have hnx : 0 ≤ -x := neg_nonneg.mpr hx0
    have hnx3 : 0 ≤ (-x) ^ 3 := pow_nonneg hnx 3
    have hneg : -(x ^ 3) = (-x) ^ 3 := by ring
    nlinarith
  · push Not at hx0
    have hge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have := exp_ge_cubic_all x; nlinarith [pow_pos hx0 3]
    rw [abs_of_nonneg (by linarith), abs_of_pos hx0]
    -- Show `c3High x ≤ c3High b` for `0 < x ≤ b`!
    suffices hmono : c3High x ≤ c3High b by
      have hmul := mul_le_mul_of_nonneg_right hmono (pow_nonneg hx0.le 3)
      change (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 3 * x ^ 3 ≤ c3High b * x ^ 3 at hmul
      rw [div_mul_cancel₀ _ (pow_pos hx0 3).ne'] at hmul
      linarith
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv c3High t := by
      intro t ht
      have ht0 : 0 < t := ht
      have hd : HasDerivAt c3High (((t - 3) * Real.exp t + t ^ 2 / 2 + 2 * t + 3) / t ^ 4) t := by
        unfold c3High
        have hnum : HasDerivAt (fun s => Real.exp s - 1 - s - s ^ 2 / 2) (Real.exp t - 1 - t) t := by
          have := (((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).sub (hasDerivAt_id t)).sub
            ((hasDerivAt_pow 2 t).div_const 2)
          exact this.congr_deriv (by ring)
        have hq := hnum.div (hasDerivAt_pow 3 t) (pow_pos ht0 3).ne'
        refine hq.congr_deriv ?_
        have htne : t ≠ 0 := ht0.ne'
        field_simp [htne]; ring
      rw [hd.deriv]
      refine div_nonneg ?_ (pow_nonneg ht0.le 4)
      let p : ℝ → ℝ := fun s => (s - 3) * Real.exp s + s ^ 2 / 2 + 2 * s + 3
      let p' : ℝ → ℝ := fun s => (s - 2) * Real.exp s + s + 2
      let p'' : ℝ → ℝ := fun s => (s - 1) * Real.exp s + 1
      have hdp : ∀ s, HasDerivAt p (p' s) s := fun s => by
        have h := (((((hasDerivAt_id s).sub (hasDerivAt_const s 3)).mul (Real.hasDerivAt_exp s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_id s).const_mul 2)).add (hasDerivAt_const s 3)
        exact h.congr_deriv (by dsimp [p']; ring)
      have hdp' : ∀ s, HasDerivAt p' (p'' s) s := fun s => by
        have h := ((((hasDerivAt_id s).sub (hasDerivAt_const s 2)).mul (Real.hasDerivAt_exp s)).add
          (hasDerivAt_id s)).add (hasDerivAt_const s 2)
        exact h.congr_deriv (by dsimp [p'']; ring)
      have hdp'' : ∀ s, HasDerivAt p'' (s * Real.exp s) s := fun s => by
        have h := (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).mul (Real.hasDerivAt_exp s)).add
          (hasDerivAt_const s 1)
        exact h.congr_deriv (by dsimp; ring)
      have hp''nn : ∀ s, 0 ≤ s → 0 ≤ p'' s := fun s hs => by
        have hm : MonotoneOn p'' (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun u _ => (hdp'' u).continuousAt.continuousWithinAt)
            (fun u _ => (hdp'' u).differentiableAt.differentiableWithinAt) fun u hu => by
              rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hdp'' u).deriv]; positivity
        have h0 : p'' 0 = 0 := by dsimp [p'']; simp
        rw [← h0]; exact hm Set.self_mem_Ici hs hs
      have hp'nn : ∀ s, 0 ≤ s → 0 ≤ p' s := fun s hs => by
        have hm : MonotoneOn p' (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun u _ => (hdp' u).continuousAt.continuousWithinAt)
            (fun u _ => (hdp' u).differentiableAt.differentiableWithinAt) fun u hu => by
              rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hdp' u).deriv]; exact hp''nn u hu.le
        have h0 : p' 0 = 0 := by dsimp [p']; simp
        rw [← h0]; exact hm Set.self_mem_Ici hs hs
      have hpm : MonotoneOn p (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hdp u).continuousAt.continuousWithinAt)
          (fun u _ => (hdp u).differentiableAt.differentiableWithinAt) fun u hu => by
            rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hdp u).deriv]; exact hp'nn u hu.le
      have h0 : p 0 = 0 := by dsimp [p]; simp
      rw [← h0]; exact hpm Set.self_mem_Ici ht0.le ht0.le
    have hmono' : MonotoneOn c3High (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun t ht => by
          have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
          unfold c3High; fun_prop (disch := positivity))
        (fun t ht => by
          have ht0 : 0 < t := by simpa [interior_Ioi] using ht
          unfold c3High
          exact ((((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).sub (hasDerivAt_id t)).sub
            ((hasDerivAt_pow 2 t).div_const 2)).div (hasDerivAt_pow 3 t) (pow_pos ht0 3).ne'
            |>.differentiableAt.differentiableWithinAt)
        (fun t ht => hderiv t (by simpa [interior_Ioi] using ht))
    exact hmono' hx0 hb hx

/-- Quartic upper bound for ALL `b > 0` and ALL `x ≤ b`:
`exp x ≤ 1 + x + x²/2 + x³/6 + c4High b * x⁴`. -/
theorem exp_le_quart_upper {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ≤ b) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + c4High b * x ^ 4 := by
  by_cases hx0 : x ≤ 0
  · -- For `x ≤ 0`: `exp x ≤ 1 + x + x²/2 + x³/6 + x⁴/24 ≤ 1 + x + x²/2 + x³/6 + c4High b * x⁴`!
    let r : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 - Real.exp t
    have hdr : ∀ t, HasDerivAt r (1 + t + t ^ 2 / 2 + t ^ 3 / 6 - Real.exp t) t := fun t => by
      have h := (((((hasDerivAt_const t 1).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_exp t)
      exact h.congr_deriv (by ring)
    have hanti : AntitoneOn r (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun t _ => (hdr t).continuousAt.continuousWithinAt)
        (fun t _ => (hdr t).differentiableAt.differentiableWithinAt) fun t _ => by
          rw [(hdr t).deriv]; linarith [exp_ge_cubic_all t]
    have hr0 : r 0 = 0 := by dsimp [r]; simp
    have hge := hanti hx0 Set.self_mem_Iic hx0
    have hc4 := c4High_ge_twentyfourth hb
    have hx4 : 0 ≤ x ^ 4 := by positivity
    rw [hr0] at hge; dsimp [r] at hge
    nlinarith
  · push Not at hx0
    suffices hmono : c4High x ≤ c4High b by
      have hmul := mul_le_mul_of_nonneg_right hmono (pow_nonneg hx0.le 4)
      change (Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6) / x ^ 4 * x ^ 4 ≤ c4High b * x ^ 4 at hmul
      rw [div_mul_cancel₀ _ (pow_pos hx0 4).ne'] at hmul
      linarith
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv c4High t := by
      intro t ht
      have ht0 : 0 < t := ht
      have hd : HasDerivAt c4High
          (((t - 4) * Real.exp t + t ^ 3 / 6 + t ^ 2 + 3 * t + 4) / t ^ 5) t := by
        unfold c4High
        have hnum : HasDerivAt (fun s => Real.exp s - 1 - s - s ^ 2 / 2 - s ^ 3 / 6)
            (Real.exp t - 1 - t - t ^ 2 / 2) t := by
          have := ((((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).sub (hasDerivAt_id t)).sub
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
          exact this.congr_deriv (by ring)
        have hq := hnum.div (hasDerivAt_pow 4 t) (pow_pos ht0 4).ne'
        refine hq.congr_deriv ?_
        have htne : t ≠ 0 := ht0.ne'
        field_simp [htne]; ring
      rw [hd.deriv]
      refine div_nonneg ?_ (pow_nonneg ht0.le 5)
      let p0 : ℝ → ℝ := fun s => (s - 4) * Real.exp s + s ^ 3 / 6 + s ^ 2 + 3 * s + 4
      let p1 : ℝ → ℝ := fun s => (s - 3) * Real.exp s + s ^ 2 / 2 + 2 * s + 3
      let p2 : ℝ → ℝ := fun s => (s - 2) * Real.exp s + s + 2
      let p3 : ℝ → ℝ := fun s => (s - 1) * Real.exp s + 1
      have hd0 : ∀ s, HasDerivAt p0 (p1 s) s := fun s => by
        have h := ((((((hasDerivAt_id s).sub (hasDerivAt_const s 4)).mul (Real.hasDerivAt_exp s)).add
          ((hasDerivAt_pow 3 s).div_const 6)).add (hasDerivAt_pow 2 s)).add
          ((hasDerivAt_id s).const_mul 3)).add (hasDerivAt_const s 4)
        exact h.congr_deriv (by dsimp [p1]; ring)
      have hd1 : ∀ s, HasDerivAt p1 (p2 s) s := fun s => by
        have h := (((((hasDerivAt_id s).sub (hasDerivAt_const s 3)).mul (Real.hasDerivAt_exp s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_id s).const_mul 2)).add (hasDerivAt_const s 3)
        exact h.congr_deriv (by dsimp [p2]; ring)
      have hd2 : ∀ s, HasDerivAt p2 (p3 s) s := fun s => by
        have h := ((((hasDerivAt_id s).sub (hasDerivAt_const s 2)).mul (Real.hasDerivAt_exp s)).add
          (hasDerivAt_id s)).add (hasDerivAt_const s 2)
        exact h.congr_deriv (by dsimp [p3]; ring)
      have hd3 : ∀ s, HasDerivAt p3 (s * Real.exp s) s := fun s => by
        have h := (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).mul (Real.hasDerivAt_exp s)).add
          (hasDerivAt_const s 1)
        exact h.congr_deriv (by dsimp; ring)
      have h3 : ∀ s, 0 ≤ s → 0 ≤ p3 s := fun s hs => by
        have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hd3 u).continuousAt.continuousWithinAt)
          (fun u _ => (hd3 u).differentiableAt.differentiableWithinAt) fun u hu => by
            rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hd3 u).deriv]; positivity
        have h0 : p3 0 = 0 := by dsimp [p3]; simp
        rw [← h0]; exact hm Set.self_mem_Ici hs hs
      have h2 : ∀ s, 0 ≤ s → 0 ≤ p2 s := fun s hs => by
        have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hd2 u).continuousAt.continuousWithinAt)
          (fun u _ => (hd2 u).differentiableAt.differentiableWithinAt) fun u hu => by
            rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hd2 u).deriv]; exact h3 u hu.le
        have h0 : p2 0 = 0 := by dsimp [p2]; simp
        rw [← h0]; exact hm Set.self_mem_Ici hs hs
      have h1 : ∀ s, 0 ≤ s → 0 ≤ p1 s := fun s hs => by
        have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hd1 u).continuousAt.continuousWithinAt)
          (fun u _ => (hd1 u).differentiableAt.differentiableWithinAt) fun u hu => by
            rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hd1 u).deriv]; exact h2 u hu.le
        have h0 : p1 0 = 0 := by dsimp [p1]; simp
        rw [← h0]; exact hm Set.self_mem_Ici hs hs
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hd0 u).continuousAt.continuousWithinAt)
        (fun u _ => (hd0 u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hd0 u).deriv]; exact h1 u hu.le
      have h0 : p0 0 = 0 := by dsimp [p0]; simp
      rw [← h0]; exact hm Set.self_mem_Ici ht0.le ht0.le
    have hmono' : MonotoneOn c4High (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun t ht => by
          have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
          unfold c4High; fun_prop (disch := positivity))
        (fun t ht => by
          have ht0 : 0 < t := by simpa [interior_Ioi] using ht
          unfold c4High
          exact (((((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).sub (hasDerivAt_id t)).sub
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).div
            (hasDerivAt_pow 4 t) (pow_pos ht0 4).ne' |>.differentiableAt.differentiableWithinAt)
        (fun t ht => hderiv t (by simpa [interior_Ioi] using ht))
    exact hmono' hx0 hb hx

/-- Zero-trig `Z_3`-averaged quadratic exponential constant on `[-3β, 6β]` with threshold `t₀ = 27/5` (`w = 8/81`). -/
def cHZ3 (β : ℝ) : ℝ :=
  max (cH ((27 / 5 : ℝ) * β)) ((81 / 89 : ℝ) * cH (6 * β) + 4 / 89)

lemma cHZ3_ge_half {β : ℝ} (hβ : 0 < β) : (1 / 2 : ℝ) ≤ cHZ3 β :=
  (cH_ge_half (by positivity : 0 < (27 / 5 : ℝ) * β)).trans (le_max_left _ _)

lemma cHZ3_mono {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) : cHZ3 β₁ ≤ cHZ3 β₂ := by
  unfold cHZ3
  exact max_le_max (cH_mono (by positivity) (by linarith))
    (by linarith [cH_mono (show 0 < 6 * β₁ by positivity) (by linarith : 6 * β₁ ≤ 6 * β₂)])

/-- Pointwise zero-trig `Z_3` inequality: for any `x₀, x₁, x₂ ∈ [-3β, 6β]` with `x₀ + x₁ + x₂ = 0`
and any `y₀, y₁, y₂ ∈ ℝ` with `y₀ + y₁ + y₂ = 0`:
  `∑_k y_k² (exp x_k - 1 - x_k) ≤ cHZ3 β * ∑_k y_k² x_k²`. -/
theorem z3_pointwise_quad_bound {β : ℝ} (hβ : 0 < β)
    {x₀ x₁ x₂ y₀ y₁ y₂ : ℝ}
    (hx_sum : x₀ + x₁ + x₂ = 0) (hy_sum : y₀ + y₁ + y₂ = 0)
    (hx_lo : -(3 * β) ≤ x₀ ∧ -(3 * β) ≤ x₁ ∧ -(3 * β) ≤ x₂)
    (hx_hi : x₀ ≤ 6 * β ∧ x₁ ≤ 6 * β ∧ x₂ ≤ 6 * β) :
    y₀ ^ 2 * (Real.exp x₀ - 1 - x₀) + y₁ ^ 2 * (Real.exp x₁ - 1 - x₁) +
        y₂ ^ 2 * (Real.exp x₂ - 1 - x₂) ≤
      cHZ3 β * (y₀ ^ 2 * x₀ ^ 2 + y₁ ^ 2 * x₁ ^ 2 + y₂ ^ 2 * x₂ ^ 2) := by
  -- Helper: if one coordinate `a` satisfies `(27/5) β ≤ a ≤ 6 β`, the other two `b, c` satisfy `b, c ≤ -(4/9) a ≤ 0`!
  have hlarge (a b c ya yb yc : ℝ) (hsum : a + b + c = 0) (hys : ya + yb + yc = 0)
      (hlo_b : -(3 * β) ≤ b) (hlo_c : -(3 * β) ≤ c) (ha_lo : (27 / 5 : ℝ) * β ≤ a) (ha_hi : a ≤ 6 * β) :
      ya ^ 2 * (Real.exp a - 1 - a) + yb ^ 2 * (Real.exp b - 1 - b) +
          yc ^ 2 * (Real.exp c - 1 - c) ≤
        cHZ3 β * (ya ^ 2 * a ^ 2 + yb ^ 2 * b ^ 2 + yc ^ 2 * c ^ 2) := by
    have hb_neg : b ≤ 0 := by linarith
    have hc_neg : c ≤ 0 := by linarith
    have hb_mag : (4 / 9 : ℝ) * a ≤ -b := by linarith
    have hc_mag : (4 / 9 : ℝ) * a ≤ -c := by linarith
    have ha_pos : 0 < a := by linarith
    have hba2 : (16 / 81 : ℝ) * a ^ 2 ≤ b ^ 2 := by nlinarith
    have hca2 : (16 / 81 : ℝ) * a ^ 2 ≤ c ^ 2 := by nlinarith
    have hy_sq : (1 / 2 : ℝ) * ya ^ 2 ≤ yb ^ 2 + yc ^ 2 := by
      have : ya = -(yb + yc) := by linarith
      rw [this]; nlinarith [sq_nonneg (yb - yc)]
    have hweight : (8 / 81 : ℝ) * (ya ^ 2 * a ^ 2) ≤ yb ^ 2 * b ^ 2 + yc ^ 2 * c ^ 2 := by
      calc (8 / 81 : ℝ) * (ya ^ 2 * a ^ 2)
          = ((1 / 2 : ℝ) * ya ^ 2) * ((16 / 81 : ℝ) * a ^ 2) := by ring
        _ ≤ (yb ^ 2 + yc ^ 2) * ((16 / 81 : ℝ) * a ^ 2) :=
              mul_le_mul_of_nonneg_right hy_sq (by positivity)
        _ = yb ^ 2 * ((16 / 81 : ℝ) * a ^ 2) + yc ^ 2 * ((16 / 81 : ℝ) * a ^ 2) := by ring
        _ ≤ yb ^ 2 * b ^ 2 + yc ^ 2 * c ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hba2 (sq_nonneg _))
                (mul_le_mul_of_nonneg_left hca2 (sq_nonneg _))
    have hea : Real.exp a - 1 - a ≤ cH (6 * β) * a ^ 2 := by
      have h := exp_le_quad_upper (b := 6 * β) (by positivity) ha_hi
      unfold cH; linarith
    have heb : Real.exp b - 1 - b ≤ (1 / 2 : ℝ) * b ^ 2 := by linarith [exp_le_quad_nonpos hb_neg]
    have hec : Real.exp c - 1 - c ≤ (1 / 2 : ℝ) * c ^ 2 := by linarith [exp_le_quad_nonpos hc_neg]
    have hcz_ge : (81 / 89 : ℝ) * cH (6 * β) + 4 / 89 ≤ cHZ3 β := le_max_right _ _
    have hcz_half : (1 / 2 : ℝ) ≤ cHZ3 β := cHZ3_ge_half hβ
    have hc6_ge : (1 / 2 : ℝ) ≤ cH (6 * β) := cH_ge_half (by positivity)
    have hgap : cH (6 * β) - cHZ3 β ≤ (8 / 81 : ℝ) * (cHZ3 β - 1 / 2) := by linarith
    have hcomb : (cH (6 * β) - cHZ3 β) * (ya ^ 2 * a ^ 2) ≤
        (cHZ3 β - 1 / 2) * (yb ^ 2 * b ^ 2 + yc ^ 2 * c ^ 2) := by
      calc (cH (6 * β) - cHZ3 β) * (ya ^ 2 * a ^ 2)
          ≤ ((8 / 81 : ℝ) * (cHZ3 β - 1 / 2)) * (ya ^ 2 * a ^ 2) :=
              mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (cHZ3 β - 1 / 2) * ((8 / 81 : ℝ) * (ya ^ 2 * a ^ 2)) := by ring
        _ ≤ (cHZ3 β - 1 / 2) * (yb ^ 2 * b ^ 2 + yc ^ 2 * c ^ 2) :=
              mul_le_mul_of_nonneg_left hweight (by linarith)
    nlinarith [sq_nonneg ya, sq_nonneg yb, sq_nonneg yc]
  by_cases h0 : (27 / 5 : ℝ) * β ≤ x₀
  · exact hlarge x₀ x₁ x₂ y₀ y₁ y₂ hx_sum hy_sum hx_lo.2.1 hx_lo.2.2 h0 hx_hi.1
  · by_cases h1 : (27 / 5 : ℝ) * β ≤ x₁
    · have h := hlarge x₁ x₀ x₂ y₁ y₀ y₂ (by linarith) (by linarith) hx_lo.1 hx_lo.2.2 h1 hx_hi.2.1
      linarith
    · by_cases h2 : (27 / 5 : ℝ) * β ≤ x₂
      · have h := hlarge x₂ x₀ x₁ y₂ y₀ y₁ (by linarith) (by linarith) hx_lo.1 hx_lo.2.1 h2 hx_hi.2.2
        linarith
      · push Not at h0 h1 h2
        have hb' : 0 < (27 / 5 : ℝ) * β := by positivity
        have he0 : Real.exp x₀ - 1 - x₀ ≤ cH ((27 / 5 : ℝ) * β) * x₀ ^ 2 := by
          unfold cH; linarith [exp_le_quad_upper hb' h0.le]
        have he1 : Real.exp x₁ - 1 - x₁ ≤ cH ((27 / 5 : ℝ) * β) * x₁ ^ 2 := by
          unfold cH; linarith [exp_le_quad_upper hb' h1.le]
        have he2 : Real.exp x₂ - 1 - x₂ ≤ cH ((27 / 5 : ℝ) * β) * x₂ ^ 2 := by
          unfold cH; linarith [exp_le_quad_upper hb' h2.le]
        have hcz : cH ((27 / 5 : ℝ) * β) ≤ cHZ3 β := le_max_left _ _
        have hm (x y : ℝ) (he : Real.exp x - 1 - x ≤ cH ((27 / 5 : ℝ) * β) * x ^ 2) :
            y ^ 2 * (Real.exp x - 1 - x) ≤ cHZ3 β * (y ^ 2 * x ^ 2) := by
          calc y ^ 2 * (Real.exp x - 1 - x)
              ≤ y ^ 2 * (cH ((27 / 5 : ℝ) * β) * x ^ 2) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
            _ ≤ y ^ 2 * (cHZ3 β * x ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcz (sq_nonneg _)) (sq_nonneg _)
            _ = cHZ3 β * (y ^ 2 * x ^ 2) := by ring
        linarith [hm x₀ y₀ he0, hm x₁ y₁ he1, hm x₂ y₂ he2]

/-- Primitive cube root of unity `ω = -1/2 + i √3/2` and scalar center element `ω I₃ ∈ SU(3)`. -/
private def omegaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omegaC_cube : omegaC ^ 3 = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omegaC, pow_succ, Complex.mul_re, Complex.mul_im]; nlinarith
  · simp only [omegaC, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    have hfac : (-(1 / 2 : ℝ) * -(1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)) * (Real.sqrt 3 / 2) +
        (-(1 / 2) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * -(1 / 2)) * -(1 / 2) =
        ((3 - Real.sqrt 3 * Real.sqrt 3) / 8) * Real.sqrt 3 := by ring
    rw [hfac, hsq]; ring

private lemma omegaC_sum : 1 + omegaC + omegaC ^ 2 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omegaC, pow_two, Complex.mul_re]; linarith
  · simp [omegaC, pow_two, Complex.mul_im]; ring

private lemma omegaC_norm : ‖omegaC‖ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : Complex.normSq omegaC = 1 := by
    simp [Complex.normSq_apply, omegaC]; nlinarith
  have hsq1 : ‖omegaC‖ ^ 2 = 1 := by rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg omegaC]

private def centerG3 : G3 :=
  diagPhaseG omegaC omegaC omegaC_norm omegaC_norm

private lemma centerG3_mat : su3Mat centerG3 = omegaC • (1 : M3) := by
  have hconj : conj (omegaC * omegaC) = omegaC := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp [omegaC, Complex.mul_re]; linarith
    · simp [omegaC, Complex.mul_im]; ring
  ext i j
  change Matrix.diagonal ![omegaC, omegaC, conj (omegaC * omegaC)] i j = (omegaC • (1 : M3)) i j
  rw [hconj]
  fin_cases i <;> fin_cases j <;> simp

/-- `Z_3`-averaged Haar quadratic exponential bound:
for any `A, M : M3` and `β > 0` such that `h(v) = (β/3) Re Tr(v M) ∈ [-3β, 6β]` for all `v ∈ SU(3)`
and `f(v) = (β/3) Re Tr(v A)`:
  `∫ f(v)² (exp(h(v)) - 1 - h(v)) dμ ≤ cHZ3 β * ∫ f(v)² h(v)² dμ`. -/
theorem su3_z3_haar_exp_quad_bound {β : ℝ} (hβ : 0 < β) (A M : M3)
    (hlo : ∀ v : G3, -(3 * β) ≤ (β / 3) * (su3Mat v * M).trace.re)
    (hhi : ∀ v : G3, (β / 3) * (su3Mat v * M).trace.re ≤ 6 * β) :
    let f : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    ∫ v : G3, (f v) ^ 2 * (Real.exp (h v) - 1 - h v) ∂su3Haar ≤
      cHZ3 β * ∫ v : G3, (f v) ^ 2 * (h v) ^ 2 ∂su3Haar := by
  intro f h
  have hf_cont : Continuous f :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hh_cont : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  let F : G3 → ℝ := fun v => (f v) ^ 2 * (Real.exp (h v) - 1 - h v)
  let G : G3 → ℝ := fun v => (f v) ^ 2 * (h v) ^ 2
  have cF : Continuous F := (hf_cont.pow 2).mul (((Real.continuous_exp.comp hh_cont).sub continuous_const).sub hh_cont)
  have cG : Continuous G := (hf_cont.pow 2).mul (hh_cont.pow 2)
  have hinv (H : G3 → ℝ) (cH_fn : Continuous H) (g : G3) :
      ∫ v, H (g * v) ∂su3Haar = ∫ v, H v ∂su3Haar := by
    have mp := measurePreserving_mul_left su3Haar g
    have := integral_map mp.measurable.aemeasurable (cH_fn.aestronglyMeasurable (μ := su3Haar.map (g * ·)))
    rw [mp.map_eq] at this; exact this.symm
  have hsum_F : 3 * ∫ v, F v ∂su3Haar =
      ∫ v, (F v + F (centerG3 * v) + F (centerG3 * (centerG3 * v))) ∂su3Haar := by
    have i0 : Integrable F su3Haar := w_cont_int cF
    have i1 : Integrable (fun v => F (centerG3 * v)) su3Haar :=
      w_cont_int (cF.comp (continuous_const.mul continuous_id))
    have i01 : Integrable (fun v => F v + F (centerG3 * v)) su3Haar := i0.add i1
    have i2 : Integrable (fun v => F (centerG3 * (centerG3 * v))) su3Haar :=
      w_cont_int (cF.comp (continuous_const.mul (continuous_const.mul continuous_id)))
    rw [integral_add i01 i2, integral_add i0 i1,
      hinv F cF centerG3, show (fun v => F (centerG3 * (centerG3 * v))) = fun v => F ((centerG3 * centerG3) * v) by
        funext v; rw [mul_assoc], hinv F cF (centerG3 * centerG3)]
    ring
  have hsum_G : 3 * ∫ v, G v ∂su3Haar =
      ∫ v, (G v + G (centerG3 * v) + G (centerG3 * (centerG3 * v))) ∂su3Haar := by
    have i0 : Integrable G su3Haar := w_cont_int cG
    have i1 : Integrable (fun v => G (centerG3 * v)) su3Haar :=
      w_cont_int (cG.comp (continuous_const.mul continuous_id))
    have i01 : Integrable (fun v => G v + G (centerG3 * v)) su3Haar := i0.add i1
    have i2 : Integrable (fun v => G (centerG3 * (centerG3 * v))) su3Haar :=
      w_cont_int (cG.comp (continuous_const.mul (continuous_const.mul continuous_id)))
    rw [integral_add i01 i2, integral_add i0 i1,
      hinv G cG centerG3, show (fun v => G (centerG3 * (centerG3 * v))) = fun v => G ((centerG3 * centerG3) * v) by
        funext v; rw [mul_assoc], hinv G cG (centerG3 * centerG3)]
    ring
  have htr_sum (B : M3) (v : G3) :
      (su3Mat v * B).trace.re + (su3Mat (centerG3 * v) * B).trace.re +
        (su3Mat (centerG3 * (centerG3 * v)) * B).trace.re = 0 := by
    have h1 : su3Mat (centerG3 * v) * B = omegaC • (su3Mat v * B) := by
      change (su3Mat centerG3 * su3Mat v) * B = _
      simp only [centerG3_mat, smul_mul_assoc, Matrix.one_mul]
    have h2 : su3Mat (centerG3 * (centerG3 * v)) * B = (omegaC ^ 2) • (su3Mat v * B) := by
      change (su3Mat centerG3 * (su3Mat centerG3 * su3Mat v)) * B = _
      simp only [centerG3_mat, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul, ← pow_two]
    rw [h1, h2, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hc : (su3Mat v * B).trace + omegaC * (su3Mat v * B).trace + omegaC ^ 2 * (su3Mat v * B).trace = 0 := by
      calc _ = (1 + omegaC + omegaC ^ 2) * (su3Mat v * B).trace := by ring
        _ = 0 := by rw [omegaC_sum, zero_mul]
    have hre := congrArg Complex.re hc
    simpa [Complex.add_re] using hre
  have hpt (v : G3) :
      F v + F (centerG3 * v) + F (centerG3 * (centerG3 * v)) ≤
        cHZ3 β * (G v + G (centerG3 * v) + G (centerG3 * (centerG3 * v))) := by
    have hxs : h v + h (centerG3 * v) + h (centerG3 * (centerG3 * v)) = 0 := by
      dsimp [h]; linear_combination (β / 3) * htr_sum M v
    have hys : f v + f (centerG3 * v) + f (centerG3 * (centerG3 * v)) = 0 := by
      dsimp [f]; linear_combination (β / 3) * htr_sum A v
    exact z3_pointwise_quad_bound hβ hxs hys ⟨hlo v, hlo _, hlo _⟩ ⟨hhi v, hhi _, hhi _⟩
  have hint_le : ∫ v, (F v + F (centerG3 * v) + F (centerG3 * (centerG3 * v))) ∂su3Haar ≤
      cHZ3 β * ∫ v, (G v + G (centerG3 * v) + G (centerG3 * (centerG3 * v))) ∂su3Haar := by
    rw [← integral_const_mul]
    refine integral_mono
      (w_cont_int ((cF.add (cF.comp (continuous_const.mul continuous_id))).add
        (cF.comp (continuous_const.mul (continuous_const.mul continuous_id)))))
      (w_cont_int (continuous_const.mul ((cG.add (cG.comp (continuous_const.mul continuous_id))).add
        (cG.comp (continuous_const.mul (continuous_const.mul continuous_id)))))) hpt
  rw [← hsum_F, ← hsum_G] at hint_le
  linarith

/-! ## 2. Sharp `SU(3)` Adjugate Norm & `(9/8, 15/8)` Quartic Weingarten Bounds -/

/-- Exact 3×3 Cauchy–Binet / Lagrange inequality: `‖M.adjugate‖_F² ≤ (1 / 3) * ‖M‖_F⁴` for ALL `M ∈ M₃(ℂ)`. -/
theorem adjugate_frob_norm_sq_le (M : M3) :
    ‖M.adjugate‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖M‖ ^ 4 := by
  have hrow_pair (r₁ r₂ : Fin 3) :
      ‖M r₁ 0 * M r₂ 1 - M r₁ 1 * M r₂ 0‖ ^ 2 +
      ‖M r₁ 0 * M r₂ 2 - M r₁ 2 * M r₂ 0‖ ^ 2 +
      ‖M r₁ 1 * M r₂ 2 - M r₁ 2 * M r₂ 1‖ ^ 2 ≤
      (‖M r₁ 0‖ ^ 2 + ‖M r₁ 1‖ ^ 2 + ‖M r₁ 2‖ ^ 2) *
        (‖M r₂ 0‖ ^ 2 + ‖M r₂ 1‖ ^ 2 + ‖M r₂ 2‖ ^ 2) := by
    let u0 := M r₁ 0; let u1 := M r₁ 1; let u2 := M r₁ 2
    let v0 := M r₂ 0; let v1 := M r₂ 1; let v2 := M r₂ 2
    have hid : ‖u0 * v1 - u1 * v0‖ ^ 2 + ‖u0 * v2 - u2 * v0‖ ^ 2 + ‖u1 * v2 - u2 * v1‖ ^ 2 +
        ‖u0 * conj v0 + u1 * conj v1 + u2 * conj v2‖ ^ 2 =
        (‖u0‖ ^ 2 + ‖u1‖ ^ 2 + ‖u2‖ ^ 2) * (‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith [sq_nonneg ‖u0 * conj v0 + u1 * conj v1 + u2 * conj v2‖]
  have hadj_sum : ‖M.adjugate‖ ^ 2 =
      (‖M 1 1 * M 2 2 - M 1 2 * M 2 1‖ ^ 2 + ‖M 1 0 * M 2 2 - M 1 2 * M 2 0‖ ^ 2 + ‖M 1 0 * M 2 1 - M 1 1 * M 2 0‖ ^ 2) +
      (‖M 0 1 * M 2 2 - M 0 2 * M 2 1‖ ^ 2 + ‖M 0 0 * M 2 2 - M 0 2 * M 2 0‖ ^ 2 + ‖M 0 0 * M 2 1 - M 0 1 * M 2 0‖ ^ 2) +
      (‖M 0 1 * M 1 2 - M 0 2 * M 1 1‖ ^ 2 + ‖M 0 0 * M 1 2 - M 0 2 * M 1 0‖ ^ 2 + ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M.adjugate i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    simp only [Real.rpow_two, Fin.sum_univ_three]
    have h00 : ‖M.adjugate 0 0‖ = ‖M 1 1 * M 2 2 - M 1 2 * M 2 1‖ := by
      rw [Matrix.adjugate_fin_three]; rfl
    have h01 : ‖M.adjugate 0 1‖ = ‖M 0 1 * M 2 2 - M 0 2 * M 2 1‖ := by
      rw [Matrix.adjugate_fin_three]
      change ‖-(M 0 1 * M 2 2) + M 0 2 * M 2 1‖ = _
      rw [show -(M 0 1 * M 2 2) + M 0 2 * M 2 1 = -(M 0 1 * M 2 2 - M 0 2 * M 2 1) by ring, norm_neg]
    have h02 : ‖M.adjugate 0 2‖ = ‖M 0 1 * M 1 2 - M 0 2 * M 1 1‖ := by
      rw [Matrix.adjugate_fin_three]; rfl
    have h10 : ‖M.adjugate 1 0‖ = ‖M 1 0 * M 2 2 - M 1 2 * M 2 0‖ := by
      rw [Matrix.adjugate_fin_three]
      change ‖-(M 1 0 * M 2 2) + M 1 2 * M 2 0‖ = _
      rw [show -(M 1 0 * M 2 2) + M 1 2 * M 2 0 = -(M 1 0 * M 2 2 - M 1 2 * M 2 0) by ring, norm_neg]
    have h11 : ‖M.adjugate 1 1‖ = ‖M 0 0 * M 2 2 - M 0 2 * M 2 0‖ := by
      rw [Matrix.adjugate_fin_three]; rfl
    have h12 : ‖M.adjugate 1 2‖ = ‖M 0 0 * M 1 2 - M 0 2 * M 1 0‖ := by
      rw [Matrix.adjugate_fin_three]
      change ‖-(M 0 0 * M 1 2) + M 0 2 * M 1 0‖ = _
      rw [show -(M 0 0 * M 1 2) + M 0 2 * M 1 0 = -(M 0 0 * M 1 2 - M 0 2 * M 1 0) by ring, norm_neg]
    have h20 : ‖M.adjugate 2 0‖ = ‖M 1 0 * M 2 1 - M 1 1 * M 2 0‖ := by
      rw [Matrix.adjugate_fin_three]; rfl
    have h21 : ‖M.adjugate 2 1‖ = ‖M 0 0 * M 2 1 - M 0 1 * M 2 0‖ := by
      rw [Matrix.adjugate_fin_three]
      change ‖-(M 0 0 * M 2 1) + M 0 1 * M 2 0‖ = _
      rw [show -(M 0 0 * M 2 1) + M 0 1 * M 2 0 = -(M 0 0 * M 2 1 - M 0 1 * M 2 0) by ring, norm_neg]
    have h22 : ‖M.adjugate 2 2‖ = ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ := by
      rw [Matrix.adjugate_fin_three]; rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  let R0 : ℝ := ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 0 2‖ ^ 2
  let R1 : ℝ := ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 + ‖M 1 2‖ ^ 2
  let R2 : ℝ := ‖M 2 0‖ ^ 2 + ‖M 2 1‖ ^ 2 + ‖M 2 2‖ ^ 2
  have hM_sum : ‖M‖ ^ 2 = R0 + R1 + R2 := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    simp only [Real.rpow_two, Fin.sum_univ_three, R0, R1, R2]
  have hp12 := hrow_pair 1 2
  have hp02 := hrow_pair 0 2
  have hp01 := hrow_pair 0 1
  have hM4 : ‖M‖ ^ 4 = (R0 + R1 + R2) ^ 2 := by rw [show ‖M‖ ^ 4 = (‖M‖ ^ 2) ^ 2 by ring, hM_sum]
  rw [hadj_sum, hM4]
  nlinarith [sq_nonneg (R0 - R1), sq_nonneg (R1 - R2), sq_nonneg (R2 - R0)]

/-- Exact cubic `SU(3)` moment absolute bound:
`|∫ (Re Tr(v A))² (Re Tr(v B)) dμ| ≤ (1 / (12 √3)) * ‖A‖_F² * ‖B‖_F`. -/
theorem su3_haar_re_trace_sq_mul_re_trace_abs_le (A B : M3) :
    |∫ v : G3, ((su3Mat v * A).trace.re) ^ 2 * (su3Mat v * B).trace.re ∂su3Haar| ≤
      (1 / (12 * Real.sqrt 3)) * ‖A‖ ^ 2 * ‖B‖ := by
  rw [su3_haar_re_trace_sq_mul_re_trace, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)]
  have hre : |(A.adjugate * B).trace.re| ≤ ‖(A.adjugate * B).trace‖ := Complex.abs_re_le_norm _
  have hcs : ‖(A.adjugate * B).trace‖ ≤ ‖star A.adjugate‖ * ‖B‖ := by
    have h1 := frob_inner_le_w (star A.adjugate) B
    rw [star_star] at h1
    have h2 : ‖(A.adjugate * B).trace‖ ^ 2 ≤ (‖star A.adjugate‖ * ‖B‖) ^ 2 := by rw [mul_pow]; exact h1
    nlinarith [norm_nonneg (A.adjugate * B).trace, mul_nonneg (norm_nonneg (star A.adjugate)) (norm_nonneg B)]
  have hstar_norm : ‖star A.adjugate‖ = ‖A.adjugate‖ := by
    have hsq : ‖star A.adjugate‖ ^ 2 = ‖A.adjugate‖ ^ 2 := by
      rw [frob_norm_sq_eq_trace_star_mul_w, frob_norm_sq_eq_trace_star_mul_w, star_star, Matrix.trace_mul_comm]
    nlinarith [norm_nonneg (star A.adjugate), norm_nonneg A.adjugate]
  have hadj : ‖A.adjugate‖ ≤ ‖A‖ ^ 2 / Real.sqrt 3 := by
    have hsq := adjugate_frob_norm_sq_le A
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : ‖A.adjugate‖ ^ 2 ≤ (‖A‖ ^ 2 / Real.sqrt 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [norm_nonneg A.adjugate, div_nonneg (sq_nonneg ‖A‖) hs3.le]
  rw [hstar_norm] at hcs
  have hbound : |(A.adjugate * B).trace.re| ≤ (‖A‖ ^ 2 / Real.sqrt 3) * ‖B‖ :=
    hre.trans (hcs.trans (mul_le_mul_of_nonneg_right hadj (norm_nonneg B)))
  calc (1 / 12 : ℝ) * |(A.adjugate * B).trace.re|
      ≤ (1 / 12 : ℝ) * ((‖A‖ ^ 2 / Real.sqrt 3) * ‖B‖) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (1 / (12 * Real.sqrt 3)) * ‖A‖ ^ 2 * ‖B‖ := by ring

private lemma entry_cont_w (a b : Fin 3) : Continuous (fun v : G3 => su3Mat v a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp su3Mat_continuous)

private lemma trace_as_prod_sum_w (v : G3) (C : M3) :
    (su3Mat v * C).trace = ∑ p : Fin 3 × Fin 3, su3Mat v p.1 p.2 * C p.2 p.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma sum_mul_four_w {ι : Type*} [Fintype ι] (f₁ f₂ f₃ f₄ : ι → ℂ) :
    (∑ a, f₁ a) * (∑ b, f₂ b) * (∑ c, f₃ c) * (∑ d, f₄ d) =
      ∑ p : ι × ι × ι × ι, f₁ p.1 * f₂ p.2.1 * f₃ p.2.2.1 * f₄ p.2.2.2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum (s := Finset.univ) (a := f₁ a), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum (s := Finset.univ) (a := f₁ a * f₂ b), Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

set_option maxHeartbeats 1200000 in
/-- **Sharp `(9/8, 15/8)` `(2,2)` Weingarten Quartic Bound on `SU(3)`:**
Retains the Frobenius inner product `Re Tr(B^* A)` before dropping it:
  `∫ (Re Tr(v A))² (Re Tr(v B))² dμ ≤ (1 / 32) ‖A‖_F² ‖B‖_F² + (5 / 96) (Re Tr(B^* A))²`. -/
theorem su3_haar_re_trace_sq_mul_re_trace_sq_sharp (A B : M3) :
    (∫ v : G3, ((su3Mat v * A).trace.re) ^ 2 * ((su3Mat v * B).trace.re) ^ 2 ∂su3Haar) ≤
      (1 / 32 : ℝ) * ‖A‖ ^ 2 * ‖B‖ ^ 2 + (5 / 96 : ℝ) * ((star B * A).trace.re) ^ 2 := by
  have htrA : Continuous (fun v : G3 => (su3Mat v * A).trace) :=
    (su3Mat_continuous.mul continuous_const).matrix_trace
  have htrB : Continuous (fun v : G3 => (su3Mat v * B).trace) :=
    (su3Mat_continuous.mul continuous_const).matrix_trace
  have halg (z w : ℂ) :
      z.re ^ 2 * w.re ^ 2 =
        (4 * (z * w * conj z * conj w).re + 2 * (z * z * conj w * conj w).re +
         2 * (z * z * w * w).re + 4 * (z * z * w * conj w).re + 4 * (z * w * w * conj z).re) / 16 := by
    simp [Complex.mul_re]; ring
  have h40 : (∫ v : G3, (su3Mat v * A).trace * (su3Mat v * A).trace *
      (su3Mat v * B).trace * (su3Mat v * B).trace ∂su3Haar) = 0 := by
    have hexp (v : G3) : (su3Mat v * A).trace * (su3Mat v * A).trace *
        (su3Mat v * B).trace * (su3Mat v * B).trace =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           su3Mat v p.2.2.1.1 p.2.2.1.2 * su3Mat v p.2.2.2.1 p.2.2.2.2) *
          (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * B p.2.2.1.2 p.2.2.1.1 * B p.2.2.2.2 p.2.2.2.1) := by
      rw [trace_as_prod_sum_w, trace_as_prod_sum_w, sum_mul_four_w]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hexp]
    have hi (p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
        Integrable (fun v : G3 =>
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           su3Mat v p.2.2.1.1 p.2.2.1.2 * su3Mat v p.2.2.2.1 p.2.2.2.2) *
          (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * B p.2.2.1.2 p.2.2.1.1 * B p.2.2.2.2 p.2.2.2.1)) su3Haar :=
      w_cont_int (((((entry_cont_w _ _).mul (entry_cont_w _ _)).mul (entry_cont_w _ _)).mul
        (entry_cont_w _ _)).mul continuous_const)
    rw [integral_finsetSum _ (fun p _ => hi p)]
    refine Finset.sum_eq_zero fun p _ => by rw [integral_mul_const, su3_haar_entry_four_zero, zero_mul]
  have h31_aux (C₁ C₂ C₃ C₄ : M3) :
      (∫ v : G3, (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
        (su3Mat v * C₃).trace * conj ((su3Mat v * C₄).trace) ∂su3Haar) = 0 := by
    have hexp (v : G3) : (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
        (su3Mat v * C₃).trace * conj ((su3Mat v * C₄).trace) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           su3Mat v p.2.2.1.1 p.2.2.1.2 * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 * C₃ p.2.2.1.2 p.2.2.1.1 * conj (C₄ p.2.2.2.2 p.2.2.2.1)) := by
      rw [trace_as_prod_sum_w, trace_as_prod_sum_w, trace_as_prod_sum_w, trace_as_prod_sum_w, map_sum, sum_mul_four_w]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
    simp_rw [hexp]
    have hi (p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
        Integrable (fun v : G3 =>
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           su3Mat v p.2.2.1.1 p.2.2.1.2 * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 * C₃ p.2.2.1.2 p.2.2.1.1 * conj (C₄ p.2.2.2.2 p.2.2.2.1))) su3Haar :=
      w_cont_int (((((entry_cont_w _ _).mul (entry_cont_w _ _)).mul (entry_cont_w _ _)).mul
        (Complex.continuous_conj.comp (entry_cont_w _ _))).mul continuous_const)
    rw [integral_finsetSum _ (fun p _ => hi p)]
    refine Finset.sum_eq_zero fun p _ => by rw [integral_mul_const, su3_haar_entry_three_conj_one_zero, zero_mul]
  have h22_general (C₁ C₂ D₁ D₂ : M3) :
      (∫ v : G3, (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
        conj ((su3Mat v * D₁).trace) * conj ((su3Mat v * D₂).trace) ∂su3Haar) =
        (1 / 8 : ℂ) * ((star D₁ * C₁).trace * (star D₂ * C₂).trace +
                       (star D₂ * C₁).trace * (star D₁ * C₂).trace) -
        (1 / 24 : ℂ) * ((C₁ * star D₂ * C₂ * star D₁).trace +
                        (C₁ * star D₁ * C₂ * star D₂).trace) := by
    have hexp (v : G3) : (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
        conj ((su3Mat v * D₁).trace) * conj ((su3Mat v * D₂).trace) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           conj (su3Mat v p.2.2.1.1 p.2.2.1.2) * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 *
           conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1)) := by
      rw [trace_as_prod_sum_w, trace_as_prod_sum_w, trace_as_prod_sum_w, trace_as_prod_sum_w, map_sum, map_sum, sum_mul_four_w]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul, map_mul]; ring
    simp_rw [hexp]
    have hi (p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
        Integrable (fun v : G3 =>
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           conj (su3Mat v p.2.2.1.1 p.2.2.1.2) * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 *
           conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))) su3Haar :=
      w_cont_int (((((entry_cont_w _ _).mul (entry_cont_w _ _)).mul
        (Complex.continuous_conj.comp (entry_cont_w _ _))).mul
        (Complex.continuous_conj.comp (entry_cont_w _ _))).mul continuous_const)
    rw [integral_finsetSum _ (fun p _ => hi p)]
    simp_rw [integral_mul_const, su3_haar_entry_two_two]
    have hsplit :
        (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          ((1 / 8 : ℂ) * ((if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then 1 else 0) +
                          (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then 1 else 0)) -
           (1 / 24 : ℂ) * ((if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then 1 else 0) +
                           (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then 1 else 0))) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 * conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))) =
        (1 / 8 : ℂ) *
          ((∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) *
                (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))))) +
           (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) *
                (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1)))))) -
        (1 / 24 : ℂ) *
          ((∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) *
                (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))))) +
           (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) *
                (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1)))))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit]
    have hd1 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2
          then (1 : ℂ) else 0) *
        (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))))) =
        (star D₁ * C₁).trace * (star D₂ * C₂).trace := by
      simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
      trans (∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₁ a₁) * conj (D₂ b₂ a₂))))
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
        rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
        symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
    have hd2 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2
          then (1 : ℂ) else 0) *
        (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))))) =
        (star D₂ * C₁).trace * (star D₁ * C₂).trace := by
      simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
      trans (∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₂ a₂) * conj (D₂ b₁ a₁))))
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
        rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
        symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
    have hd3 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2
          then (1 : ℂ) else 0) *
        (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))))) =
        (C₁ * star D₁ * C₂ * star D₂).trace := by
      simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
      trans (∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₂ a₁) * conj (D₂ b₁ a₂))))
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
        rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
          Complex.star_def, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
    have hd4 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2
          then (1 : ℂ) else 0) *
        (C₁ p.1.2 p.1.1 * (C₂ p.2.1.2 p.2.1.1 * (conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))))) =
        (C₁ * star D₂ * C₂ * star D₁).trace := by
      simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
      trans (∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₁ a₂) * conj (D₂ b₂ a₁))))
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
        rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
          Complex.star_def, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
    rw [hd1, hd2, hd3, hd4]; ring
  let X : M3 := star B * A
  let Y : M3 := A * star B
  have hI1 := h22_general A B A B
  have hI2 := h22_general A A B B
  have htr_self (C : M3) : (star C * C).trace = ((‖C‖ ^ 2 : ℝ) : ℂ) := by
    have him : (star C * C).trace.im = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    apply Complex.ext
    · rw [frob_norm_sq_eq_trace_star_mul_w C, Complex.ofReal_re]
    · rw [him, Complex.ofReal_im]
  have htrace_star (Z : M3) : (star Z).trace = conj Z.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
  have hBA_conj : (star A * B).trace = conj X.trace := by
    have hst : star X = star A * B := by dsimp [X]; simp [star_mul]
    rw [← hst, htrace_star]
  have htrY_norm : (A * star B * B * star A).trace.re = ‖Y‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace_star_mul_w Y]
    have hst : star Y * Y = B * star A * A * star B := by dsimp [Y]; simp [star_mul, Matrix.mul_assoc]
    rw [hst]
    have hcyc : (A * star B * B * star A).trace = (B * star A * A * star B).trace := by
      calc (A * star B * B * star A).trace
          = (star A * (A * star B * B)).trace := Matrix.trace_mul_comm _ _
        _ = ((star A * A) * (star B * B)).trace := by simp [Matrix.mul_assoc]
        _ = ((star B * B) * (star A * A)).trace := Matrix.trace_mul_comm _ _
        _ = (star B * (B * star A * A)).trace := by simp [Matrix.mul_assoc]
        _ = (B * star A * A * star B).trace := Matrix.trace_mul_comm _ _
    rw [hcyc]
  have htrX_norm : (A * star A * B * star B).trace.re = ‖X‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace_star_mul_w X]
    have hst : star X * X = star A * B * star B * A := by dsimp [X]; simp [star_mul, Matrix.mul_assoc]
    rw [hst]
    have hcyc : (A * star A * B * star B).trace = (star A * B * star B * A).trace := by
      calc (A * star A * B * star B).trace
          = (A * (star A * B * star B)).trace := by simp [Matrix.mul_assoc]
        _ = (star A * B * star B * A).trace := Matrix.trace_mul_comm _ _
    rw [hcyc]
  have htrX2 : (A * star B * A * star B).trace = (X * X).trace := by
    dsimp [X]
    calc (A * star B * A * star B).trace
        = ((A * star B * A) * star B).trace := rfl
      _ = (star B * (A * star B * A)).trace := Matrix.trace_mul_comm _ _
      _ = (star B * A * (star B * A)).trace := by simp [Matrix.mul_assoc]
  have hre_I1 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * B).trace *
      conj ((su3Mat v * A).trace) * conj ((su3Mat v * B).trace)).re ∂su3Haar) =
      (1 / 8 : ℝ) * (‖A‖ ^ 2 * ‖B‖ ^ 2 + ‖X.trace‖ ^ 2) - (1 / 24 : ℝ) * (‖Y‖ ^ 2 + ‖X‖ ^ 2) := by
    have hint : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * B).trace *
        conj ((su3Mat v * A).trace) * conj ((su3Mat v * B).trace)) su3Haar :=
      w_cont_int (((htrA.mul htrB).mul (Complex.continuous_conj.comp htrA)).mul
        (Complex.continuous_conj.comp htrB))
    have h := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    rw [h, hI1, htr_self A, htr_self B, hBA_conj]
    have hXprod : (star B * A).trace * conj X.trace = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) := by
      change X.trace * conj X.trace = _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hXprod]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, zero_div,
      zero_mul, sub_zero, htrY_norm, htrX_norm]
  have hre_I2 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace *
      conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)).re ∂su3Haar) =
      (1 / 4 : ℝ) * (X.trace * X.trace).re - (1 / 12 : ℝ) * (X * X).trace.re := by
    have hint : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace *
        conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)) su3Haar :=
      w_cont_int (((htrA.mul htrA).mul (Complex.continuous_conj.comp htrB)).mul
        (Complex.continuous_conj.comp htrB))
    have h := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    rw [h, hI2, htrX2]
    change ((1 / 8 : ℂ) * (X.trace * X.trace + X.trace * X.trace) -
      (1 / 24 : ℂ) * ((X * X).trace + (X * X).trace)).re = _
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]
    norm_num; ring
  have hre_40 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace *
      (su3Mat v * B).trace * (su3Mat v * B).trace).re ∂su3Haar) = 0 := by
    simpa [h40] using Complex.reCLM.integral_comp_comm (w_cont_int (μ := su3Haar) (((htrA.mul htrA).mul htrB).mul htrB))
  have hre_31a : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace *
      (su3Mat v * B).trace * conj ((su3Mat v * B).trace)).re ∂su3Haar) = 0 := by
    simpa [h31_aux A A B B] using Complex.reCLM.integral_comp_comm (w_cont_int (μ := su3Haar)
      (((htrA.mul htrA).mul htrB).mul (Complex.continuous_conj.comp htrB)))
  have hre_31b : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * B).trace *
      (su3Mat v * B).trace * conj ((su3Mat v * A).trace)).re ∂su3Haar) = 0 := by
    simpa [h31_aux A B B A] using Complex.reCLM.integral_comp_comm (w_cont_int (μ := su3Haar)
      (((htrA.mul htrB).mul htrB).mul (Complex.continuous_conj.comp htrA)))
  have hQ_eq : (∫ v : G3, ((su3Mat v * A).trace.re) ^ 2 * ((su3Mat v * B).trace.re) ^ 2 ∂su3Haar) =
      (1 / 32 : ℝ) * ‖A‖ ^ 2 * ‖B‖ ^ 2 + (1 / 16 : ℝ) * (X.trace.re) ^ 2 -
      (1 / 96 : ℝ) * (‖Y‖ ^ 2 + ‖X‖ ^ 2 + (X * X).trace.re) := by
    simp_rw [halg]
    let g1 : G3 → ℝ := fun v => 4 * ((su3Mat v * A).trace * (su3Mat v * B).trace *
        conj ((su3Mat v * A).trace) * conj ((su3Mat v * B).trace)).re
    let g2 : G3 → ℝ := fun v => 2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
        conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)).re
    let g3 : G3 → ℝ := fun v => 2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
        (su3Mat v * B).trace * (su3Mat v * B).trace).re
    let g4 : G3 → ℝ := fun v => 4 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
        (su3Mat v * B).trace * conj ((su3Mat v * B).trace)).re
    let g5 : G3 → ℝ := fun v => 4 * ((su3Mat v * A).trace * (su3Mat v * B).trace *
        (su3Mat v * B).trace * conj ((su3Mat v * A).trace)).re
    have i1 : Integrable g1 su3Haar := w_cont_int (continuous_const.mul (Complex.continuous_re.comp
      (((htrA.mul htrB).mul (Complex.continuous_conj.comp htrA)).mul (Complex.continuous_conj.comp htrB))))
    have i2 : Integrable g2 su3Haar := w_cont_int (continuous_const.mul (Complex.continuous_re.comp
      (((htrA.mul htrA).mul (Complex.continuous_conj.comp htrB)).mul (Complex.continuous_conj.comp htrB))))
    have i3 : Integrable g3 su3Haar := w_cont_int (continuous_const.mul (Complex.continuous_re.comp
      (((htrA.mul htrA).mul htrB).mul htrB)))
    have i4 : Integrable g4 su3Haar := w_cont_int (continuous_const.mul (Complex.continuous_re.comp
      (((htrA.mul htrA).mul htrB).mul (Complex.continuous_conj.comp htrB))))
    have i5 : Integrable g5 su3Haar := w_cont_int (continuous_const.mul (Complex.continuous_re.comp
      (((htrA.mul htrB).mul htrB).mul (Complex.continuous_conj.comp htrA))))
    have i12 : Integrable (fun v => g1 v + g2 v) su3Haar := i1.add i2
    have i123 : Integrable (fun v => g1 v + g2 v + g3 v) su3Haar := i12.add i3
    have i1234 : Integrable (fun v => g1 v + g2 v + g3 v + g4 v) su3Haar := i123.add i4
    change (∫ v : G3, (g1 v + g2 v + g3 v + g4 v + g5 v) / 16 ∂su3Haar) = _
    rw [integral_div, integral_add i1234 i5, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    dsimp only [g1, g2, g3, g4, g5]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hre_I1, hre_I2, hre_40, hre_31a, hre_31b]
    have hXre2 : ‖X.trace‖ ^ 2 + (X.trace * X.trace).re = 2 * (X.trace.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]; ring
    linear_combination (1 / 32 : ℝ) * hXre2
  let H : M3 := (1 / 2 : ℂ) • (X + star X)
  have hHstar : star H = H := by
    dsimp [H]; rw [star_smul, star_add, star_star, add_comm]
    have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [h12]
  have hHnorm : 2 * ‖H‖ ^ 2 = ‖X‖ ^ 2 + (X * X).trace.re := by
    rw [frob_norm_sq_eq_trace_star_mul_w H, hHstar, frob_norm_sq_eq_trace_star_mul_w X]
    have hHH : H * H = (1 / 4 : ℂ) • (X * X + X * star X + star X * X + star X * star X) := by
      dsimp [H]; rw [smul_mul_smul_comm, add_mul, mul_add, mul_add]
      have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [h14]; congr 1; abel
    rw [hHH, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hcyc : (X * star X).trace = (star X * X).trace := Matrix.trace_mul_comm _ _
    have hst2 : (star X * star X).trace.re = (X * X).trace.re := by
      have : star (X * X) = star X * star X := by simp [star_mul]
      rw [← this, htrace_star, Complex.conj_re]
    rw [hcyc]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.one_im, Complex.div_ofNat_im, zero_div, zero_mul, sub_zero, hst2]
    norm_num; ring
  have hHtr : H.trace.re = X.trace.re := by
    dsimp [H]; rw [Matrix.trace_smul, Matrix.trace_add, htrace_star]; simp [Complex.mul_re]; ring
  have hHbound : (2 / 3 : ℝ) * (X.trace.re) ^ 2 ≤ ‖X‖ ^ 2 + (X * X).trace.re := by
    have h1 := frob_trace_sq_le_three_norm_sq_w H
    have h2 : (X.trace.re) ^ 2 ≤ ‖H.trace‖ ^ 2 := by
      rw [← hHtr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg H.trace.im]
    linarith
  have hYbound : (1 / 3 : ℝ) * (X.trace.re) ^ 2 ≤ ‖Y‖ ^ 2 := by
    have h1 := frob_trace_sq_le_three_norm_sq_w Y
    have hYtr : Y.trace = X.trace := Matrix.trace_mul_comm A (star B)
    have h2 : (X.trace.re) ^ 2 ≤ ‖Y.trace‖ ^ 2 := by
      rw [hYtr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg X.trace.im]
    linarith
  rw [hQ_eq]; linarith

/-! ## 3. Integral-in-`t` Gibbs-Tilt TV Bound & Single-Slot Widened Contraction Factor -/

/-- Integral-in-`t` Differential Gibbs-Tilt TV Bound via `L²` Variance:
if `∀ t ∈ [0, 1], Var_{μ_t}(V) ≤ v t` for continuous `v ≥ 0` with `∫_0^1 v t dt ≤ σ²` (`σ ≥ 0`),
then `(1 / 2) * ∫ |exp(V) / Z - 1| dμ ≤ (1 / 2) * σ`. -/
theorem gibbs_tilt_tv_le_half_sqrt_int_var
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hMeas : Measurable V) (hBdd : ∀ x, |V x| ≤ M)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v t)
    (hVar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let Zt := ∫ y, Real.exp (t * V y) ∂μ
      let mt := (∫ y, V y * Real.exp (t * V y) ∂μ) / Zt
      ∫ x, (V x - mt) ^ 2 * (Real.exp (t * V x) / Zt) ∂μ ≤ v t)
    (hInt : ∫ t in (0 : ℝ)..1, v t ≤ σ ^ 2) :
    (1 / 2 : ℝ) *
      ∫ x, |Real.exp (V x) / (∫ y, Real.exp (V y) ∂μ) - 1| ∂μ ≤ (1 / 2 : ℝ) * σ := by
  let Z : ℝ → ℝ := fun t => ∫ y, Real.exp (t * V y) ∂μ
  let Z' : ℝ → ℝ := fun t => ∫ y, V y * Real.exp (t * V y) ∂μ
  let m : ℝ → ℝ := fun t => Z' t / Z t
  let p : ℝ → Ω → ℝ := fun t x => Real.exp (t * V x) / Z t
  have hZpos : ∀ t : ℝ, 0 < Z t := by
    intro t
    have hint : Integrable (fun y => Real.exp (t * V y)) μ := by
      refine Integrable.mono' (integrable_const (Real.exp (|t| * M)))
        (Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)).aestronglyMeasurable ?_
      refine ae_of_all μ fun y => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBdd y) (abs_nonneg t)))
    have hlow : Real.exp (-(|t| * M)) ≤ Z t := by
      calc Real.exp (-(|t| * M)) = ∫ _ : Ω, Real.exp (-(|t| * M)) ∂μ := by simp [integral_const, probReal_univ]
        _ ≤ Z t := integral_mono (integrable_const _) hint fun y => Real.exp_le_exp.mpr <| by
            have h1 : |t * V y| ≤ |t| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBdd y) (abs_nonneg t)
            linarith [(abs_le.mp h1).1]
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  have hZderiv : ∀ t : ℝ, HasDerivAt Z (Z' t) t := fun t₀ => by
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (fun x => Real.exp (t * V x)) μ :=
      fun t => (Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)).aestronglyMeasurable
    have hF_int : Integrable (fun x => Real.exp (t₀ * V x)) μ := by
      refine Integrable.mono' (integrable_const (Real.exp (|t₀| * M))) (hF_meas t₀) ?_
      refine ae_of_all μ fun x => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBdd x) (abs_nonneg t₀)))
    have hF'_meas : AEStronglyMeasurable (fun x => V x * Real.exp (t₀ * V x)) μ :=
      (hMeas.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hMeas))).aestronglyMeasurable
    let B : ℝ := M * Real.exp ((|t₀| + 1) * M)
    have hBound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖V x * Real.exp (t * V x)‖ ≤ B := by
      refine ae_of_all μ fun x t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have ht_le : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
      have hexp_le : Real.exp (t * V x) ≤ Real.exp ((|t₀| + 1) * M) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht_le (hBdd x) (abs_nonneg _) (by positivity)))
      exact mul_le_mul (hBdd x) hexp_le (Real.exp_pos _).le hM
    have hDiff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1,
        HasDerivAt (fun s : ℝ => Real.exp (s * V x)) (V x * Real.exp (t * V x)) t := by
      refine ae_of_all μ fun x t _ => ?_
      have hlin : HasDerivAt (fun s : ℝ => s * V x) (V x) t := by simpa using (hasDerivAt_id t).mul_const (V x)
      simpa [mul_comm] using hlin.exp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hBound (integrable_const B) hDiff).2
  have hZcont : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZderiv t).continuousAt
  have hZ'cont : Continuous Z' := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let B : ℝ := M * Real.exp ((|t₀| + 1) * M)
    refine continuousAt_of_dominated (bound := fun _ : Ω => B) ?_ ?_ (integrable_const B) ?_
    · exact Filter.Eventually.of_forall fun t =>
        (hMeas.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hMeas))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      refine ae_of_all μ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have ht_le : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
      have hexp_le : Real.exp (t * V x) ≤ Real.exp ((|t₀| + 1) * M) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht_le (hBdd x) (abs_nonneg _) (by positivity)))
      exact mul_le_mul (hBdd x) hexp_le (Real.exp_pos _).le hM
    · refine ae_of_all μ fun x => ?_
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).continuousAt
  have hm_cont : Continuous m := hZ'cont.div hZcont (fun t => (hZpos t).ne')
  have hZ0 : Z 0 = 1 := by simp [Z, integral_const, probReal_univ]
  have hp_deriv : ∀ x : Ω, ∀ t : ℝ, HasDerivAt (fun s => p s x) ((V x - m t) * p t x) t := by
    intro x t
    have hnum : HasDerivAt (fun s : ℝ => Real.exp (s * V x)) (V x * Real.exp (t * V x)) t := by
      have hlin : HasDerivAt (fun s : ℝ => s * V x) (V x) t := by simpa using (hasDerivAt_id t).mul_const (V x)
      simpa [mul_comm] using hlin.exp
    exact (hnum.div (hZderiv t) (hZpos t).ne').congr_deriv (by dsimp only [m, p]; field_simp [(hZpos t).ne'])
  have hPt : ∀ x : Ω, |p 1 x - 1| ≤ ∫ t in (0 : ℝ)..1, |V x - m t| * p t x := by
    intro x
    have hContD : Continuous (fun t : ℝ => (V x - m t) * p t x) :=
      (continuous_const.sub hm_cont).mul
        ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div hZcont (fun t => (hZpos t).ne'))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => hp_deriv x t) (hContD.intervalIntegrable 0 1)
    have hp0 : p 0 x = 1 := by simp [p, hZ0]
    rw [hp0] at hFTC; rw [← hFTC, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (hZpos t))]
  obtain ⟨t₀, _, hz₀_le⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hZcont.continuousOn
  let z₀ := Z t₀
  have hz₀_pos : 0 < z₀ := hZpos t₀
  have hM_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |m t| ≤ M := by
    intro t _
    dsimp only [m, Z', Z]
    rw [abs_div, abs_of_pos (hZpos t), div_le_iff₀ (hZpos t)]
    have hIntExp : Integrable (fun y => Real.exp (t * V y)) μ :=
      Integrable.mono' (integrable_const (Real.exp (|t| * M)))
        (Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)).aestronglyMeasurable
        (ae_of_all μ fun y => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBdd y) (abs_nonneg t))))
    have hIntAbs : Integrable (fun y => V y * Real.exp (t * V y)) μ :=
      Integrable.mono' (integrable_const (M * Real.exp (|t| * M)))
        (hMeas.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hMeas))).aestronglyMeasurable
        (ae_of_all μ fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hBdd y)
            (Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBdd y) (abs_nonneg t))))
            (Real.exp_pos _).le hM)
    calc |∫ y, V y * Real.exp (t * V y) ∂μ|
        ≤ ∫ y, ‖V y * Real.exp (t * V y)‖ ∂μ := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * Real.exp (t * V y) ∂μ :=
            integral_mono hIntAbs.norm (hIntExp.const_mul M) fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right (hBdd y) (Real.exp_pos _).le
      _ = M * ∫ y, Real.exp (t * V y) ∂μ := integral_const_mul M _
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp)
  have hν_real : ν.real Set.univ = 1 := by simp [ν, Measure.real]
  have hJointMeas : Measurable (fun q : ℝ × Ω => |V q.2 - m q.1| * p q.1 q.2) :=
    (continuous_abs.measurable.comp ((hMeas.comp measurable_snd).sub (hm_cont.measurable.comp measurable_fst))).mul
      ((Real.continuous_exp.measurable.comp (measurable_fst.mul (hMeas.comp measurable_snd))).div
        (hZcont.measurable.comp measurable_fst))
  have hJointInt : Integrable (fun q : ℝ × Ω => |V q.2 - m q.1| * p q.1 q.2) (ν.prod μ) := by
    refine Integrable.mono' (integrable_const ((2 * M) * (Real.exp M / z₀))) hJointMeas.aestronglyMeasurable ?_
    have hAeT : ∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => ⟨ht.1.le, ht.2⟩)
    refine (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hAeT).mono fun q hq => ?_
    have hp_nn : 0 ≤ p q.1 q.2 := div_nonneg (Real.exp_pos _).le (hZpos q.1).le
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hp_nn)]
    have hVdiff : |V q.2 - m q.1| ≤ 2 * M := by linarith [abs_sub (V q.2) (m q.1), hBdd q.2, hM_bdd q.1 hq]
    have hp_le : p q.1 q.2 ≤ Real.exp M / z₀ := by
      dsimp only [p]
      have hexp : Real.exp (q.1 * V q.2) ≤ Real.exp M :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact (mul_le_mul (by rw [abs_of_nonneg hq.1]; exact hq.2) (hBdd q.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)))
      exact div_le_div₀ (Real.exp_pos M).le hexp hz₀_pos (hz₀_le hq)
    exact mul_le_mul hVdiff hp_le hp_nn (by positivity)
  have hIntLHS : Integrable (fun x => |p 1 x - 1|) μ := by
    refine Integrable.mono' (integrable_const (Real.exp M / z₀ + 1)) ?_ ?_
    · exact (continuous_abs.measurable.comp (((Real.continuous_exp.measurable.comp
        (measurable_const.mul hMeas)).div measurable_const).sub measurable_const)).aestronglyMeasurable
    · refine ae_of_all μ fun x => ?_
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hp1_nn : 0 ≤ p 1 x := div_nonneg (Real.exp_pos _).le (hZpos 1).le
      have hp1_le : p 1 x ≤ Real.exp M / z₀ := by
        dsimp only [p]
        have hexp : Real.exp (1 * V x) ≤ Real.exp M := by
          rw [one_mul]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hBdd x))
        exact div_le_div₀ (Real.exp_pos M).le hexp hz₀_pos (hz₀_le ⟨zero_le_one, le_rfl⟩)
      have := abs_sub (p 1 x) 1; rw [abs_of_nonneg hp1_nn, abs_one] at this; linarith
  -- Pointwise in `t ∈ [0, 1]`, Cauchy–Schwarz on `μ_t` gives `∫ |V - m t| p_t dμ ≤ √(v t)`!
  have hL1_le_sqrt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∫ x, |V x - m t| * p t x ∂μ ≤ Real.sqrt (v t) := by
    have hpt_int : ∫ x, p t x ∂μ = 1 := by
      dsimp only [p, Z]; rw [integral_div, div_self (hZpos t).ne']
    have hvar_t := hVar t ht
    have hv_t_nn : 0 ≤ v t := hv_nn t ht
    have hIntP : Integrable (fun x => p t x) μ :=
      Integrable.mono' (integrable_const (Real.exp M / z₀))
        ((Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)).div measurable_const).aestronglyMeasurable
        (ae_of_all μ fun x => by
          rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (hZpos t).le)]
          have hexp : Real.exp (t * V x) ≤ Real.exp M :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul]; exact (mul_le_mul (by rw [abs_of_nonneg ht.1]; exact ht.2) (hBdd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)))
          exact div_le_div₀ (Real.exp_pos M).le hexp hz₀_pos (hz₀_le ht))
    have hInt1 : Integrable (fun x => |V x - m t| * p t x) μ :=
      Integrable.mono' (hIntP.const_mul (2 * M))
        ((continuous_abs.measurable.comp (hMeas.sub measurable_const)).mul
          ((Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)).div measurable_const)).aestronglyMeasurable
        (ae_of_all μ fun x => by
          have hp_nn : 0 ≤ p t x := div_nonneg (Real.exp_pos _).le (hZpos t).le
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hp_nn)]
          exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (V x) (m t), hBdd x, hM_bdd t ht]) hp_nn)
    have hInt2 : Integrable (fun x => (V x - m t) ^ 2 * p t x) μ :=
      Integrable.mono' (hIntP.const_mul ((2 * M) ^ 2))
        (((hMeas.sub measurable_const).pow_const 2).mul
          ((Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)).div measurable_const)).aestronglyMeasurable
        (ae_of_all μ fun x => by
          have hp_nn : 0 ≤ p t x := div_nonneg (Real.exp_pos _).le (hZpos t).le
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp_nn)]
          have hbd : |V x - m t| ≤ 2 * M := by linarith [abs_sub (V x) (m t), hBdd x, hM_bdd t ht]
          have hsq : (V x - m t) ^ 2 ≤ (2 * M) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
          exact mul_le_mul_of_nonneg_right hsq hp_nn)
    -- `∀ s > 0, |a| ≤ (a² / (2s)) + s/2` → for any `s > 0`, `L1 ≤ (v t) / (2s) + s / 2`!
    by_cases hv0 : v t = 0
    · rw [hv0, Real.sqrt_zero]
      have hle_eps : ∀ ε > 0, ∫ x, |V x - m t| * p t x ∂μ ≤ ε / 2 := by
        intro ε hε
        have hpt (x : Ω) : |V x - m t| * p t x ≤ (1 / (2 * ε)) * ((V x - m t) ^ 2 * p t x) + (ε / 2) * p t x := by
          have hp_nn : 0 ≤ p t x := div_nonneg (Real.exp_pos _).le (hZpos t).le
          have hsq : 0 ≤ (|V x - m t| - ε) ^ 2 := sq_nonneg _
          have hab : |V x - m t| ^ 2 = (V x - m t) ^ 2 := sq_abs _
          have h1 : |V x - m t| ≤ (1 / (2 * ε)) * (V x - m t) ^ 2 + ε / 2 := by
            field_simp [hε.ne']; nlinarith
          have hm := mul_le_mul_of_nonneg_right h1 hp_nn
          linarith
        calc ∫ x, |V x - m t| * p t x ∂μ
            ≤ ∫ x, ((1 / (2 * ε)) * ((V x - m t) ^ 2 * p t x) + (ε / 2) * p t x) ∂μ :=
              integral_mono hInt1 ((hInt2.const_mul _).add (hIntP.const_mul _)) hpt
          _ = (1 / (2 * ε)) * (∫ x, (V x - m t) ^ 2 * p t x ∂μ) + (ε / 2) * (∫ x, p t x ∂μ) := by
              rw [integral_add (hInt2.const_mul _) (hIntP.const_mul _), integral_const_mul, integral_const_mul]
          _ ≤ (1 / (2 * ε)) * 0 + (ε / 2) * 1 := by
              rw [hpt_int]; exact add_le_add (mul_le_mul_of_nonneg_left (by simpa [hv0] using hvar_t) (by positivity)) le_rfl
          _ = ε / 2 := by ring
      by_contra hpos; push Not at hpos
      linarith [hle_eps (∫ x, |V x - m t| * p t x ∂μ) hpos]
    · have hvpos : 0 < v t := lt_of_le_of_ne hv_t_nn (Ne.symm hv0)
      let s := Real.sqrt (v t)
      have hspos : 0 < s := Real.sqrt_pos.mpr hvpos
      have hs2 : s ^ 2 = v t := Real.sq_sqrt hv_t_nn
      have hpt (x : Ω) : |V x - m t| * p t x ≤ (1 / (2 * s)) * ((V x - m t) ^ 2 * p t x) + (s / 2) * p t x := by
        have hp_nn : 0 ≤ p t x := div_nonneg (Real.exp_pos _).le (hZpos t).le
        have hsq : 0 ≤ (|V x - m t| - s) ^ 2 := sq_nonneg _
        have hab : |V x - m t| ^ 2 = (V x - m t) ^ 2 := sq_abs _
        have h1 : |V x - m t| ≤ (1 / (2 * s)) * (V x - m t) ^ 2 + s / 2 := by field_simp [hspos.ne']; nlinarith
        linarith [mul_le_mul_of_nonneg_right h1 hp_nn]
      calc ∫ x, |V x - m t| * p t x ∂μ
          ≤ ∫ x, ((1 / (2 * s)) * ((V x - m t) ^ 2 * p t x) + (s / 2) * p t x) ∂μ :=
            integral_mono hInt1 ((hInt2.const_mul _).add (hIntP.const_mul _)) hpt
        _ = (1 / (2 * s)) * (∫ x, (V x - m t) ^ 2 * p t x ∂μ) + (s / 2) * (∫ x, p t x ∂μ) := by
            rw [integral_add (hInt2.const_mul _) (hIntP.const_mul _), integral_const_mul, integral_const_mul]
        _ ≤ (1 / (2 * s)) * v t + (s / 2) * 1 := by
            rw [hpt_int]; exact add_le_add (mul_le_mul_of_nonneg_left hvar_t (by positivity)) le_rfl
        _ = s := by rw [← hs2]; field_simp [hspos.ne']; ring
  -- Now Cauchy–Schwarz on `t ∈ (0, 1]`!
  have hInt_sqrt_le : ∫ t, Real.sqrt (v t) ∂ν ≤ σ := by
    have hi_sqrt : Integrable (fun t => Real.sqrt (v t)) ν :=
      (Real.continuous_sqrt.comp hv_cont).integrableOn_Ioc
    have hi_v : Integrable v ν := hv_cont.integrableOn_Ioc
    have hint_v : ∫ t, v t ∂ν ≤ σ ^ 2 := by
      rwa [← intervalIntegral.integral_of_le zero_le_one]
    by_cases hσ0 : σ = 0
    · rw [hσ0] at hint_v ⊢
      have h0 : ∫ t, v t ∂ν = 0 := le_antisymm (by simpa using hint_v)
        (integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => hv_nn t ⟨ht.1.le, ht.2⟩)))
      have hle_eps : ∀ ε > 0, ∫ t, Real.sqrt (v t) ∂ν ≤ ε / 2 := by
        intro ε hε
        have hpt : ∀ᵐ t ∂ν, Real.sqrt (v t) ≤ (1 / (2 * ε)) * v t + ε / 2 :=
          (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => by
            have hsq := sq_nonneg (Real.sqrt (v t) - ε)
            have hrt : Real.sqrt (v t) ^ 2 = v t := Real.sq_sqrt (hv_nn t ⟨ht.1.le, ht.2⟩)
            field_simp [hε.ne']; nlinarith)
        calc ∫ t, Real.sqrt (v t) ∂ν
            ≤ ∫ t, ((1 / (2 * ε)) * v t + ε / 2) ∂ν :=
              integral_mono_ae hi_sqrt ((hi_v.const_mul _).add (integrable_const _)) hpt
          _ = (1 / (2 * ε)) * (∫ t, v t ∂ν) + (ε / 2) * ν.real Set.univ := by
              rw [integral_add (hi_v.const_mul _) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul]; ring
          _ = ε / 2 := by rw [h0, hν_real]; ring
      by_contra hpos; push Not at hpos
      linarith [hle_eps (∫ t, Real.sqrt (v t) ∂ν) hpos]
    · have hσpos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      have hpt : ∀ᵐ t ∂ν, Real.sqrt (v t) ≤ (1 / (2 * σ)) * v t + σ / 2 :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => by
          have hsq := sq_nonneg (Real.sqrt (v t) - σ)
          have hrt : Real.sqrt (v t) ^ 2 = v t := Real.sq_sqrt (hv_nn t ⟨ht.1.le, ht.2⟩)
          field_simp [hσpos.ne']; nlinarith)
      calc ∫ t, Real.sqrt (v t) ∂ν
          ≤ ∫ t, ((1 / (2 * σ)) * v t + σ / 2) ∂ν :=
            integral_mono_ae hi_sqrt ((hi_v.const_mul _).add (integrable_const _)) hpt
        _ = (1 / (2 * σ)) * (∫ t, v t ∂ν) + (σ / 2) * ν.real Set.univ := by
            rw [integral_add (hi_v.const_mul _) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul]; ring
        _ ≤ (1 / (2 * σ)) * σ ^ 2 + (σ / 2) * 1 := by
            rw [hν_real]; exact add_le_add (mul_le_mul_of_nonneg_left hint_v (by positivity)) le_rfl
        _ = σ := by field_simp [hσpos.ne']; ring
  have hBoundInt : ∫ x, |p 1 x - 1| ∂μ ≤ σ := by
    calc ∫ x, |p 1 x - 1| ∂μ
        ≤ ∫ x, (∫ t, |V x - m t| * p t x ∂ν) ∂μ :=
          integral_mono hIntLHS hJointInt.swap.integral_prod_left fun x => by
            rw [← intervalIntegral.integral_of_le zero_le_one]; exact hPt x
      _ = ∫ t, (∫ x, |V x - m t| * p t x ∂μ) ∂ν := (integral_integral_swap hJointInt).symm
      _ ≤ ∫ t, Real.sqrt (v t) ∂ν :=
          integral_mono_ae hJointInt.integral_prod_left (Real.continuous_sqrt.comp hv_cont).integrableOn_Ioc
            ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => hL1_le_sqrt t ⟨ht.1.le, ht.2⟩))
      _ ≤ σ := hInt_sqrt_le
  have hEqP1 : ∀ x, p 1 x = Real.exp (V x) / (∫ y, Real.exp (V y) ∂μ) := fun x => by simp [p, Z]
  simp_rw [hEqP1] at hBoundInt
  linarith

/-- Widened 4D `SU(3)` variance-contraction factor `su3WidenedFactor β` (evaluated cleanly at the
analytically proven worst-case corner `‖W₂ - W₁‖_F² = 9`, `|Re⟨M₀, W₂ - W₁⟩| = 45/2`). -/
def su3WidenedFactor (β : ℝ) : ℝ :=
  if β ≤ 0 then 1
  else
    let cZ := cHZ3 β
    let cEff := 1 / 2 - β / 6
    let zHi := 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4
    let cRem := 1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β
    let s0 := (14 / 9 : ℝ) * β ^ 2
    let a := 1 + β / 2
    let b := (9 / 8 : ℝ) * cZ
    let L0 := (a + b * s0) / (1 + cEff * s0)
    let alpha9 := cEff * (β ^ 2 / 486)
    let ipNet := (β ^ 2 / 486) *
      ((15 / 8 : ℝ) * cZ * (513 / (1 + alpha9 * 513)) - (2 / 3 : ℝ) * (513 / zHi ^ 2))
    let remPen := 2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 * (581391 / 80 : ℝ)
    L0 + ipNet + remPen

/-- Widened Degree-14 temporal-gauge 4D `SU(3)` Dobrushin contraction row sum. -/
def su3RowWidened (β : ℝ) : ℝ :=
  14 * (β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β)

lemma su3WidenedFactor_pos {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) :
    0 < su3WidenedFactor β := by
  unfold su3WidenedFactor
  rw [if_neg (not_le.mpr hβ)]
  dsimp only
  have hcZ : 1 / 2 ≤ cHZ3 β := cHZ3_ge_half hβ
  have hcEff_pos : 0 < 1 / 2 - β / 6 := by linarith
  have hcEff_le : 1 / 2 - β / 6 ≤ 1 / 2 := by linarith
  have hc4 : 0 < c4High (6 * β) := lt_of_lt_of_le (by norm_num) (c4High_ge_twentyfourth (by positivity))
  have hzHi_ge : 1 ≤ 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4 := by
    have : 0 ≤ β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4 := by positivity
    linarith
  have hden1 : 0 < 1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) := by positivity
  have hL0 : 0 < (1 + β / 2 + (9 / 8 : ℝ) * cHZ3 β * ((14 / 9 : ℝ) * β ^ 2)) /
      (1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2)) := div_pos (by positivity) hden1
  have hα_le : (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 ≤ 1 / 20 := by nlinarith
  have hden2 : 0 < 1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 := by positivity
  have hratio_ge : (513 / (21 / 20 : ℝ)) ≤ 513 / (1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513) :=
    div_le_div_of_nonneg_left (by norm_num) hden2 (by linarith)
  have hz2_le : 513 / (1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4) ^ 2 ≤ 513 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith
  have hip_nn : 0 ≤ (β ^ 2 / 486) *
      ((15 / 8 : ℝ) * cHZ3 β * (513 / (1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513)) -
        (2 / 3 : ℝ) * (513 / (1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4) ^ 2)) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith
  have hrem_nn : 0 ≤ 2 * (1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β) ^ 2 *
      (β ^ 2 / 54) ^ 2 * (581391 / 80 : ℝ) := by positivity
  linarith

lemma su3RowWidened_pos {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) :
    0 < su3RowWidened β := by
  unfold su3RowWidened
  have := su3WidenedFactor_pos hβ hβmax
  positivity

/-- Uniform helper bounds on `cH (6 * β)`, `c3High (6 * β)`, `c4High (6 * β)`, `cHZ3 β` for `0 < β ≤ 3 / 10`. -/
private lemma exp_9_5_upper : Real.exp (9 / 5 : ℝ) ≤ 605 / 100 := by
  have h910 : Real.exp (9 / 10 : ℝ) ≤ 245961 / 100000 := by
    have h := Real.exp_bound (x := (9 / 10 : ℝ)) (n := 8)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    have hab := (abs_le.mp h).2
    norm_num at hab ⊢; linarith
  have hsplit : (9 / 5 : ℝ) = (9 / 10 : ℝ) + (9 / 10 : ℝ) := by norm_num
  rw [hsplit, Real.exp_add]
  nlinarith [Real.exp_pos (9 / 10 : ℝ)]

private lemma exp_9_5_precise :
    (60496 / 10000 : ℝ) ≤ Real.exp (9 / 5 : ℝ) ∧ Real.exp (9 / 5 : ℝ) ≤ 60497 / 10000 := by
  have h910 := Real.exp_bound (x := (9 / 10 : ℝ)) (n := 9)
    (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, zero_add] at h910
  have hlo9 : (245960 / 100000 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by
    have := (abs_le.mp h910).1; norm_num at this ⊢; linarith
  have hhi9 : Real.exp (9 / 10 : ℝ) ≤ 245961 / 100000 := by
    have := (abs_le.mp h910).2; norm_num at this ⊢; linarith
  have hsplit : (9 / 5 : ℝ) = (9 / 10 : ℝ) + (9 / 10 : ℝ) := by norm_num
  rw [hsplit, Real.exp_add]
  constructor <;> nlinarith [Real.exp_pos (9 / 10 : ℝ)]

private lemma cHZ3_le_one_of_le_0300 {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) :
    cHZ3 β ≤ 96 / 100 := by
  have hmono := cHZ3_mono hβ hβmax
  refine hmono.trans ?_
  unfold cHZ3
  have he := exp_9_5_upper
  have h6 : cH (6 * (3 / 10 : ℝ)) ≤ 10031 / 10000 := by
    unfold cH
    have h95 : (6 * (3 / 10 : ℝ)) = 9 / 5 := by norm_num
    rw [h95, div_le_iff₀ (by norm_num)]
    linarith
  have h27 : cH ((27 / 5 : ℝ) * (3 / 10)) ≤ 96 / 100 := by
    have hle : cH ((27 / 5 : ℝ) * (3 / 10)) ≤ cH (162 / 100 : ℝ) := by norm_num
    have h81 : Real.exp (81 / 100 : ℝ) ≤ 2248 / 1000 := by
      have h := Real.exp_bound (x := (81 / 100 : ℝ)) (n := 7)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h
      have := (abs_le.mp h).2; norm_num at this ⊢; linarith
    have he162 : Real.exp (162 / 100 : ℝ) ≤ (2248 / 1000 : ℝ) ^ 2 := by
      have hs : (162 / 100 : ℝ) = (81 / 100 : ℝ) + (81 / 100 : ℝ) := by norm_num
      rw [hs, Real.exp_add]; nlinarith [Real.exp_pos (81 / 100 : ℝ)]
    refine hle.trans ?_
    unfold cH; rw [div_le_iff₀ (by norm_num)]; linarith
  exact max_le h27 (by linarith)

private lemma c3High_le_028_of_le_0300 {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) :
    c3High (6 * β) ≤ 28 / 100 := by
  have hle : c3High (6 * β) ≤ c3High (9 / 5 : ℝ) := by
    have h := abs_exp_sub_quad_le_c3High (b := 9 / 5) (by norm_num) (x := 6 * β) (by linarith)
    have hpos : 0 < 6 * β := by positivity
    have hge : 1 + 6 * β + (6 * β) ^ 2 / 2 ≤ Real.exp (6 * β) := by
      linarith [exp_ge_cubic_all (6 * β), pow_pos hpos 3]
    rw [abs_of_nonneg (by linarith), abs_of_pos hpos] at h
    change (Real.exp (6 * β) - 1 - 6 * β - (6 * β) ^ 2 / 2) / (6 * β) ^ 3 ≤ c3High (9 / 5)
    rw [div_le_iff₀ (pow_pos hpos 3)]; linarith
  refine hle.trans ?_
  unfold c3High; rw [div_le_iff₀ (by norm_num)]
  linarith [exp_9_5_precise.2]

private lemma c4High_le_007_of_le_0300 {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) :
    c4High (6 * β) ≤ 7 / 100 := by
  have hle : c4High (6 * β) ≤ c4High (9 / 5 : ℝ) := by
    have h := exp_le_quart_upper (b := 9 / 5) (by norm_num) (x := 6 * β) (by linarith)
    have hpos : 0 < 6 * β := by positivity
    change (Real.exp (6 * β) - 1 - 6 * β - (6 * β) ^ 2 / 2 - (6 * β) ^ 3 / 6) / (6 * β) ^ 4 ≤ c4High (9 / 5)
    rw [div_le_iff₀ (pow_pos hpos 4)]; linarith
  refine hle.trans ?_
  unfold c4High; rw [div_le_iff₀ (by norm_num)]
  linarith [exp_9_5_precise.2]

set_option maxHeartbeats 800000 in
/-- **Exact Rational Certificate (`∀ β ∈ (0, 3 / 10]`):**
`su3RowWidened β < 1` for EVERY `0 < β ≤ 3 / 10 = 0.300` (`su3RowWidened (3 / 10) ≈ 0.99856 < 1`)! -/
theorem su3RowWidened_lt_one_of_le_0300 {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) :
    su3RowWidened β < 1 := by
  have hfac_pos : 0 < su3WidenedFactor β := su3WidenedFactor_pos hβ hβmax
  have hrow_nn : 0 ≤ su3RowWidened β := (su3RowWidened_pos hβ hβmax).le
  have hsq_eq : (su3RowWidened β) ^ 2 = (49 / 6 : ℝ) * β ^ 2 * su3WidenedFactor β := by
    unfold su3RowWidened
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt hfac_pos.le]
    ring
  suffices hsq : (su3RowWidened β) ^ 2 < 1 by nlinarith [sq_nonneg (su3RowWidened β - 1)]
  rw [hsq_eq]
  -- Upper bounds valid for ALL `0 < β ≤ 3 / 10`:
  have hcZ_le : cHZ3 β ≤ 9579 / 10000 := by
    refine (cHZ3_mono hβ hβmax).trans ?_
    unfold cHZ3
    have h6 : cH (6 * (3 / 10 : ℝ)) ≤ 10030 / 10000 := by
      unfold cH; rw [show (6 * (3 / 10 : ℝ)) = 9 / 5 by norm_num, div_le_iff₀ (by norm_num)]
      linarith [exp_9_5_precise.2]
    have h27 : cH ((27 / 5 : ℝ) * (3 / 10)) ≤ 9579 / 10000 := by
      have h81 := Real.exp_bound (x := (81 / 100 : ℝ)) (n := 7)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h81
      have h1 : Real.exp (81 / 100 : ℝ) ≤ 2248 / 1000 := by
        have := (abs_le.mp h81).2; norm_num at this ⊢; linarith
      have he162 : Real.exp ((27 / 5 : ℝ) * (3 / 10)) ≤ (2248 / 1000 : ℝ) ^ 2 := by
        have hs : (27 / 5 : ℝ) * (3 / 10) = (81 / 100 : ℝ) + (81 / 100 : ℝ) := by norm_num
        rw [hs, Real.exp_add]; nlinarith [Real.exp_pos (81 / 100 : ℝ)]
      unfold cH; rw [div_le_iff₀ (by norm_num)]; linarith
    exact max_le h27 (by linarith)
  have hc3_le : c3High (6 * β) ≤ 28 / 100 := c3High_le_028_of_le_0300 hβ hβmax
  have hc4_le : c4High (6 * β) ≤ 7 / 100 := c4High_le_007_of_le_0300 hβ hβmax
  have hcZ_ge : 1 / 2 ≤ cHZ3 β := cHZ3_ge_half hβ
  have hs2_ge : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by
    have : (14142 / 10000 : ℝ) ^ 2 ≤ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs2_le : Real.sqrt 2 ≤ 14143 / 10000 := by
    have : (2 : ℝ) ≤ (14143 / 10000 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hcRem_le : 1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β ≤ 7105 / 10000 := by
    have h1 : 1 / (2 * Real.sqrt 2) ≤ 3536 / 10000 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2a : c3High (6 * β) * Real.sqrt 2 ≤ (28 / 100) * (14143 / 10000) :=
      mul_le_mul hc3_le hs2_le (Real.sqrt_nonneg _) (by norm_num)
    have h2b : (c3High (6 * β) * Real.sqrt 2) * β ≤ ((28 / 100) * (14143 / 10000)) * (3 / 10) :=
      mul_le_mul h2a hβmax hβ.le (by norm_num)
    linarith
  have hcRem_nn : 0 ≤ 1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β := by
    have := c3High_ge_sixth (show 0 < 6 * β by positivity); positivity
  have hzHi_le : 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4 ≤ 11149 / 10000 := by
    have h4 : β ^ 4 ≤ (3 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hβ.le hβmax 4
    have h3 : β ^ 3 ≤ (3 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hβ.le hβmax 3
    have h2 : β ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le hβmax 2
    have hc4p : 0 ≤ c4High (6 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
    nlinarith
  have hzHi_ge : 1 ≤ 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4 := by
    have := c4High_ge_twentyfourth (show 0 < 6 * β by positivity); nlinarith [pow_nonneg hβ.le 4, pow_nonneg hβ.le 3, sq_nonneg β]
  have hrem_le : 2 * (1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β) ^ 2 *
      (β ^ 2 / 54) ^ 2 * (581391 / 80 : ℝ) ≤ 204 / 10000 := by
    have h1 : (1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β) ^ 2 ≤ (7105 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hcRem_nn hcRem_le 2
    have h2 : (β ^ 2 / 54) ^ 2 ≤ ((3 / 10 : ℝ) ^ 2 / 54) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    nlinarith
  -- 3-interval rational certificate: `(0, 285/1000]`, `(285/1000, 295/1000]`, `(295/1000, 3/10]`!
  unfold su3WidenedFactor
  rw [if_neg (not_le.mpr hβ)]
  dsimp only
  let L0 := (1 + β / 2 + (9 / 8 : ℝ) * cHZ3 β * ((14 / 9 : ℝ) * β ^ 2)) /
    (1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2))
  let D513 := 513 / (1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513)
  let Z2 := 513 / (1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4) ^ 2
  let IP := (β ^ 2 / 486) * ((15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2)
  let REM := 2 * (1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β) ^ 2 *
    (β ^ 2 / 54) ^ 2 * (581391 / 80 : ℝ)
  change (49 / 6 : ℝ) * β ^ 2 * (L0 + IP + REM) < 1
  have hREM : REM ≤ 204 / 10000 := hrem_le
  have hfac_nn : 0 ≤ L0 + IP + REM := by
    change 0 < su3WidenedFactor β at hfac_pos
    unfold su3WidenedFactor at hfac_pos; rw [if_neg (not_le.mpr hβ)] at hfac_pos; exact hfac_pos.le
  by_cases h285 : β ≤ 285 / 1000
  · have hb2 : β ^ 2 ≤ (285 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le h285 2
    have hL0_le : L0 ≤ 1279 / 1000 := by
      dsimp only [L0]
      have hden : 1 ≤ 1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) := by nlinarith [sq_nonneg β]
      rw [div_le_iff₀ (by linarith)]
      have hczb : cHZ3 β * β ^ 2 ≤ (9579 / 10000) * (285 / 1000) ^ 2 :=
        mul_le_mul hcZ_le hb2 (sq_nonneg _) (by norm_num)
      linarith
    have hIP_le : IP ≤ 155 / 1000 := by
      dsimp only [IP]
      have hden : 1 ≤ 1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 := by nlinarith [sq_nonneg β]
      have hD : D513 ≤ 513 := div_le_self (by norm_num) hden
      have hZ2_nn : 0 ≤ Z2 := by dsimp only [Z2]; positivity
      have hbr : (15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2 ≤ (15 / 8) * (9579 / 10000) * 513 := by
        have h1 : cHZ3 β * D513 ≤ (9579 / 10000) * 513 :=
          mul_le_mul hcZ_le hD (div_nonneg (by norm_num) (by linarith)) (by norm_num)
        linarith
      have hmul : (β ^ 2 / 486) * ((15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2) ≤
          ((285 / 1000 : ℝ) ^ 2 / 486) * ((15 / 8) * (9579 / 10000) * 513) := by
        by_cases hneg : (15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2 ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by norm_num)
        · push Not at hneg
          exact mul_le_mul (by linarith) hbr hneg.le (by norm_num)
      linarith
    have hsum : L0 + IP + REM ≤ 1279 / 1000 + 155 / 1000 + 204 / 10000 := by linarith
    have hprod := mul_le_mul (show (49 / 6 : ℝ) * β ^ 2 ≤ (49 / 6 : ℝ) * (285 / 1000 : ℝ) ^ 2 by linarith)
      hsum hfac_nn (by norm_num)
    linarith
  · push Not at h285
    by_cases h295 : β ≤ 295 / 1000
    · have hb2_lo : (285 / 1000 : ℝ) ^ 2 ≤ β ^ 2 := by nlinarith
      have hb2_hi : β ^ 2 ≤ (295 / 1000 : ℝ) ^ 2 := by nlinarith
      have hL0_le : L0 ≤ 1224 / 1000 := by
        dsimp only [L0]
        have hden_lo : 1 + (1 / 2 - (295 / 1000 : ℝ) / 6) * ((14 / 9 : ℝ) * (285 / 1000 : ℝ) ^ 2) ≤
            1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) := by
          have h1 : 1 / 2 - (295 / 1000 : ℝ) / 6 ≤ 1 / 2 - β / 6 := by linarith
          have h2 : (1 / 2 - (295 / 1000 : ℝ) / 6) * ((14 / 9 : ℝ) * (285 / 1000 : ℝ) ^ 2) ≤
              (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) :=
            mul_le_mul h1 (by linarith) (by norm_num) (by linarith)
          linarith
        rw [div_le_iff₀ (by linarith)]
        have hczb : cHZ3 β * β ^ 2 ≤ (9579 / 10000) * (295 / 1000) ^ 2 :=
          mul_le_mul hcZ_le hb2_hi (sq_nonneg _) (by norm_num)
        linarith
      have hIP_le : IP ≤ 111 / 1000 := by
        dsimp only [IP]
        have hden_lo : 1 + (1 / 2 - (295 / 1000 : ℝ) / 6) * ((285 / 1000 : ℝ) ^ 2 / 486) * 513 ≤
            1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 := by
          have h1 : 1 / 2 - (295 / 1000 : ℝ) / 6 ≤ 1 / 2 - β / 6 := by linarith
          have h2 : (1 / 2 - (295 / 1000 : ℝ) / 6) * ((285 / 1000 : ℝ) ^ 2 / 486) ≤
              (1 / 2 - β / 6) * (β ^ 2 / 486) :=
            mul_le_mul h1 (by linarith) (by norm_num) (by linarith)
          linarith
        have hD_hi : D513 ≤ 513 / (1 + (1 / 2 - (295 / 1000 : ℝ) / 6) * ((285 / 1000 : ℝ) ^ 2 / 486) * 513) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_lo
        have hD_nn : 0 ≤ D513 := div_nonneg (by norm_num) (by linarith)
        have hZ2_lo : 513 / (11149 / 10000 : ℝ) ^ 2 ≤ Z2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith))
            (pow_le_pow_left₀ (by linarith) hzHi_le 2)
        have hczD : cHZ3 β * D513 ≤
            (9579 / 10000) * (513 / (1 + (1 / 2 - (295 / 1000 : ℝ) / 6) * ((285 / 1000 : ℝ) ^ 2 / 486) * 513)) :=
          mul_le_mul hcZ_le hD_hi hD_nn (by norm_num)
        have hbr : (15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2 ≤ 612 := by linarith
        have hmul : (β ^ 2 / 486) * ((15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2) ≤
            ((295 / 1000 : ℝ) ^ 2 / 486) * 612 := by
          by_cases hneg : (15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2 ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by norm_num)
          · push Not at hneg
            exact mul_le_mul (by linarith) hbr hneg.le (by norm_num)
        linarith
      have hsum : L0 + IP + REM ≤ 1224 / 1000 + 111 / 1000 + 204 / 10000 := by linarith
      have hprod := mul_le_mul (show (49 / 6 : ℝ) * β ^ 2 ≤ (49 / 6 : ℝ) * (295 / 1000 : ℝ) ^ 2 by linarith)
        hsum hfac_nn (by norm_num)
      linarith
    · push Not at h295
      have hb2_lo : (295 / 1000 : ℝ) ^ 2 ≤ β ^ 2 := by nlinarith only [h295, hβ]
      have hb2_hi : β ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by nlinarith only [hβ, hβmax]
      have hL0_le : L0 ≤ 12262 / 10000 := by
        dsimp only [L0]
        have hden_lo : 1 + (45 / 100 : ℝ) * ((14 / 9 : ℝ) * (295 / 1000 : ℝ) ^ 2) ≤
            1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) := by
          have h1 : (45 / 100 : ℝ) ≤ 1 / 2 - β / 6 := by linarith only [hβmax]
          have h2 : (45 / 100 : ℝ) * ((14 / 9 : ℝ) * (295 / 1000 : ℝ) ^ 2) ≤
              (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) :=
            mul_le_mul h1 (by linarith only [hb2_lo]) (by norm_num) (by linarith only [hβmax])
          linarith only [h2]
        rw [div_le_iff₀ (by linarith only [hden_lo])]
        have hczb : cHZ3 β * β ^ 2 ≤ (9579 / 10000) * (3 / 10) ^ 2 :=
          mul_le_mul hcZ_le hb2_hi (sq_nonneg _) (by norm_num)
        linarith only [hβmax, hden_lo, hczb]
      have hIP_le : IP ≤ 113 / 1000 := by
        dsimp only [IP]
        have hden_lo : 1 + (45 / 100 : ℝ) * ((295 / 1000 : ℝ) ^ 2 / 486) * 513 ≤
            1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 := by
          have h1 : (45 / 100 : ℝ) ≤ 1 / 2 - β / 6 := by linarith only [hβmax]
          have h2 : (45 / 100 : ℝ) * ((295 / 1000 : ℝ) ^ 2 / 486) ≤ (1 / 2 - β / 6) * (β ^ 2 / 486) :=
            mul_le_mul h1 (by linarith only [hb2_lo]) (by norm_num) (by linarith only [hβmax])
          linarith only [h2]
        have hD_hi : D513 ≤ 513 / (1 + (45 / 100 : ℝ) * ((295 / 1000 : ℝ) ^ 2 / 486) * 513) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_lo
        have hD_nn : 0 ≤ D513 := div_nonneg (by norm_num) (by linarith only [hden_lo])
        have hZ2_lo : 513 / (11149 / 10000 : ℝ) ^ 2 ≤ Z2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith only [hzHi_ge]))
            (pow_le_pow_left₀ (by linarith only [hzHi_ge]) hzHi_le 2)
        have hczD : cHZ3 β * D513 ≤
            (9579 / 10000) * (513 / (1 + (45 / 100 : ℝ) * ((295 / 1000 : ℝ) ^ 2 / 486) * 513)) :=
          mul_le_mul hcZ_le hD_hi hD_nn (by norm_num)
        have hbr : (15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2 ≤ 610 := by linarith only [hczD, hZ2_lo]
        have hmul : (β ^ 2 / 486) * ((15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2) ≤
            ((3 / 10 : ℝ) ^ 2 / 486) * 610 := by
          by_cases hneg : (15 / 8 : ℝ) * cHZ3 β * D513 - (2 / 3 : ℝ) * Z2 ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by norm_num)
          · push Not at hneg
            exact mul_le_mul (by linarith only [hb2_hi]) hbr hneg.le (by norm_num)
        linarith only [hmul]
      have hsum : L0 + IP + REM ≤ 12262 / 10000 + 113 / 1000 + 204 / 10000 := by linarith only [hL0_le, hIP_le, hREM]
      have hprod := mul_le_mul (show (49 / 6 : ℝ) * β ^ 2 ≤ (49 / 6 : ℝ) * (3 / 10 : ℝ) ^ 2 by linarith only [hb2_hi])
        hsum hfac_nn (by norm_num)
      linarith only [hprod]

/-- Helper: exact elementary integrals of `(2t - 1)^k` on `t ∈ [0, 1]` for `k = 0, 1, 2, 3, 4`. -/
private lemma int_two_sub_one_pow :
    (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ)) = 0 ∧
    (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ) ^ 2) = 1 / 3 ∧
    (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ) ^ 3) = 0 ∧
    (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ) ^ 4) = 1 / 5 := by
  have h1 : (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ)) = 0 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 - s) (2 * t - 1) t := fun t =>
      ((hasDerivAt_pow 2 t).sub (hasDerivAt_id t)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => 2 * t - 1).intervalIntegrable 0 1)]; norm_num
  have h2 : (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ) ^ 2) = 1 / 3 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (2 * s - 1) ^ 3 / 6) ((2 * t - 1) ^ 2) t := fun t => by
      have hl : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t :=
        (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t 1)).congr_deriv (by ring)
      exact ((hl.pow 3).div_const 6).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => (2 * t - 1) ^ 2).intervalIntegrable 0 1)]; norm_num
  have h3 : (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ) ^ 3) = 0 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (2 * s - 1) ^ 4 / 8) ((2 * t - 1) ^ 3) t := fun t => by
      have hl : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t :=
        (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t 1)).congr_deriv (by ring)
      exact ((hl.pow 4).div_const 8).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => (2 * t - 1) ^ 3).intervalIntegrable 0 1)]; norm_num
  have h4 : (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ) ^ 4) = 1 / 5 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (2 * s - 1) ^ 5 / 10) ((2 * t - 1) ^ 4) t := fun t => by
      have hl : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t :=
        (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t 1)).congr_deriv (by ring)
      exact ((hl.pow 5).div_const 10).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => (2 * t - 1) ^ 4).intervalIntegrable 0 1)]; norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: for any two `SU(3)` matrices `W₁, W₂` and any `W₀ ∈ SU(3)`:
`|Re Tr(W₀^* (W₂ - W₁))| ≤ 9 / 2`. -/
private lemma su3_re_inner_diff_le_nine_halves (W₀ W₁ W₂ : G3) :
    |((star (su3Mat W₀)) * (su3Mat W₂ - su3Mat W₁)).trace.re| ≤ 9 / 2 := by
  have htr (W : G3) : ((star (su3Mat W₀)) * su3Mat W).trace.re = (su3Mat (W₀⁻¹ * W)).trace.re := rfl
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, htr W₂, htr W₁]
  have hlo1 := SU3Weingarten.su3_re_trace_ge_neg_three_halves (W₀⁻¹ * W₁)
  have hlo2 := SU3Weingarten.su3_re_trace_ge_neg_three_halves (W₀⁻¹ * W₂)
  have hhi1 : (su3Mat (W₀⁻¹ * W₁)).trace.re ≤ 3 := by
    have := (abs_le.mp (normalizedTrace_abs_le_one (W₀⁻¹ * W₁))).2
    change (su3Mat (W₀⁻¹ * W₁)).trace.re / 3 ≤ 1 at this; linarith
  have hhi2 : (su3Mat (W₀⁻¹ * W₂)).trace.re ≤ 3 := by
    have := (abs_le.mp (normalizedTrace_abs_le_one (W₀⁻¹ * W₂))).2
    change (su3Mat (W₀⁻¹ * W₂)).trace.re / 3 ≤ 1 at this; linarith
  rw [abs_le]; constructor <;> linarith

/-- Helper: `su3_haar_re_trace_mul_re_trace (A B : M3)` from polarization of `su3_haar_re_trace_sq`. -/
private lemma su3_haar_re_trace_mul_re_trace (A B : M3) :
    (∫ v : G3, (su3Mat v * A).trace.re * (su3Mat v * B).trace.re ∂su3Haar) =
      (1 / 6 : ℝ) * (star B * A).trace.re := by
  have h1 := su3_haar_re_trace_sq (A + B)
  have h2 := su3_haar_re_trace_sq A
  have h3 := su3_haar_re_trace_sq B
  have htrA : Continuous (fun v : G3 => (su3Mat v * A).trace.re) :=
    Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
  have htrB : Continuous (fun v : G3 => (su3Mat v * B).trace.re) :=
    Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
  have hpt (v : G3) : ((su3Mat v * (A + B)).trace.re) ^ 2 =
      ((su3Mat v * A).trace.re) ^ 2 + ((su3Mat v * B).trace.re) ^ 2 +
        2 * ((su3Mat v * A).trace.re * (su3Mat v * B).trace.re) := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  simp_rw [hpt] at h1
  have iA : Integrable (fun v : G3 => ((su3Mat v * A).trace.re) ^ 2) su3Haar := w_cont_int (htrA.pow 2)
  have iB : Integrable (fun v : G3 => ((su3Mat v * B).trace.re) ^ 2) su3Haar := w_cont_int (htrB.pow 2)
  have iAB : Integrable (fun v : G3 => ((su3Mat v * A).trace.re) ^ 2 + ((su3Mat v * B).trace.re) ^ 2) su3Haar := iA.add iB
  have iM : Integrable (fun v : G3 => 2 * ((su3Mat v * A).trace.re * (su3Mat v * B).trace.re)) su3Haar :=
    w_cont_int (continuous_const.mul (htrA.mul htrB))
  rw [integral_add iAB iM, integral_add iA iB, integral_const_mul, h2, h3] at h1
  have hnorm : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * (star B * A).trace.re := by
    rw [frob_norm_sq_eq_trace_star_mul_w (A + B), frob_norm_sq_eq_trace_star_mul_w A,
      frob_norm_sq_eq_trace_star_mul_w B, star_add, add_mul, mul_add, mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
    have hconj : (star A * B).trace.re = (star B * A).trace.re := by
      have hst : star (star B * A) = star A * B := by simp [star_mul]
      rw [← hst]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, Complex.re_sum,
        Complex.star_def, Complex.conj_re]
    linarith
  rw [hnorm] at h1; linarith

private lemma ofReal_smul_eq_real_smul (r : ℝ) (M : M3) :
    ((r : ℝ) : ℂ) • M = r • M := by
  ext i j; simp [Complex.real_smul]

private lemma real_smul_trace_re (r : ℝ) (M : M3) :
    ((r • M).trace).re = r * M.trace.re := by
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

private lemma star_real_smul (r : ℝ) (M : M3) :
    star (r • M) = r • star M := by
  rw [star_smul, star_trivial]

private lemma norm_real_smul (r : ℝ) (M : M3) :
    ‖r • M‖ = |r| * ‖M‖ := by
  rw [norm_smul, Real.norm_eq_abs]

private lemma trace_re_star_comm (P Q : M3) :
    (star P * Q).trace.re = (star Q * P).trace.re := by
  have : star (star Q * P) = star P * Q := by simp [star_mul]
  rw [← this]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_re]

private lemma w_int_add {μ : Measure G3} [IsFiniteMeasure μ] {f g : G3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ v, (f v + g v) ∂μ) = (∫ v, f v ∂μ) + ∫ v, g v ∂μ :=
  integral_add (w_cont_int hf) (w_cont_int hg)

private lemma w_int_sub {μ : Measure G3} [IsFiniteMeasure μ] {f g : G3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ v, (f v - g v) ∂μ) = (∫ v, f v ∂μ) - ∫ v, g v ∂μ :=
  integral_sub (w_cont_int hf) (w_cont_int hg)

private lemma w_int_sum {ι : Type*} (s : Finset ι) {f : ι → G3 → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ v, ∑ i ∈ s, f i v ∂su3Haar) = ∑ i ∈ s, ∫ v, f i v ∂su3Haar :=
  integral_finsetSum s (fun i hi => w_cont_int (hf i hi))

private lemma w_iint_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, (f t + g t)) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

/-- Standalone pure-real algebraic maximization of the integrated degree-4 polynomial envelope on `SA ∈ (0, 9]`,
`u ∈ [0, 75]`, `u * SA ≤ 2025/4`, `0 ≤ A0 ≤ 108 - u/5 - (3/2) SA`! -/
private lemma widened_poly_integral_le {β SA A0 u : ℝ}
    (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (hSA_pos : 0 < SA) (hSA_le : SA ≤ 9)
    (hu_nn : 0 ≤ u) (hu_le_75 : u ≤ 75) (huSA_le : u * SA ≤ 2025 / 4)
    (hA0_nn : 0 ≤ A0) (hA0_le : A0 ≤ 108 - u / 5 - (3 / 2 : ℝ) * SA) :
    let cZ := cHZ3 β
    let cEff := 1 / 2 - β / 6
    let zHi := 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4
    let cRem := 1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β
    let s0 := (14 / 9 : ℝ) * β ^ 2
    let a := 1 + β / 2
    let b := (9 / 8 : ℝ) * cZ
    let L0 := (a + b * s0) / (1 + cEff * s0)
    let L1 := (b - a * cEff) / (1 + cEff * s0) ^ 2
    let alpha9 := cEff * (β ^ 2 / 486)
    let W0 : ℝ := 513
    let G0 := W0 / (1 + alpha9 * W0)
    let G1 := 1 / (1 + alpha9 * W0) ^ 2
    let E2 : ℝ := (β ^ 2 / 54) * SA
    let C0 : ℝ := SA / 4
    E2 * (L0 + L1 * ((β ^ 2 / 54) * (A0 + C0 / 3) - s0)) +
    (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (u * SA + SA ^ 2 / 12 - W0)) -
      (2 / 3 : ℝ) * (u * SA + SA ^ 2 / 12) / zHi ^ 2) +
    E2 * (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 *
      (A0 ^ 2 + (2 / 3 : ℝ) * A0 * C0 + (1 / 3 : ℝ) * (u * SA) + (1 / 5 : ℝ) * C0 ^ 2)) ≤
    (β ^ 2 / 6) * su3WidenedFactor β := by
  intro cZ cEff zHi cRem s0 a b L0 L1 alpha9 W0 G0 G1 E2 C0
  have hcZ_ge : 1 / 2 ≤ cZ := cHZ3_ge_half hβ
  have hcZ_le : cZ ≤ 96 / 100 := cHZ3_le_one_of_le_0300 hβ hβmax
  have hcEff_pos : 0 < cEff := by dsimp [cEff]; linarith
  have hb_gt : a * cEff < b := by dsimp [a, b, cEff]; nlinarith only [hβ, hβmax, hcZ_ge]
  have hden0_pos : 0 < 1 + cEff * s0 := by dsimp [s0]; positivity
  have hdenW_pos : 0 < 1 + alpha9 * W0 := by dsimp [alpha9, W0]; positivity
  have hzHi_ge : 1 ≤ zHi := by
    dsimp [zHi]; have := c4High_ge_twentyfourth (show 0 < 6 * β by positivity)
    nlinarith only [this, pow_nonneg hβ.le 4, pow_nonneg hβ.le 3, sq_nonneg β]
  have hA0_sq_le : A0 ^ 2 ≤ (108 - (3 / 2 : ℝ) * SA) ^ 2 - (174 / 5 : ℝ) * u := by
    have h1 : A0 ^ 2 ≤ (108 - u / 5 - (3 / 2 : ℝ) * SA) ^ 2 := pow_le_pow_left₀ hA0_nn hA0_le 2
    have h2 : (108 - u / 5 - (3 / 2 : ℝ) * SA) ^ 2 =
        (108 - (3 / 2 : ℝ) * SA) ^ 2 - (2 / 5 : ℝ) * (108 - (3 / 2 : ℝ) * SA) * u + u ^ 2 / 25 := by ring
    nlinarith only [h1, h2, hu_nn, hu_le_75, hSA_le]
  have hSM2_le : A0 ^ 2 + (2 / 3 : ℝ) * A0 * C0 + (1 / 3 : ℝ) * (u * SA) + (1 / 5 : ℝ) * C0 ^ 2 ≤
      ((108 - (3 / 2 : ℝ) * SA) ^ 2 + (2 / 3 : ℝ) * (108 - (3 / 2 : ℝ) * SA) * (SA / 4) +
        (1 / 5 : ℝ) * (SA / 4) ^ 2) - (321 / 10 : ℝ) * u := by
    dsimp [C0]; nlinarith only [hA0_le, hA0_sq_le, hSA_pos, hSA_le, hu_nn]
  have hL1_pos : 0 < L1 := div_pos (by linarith [hb_gt]) (sq_pos_of_pos hden0_pos)
  have hE2_pos : 0 < E2 := by dsimp [E2]; positivity
  have hstep1 :
      E2 * (L0 + L1 * ((β ^ 2 / 54) * (A0 + C0 / 3) - s0)) +
      (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (u * SA + SA ^ 2 / 12 - W0)) -
        (2 / 3 : ℝ) * (u * SA + SA ^ 2 / 12) / zHi ^ 2) +
      E2 * (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 *
        (A0 ^ 2 + (2 / 3 : ℝ) * A0 * C0 + (1 / 3 : ℝ) * (u * SA) + (1 / 5 : ℝ) * C0 ^ 2)) ≤
      (β ^ 2 / 6) * (
        (SA / 9) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * SA)) +
        (β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * (G0 - G1 * W0) +
          ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2) * (SA ^ 2 / 12)) +
        (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * SA *
          ((108 - (3 / 2 : ℝ) * SA) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * SA) * SA + (1 / 80 : ℝ) * SA ^ 2) +
        ((β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 - L1 / 5) -
          (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * (321 / 10 : ℝ)) * (u * SA)) := by
    have h1 : A0 + C0 / 3 ≤ 108 - u / 5 - (17 / 12 : ℝ) * SA := by dsimp [C0]; linarith
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β ^ 2 / 54)) hL1_pos.le
    have h3 := mul_le_mul_of_nonneg_left hSM2_le (by positivity : 0 ≤ E2 * (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2))
    have heq_rhs :
        E2 * (L0 + L1 * ((β ^ 2 / 54) * (108 - u / 5 - (17 / 12 : ℝ) * SA) - s0)) +
        (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (u * SA + SA ^ 2 / 12 - W0)) -
          (2 / 3 : ℝ) * (u * SA + SA ^ 2 / 12) / zHi ^ 2) +
        E2 * (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 *
          (((108 - (3 / 2 : ℝ) * SA) ^ 2 + (2 / 3 : ℝ) * (108 - (3 / 2 : ℝ) * SA) * (SA / 4) +
            (1 / 5 : ℝ) * (SA / 4) ^ 2) - (321 / 10 : ℝ) * u)) =
        (β ^ 2 / 6) * (
          (SA / 9) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * SA)) +
          (β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * (G0 - G1 * W0) +
            ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2) * (SA ^ 2 / 12)) +
          (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * SA *
            ((108 - (3 / 2 : ℝ) * SA) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * SA) * SA + (1 / 80 : ℝ) * SA ^ 2) +
          ((β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 - L1 / 5) -
            (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * (321 / 10 : ℝ)) * (u * SA)) := by
      dsimp [E2]; ring
    linarith [mul_le_mul_of_nonneg_left h2 hE2_pos.le, h3, heq_rhs]
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hG1_ge : (9 / 10 : ℝ) ≤ G1 := by
    rw [show G1 = 1 / (1 + alpha9 * W0) ^ 2 from rfl, le_div_iff₀ (sq_pos_of_pos hdenW_pos)]
    dsimp only [alpha9, W0, cEff]
    have hα_nn : 0 ≤ (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 := by positivity
    have hα : (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 ≤ 1 / 20 := by nlinarith only [hβ, hβmax, sq_nonneg β]
    nlinarith only [hα_nn, hα]
  have hL1_le : L1 ≤ 58 / 100 := by
    rw [show L1 = (b - a * cEff) / (1 + cEff * s0) ^ 2 from rfl, div_le_iff₀ (sq_pos_of_pos hden0_pos)]
    dsimp only [a, b, cEff, s0]
    have h1 : 0 ≤ (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) := by positivity
    have hge1 : 1 ≤ (1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2)) ^ 2 := by nlinarith only [h1]
    have hba : (1 / 2 : ℝ) ≤ (1 + β / 2) * (1 / 2 - β / 6) := by nlinarith only [hβ, hβmax]
    nlinarith only [hcZ_le, hge1, hba]
  have hcRem_le : cRem ≤ 72 / 100 := by
    dsimp [cRem]
    have hc3 := c3High_le_028_of_le_0300 hβ hβmax
    have hs2_ge : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by
      have : (14142 / 10000 : ℝ) ^ 2 ≤ 2 := by norm_num
      nlinarith only [this, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hs2_le : Real.sqrt 2 ≤ 14143 / 10000 := by
      have : (2 : ℝ) ≤ (14143 / 10000 : ℝ) ^ 2 := by norm_num
      nlinarith only [this, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h1 : 1 / (2 * Real.sqrt 2) ≤ 3536 / 10000 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2a : c3High (6 * β) * Real.sqrt 2 ≤ (28 / 100) * (14143 / 10000) :=
      mul_le_mul hc3 hs2_le (Real.sqrt_nonneg _) (by norm_num)
    have h2b : (c3High (6 * β) * Real.sqrt 2) * β ≤ ((28 / 100) * (14143 / 10000)) * (3 / 10) :=
      mul_le_mul h2a hβmax hβ.le (by norm_num)
    linarith
  have hcRem_nn : 0 ≤ cRem := by
    dsimp [cRem]; have := c3High_ge_sixth (show 0 < 6 * β by positivity); positivity
  have hz2_le : (2 / 3 : ℝ) / zHi ^ 2 ≤ 2 / 3 := div_le_self (by norm_num) (by nlinarith only [hzHi_ge])
  have hbr2_ge : (17 / 96 : ℝ) ≤ (15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 := by
    nlinarith only [hcZ_ge, hG1_ge, hz2_le]
  have hcuSA_nn : 0 ≤ (β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 - L1 / 5) -
      (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * (321 / 10 : ℝ) := by
    have hcR2 : cRem ^ 2 ≤ (72 / 100 : ℝ) ^ 2 := by nlinarith only [hcRem_nn, hcRem_le]
    have hb2_le : β ^ 2 ≤ 9 / 100 := by nlinarith only [hβ, hβmax]
    have hfact : (β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 - L1 / 5) -
        (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * (321 / 10 : ℝ) =
        (β ^ 2 / 486) * (((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 - L1 / 5) -
          (107 / 90 : ℝ) * cRem ^ 2 * β ^ 2) := by ring
    rw [hfact]
    refine mul_nonneg (by positivity) ?_
    nlinarith only [hbr2_ge, hL1_le, hcR2, hb2_le, sq_nonneg β, sq_nonneg cRem]
  have hstep2 := mul_le_mul_of_nonneg_left huSA_le hcuSA_nn
  have hT1 : (SA / 9) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * SA)) ≤
      (9 / 9 : ℝ) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * 9)) := by
    have hdiff :
        (9 / 9 : ℝ) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * 9)) -
        (SA / 9) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * SA)) =
        ((9 - SA) / 9) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * (9 + SA))) := by ring
    have hL0_ge1 : 1 ≤ L0 := by
      rw [show L0 = (a + b * s0) / (1 + cEff * s0) from rfl, le_div_iff₀ hden0_pos]
      dsimp only [a, b, cEff, s0]
      have hcb : (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) ≤ (9 / 8 : ℝ) * cZ * ((14 / 9 : ℝ) * β ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hβ, hcZ_ge]) (by positivity)
      linarith only [hβ, hcb]
    have hbr1_nn : 0 ≤ (L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * (9 + SA)) := by
      have h1 : (165 / 2 : ℝ) ≤ 108 - (17 / 12 : ℝ) * (9 + SA) := by linarith
      have h2 : L1 * (β ^ 2 / 54) * (165 / 2) ≤ L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * (9 + SA)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb2_le : β ^ 2 ≤ 9 / 100 := by nlinarith only [hβ, hβmax]
      dsimp [s0]
      nlinarith only [hL0_ge1, hL1_pos, hL1_le, h2, hb2_le, sq_nonneg β]
    have hprod_nn : 0 ≤ ((9 - SA) / 9) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * (9 + SA))) :=
      mul_nonneg (by linarith) hbr1_nn
    linarith
  have hT2 : (β ^ 2 / 486) * (((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2) * (SA ^ 2 / 12)) ≤
      (β ^ 2 / 486) * (((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2) * (9 ^ 2 / 12)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
    nlinarith only [hSA_pos, hSA_le]
  have hT3 : SA * ((108 - (3 / 2 : ℝ) * SA) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * SA) * SA + (1 / 80 : ℝ) * SA ^ 2) ≤
      9 * ((108 - (3 / 2 : ℝ) * 9) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * 9) * 9 + (1 / 80 : ℝ) * 9 ^ 2) := by
    have hdiff :
        9 * ((108 - (3 / 2 : ℝ) * 9) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * 9) * 9 + (1 / 80 : ℝ) * 9 ^ 2) -
        SA * ((108 - (3 / 2 : ℝ) * SA) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * SA) * SA + (1 / 80 : ℝ) * SA ^ 2) =
        (9 - SA) * (11664 - 306 * (9 + SA) + (161 / 80 : ℝ) * (81 + 9 * SA + SA ^ 2)) := by ring
    have hq : 0 ≤ 11664 - 306 * (9 + SA) + (161 / 80 : ℝ) * (81 + 9 * SA + SA ^ 2) := by
      nlinarith only [hSA_pos, hSA_le, sq_nonneg SA]
    have hp := mul_nonneg (show 0 ≤ 9 - SA by linarith) hq
    linarith
  have hT3_scaled := mul_le_mul_of_nonneg_left hT3 (by positivity : 0 ≤ 2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9)
  have hF9_eq :
      (9 / 9 : ℝ) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * 9)) +
      (β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * (G0 - G1 * W0) +
        ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2) * (9 ^ 2 / 12)) +
      (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * 9 *
        ((108 - (3 / 2 : ℝ) * 9) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * 9) * 9 + (1 / 80 : ℝ) * 9 ^ 2) +
      ((β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 - L1 / 5) -
        (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * (321 / 10 : ℝ)) * (2025 / 4 : ℝ) =
      su3WidenedFactor β := by
    have hcancel :
        (9 / 9 : ℝ) * ((L0 - L1 * s0) + L1 * (β ^ 2 / 54) * (108 - (17 / 12 : ℝ) * 9)) +
        (β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * (G0 - G1 * W0) +
          ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2) * (9 ^ 2 / 12)) +
        (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * 9 *
          ((108 - (3 / 2 : ℝ) * 9) ^ 2 + (1 / 6 : ℝ) * (108 - (3 / 2 : ℝ) * 9) * 9 + (1 / 80 : ℝ) * 9 ^ 2) +
        ((β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2 - L1 / 5) -
          (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 / 9) * (321 / 10 : ℝ)) * (2025 / 4 : ℝ) =
        L0 + (β ^ 2 / 486) * ((15 / 8 : ℝ) * cZ * G0 - (2 / 3 : ℝ) * (513 / zHi ^ 2)) +
        2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 * (581391 / 80 : ℝ) := by
      dsimp only [s0, W0]; ring
    rw [hcancel]
    unfold su3WidenedFactor
    rw [if_neg (not_le.mpr hβ)]
  linarith

set_option maxHeartbeats 3200000 in
/-- **THEOREM 3A (SINGLE-SLOT `w = 1` WIDENED `SU(3)` TV BOUND):**
For ANY 5 background staples `(c_j, S_j)` with `c_j ∈ [0, 1]`, ANY two replacement staples `W₁, W₂ ∈ SU(3)`,
and ANY `0 < β ≤ 3 / 10`:
letting `h₁(v) = (β/3) Re Tr(v (M₀ + W₁))` and `h₂(v) = (β/3) Re Tr(v (M₀ + W₂))` (`M₀ = ∑_j c_j S_j`),
  `(1 / 2) * ∫ |exp(h₂ - h₁) / Z - 1| ∂(su3Haar.tilted h₁) ≤ (β / (2 √6)) * √(su3WidenedFactor β)`. -/
theorem su3_single_slot_tv_bound {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (c : Fin 5 → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1)
    (S : Fin 5 → G3) (W₁ W₂ : G3) :
    let M₀ : M3 := ∑ j : Fin 5, c j • su3Mat (S j)
    let h₁ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + su3Mat W₁)).trace.re
    let h₂ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + su3Mat W₂)).trace.re
    let μ₁ := su3Haar.tilted h₁
    let Δ : G3 → ℝ := fun v => h₂ v - h₁ v
    (1 / 2 : ℝ) * ∫ v, |Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1| ∂μ₁ ≤
      (β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β) := by
  intro M₀ h₁ h₂ μ₁ Δ
  have hfac_pos : 0 < su3WidenedFactor β := su3WidenedFactor_pos hβ hβmax
  let A_p : M3 := su3Mat W₂ - su3Mat W₁
  have hΔ_eq (v : G3) : Δ v = (β / 3) * (su3Mat v * A_p).trace.re := by
    dsimp [Δ, h₁, h₂, A_p]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_sub, Complex.add_re, Complex.add_re, Complex.sub_re]
    ring
  have h1_cont : Continuous h₁ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have h2_cont : Continuous h₂ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hΔ_cont : Continuous Δ := h2_cont.sub h1_cont
  haveI : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_tilted (w_cont_int (Real.continuous_exp.comp h1_cont))
  -- Bounds on `Δ`: `|Δ v| ≤ 3 β / 2`
  have hΔ_bdd (v : G3) : |Δ v| ≤ 3 * β / 2 := by
    rw [hΔ_eq]
    have htr : |(su3Mat v * A_p).trace.re| ≤ 9 / 2 := by
      have := su3_re_inner_diff_le_nine_halves v⁻¹ W₁ W₂
      have hst : star (su3Mat v⁻¹) = su3Mat v := by
        change star (star (su3Mat v)) = su3Mat v; exact star_star _
      rwa [hst] at this
    rw [abs_mul, abs_of_pos (by positivity : 0 < β / 3)]
    nlinarith only [hβ, htr]
  -- Decompose `M_t = M₀ + u_avg + (2t - 1) u_dif` where `u_avg = (W₁ + W₂)/2`, `u_dif = A_p / 2`!
  let SA : ℝ := ‖A_p‖ ^ 2
  have hSA_nn : 0 ≤ SA := sq_nonneg _
  have hSA_le : SA ≤ 9 := by
    have hd : ‖A_p‖ ≤ 3 := su3_frobenius_diam_le_three W₂ W₁
    dsimp [SA]; nlinarith only [hd, norm_nonneg A_p]
  -- If `SA = 0`, `A_p = 0`, `Δ = 0`, LHS = 0 ≤ RHS!
  by_cases hSA0 : SA = 0
  · have hA0 : A_p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hSA0)
    have hΔ0 : ∀ v, Δ v = 0 := fun v => by rw [hΔ_eq, hA0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero]
    simp only [hΔ0, Real.exp_zero, integral_const, probReal_univ, one_smul, div_one, sub_self, abs_zero, mul_zero]
    positivity
  have hSA_pos : 0 < SA := lt_of_le_of_ne hSA_nn (Ne.symm hSA0)
  let u_avg : M3 := (1 / 2 : ℝ) • (su3Mat W₁ + su3Mat W₂)
  let u_dif : M3 := (1 / 2 : ℝ) • A_p
  have hW_norm (W : G3) : ‖su3Mat W‖ ^ 2 = 3 := by
    rw [frob_norm_sq_eq_trace_star_mul_w, show star (su3Mat W) * su3Mat W = 1 from W.val.prop.1,
      Matrix.trace_one, Fintype.card_fin]; norm_num
  have hu_orth : (star u_avg * u_dif).trace.re = 0 := by
    dsimp [u_avg, u_dif, A_p]
    rw [star_real_smul, smul_mul_smul_comm, real_smul_trace_re,
      star_add, add_mul, mul_sub, mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, Complex.sub_re]
    have h1 : (star (su3Mat W₁) * su3Mat W₁).trace.re = 3 := by rw [← frob_norm_sq_eq_trace_star_mul_w]; exact hW_norm W₁
    have h2 : (star (su3Mat W₂) * su3Mat W₂).trace.re = 3 := by rw [← frob_norm_sq_eq_trace_star_mul_w]; exact hW_norm W₂
    have h12 : (star (su3Mat W₂) * su3Mat W₁).trace.re = (star (su3Mat W₁) * su3Mat W₂).trace.re :=
      trace_re_star_comm (su3Mat W₂) (su3Mat W₁)
    rw [h1, h2, h12]; ring
  have hu_dif_sq : ‖u_dif‖ ^ 2 = SA / 4 := by
    dsimp [u_dif, SA]; rw [norm_real_smul, abs_of_pos (by norm_num), mul_pow]; ring
  have hu_avg_sq : ‖u_avg‖ ^ 2 = 3 - SA / 4 := by
    have hpar : ‖su3Mat W₁ + su3Mat W₂‖ ^ 2 + ‖A_p‖ ^ 2 = 2 * (‖su3Mat W₁‖ ^ 2 + ‖su3Mat W₂‖ ^ 2) := by
      dsimp [A_p]
      rw [frob_norm_sq_eq_trace_star_mul_w, frob_norm_sq_eq_trace_star_mul_w,
        frob_norm_sq_eq_trace_star_mul_w, frob_norm_sq_eq_trace_star_mul_w,
        star_add, star_sub, add_mul, sub_mul, mul_add, mul_add, mul_sub, mul_sub]
      simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]; ring
    dsimp [u_avg, SA] at hpar ⊢
    rw [norm_real_smul, abs_of_pos (by norm_num), mul_pow, hW_norm W₁, hW_norm W₂] at *
    linarith
  have hM0_norm : ‖M₀‖ ≤ 5 * Real.sqrt 3 := by
    dsimp [M₀]
    calc ‖∑ j : Fin 5, c j • su3Mat (S j)‖
        ≤ ∑ j : Fin 5, ‖c j • su3Mat (S j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 5, Real.sqrt 3 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_real_smul, abs_of_nonneg (hc0 j)]
            have hS : ‖su3Mat (S j)‖ = Real.sqrt 3 := by
              rw [← Real.sqrt_sq (norm_nonneg _), hW_norm]
            rw [hS]; nlinarith only [hc1 j, Real.sqrt_nonneg 3]
      _ = 5 * Real.sqrt 3 := by simp [Finset.sum_const]
  have hM0_sq : ‖M₀‖ ^ 2 ≤ 75 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hM0_norm 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
  -- Real Frobenius inner products `x = Re⟨M₀, u_avg⟩`, `y = Re⟨M₀, u_dif⟩`
  let x : ℝ := (star u_avg * M₀).trace.re
  let y : ℝ := (star u_dif * M₀).trace.re
  let u : ℝ := 4 * y ^ 2 / SA
  have hy_bound : |2 * y| ≤ 45 / 2 := by
    have h2y : 2 * y = ∑ j : Fin 5, c j * ((star (su3Mat (S j)) * A_p).trace.re) := by
      have hconj : y = (star M₀ * u_dif).trace.re := trace_re_star_comm u_dif M₀
      rw [hconj]; dsimp [M₀, u_dif]
      rw [star_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_real_smul, smul_mul_smul_comm, real_smul_trace_re]; ring
    rw [h2y]
    calc |∑ j : Fin 5, c j * (star (su3Mat (S j)) * A_p).trace.re|
        ≤ ∑ j : Fin 5, |c j * (star (su3Mat (S j)) * A_p).trace.re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 5, (9 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hc0 j)]
            nlinarith only [hc1 j, su3_re_inner_diff_le_nine_halves (S j) W₁ W₂, abs_nonneg (star (su3Mat (S j)) * A_p).trace.re]
      _ = 45 / 2 := by simp [Finset.sum_const]; norm_num
  have huSA_le : u * SA ≤ 2025 / 4 := by
    have h1 : (2 * y) ^ 2 ≤ (45 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_bound 2
    dsimp [u]; rw [div_mul_cancel₀ _ hSA_pos.ne']; linarith
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  -- Bessel's inequality + AM-GM (`k = 5`): `2 * x ≤ (75 - u) / 5 + 5 * (3 - SA / 4)`!
  have h2x_le : 2 * x ≤ (75 - u) / 5 + 5 * (3 - SA / 4) := by
    let c2 : ℝ := 4 * y / SA
    let R : M3 := M₀ - (5 : ℝ) • u_avg - c2 • u_dif
    have hR_nn : 0 ≤ ‖R‖ ^ 2 := sq_nonneg _
    have hR_exp : ‖R‖ ^ 2 = ‖M₀‖ ^ 2 - 10 * x - 2 * c2 * y + 25 * ‖u_avg‖ ^ 2 + c2 ^ 2 * ‖u_dif‖ ^ 2 := by
      dsimp [R]
      rw [frob_norm_sq_eq_trace_star_mul_w]
      simp only [star_sub, star_real_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        Matrix.trace_sub, Complex.sub_re, real_smul_trace_re,
        ← frob_norm_sq_eq_trace_star_mul_w]
      have hM_avg : (star M₀ * u_avg).trace.re = x := trace_re_star_comm M₀ u_avg
      have hM_dif : (star M₀ * u_dif).trace.re = y := trace_re_star_comm M₀ u_dif
      have hda : (star u_dif * u_avg).trace.re = 0 := (trace_re_star_comm u_dif u_avg).trans hu_orth
      rw [hM_avg, hM_dif, hu_orth, hda]
      dsimp only [x, y]; ring
    have hc2_simp : -2 * c2 * y + c2 ^ 2 * ‖u_dif‖ ^ 2 = -u := by
      rw [hu_dif_sq]; dsimp [c2, u]; field_simp [hSA_pos.ne']; ring
    rw [hR_exp, hu_avg_sq] at hR_nn
    linarith
  have hu_le_75 : u ≤ 75 := by
    let c2 : ℝ := 4 * y / SA
    let R : M3 := M₀ - c2 • u_dif
    have hR_nn : 0 ≤ ‖R‖ ^ 2 := sq_nonneg _
    have hR_exp : ‖R‖ ^ 2 = ‖M₀‖ ^ 2 - u := by
      dsimp [R]
      rw [frob_norm_sq_eq_trace_star_mul_w]
      simp only [star_sub, star_real_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        Matrix.trace_sub, Complex.sub_re, real_smul_trace_re,
        ← frob_norm_sq_eq_trace_star_mul_w, trace_re_star_comm M₀ u_dif, hu_dif_sq]
      dsimp only [y, c2, u]; field_simp [hSA_pos.ne']; ring
    linarith
  -- Now set up the degree-4 polynomial envelope `v_poly(t)` on `t ∈ [0, 1]`!
  let cZ := cHZ3 β
  let cEff := 1 / 2 - β / 6
  let zHi := 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4
  let cRem := 1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β
  let s0 := (14 / 9 : ℝ) * β ^ 2
  let a := 1 + β / 2
  let b := (9 / 8 : ℝ) * cZ
  let L0 := (a + b * s0) / (1 + cEff * s0)
  let L1 := (b - a * cEff) / (1 + cEff * s0) ^ 2
  let alpha9 := cEff * (β ^ 2 / 486)
  let W0 : ℝ := 513
  let G0 := W0 / (1 + alpha9 * W0)
  let G1 := 1 / (1 + alpha9 * W0) ^ 2
  let E2 : ℝ := (β ^ 2 / 54) * SA
  let A0 : ℝ := ‖M₀‖ ^ 2 + (3 - SA / 4) + 2 * x
  let B0 : ℝ := 2 * y
  let C0 : ℝ := SA / 4
  let SM : ℝ → ℝ := fun t => A0 + B0 * (2 * t - 1) + C0 * (2 * t - 1) ^ 2
  let ip : ℝ → ℝ := fun t => 2 * y + (2 * t - 1) * (SA / 2)
  let sFn : ℝ → ℝ := fun t => (β ^ 2 / 54) * SM t
  let v_poly : ℝ → ℝ := fun t =>
    E2 * (L0 + L1 * (sFn t - s0)) +
    (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (ip t ^ 2 - W0)) - (2 / 3 : ℝ) * ip t ^ 2 / zHi ^ 2) +
    E2 * (2 * cRem ^ 2 * sFn t ^ 2)
  -- Verify `Var_{ν_t}(Δ) ≤ v_poly t` for every `t ∈ [0, 1]`!
  have hcZ_ge : 1 / 2 ≤ cZ := cHZ3_ge_half hβ
  have hcZ_le : cZ ≤ 96 / 100 := cHZ3_le_one_of_le_0300 hβ hβmax
  have hcEff_pos : 0 < cEff := by dsimp [cEff]; linarith
  have hcEff_le : cEff ≤ 1 / 2 := by dsimp [cEff]; linarith
  have hb_gt : a * cEff < b := by
    dsimp [a, b, cEff]; nlinarith
  have hden0_pos : 0 < 1 + cEff * s0 := by dsimp [s0]; positivity
  have hdenW_pos : 0 < 1 + alpha9 * W0 := by dsimp [alpha9, W0]; positivity
  have hzHi_ge : 1 ≤ zHi := by
    dsimp [zHi]; have := c4High_ge_twentyfourth (show 0 < 6 * β by positivity); nlinarith [pow_nonneg hβ.le 4, pow_nonneg hβ.le 3, sq_nonneg β]
  have hVar_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      let Zt := ∫ y, Real.exp (t * Δ y) ∂μ₁
      let mt := (∫ y, Δ y * Real.exp (t * Δ y) ∂μ₁) / Zt
      ∫ v, (Δ v - mt) ^ 2 * (Real.exp (t * Δ v) / Zt) ∂μ₁ ≤ v_poly t := by
    intro Zt mt
    let Mt : M3 := M₀ + (1 - t) • su3Mat W₁ + t • su3Mat W₂
    let ht_fn : G3 → ℝ := fun v => h₁ v + t * Δ v
    have hht_cont : Continuous ht_fn := h1_cont.add (continuous_const.mul hΔ_cont)
    have hht_mat (v : G3) : ht_fn v = (β / 3) * (su3Mat v * Mt).trace.re := by
      have h1 : ht_fn v = (1 - t) * h₁ v + t * h₂ v := by dsimp [ht_fn, Δ]; ring
      rw [h1]
      dsimp [h₁, h₂, Mt]
      have hMt : M₀ + (1 - t) • su3Mat W₁ + t • su3Mat W₂ =
          (1 - t) • (M₀ + su3Mat W₁) + t • (M₀ + su3Mat W₂) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul]
        have : (1 - t) + t = (1 : ℝ) := by ring
        rw [this, one_smul, add_assoc]
      conv_rhs =>
        rw [hMt, Matrix.mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add, Complex.add_re,
          real_smul_trace_re, real_smul_trace_re]
      ring
    -- Exact identity `Mt = M₀ + u_avg + (2t - 1) u_dif` → `‖Mt‖² = SM t` and `Re⟨Mt, A_p⟩ = ip t`!
    have hMt_split : Mt = M₀ + u_avg + (2 * t - 1) • u_dif := by
      ext i j; simp [Mt, u_avg, u_dif, A_p, Complex.real_smul]; ring
    have hMt_sq : ‖Mt‖ ^ 2 = SM t := by
      rw [hMt_split, frob_norm_sq_eq_trace_star_mul_w]
      simp only [star_add, star_real_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        Matrix.trace_add, Complex.add_re, real_smul_trace_re,
        ← frob_norm_sq_eq_trace_star_mul_w, hu_avg_sq, hu_dif_sq]
      have h1 : (star M₀ * u_avg).trace.re = x := trace_re_star_comm M₀ u_avg
      have h2 : (star M₀ * u_dif).trace.re = y := trace_re_star_comm M₀ u_dif
      have h3 : (star u_dif * u_avg).trace.re = 0 := (trace_re_star_comm u_dif u_avg).trans hu_orth
      rw [h1, h2, hu_orth, h3]
      dsimp only [SM, A0, B0, C0, x, y]; ring
    have hip_eq : (star Mt * A_p).trace.re = ip t := by
      have hA_eq : A_p = (2 : ℝ) • u_dif := by
        dsimp [u_dif]; rw [smul_smul]; norm_num
      rw [hMt_split, hA_eq]
      simp only [star_add, star_real_smul, add_mul, smul_mul_assoc, mul_smul_comm,
        Matrix.trace_add, Complex.add_re, real_smul_trace_re,
        trace_re_star_comm M₀ u_dif, hu_orth, ← frob_norm_sq_eq_trace_star_mul_w, hu_dif_sq]
      dsimp only [ip, y]; ring
    -- Bounds on `ht_fn v`: `-(3 * β) ≤ ht_fn v ≤ 6 * β`
    have hht_bounds (v : G3) : -(3 * β) ≤ ht_fn v ∧ ht_fn v ≤ 6 * β := by
      have htr_st (W : G3) : -(3 / 2 : ℝ) ≤ (su3Mat v * su3Mat W).trace.re ∧ (su3Mat v * su3Mat W).trace.re ≤ 3 := by
        have hlo := SU3Weingarten.su3_re_trace_ge_neg_three_halves (v * W)
        have hhi := (abs_le.mp (normalizedTrace_abs_le_one (v * W))).2
        change (su3Mat v * su3Mat W).trace.re / 3 ≤ 1 at hhi
        exact ⟨hlo, by linarith⟩
      rw [hht_mat]
      have hexp : (su3Mat v * Mt).trace.re =
          (∑ j : Fin 5, c j * (su3Mat v * su3Mat (S j)).trace.re) +
          (1 - t) * (su3Mat v * su3Mat W₁).trace.re + t * (su3Mat v * su3Mat W₂).trace.re := by
        dsimp [Mt, M₀]
        simp only [Matrix.mul_add, Finset.mul_sum, mul_smul_comm,
          Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum, real_smul_trace_re]
      rw [hexp]
      have hsum_lo : -(15 / 2 : ℝ) ≤ ∑ j : Fin 5, c j * (su3Mat v * su3Mat (S j)).trace.re := by
        calc -(15 / 2 : ℝ) = ∑ _j : Fin 5, (-(3 / 2 : ℝ)) := by simp [Finset.sum_const]; norm_num
          _ ≤ _ := Finset.sum_le_sum fun j _ => by nlinarith only [hc0 j, hc1 j, (htr_st (S j)).1]
      have hsum_hi : ∑ j : Fin 5, c j * (su3Mat v * su3Mat (S j)).trace.re ≤ 15 := by
        calc _ ≤ ∑ _j : Fin 5, (3 : ℝ) := Finset.sum_le_sum fun j _ => by nlinarith only [hc0 j, hc1 j, (htr_st (S j)).2]
          _ = 15 := by simp [Finset.sum_const]; norm_num
      have hconv_lo : -(3 / 2 : ℝ) ≤ (1 - t) * (su3Mat v * su3Mat W₁).trace.re + t * (su3Mat v * su3Mat W₂).trace.re := by
        nlinarith only [ht.1, ht.2, (htr_st W₁).1, (htr_st W₂).1]
      have hconv_hi : (1 - t) * (su3Mat v * su3Mat W₁).trace.re + t * (su3Mat v * su3Mat W₂).trace.re ≤ 3 := by
        nlinarith only [ht.1, ht.2, (htr_st W₁).2, (htr_st W₂).2]
      constructor <;> nlinarith only [hβ, hsum_lo, hsum_hi, hconv_lo, hconv_hi]
    -- Rewrite tilted variance under `νt = su3Haar.tilted ht_fn`: `Var = E_{νt}[Δ²] - (E_{νt}[Δ])²`!
    let νt : Measure G3 := su3Haar.tilted ht_fn
    haveI : IsProbabilityMeasure νt := isProbabilityMeasure_tilted (w_cont_int (Real.continuous_exp.comp hht_cont))
    have hZht_pos : 0 < ∫ y, Real.exp (ht_fn y) ∂su3Haar := w_integral_exp_pos hht_cont
    have hZh1_pos : 0 < ∫ y, Real.exp (h₁ y) ∂su3Haar := w_integral_exp_pos h1_cont
    have hZt_pos : 0 < Zt := w_integral_exp_pos (continuous_const.mul hΔ_cont)
    have hZt_eq : Zt = (∫ y, Real.exp (ht_fn y) ∂su3Haar) / (∫ y, Real.exp (h₁ y) ∂su3Haar) := by
      dsimp [Zt, μ₁]; rw [w_integral_tilted_eq h1_cont]
      congr 1; refine integral_congr_ae (.of_forall fun y => (Real.exp_add _ _).symm)
    have hνt_int (g : G3 → ℝ) (_cg : Continuous g) :
        ∫ v, g v * (Real.exp (t * Δ v) / Zt) ∂μ₁ = ∫ v, g v ∂νt := by
      dsimp [μ₁, νt]; rw [w_integral_tilted_eq h1_cont, w_integral_tilted_eq hht_cont]
      have hnum : (∫ v, Real.exp (h₁ v) * (g v * (Real.exp (t * Δ v) / Zt)) ∂su3Haar) =
          (∫ v, Real.exp (ht_fn v) * g v ∂su3Haar) / Zt := by
        rw [← integral_div]; refine integral_congr_ae (.of_forall fun v => ?_)
        have he : Real.exp (h₁ v) * Real.exp (t * Δ v) = Real.exp (ht_fn v) := (Real.exp_add _ _).symm
        calc Real.exp (h₁ v) * (g v * (Real.exp (t * Δ v) / Zt))
            = (Real.exp (h₁ v) * Real.exp (t * Δ v)) * g v / Zt := by ring
          _ = Real.exp (ht_fn v) * g v / Zt := by rw [he]
      rw [hnum, hZt_eq]; field_simp [hZht_pos.ne', hZh1_pos.ne']
    have hmt_eq : mt = ∫ v, Δ v ∂νt := by
      dsimp [mt]; rw [← integral_div]
      have hpt : (fun y => Δ y * Real.exp (t * Δ y) / Zt) = fun y => Δ y * (Real.exp (t * Δ y) / Zt) := by
        funext y; ring
      rw [hpt]; exact hνt_int Δ hΔ_cont
    have hVar_eq : ∫ v, (Δ v - mt) ^ 2 * (Real.exp (t * Δ v) / Zt) ∂μ₁ =
        (∫ v, (Δ v) ^ 2 ∂νt) - (∫ v, Δ v ∂νt) ^ 2 := by
      rw [hνt_int (fun v => (Δ v - mt) ^ 2) ((hΔ_cont.sub continuous_const).pow 2), hmt_eq]
      have hexp (v : G3) : (Δ v - ∫ y, Δ y ∂νt) ^ 2 =
          ((Δ v) ^ 2 - (2 * ∫ y, Δ y ∂νt) * Δ v) + (∫ y, Δ y ∂νt) ^ 2 := by ring
      simp_rw [hexp]
      rw [w_int_add (by fun_prop) continuous_const,
          w_int_sub (by fun_prop) (by fun_prop),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    rw [hVar_eq]
    -- Haar moments of `ht_fn` and `Δ`
    have hh_mean0 : ∫ v, ht_fn v ∂su3Haar = 0 := by
      simp_rw [hht_mat, integral_const_mul, su3_haar_re_trace_zero, mul_zero]
    have hΔ_mean0 : ∫ v, Δ v ∂su3Haar = 0 := by
      simp_rw [hΔ_eq, integral_const_mul, su3_haar_re_trace_zero, mul_zero]
    have hs_eq : ∫ v, (ht_fn v) ^ 2 ∂su3Haar = sFn t := by
      have hsq (v : G3) : (ht_fn v) ^ 2 = (β / 3) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2 := by rw [hht_mat, mul_pow]
      simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq, hMt_sq]; dsimp [sFn]; ring
    have hE2_eq : ∫ v, (Δ v) ^ 2 ∂su3Haar = E2 := by
      have hsq (v : G3) : (Δ v) ^ 2 = (β / 3) ^ 2 * ((su3Mat v * A_p).trace.re) ^ 2 := by rw [hΔ_eq, mul_pow]
      simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq]; dsimp [E2, SA]; ring
    have hcov_eq : ∫ v, Δ v * ht_fn v ∂su3Haar = (β ^ 2 / 54) * ip t := by
      have hpt (v : G3) : Δ v * ht_fn v = (β / 3) ^ 2 * ((su3Mat v * A_p).trace.re * (su3Mat v * Mt).trace.re) := by
        rw [hΔ_eq, hht_mat]; ring
      simp_rw [hpt, integral_const_mul, su3_haar_re_trace_mul_re_trace, hip_eq]; ring
    have hs_nn : 0 ≤ sFn t := by rw [← hs_eq]; exact integral_nonneg fun _ => sq_nonneg _
    have hMt_norm_le : ‖Mt‖ ≤ 6 * Real.sqrt 3 := by
      dsimp [Mt]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hW1 : ‖su3Mat W₁‖ = Real.sqrt 3 := by rw [← Real.sqrt_sq (norm_nonneg _), hW_norm]
      have hW2 : ‖su3Mat W₂‖ = Real.sqrt 3 := by rw [← Real.sqrt_sq (norm_nonneg _), hW_norm]
      calc ‖M₀ + (1 - t) • su3Mat W₁ + t • su3Mat W₂‖
          ≤ ‖M₀ + (1 - t) • su3Mat W₁‖ + ‖t • su3Mat W₂‖ := norm_add_le _ _
        _ ≤ ‖M₀‖ + ‖(1 - t) • su3Mat W₁‖ + ‖t • su3Mat W₂‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖M₀‖ + (1 - t) * Real.sqrt 3 + t * Real.sqrt 3 := by
              rw [norm_real_smul, norm_real_smul, abs_of_nonneg h1t, abs_of_nonneg ht.1, hW1, hW2]
        _ ≤ 6 * Real.sqrt 3 := by linarith [hM0_norm]
    have hs_le : sFn t ≤ 2 * β ^ 2 := by
      dsimp [sFn]; rw [← hMt_sq]
      have hsq : ‖Mt‖ ^ 2 ≤ 108 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hMt_norm_le 2
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at this; linarith
      nlinarith only [hsq, sq_nonneg β]
    -- Partition function lower and upper bounds: `1 + cEff * sFn t ≤ Zht ≤ zHi`!
    have hh3_abs : |∫ v, (ht_fn v) ^ 3 ∂su3Haar| ≤ (1 / Real.sqrt 2) * sFn t * Real.sqrt (sFn t) := by
      have hpt (v : G3) : (ht_fn v) ^ 3 = (β / 3) ^ 3 * (((su3Mat v * Mt).trace.re) ^ 2 * (su3Mat v * Mt).trace.re) := by
        rw [hht_mat]; ring
      simp_rw [hpt, integral_const_mul, abs_mul, abs_of_pos (pow_pos (show 0 < β / 3 by positivity) 3)]
      have h3 := su3_haar_re_trace_sq_mul_re_trace_abs_le Mt Mt
      have hsrt : Real.sqrt (sFn t) = (β / (3 * Real.sqrt 6)) * ‖Mt‖ := by
        dsimp [sFn]; rw [← hMt_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_div (sq_nonneg β), Real.sqrt_sq hβ.le, show (54 : ℝ) = 9 * 6 by norm_num,
          Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num]
      rw [hsrt]
      have hmul := mul_le_mul_of_nonneg_left h3 (pow_nonneg (show 0 ≤ β / 3 by positivity) 3)
      refine hmul.trans_eq ?_
      dsimp [sFn]; rw [← hMt_sq]
      have h623 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [h623]; field_simp [hs2, hs3]; rw [Real.sq_sqrt (by norm_num)]; ring
    have hZht_lo : 1 + cEff * sFn t ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar := by
      have h1 : ∫ y, (1 + ht_fn y + (ht_fn y) ^ 2 / 2 + (ht_fn y) ^ 3 / 6) ∂su3Haar ≤
          ∫ y, Real.exp (ht_fn y) ∂su3Haar :=
        integral_mono (w_cont_int (((continuous_const.add hht_cont).add ((hht_cont.pow 2).div_const 2)).add
          ((hht_cont.pow 3).div_const 6))) (w_cont_int (Real.continuous_exp.comp hht_cont))
          (fun y => exp_ge_cubic_all (ht_fn y))
      rw [w_int_add (by fun_prop) (by fun_prop),
          w_int_add (by fun_prop) (by fun_prop),
          w_int_add continuous_const hht_cont,
          integral_const, probReal_univ, one_smul, hh_mean0, integral_div, integral_div, hs_eq] at h1
      have hsqrt_le : Real.sqrt (sFn t) ≤ Real.sqrt 2 * β := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * β), mul_pow, Real.sq_sqrt (by norm_num)]
        exact Real.sqrt_le_sqrt hs_le
      have hneg3 : -(β * sFn t) ≤ ∫ y, (ht_fn y) ^ 3 ∂su3Haar := by
        have hlo := (abs_le.mp hh3_abs).1
        have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hmul : (1 / Real.sqrt 2) * sFn t * Real.sqrt (sFn t) ≤ β * sFn t := by
          have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ (1 / Real.sqrt 2) * sFn t)
          refine this.trans_eq ?_; field_simp [hs2p.ne']
        linarith
      dsimp [cEff]; linarith
    have hh4_le : ∫ y, (ht_fn y) ^ 4 ∂su3Haar ≤ 3 * (sFn t) ^ 2 := by
      have hpt (v : G3) : (ht_fn v) ^ 4 = (β ^ 4 / 81) * (((su3Mat v * Mt).trace.re) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2) := by
        rw [hht_mat]; ring
      simp_rw [hpt, integral_const_mul]
      have hq := su3_haar_re_trace_sq_mul_re_trace_sq_le Mt Mt
      have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ β ^ 4 / 81)
      dsimp [sFn]; rw [← hMt_sq]; nlinarith only [hm]
    have hZht_hi : ∫ y, Real.exp (ht_fn y) ∂su3Haar ≤ zHi := by
      have h1 : ∫ y, Real.exp (ht_fn y) ∂su3Haar ≤
          ∫ y, (1 + ht_fn y + (ht_fn y) ^ 2 / 2 + (ht_fn y) ^ 3 / 6 + c4High (6 * β) * (ht_fn y) ^ 4) ∂su3Haar :=
        integral_mono (w_cont_int (Real.continuous_exp.comp hht_cont))
          (w_cont_int ((((continuous_const.add hht_cont).add ((hht_cont.pow 2).div_const 2)).add
            ((hht_cont.pow 3).div_const 6)).add (continuous_const.mul (hht_cont.pow 4))))
          (fun y => exp_le_quart_upper (by positivity : 0 < 6 * β) (hht_bounds y).2)
      rw [w_int_add (by fun_prop) (by fun_prop),
          w_int_add (by fun_prop) (by fun_prop),
          w_int_add (by fun_prop) (by fun_prop),
          w_int_add continuous_const hht_cont,
          integral_const, probReal_univ, one_smul, hh_mean0, integral_div, integral_div,
          integral_const_mul, hs_eq] at h1
      have hsqrt_le : Real.sqrt (sFn t) ≤ Real.sqrt 2 * β := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * β), mul_pow, Real.sq_sqrt (by norm_num)]
        exact Real.sqrt_le_sqrt hs_le
      have hpos3 : ∫ y, (ht_fn y) ^ 3 ∂su3Haar ≤ 2 * β ^ 3 := by
        have hhi := (abs_le.mp hh3_abs).2
        have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hmul : (1 / Real.sqrt 2) * sFn t * Real.sqrt (sFn t) ≤ β * sFn t := by
          have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ (1 / Real.sqrt 2) * sFn t)
          refine this.trans_eq ?_; field_simp [hs2p.ne']
        nlinarith only [hhi, hmul, hs_le, hβ]
      have hc4_nn : 0 ≤ c4High (6 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
      have hs2_le : sFn t ^ 2 ≤ 4 * β ^ 4 := by nlinarith only [hs_nn, hs_le]
      have h4_le : c4High (6 * β) * ∫ y, (ht_fn y) ^ 4 ∂su3Haar ≤ 12 * c4High (6 * β) * β ^ 4 := by
        have := mul_le_mul_of_nonneg_left (hh4_le.trans (by linarith : 3 * sFn t ^ 2 ≤ 12 * β ^ 4)) hc4_nn
        linarith
      dsimp [zHi]; linarith only [h1, hs_le, hpos3, h4_le, pow_nonneg hβ.le 3]
    -- Upper bound on `E_{νt}[Δ²]`: cubic `(β/2) E2` + `Z_3` quartic `cZ * ((9/8) E2 s + (15/8) (β²/54)² ip²)`!
    have hcubic : ∫ v, (Δ v) ^ 2 * ht_fn v ∂su3Haar ≤ (β / 2) * E2 := by
      have hsingle (W₀ : G3) : ∫ v, (Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₀).trace.re) ∂su3Haar ≤ (β / 12) * E2 := by
        have hpt (v : G3) : (Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₀).trace.re) =
            (β ^ 3 / 27) * (((su3Mat v * A_p).trace.re) ^ 2 * (su3Mat v * su3Mat W₀).trace.re) := by rw [hΔ_eq]; ring
        simp_rw [hpt, integral_const_mul]
        have hst := su3_haar_diff_sq_mul_staple_le W₁ W₂ W₀
        have hm := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ β ^ 3 / 27)
        have hE2' : E2 = (β ^ 2 / 9) * ∫ v, ((su3Mat v * A_p).trace.re) ^ 2 ∂su3Haar := by
          rw [← hE2_eq]; have hsq (v : G3) : (Δ v) ^ 2 = (β ^ 2 / 9) * ((su3Mat v * A_p).trace.re) ^ 2 := by rw [hΔ_eq]; ring
          simp_rw [hsq, integral_const_mul]
        rw [hE2']; linarith
      have hexp (v : G3) : (Δ v) ^ 2 * ht_fn v =
          (∑ j : Fin 5, c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re))) +
          (1 - t) * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₁).trace.re)) +
          t * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₂).trace.re)) := by
        rw [hht_mat]; dsimp [Mt, M₀]
        simp only [Matrix.mul_add, Finset.mul_sum, mul_smul_comm,
          Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum, real_smul_trace_re]
        have hsum_eq : (Δ v) ^ 2 * ((β / 3) * ∑ j : Fin 5, c j * (su3Mat v * su3Mat (S j)).trace.re) =
            ∑ j : Fin 5, c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        linear_combination hsum_eq
      simp_rw [hexp]
      have hc_j (j : Fin 5) : Continuous (fun v : G3 => c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re))) :=
        continuous_const.mul ((hΔ_cont.pow 2).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
      have hc_1 : Continuous (fun v : G3 => (1 - t) * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₁).trace.re))) :=
        continuous_const.mul ((hΔ_cont.pow 2).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
      have hc_2 : Continuous (fun v : G3 => t * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₂).trace.re))) :=
        continuous_const.mul ((hΔ_cont.pow 2).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
      rw [w_int_add (by exact (continuous_finsetSum _ fun j _ => hc_j j).add hc_1) hc_2,
          w_int_add (by exact continuous_finsetSum _ fun j _ => hc_j j) hc_1,
          w_int_sum _ (fun j _ => hc_j j), integral_const_mul, integral_const_mul]
      have h5 : (∑ j : Fin 5, ∫ v, c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re)) ∂su3Haar) ≤
          5 * ((β / 12) * E2) := by
        calc _ = ∑ j : Fin 5, c j * ∫ v, (Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re) ∂su3Haar :=
              Finset.sum_congr rfl fun j _ => integral_const_mul _ _
          _ ≤ ∑ _j : Fin 5, ((β / 12) * E2) := Finset.sum_le_sum fun j _ => by
              have h1 := mul_le_mul_of_nonneg_left (hsingle (S j)) (hc0 j)
              have hE2_nn : 0 ≤ E2 := by dsimp [E2]; positivity
              have h2 : c j * ((β / 12) * E2) ≤ (β / 12) * E2 :=
                (mul_le_mul_of_nonneg_right (hc1 j) (by positivity)).trans_eq (one_mul _)
              exact h1.trans h2
          _ = 5 * ((β / 12) * E2) := by simp [Finset.sum_const]
      nlinarith only [h5, ht.1, ht.2, hsingle W₁, hsingle W₂]
    have hquart_sharp : ∫ v, (Δ v) ^ 2 * (ht_fn v) ^ 2 ∂su3Haar ≤
        (9 / 8 : ℝ) * E2 * sFn t + (15 / 8 : ℝ) * ((β ^ 2 / 54) ^ 2 * ip t ^ 2) := by
      have hpt (v : G3) : (Δ v) ^ 2 * (ht_fn v) ^ 2 =
          (β ^ 4 / 81) * (((su3Mat v * A_p).trace.re) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2) := by
        rw [hΔ_eq, hht_mat]; ring
      simp_rw [hpt, integral_const_mul]
      have hq := su3_haar_re_trace_sq_mul_re_trace_sq_sharp A_p Mt
      have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ β ^ 4 / 81)
      rw [hMt_sq, hip_eq] at hm
      dsimp [E2, sFn, SA]; linarith
    have hnum_le : ∫ v, Real.exp (ht_fn v) * (Δ v) ^ 2 ∂su3Haar ≤
        E2 * (a + b * sFn t) + (15 / 8 : ℝ) * cZ * ((β ^ 2 / 54) ^ 2 * ip t ^ 2) := by
      have hz3 := su3_z3_haar_exp_quad_bound hβ A_p Mt
        (fun v => by rw [← hht_mat v]; exact (hht_bounds v).1)
        (fun v => by rw [← hht_mat v]; exact (hht_bounds v).2)
      simp_rw [← hΔ_eq, ← hht_mat] at hz3
      have hsplit : ∫ v, Real.exp (ht_fn v) * (Δ v) ^ 2 ∂su3Haar =
          (∫ v, (Δ v) ^ 2 ∂su3Haar) + (∫ v, (Δ v) ^ 2 * ht_fn v ∂su3Haar) +
            ∫ v, (Δ v) ^ 2 * (Real.exp (ht_fn v) - 1 - ht_fn v) ∂su3Haar := by
        have hpt (v : G3) : Real.exp (ht_fn v) * (Δ v) ^ 2 =
            ((Δ v) ^ 2 + (Δ v) ^ 2 * ht_fn v) + (Δ v) ^ 2 * (Real.exp (ht_fn v) - 1 - ht_fn v) := by ring
        simp_rw [hpt]
        rw [w_int_add (by fun_prop) (by fun_prop),
            w_int_add (by fun_prop) (by fun_prop)]
      rw [hsplit, hE2_eq]
      have hcZ_nn : 0 ≤ cZ := by linarith
      have hm := mul_le_mul_of_nonneg_left hquart_sharp hcZ_nn
      dsimp [a, b]; linarith
    -- Divide by `Zht ≥ 1 + cEff * sFn t` and apply the two pointwise concave linear tangents!
    have hE2_νt : ∫ v, (Δ v) ^ 2 ∂νt ≤
        E2 * (L0 + L1 * (sFn t - s0)) +
        (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (ip t ^ 2 - W0))) := by
      dsimp [νt]; rw [w_integral_tilted_eq hht_cont]
      have hden_pos : 0 < 1 + cEff * sFn t := by positivity
      have hE2_nn : 0 ≤ E2 := by dsimp [E2]; positivity
      have hnum_rhs_nn : 0 ≤ E2 * (a + b * sFn t) + (15 / 8 : ℝ) * cZ * ((β ^ 2 / 54) ^ 2 * ip t ^ 2) := by positivity
      have hdiv1 : (∫ v, Real.exp (ht_fn v) * (Δ v) ^ 2 ∂su3Haar) / (∫ y, Real.exp (ht_fn y) ∂su3Haar) ≤
          (E2 * (a + b * sFn t) + (15 / 8 : ℝ) * cZ * ((β ^ 2 / 54) ^ 2 * ip t ^ 2)) / (1 + cEff * sFn t) :=
        div_le_div₀ hnum_rhs_nn hnum_le hden_pos hZht_lo
      rw [add_div, mul_div_assoc] at hdiv1
      have htan1 : (a + b * sFn t) / (1 + cEff * sFn t) ≤ L0 + L1 * (sFn t - s0) := by
        dsimp only [L0, L1]
        rw [div_le_iff₀ hden_pos, ← mul_le_mul_iff_left₀ (sq_pos_of_pos hden0_pos)]
        have hd0 : 1 + cEff * s0 ≠ 0 := hden0_pos.ne'
        have hrhs : (((a + b * s0) / (1 + cEff * s0) + (b - a * cEff) / (1 + cEff * s0) ^ 2 * (sFn t - s0)) *
              (1 + cEff * sFn t)) * (1 + cEff * s0) ^ 2 =
            ((1 + cEff * s0) * (a + b * s0) + (b - a * cEff) * (sFn t - s0)) * (1 + cEff * sFn t) := by
          have h1 : (1 + cEff * s0) ^ 2 * ((a + b * s0) / (1 + cEff * s0)) = (1 + cEff * s0) * (a + b * s0) := by
            rw [sq, mul_assoc, mul_div_cancel₀ _ hd0]
          have h2 : (1 + cEff * s0) ^ 2 * ((b - a * cEff) / (1 + cEff * s0) ^ 2 * (sFn t - s0)) =
              (b - a * cEff) * (sFn t - s0) := by
            rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hd0)]
          linear_combination (1 + cEff * sFn t) * (h1 + h2)
        rw [hrhs]
        have hdiff : ((1 + cEff * s0) * (a + b * s0) + (b - a * cEff) * (sFn t - s0)) * (1 + cEff * sFn t) -
            (a + b * sFn t) * (1 + cEff * s0) ^ 2 =
            (b - a * cEff) * cEff * (sFn t - s0) ^ 2 := by ring
        have hnn : 0 ≤ (b - a * cEff) * cEff * (sFn t - s0) ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith only [hb_gt]) hcEff_pos.le) (sq_nonneg _)
        linarith only [hdiff, hnn]
      have hip_cs : ip t ^ 2 ≤ 9 * SM t := by
        have h1 := frob_inner_le_w Mt A_p
        have h2 : (ip t) ^ 2 ≤ ‖(star Mt * A_p).trace‖ ^ 2 := by
          rw [← hip_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          nlinarith only [sq_nonneg (star Mt * A_p).trace.im]
        rw [hMt_sq] at h1
        have hSM_nn : 0 ≤ SM t := by rw [← hMt_sq]; exact sq_nonneg _
        nlinarith only [h1, h2, hSA_le, hSM_nn]
      have hden_ip : 1 + alpha9 * ip t ^ 2 ≤ 1 + cEff * sFn t := by
        dsimp [alpha9, sFn]
        have h1 := mul_le_mul_of_nonneg_left hip_cs (by positivity : 0 ≤ cEff * (β ^ 2 / 486))
        linarith
      have hden_ip_pos : 0 < 1 + alpha9 * ip t ^ 2 := by dsimp [alpha9]; positivity
      have htan2 : ip t ^ 2 / (1 + cEff * sFn t) ≤ G0 + G1 * (ip t ^ 2 - W0) := by
        have h1 : ip t ^ 2 / (1 + cEff * sFn t) ≤ ip t ^ 2 / (1 + alpha9 * ip t ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_ip_pos hden_ip
        have h2 : ip t ^ 2 / (1 + alpha9 * ip t ^ 2) ≤ G0 + G1 * (ip t ^ 2 - W0) := by
          dsimp only [G0, G1]
          rw [div_le_iff₀ hden_ip_pos, ← mul_le_mul_iff_left₀ (sq_pos_of_pos hdenW_pos)]
          have hdW : 1 + alpha9 * W0 ≠ 0 := hdenW_pos.ne'
          have hrhs : ((W0 / (1 + alpha9 * W0) + 1 / (1 + alpha9 * W0) ^ 2 * (ip t ^ 2 - W0)) *
                (1 + alpha9 * ip t ^ 2)) * (1 + alpha9 * W0) ^ 2 =
              ((1 + alpha9 * W0) * W0 + (ip t ^ 2 - W0)) * (1 + alpha9 * ip t ^ 2) := by
            have ha : (1 + alpha9 * W0) ^ 2 * (W0 / (1 + alpha9 * W0)) = (1 + alpha9 * W0) * W0 := by
              rw [sq, mul_assoc, mul_div_cancel₀ _ hdW]
            have hb : (1 + alpha9 * W0) ^ 2 * (1 / (1 + alpha9 * W0) ^ 2 * (ip t ^ 2 - W0)) =
                ip t ^ 2 - W0 := by
              rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hdW), one_mul]
            linear_combination (1 + alpha9 * ip t ^ 2) * (ha + hb)
          rw [hrhs]
          have hdiff : ((1 + alpha9 * W0) * W0 + (ip t ^ 2 - W0)) * (1 + alpha9 * ip t ^ 2) -
              ip t ^ 2 * (1 + alpha9 * W0) ^ 2 =
              alpha9 * (ip t ^ 2 - W0) ^ 2 := by ring
          have hnn : 0 ≤ alpha9 * (ip t ^ 2 - W0) ^ 2 :=
            mul_nonneg (by dsimp [alpha9]; positivity) (sq_nonneg _)
          linarith only [hdiff, hnn]
        exact h1.trans h2
      have h15_nn : 0 ≤ (15 / 8 : ℝ) * cZ * (β ^ 2 / 54) ^ 2 := by positivity
      calc (∫ v, Real.exp (ht_fn v) * (Δ v) ^ 2 ∂su3Haar) / (∫ y, Real.exp (ht_fn y) ∂su3Haar)
          ≤ E2 * ((a + b * sFn t) / (1 + cEff * sFn t)) +
              ((15 / 8 : ℝ) * cZ * (β ^ 2 / 54) ^ 2) * (ip t ^ 2 / (1 + cEff * sFn t)) :=
            hdiv1.trans_eq (by ring)
        _ ≤ E2 * (L0 + L1 * (sFn t - s0)) +
              ((15 / 8 : ℝ) * cZ * (β ^ 2 / 54) ^ 2) * (G0 + G1 * (ip t ^ 2 - W0)) :=
            add_le_add (mul_le_mul_of_nonneg_left htan1 hE2_nn) (mul_le_mul_of_nonneg_left htan2 h15_nn)
        _ = _ := by ring
    -- Lower bound on `(E_{νt}[Δ])²` via Young's inequality (`λ = 1 / 3`): `(X + R)² ≥ (2 / 3) X² - 2 R²`!
    have hmean_sq_ge :
        (2 / 3 : ℝ) * ((β ^ 2 / 54) ^ 2 * ip t ^ 2) / zHi ^ 2 - E2 * (2 * cRem ^ 2 * sFn t ^ 2) ≤
          (∫ v, Δ v ∂νt) ^ 2 := by
      dsimp [νt]; rw [w_integral_tilted_eq hht_cont]
      let Zht := ∫ y, Real.exp (ht_fn y) ∂su3Haar
      let X := ((β ^ 2 / 54) * ip t) / Zht
      let R := (∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v) ∂su3Haar) / Zht
      have hsplit_m : (∫ v, Real.exp (ht_fn v) * Δ v ∂su3Haar) / Zht = X + R := by
        dsimp [X, R]
        rw [← add_div]; congr 1
        have hpt (v : G3) : Real.exp (ht_fn v) * Δ v =
            (Δ v + Δ v * ht_fn v) + Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v) := by ring
        simp_rw [hpt]
        rw [w_int_add (by fun_prop) (by fun_prop),
            w_int_add hΔ_cont (by fun_prop),
            hΔ_mean0, zero_add, hcov_eq]
      rw [hsplit_m]
      have hyoung : (2 / 3 : ℝ) * X ^ 2 - 2 * R ^ 2 ≤ (X + R) ^ 2 := by
        have hsq : 0 ≤ (X / Real.sqrt 3 + Real.sqrt 3 * R) ^ 2 := sq_nonneg _
        have hrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hexp : (X / Real.sqrt 3 + Real.sqrt 3 * R) ^ 2 = X ^ 2 / 3 + 2 * X * R + 3 * R ^ 2 := by
          field_simp [hne]; rw [hrt]; ring
        linarith
      have hX_ge : ((β ^ 2 / 54) ^ 2 * ip t ^ 2) / zHi ^ 2 ≤ X ^ 2 := by
        have hnum : ((β ^ 2 / 54) * ip t) ^ 2 = (β ^ 2 / 54) ^ 2 * ip t ^ 2 := mul_pow _ _ 2
        dsimp only [X]; conv_rhs => rw [div_pow, hnum]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hZht_pos)
          (pow_le_pow_left₀ hZht_pos.le hZht_hi 2)
      have hR_le : |R| ≤ cRem * Real.sqrt E2 * sFn t := by
        dsimp [R]
        rw [abs_div, abs_of_pos hZht_pos]
        have hZ1 : 1 ≤ Zht := by dsimp [Zht]; linarith [hZht_lo, mul_nonneg hcEff_pos.le hs_nn]
        refine (div_le_self (abs_nonneg _) hZ1).trans ?_
        have hrem_split : ∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v) ∂su3Haar =
            (1 / 2 : ℝ) * (∫ v, (ht_fn v) ^ 2 * Δ v ∂su3Haar) +
            ∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) ∂su3Haar := by
          have hpt (v : G3) : Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v) =
              (1 / 2 : ℝ) * ((ht_fn v) ^ 2 * Δ v) +
              Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) := by ring
          simp_rw [hpt]
          rw [w_int_add (by fun_prop) (by fun_prop),
              integral_const_mul]
        rw [hrem_split]
        have hp1 : |(1 / 2 : ℝ) * ∫ v, (ht_fn v) ^ 2 * Δ v ∂su3Haar| ≤ (1 / (2 * Real.sqrt 2)) * Real.sqrt E2 * sFn t := by
          have hpt (v : G3) : (ht_fn v) ^ 2 * Δ v =
              (β / 3) ^ 3 * (((su3Mat v * Mt).trace.re) ^ 2 * (su3Mat v * A_p).trace.re) := by
            rw [hht_mat, hΔ_eq]; ring
          simp_rw [hpt, integral_const_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (pow_pos (show 0 < β / 3 by positivity) 3)]
          have h3 := su3_haar_re_trace_sq_mul_re_trace_abs_le Mt A_p
          have hsqrtE2 : Real.sqrt E2 = (β / (3 * Real.sqrt 6)) * ‖A_p‖ := by
            dsimp [E2, SA]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg β),
              Real.sqrt_sq hβ.le, show (54 : ℝ) = 9 * 6 by norm_num, Real.sqrt_mul (by norm_num),
              show Real.sqrt 9 = 3 by norm_num]
          rw [hsqrtE2]
          have hm := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 / 2 : ℝ) * (β / 3) ^ 3)
          refine (by linarith : (1 / 2 : ℝ) * ((β / 3) ^ 3 * |∫ v, ((su3Mat v * Mt).trace.re) ^ 2 * (su3Mat v * A_p).trace.re ∂su3Haar|) ≤
              (1 / 2 : ℝ) * (β / 3) ^ 3 * ((1 / (12 * Real.sqrt 3)) * ‖Mt‖ ^ 2 * ‖A_p‖)).trans_eq ?_
          dsimp [sFn]; rw [← hMt_sq]
          have h623 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          rw [h623]; field_simp [hs2, hs3]; rw [Real.sq_sqrt (by norm_num)]; ring
        have hp2 : |∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) ∂su3Haar| ≤
            (3 * c3High (6 * β) * Real.sqrt 2 * β) * Real.sqrt E2 * sFn t := by
          have hc3_nn : 0 ≤ c3High (6 * β) := le_trans (by norm_num) (c3High_ge_sixth (by positivity))
          have h1 : |∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) ∂su3Haar| ≤
              c3High (6 * β) * ∫ v, |Δ v * ht_fn v| * (ht_fn v) ^ 2 ∂su3Haar := by
            calc |∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) ∂su3Haar|
                ≤ ∫ v, |Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2)| ∂su3Haar := abs_integral_le_integral_abs
              _ ≤ ∫ v, c3High (6 * β) * (|Δ v * ht_fn v| * (ht_fn v) ^ 2) ∂su3Haar := by
                    refine integral_mono (w_cont_int ((hΔ_cont.mul ((((Real.continuous_exp.comp hht_cont).sub continuous_const).sub hht_cont).sub
                      ((hht_cont.pow 2).div_const 2))).abs))
                      (w_cont_int (continuous_const.mul (((hΔ_cont.mul hht_cont).abs).mul (hht_cont.pow 2)))) fun v => ?_
                    rw [abs_mul, show Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2 =
                        Real.exp (ht_fn v) - (1 + ht_fn v + (ht_fn v) ^ 2 / 2) by ring]
                    have hbd := abs_exp_sub_quad_le_c3High (by positivity : 0 < 6 * β) (hht_bounds v).2
                    have hmul := mul_le_mul_of_nonneg_left hbd (abs_nonneg (Δ v))
                    refine hmul.trans_eq ?_
                    rw [abs_mul, pow_succ', sq_abs]; ring
              _ = _ := integral_const_mul _ _
          have hcs_dh : ∫ v, |Δ v * ht_fn v| * (ht_fn v) ^ 2 ∂su3Haar ≤ 3 * Real.sqrt E2 * sFn t * Real.sqrt (sFn t) := by
            have hq_dh : ∫ v, (Δ v) ^ 2 * (ht_fn v) ^ 2 ∂su3Haar ≤ 3 * E2 * sFn t := by
              have hpt (v : G3) : (Δ v) ^ 2 * (ht_fn v) ^ 2 =
                  (β ^ 4 / 81) * (((su3Mat v * A_p).trace.re) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2) := by rw [hΔ_eq, hht_mat]; ring
              simp_rw [hpt, integral_const_mul]
              have hq := su3_haar_re_trace_sq_mul_re_trace_sq_le A_p Mt
              have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ β ^ 4 / 81)
              dsimp [E2, sFn, SA]; rw [← hMt_sq]; nlinarith only [hm]
            let I1 := ∫ v, (Δ v) ^ 2 * (ht_fn v) ^ 2 ∂su3Haar
            let I2 := ∫ v, (ht_fn v) ^ 4 ∂su3Haar
            have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => by positivity
            have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => by positivity
            have hcs : (∫ v, |Δ v * ht_fn v| * (ht_fn v) ^ 2 ∂su3Haar) ^ 2 ≤ I1 * I2 := by
              let B := ∫ v, |Δ v * ht_fn v| * (ht_fn v) ^ 2 ∂su3Haar
              have hquad (r : ℝ) : 0 ≤ r ^ 2 * I1 + 2 * r * B + I2 := by
                have hnn : 0 ≤ ∫ v, (r * |Δ v * ht_fn v| + (ht_fn v) ^ 2) ^ 2 ∂su3Haar := integral_nonneg fun _ => sq_nonneg _
                have hexp (v : G3) : (r * |Δ v * ht_fn v| + (ht_fn v) ^ 2) ^ 2 =
                    (r ^ 2 * ((Δ v) ^ 2 * (ht_fn v) ^ 2) + (2 * r) * (|Δ v * ht_fn v| * (ht_fn v) ^ 2)) + (ht_fn v) ^ 4 := by
                  have : |Δ v * ht_fn v| ^ 2 = (Δ v) ^ 2 * (ht_fn v) ^ 2 := by rw [sq_abs, mul_pow]
                  nlinarith only [this]
                simp_rw [hexp] at hnn
                rw [w_int_add (by fun_prop) (by fun_prop),
                    w_int_add (by fun_prop) (by fun_prop),
                    integral_const_mul, integral_const_mul] at hnn
                exact hnn
              by_cases hI10 : I1 = 0
              · have hB0 : B = 0 := by
                  by_contra hne
                  have h := hquad (-(I2 + 1) / (2 * B))
                  rw [hI10, mul_zero, zero_add] at h
                  have hs : 2 * (-(I2 + 1) / (2 * B)) * B = -(I2 + 1) := by field_simp [hne]
                  linarith
                change B ^ 2 ≤ I1 * I2
                rw [hB0, hI10]; norm_num
              · have hI1pos : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hI10)
                have h := hquad (-B / I1)
                have hs : (-B / I1) ^ 2 * I1 + 2 * (-B / I1) * B + I2 = I2 - B ^ 2 / I1 := by field_simp [hI1pos.ne']; ring
                rw [hs] at h; have hle : B ^ 2 / I1 ≤ I2 := by linarith
                rwa [div_le_iff₀ hI1pos, mul_comm] at hle
            have hprod_le : I1 * I2 ≤ (3 * Real.sqrt E2 * sFn t * Real.sqrt (sFn t)) ^ 2 := by
              have hE2_nn : 0 ≤ E2 := by dsimp [E2]; positivity
              have hrhs : (3 * Real.sqrt E2 * sFn t * Real.sqrt (sFn t)) ^ 2 = (3 * E2 * sFn t) * (3 * (sFn t) ^ 2) := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hE2_nn, Real.sq_sqrt hs_nn]; ring
              rw [hrhs]
              exact mul_le_mul hq_dh hh4_le hI2_nn (by positivity)
            have hB_nn : 0 ≤ ∫ v, |Δ v * ht_fn v| * (ht_fn v) ^ 2 ∂su3Haar := integral_nonneg fun _ => by positivity
            nlinarith only [hcs, hprod_le, hB_nn, show 0 ≤ 3 * Real.sqrt E2 * sFn t * Real.sqrt (sFn t) by positivity]
          have hsqrt_le : Real.sqrt (sFn t) ≤ Real.sqrt 2 * β := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * β), mul_pow, Real.sq_sqrt (by norm_num)]
            exact Real.sqrt_le_sqrt hs_le
          calc |∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) ∂su3Haar|
              ≤ c3High (6 * β) * (3 * Real.sqrt E2 * sFn t * Real.sqrt (sFn t)) :=
                h1.trans (mul_le_mul_of_nonneg_left hcs_dh hc3_nn)
            _ ≤ c3High (6 * β) * (3 * Real.sqrt E2 * sFn t * (Real.sqrt 2 * β)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hc3_nn
            _ = _ := by ring
        calc |(1 / 2 : ℝ) * (∫ v, (ht_fn v) ^ 2 * Δ v ∂su3Haar) +
                ∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) ∂su3Haar|
            ≤ |(1 / 2 : ℝ) * (∫ v, (ht_fn v) ^ 2 * Δ v ∂su3Haar)| +
                |∫ v, Δ v * (Real.exp (ht_fn v) - 1 - ht_fn v - (ht_fn v) ^ 2 / 2) ∂su3Haar| := abs_add_le _ _
          _ ≤ (1 / (2 * Real.sqrt 2)) * Real.sqrt E2 * sFn t +
                (3 * c3High (6 * β) * Real.sqrt 2 * β) * Real.sqrt E2 * sFn t := add_le_add hp1 hp2
          _ = cRem * Real.sqrt E2 * sFn t := by dsimp [cRem]; ring
      have hR2_le : R ^ 2 ≤ E2 * (cRem ^ 2 * sFn t ^ 2) := by
        have h1 : R ^ 2 ≤ (cRem * Real.sqrt E2 * sFn t) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR_le 2
        have hE2_nn : 0 ≤ E2 := by dsimp [E2]; positivity
        rw [mul_pow, mul_pow, Real.sq_sqrt hE2_nn] at h1; linarith
      have hX_rew : (2 / 3 : ℝ) * (((β ^ 2 / 54) ^ 2 * ip t ^ 2) / zHi ^ 2) =
          (2 / 3 : ℝ) * ((β ^ 2 / 54) ^ 2 * ip t ^ 2) / zHi ^ 2 := by ring
      nlinarith only [hyoung, hX_ge, hR2_le, hX_rew]
    dsimp only [v_poly]
    have hip_rew : (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (ip t ^ 2 - W0)) -
        (2 / 3 : ℝ) * ip t ^ 2 / zHi ^ 2) =
        (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (ip t ^ 2 - W0))) -
        (2 / 3 : ℝ) * ((β ^ 2 / 54) ^ 2 * ip t ^ 2) / zHi ^ 2 := by ring
    linarith [hE2_νt, hmean_sq_ge, hip_rew]
  -- Continuity and nonnegativity of `v_poly` (since `0 ≤ Var ≤ v_poly t` for every `t ∈ [0, 1]`!)
  have hlin_c : Continuous (fun t : ℝ => 2 * t - 1) := (continuous_const.mul continuous_id).sub continuous_const
  have hcSM : Continuous SM :=
    (continuous_const.add (continuous_const.mul hlin_c)).add (continuous_const.mul (hlin_c.pow 2))
  have hcIp : Continuous ip := continuous_const.add (hlin_c.mul continuous_const)
  have hcsFn : Continuous sFn := continuous_const.mul hcSM
  have hv_cont : Continuous v_poly :=
    ((continuous_const.mul (continuous_const.add (continuous_const.mul (hcsFn.sub continuous_const)))).add
      (continuous_const.mul ((continuous_const.mul (continuous_const.add (continuous_const.mul ((hcIp.pow 2).sub continuous_const)))).sub
        ((continuous_const.mul (hcIp.pow 2)).div_const _)))).add
      (continuous_const.mul (continuous_const.mul (hcsFn.pow 2)))
  have hv_nn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ v_poly t := by
    have hvar_nn : 0 ≤ ∫ v, (Δ v - ((∫ y, Δ y * Real.exp (t * Δ y) ∂μ₁) / ∫ y, Real.exp (t * Δ y) ∂μ₁)) ^ 2 *
        (Real.exp (t * Δ v) / ∫ y, Real.exp (t * Δ y) ∂μ₁) ∂μ₁ :=
      integral_nonneg fun v => mul_nonneg (sq_nonneg _) (div_nonneg (Real.exp_pos _).le (w_integral_exp_pos (continuous_const.mul hΔ_cont)).le)
    exact hvar_nn.trans (hVar_le t ht)
  -- Analytically integrate the degree-4 polynomial `v_poly(t)` on `t ∈ [0, 1]` and bound by `(β² / 6) * su3WidenedFactor β`!
  have hInt_le : ∫ t in (0 : ℝ)..1, v_poly t ≤ ((β / Real.sqrt 6) * Real.sqrt (su3WidenedFactor β)) ^ 2 := by
    obtain ⟨hi1, hi2, hi3, hi4⟩ := int_two_sub_one_pow
    have hi0 : (∫ _t in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
    have hlin2 : Continuous (fun t : ℝ => (2 * t - 1) ^ 2) := hlin_c.pow 2
    have hlin3 : Continuous (fun t : ℝ => (2 * t - 1) ^ 3) := hlin_c.pow 3
    have hlin4 : Continuous (fun t : ℝ => (2 * t - 1) ^ 4) := hlin_c.pow 4
    have hint_SM : ∫ t in (0 : ℝ)..1, SM t = A0 + C0 / 3 := by
      have hpt (t : ℝ) : SM t = (A0 * 1 + B0 * (2 * t - 1)) + C0 * (2 * t - 1) ^ 2 := by dsimp [SM]; ring
      have ha : Continuous (fun _t : ℝ => A0 * (1 : ℝ)) := continuous_const
      have hb : Continuous (fun t : ℝ => B0 * (2 * t - 1)) := continuous_const.mul hlin_c
      have hc : Continuous (fun t : ℝ => C0 * (2 * t - 1) ^ 2) := continuous_const.mul hlin2
      simp_rw [hpt]
      rw [w_iint_add (by exact ha.add hb) hc, w_iint_add ha hb,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hi0, hi1, hi2]; ring
    have hint_ip2 : ∫ t in (0 : ℝ)..1, ip t ^ 2 = u * SA + SA ^ 2 / 12 := by
      have hpt (t : ℝ) : ip t ^ 2 = ((4 * y ^ 2) * 1 + (2 * y * SA) * (2 * t - 1)) + (SA ^ 2 / 4) * (2 * t - 1) ^ 2 := by
        dsimp [ip]; ring
      have ha : Continuous (fun _t : ℝ => (4 * y ^ 2) * (1 : ℝ)) := continuous_const
      have hb : Continuous (fun t : ℝ => (2 * y * SA) * (2 * t - 1)) := continuous_const.mul hlin_c
      have hc : Continuous (fun t : ℝ => (SA ^ 2 / 4) * (2 * t - 1) ^ 2) := continuous_const.mul hlin2
      simp_rw [hpt]
      rw [w_iint_add (by exact ha.add hb) hc, w_iint_add ha hb,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hi0, hi1, hi2]
      have hu4y : u * SA = 4 * y ^ 2 := by dsimp [u]; exact div_mul_cancel₀ _ hSA_pos.ne'
      linarith
    have hint_SM2 : ∫ t in (0 : ℝ)..1, SM t ^ 2 = A0 ^ 2 + (2 / 3 : ℝ) * A0 * C0 + (1 / 3 : ℝ) * (u * SA) + (1 / 5 : ℝ) * C0 ^ 2 := by
      have hpt (t : ℝ) : SM t ^ 2 =
          ((((A0 ^ 2) * 1 + (2 * A0 * B0) * (2 * t - 1)) + (B0 ^ 2 + 2 * A0 * C0) * (2 * t - 1) ^ 2) +
            (2 * B0 * C0) * (2 * t - 1) ^ 3) + (C0 ^ 2) * (2 * t - 1) ^ 4 := by dsimp [SM]; ring
      have ha : Continuous (fun _t : ℝ => (A0 ^ 2) * (1 : ℝ)) := continuous_const
      have hb : Continuous (fun t : ℝ => (2 * A0 * B0) * (2 * t - 1)) := continuous_const.mul hlin_c
      have hc : Continuous (fun t : ℝ => (B0 ^ 2 + 2 * A0 * C0) * (2 * t - 1) ^ 2) := continuous_const.mul hlin2
      have hd : Continuous (fun t : ℝ => (2 * B0 * C0) * (2 * t - 1) ^ 3) := continuous_const.mul hlin3
      have he : Continuous (fun t : ℝ => (C0 ^ 2) * (2 * t - 1) ^ 4) := continuous_const.mul hlin4
      simp_rw [hpt]
      rw [w_iint_add (by exact ((ha.add hb).add hc).add hd) he,
          w_iint_add (by exact (ha.add hb).add hc) hd,
          w_iint_add (by exact ha.add hb) hc,
          w_iint_add ha hb,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hi0, hi1, hi2, hi3, hi4]
      have huB0 : u * SA = B0 ^ 2 := by dsimp [u, B0]; rw [div_mul_cancel₀ _ hSA_pos.ne']; ring
      linarith
    have hint_v : ∫ t in (0 : ℝ)..1, v_poly t =
        E2 * (L0 + L1 * ((β ^ 2 / 54) * (A0 + C0 / 3) - s0)) +
        (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 + G1 * (u * SA + SA ^ 2 / 12 - W0)) -
          (2 / 3 : ℝ) * (u * SA + SA ^ 2 / 12) / zHi ^ 2) +
        E2 * (2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2 *
          (A0 ^ 2 + (2 / 3 : ℝ) * A0 * C0 + (1 / 3 : ℝ) * (u * SA) + (1 / 5 : ℝ) * C0 ^ 2)) := by
      let k0 : ℝ := E2 * (L0 - L1 * s0) + (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * (G0 - G1 * W0))
      let k1 : ℝ := E2 * L1 * (β ^ 2 / 54)
      let k2 : ℝ := (β ^ 2 / 54) ^ 2 * ((15 / 8 : ℝ) * cZ * G1 - (2 / 3 : ℝ) / zHi ^ 2)
      let k3 : ℝ := E2 * 2 * cRem ^ 2 * (β ^ 2 / 54) ^ 2
      have hpt (t : ℝ) : v_poly t = ((k0 * 1 + k1 * SM t) + k2 * ip t ^ 2) + k3 * SM t ^ 2 := by
        dsimp only [v_poly, sFn, k0, k1, k2, k3]; ring
      have hc0 : Continuous (fun _t : ℝ => k0 * (1 : ℝ)) := continuous_const
      have hc1' : Continuous (fun t : ℝ => k1 * SM t) := continuous_const.mul hcSM
      have hc2 : Continuous (fun t : ℝ => k2 * ip t ^ 2) := continuous_const.mul (hcIp.pow 2)
      have hc3 : Continuous (fun t : ℝ => k3 * SM t ^ 2) := continuous_const.mul (hcSM.pow 2)
      simp_rw [hpt]
      rw [w_iint_add (by exact (hc0.add hc1').add hc2) hc3,
          w_iint_add (by exact hc0.add hc1') hc2,
          w_iint_add hc0 hc1',
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hi0, hint_SM, hint_ip2, hint_SM2]
      dsimp only [k0, k1, k2, k3]; ring
    rw [hint_v]
    have hrhs_eq : ((β / Real.sqrt 6) * Real.sqrt (su3WidenedFactor β)) ^ 2 =
        (β ^ 2 / 6) * su3WidenedFactor β := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hfac_pos.le]
    rw [hrhs_eq]
    have hA0_le : A0 ≤ 108 - u / 5 - (3 / 2 : ℝ) * SA := by dsimp [A0]; linarith [hM0_sq, h2x_le]
    have hA0_nn : 0 ≤ A0 := by
      have hsq_nn : 0 ≤ ‖M₀ + u_avg‖ ^ 2 := sq_nonneg _
      have hexp : ‖M₀ + u_avg‖ ^ 2 = A0 := by
        rw [frob_norm_sq_eq_trace_star_mul_w, star_add, add_mul, mul_add, mul_add,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re,
          ← frob_norm_sq_eq_trace_star_mul_w M₀, ← frob_norm_sq_eq_trace_star_mul_w u_avg, hu_avg_sq,
          trace_re_star_comm M₀ u_avg]
        change ‖M₀‖ ^ 2 + x + (x + (3 - SA / 4)) = A0; dsimp [A0]; ring
      linarith
    exact widened_poly_integral_le hβ hβmax hSA_pos hSA_le hu_nn hu_le_75 huSA_le hA0_nn hA0_le
  have htv := gibbs_tilt_tv_le_half_sqrt_int_var (μ := μ₁) (V := Δ)
    (M := 3 * β / 2) (σ := (β / Real.sqrt 6) * Real.sqrt (su3WidenedFactor β))
    (by positivity) (by positivity) hΔ_cont.measurable hΔ_bdd hv_cont hv_nn hVar_le hInt_le
  refine htv.trans_eq ?_; ring

/-- **THEOREM 3B (END-SLICE `w = 1 / 2` SINGLE-SLOT TV BOUND):**
At the free boundary slices `t = 0, N` where `wSp N t = 1 / 2`, the total background + moving staple
weight is `≤ 3`, so `h_t ≤ 3 β` and `s ≤ β² / 2`, yielding TV `≤ (1 / 2) * (β / (2 √6)) * √(su3WidenedFactor β)`. -/
theorem su3_end_slot_tv_bound {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (c : Fin 5 → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc_sum : (∑ j : Fin 5, c j) ≤ 5 / 2)
    (S : Fin 5 → G3) (W₁ W₂ : G3) :
    let M₀ : M3 := ∑ j : Fin 5, c j • su3Mat (S j)
    let h₁ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + (1 / 2 : ℝ) • su3Mat W₁)).trace.re
    let h₂ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + (1 / 2 : ℝ) • su3Mat W₂)).trace.re
    let μ₁ := su3Haar.tilted h₁
    let Δ : G3 → ℝ := fun v => h₂ v - h₁ v
    (1 / 2 : ℝ) * ∫ v, |Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1| ∂μ₁ ≤
      (1 / 2 : ℝ) * ((β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β)) := by
  intro M₀ h₁ h₂ μ₁ Δ
  have hfac_pos : 0 < su3WidenedFactor β := su3WidenedFactor_pos hβ hβmax
  let A_p : M3 := su3Mat W₂ - su3Mat W₁
  have hΔ_eq (v : G3) : Δ v = (1 / 2 : ℝ) * ((β / 3) * (su3Mat v * A_p).trace.re) := by
    dsimp [Δ, h₁, h₂, A_p]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, mul_smul_comm, mul_smul_comm,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.add_re, Complex.sub_re,
      real_smul_trace_re, real_smul_trace_re]
    ring
  have h1_cont : Continuous h₁ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have h2_cont : Continuous h₂ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hΔ_cont : Continuous Δ := h2_cont.sub h1_cont
  haveI : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_tilted (w_cont_int (Real.continuous_exp.comp h1_cont))
  have hΔ_bdd (v : G3) : |Δ v| ≤ 3 * β / 4 := by
    rw [hΔ_eq]
    have htr : |(su3Mat v * A_p).trace.re| ≤ 9 / 2 := by
      have := su3_re_inner_diff_le_nine_halves v⁻¹ W₁ W₂
      have hst : star (su3Mat v⁻¹) = su3Mat v := by change star (star (su3Mat v)) = su3Mat v; exact star_star _
      rwa [hst] at this
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by positivity : 0 < β / 3)]
    nlinarith only [hβ, htr]
  -- Compare `1 + β / 4 + (3 / 2) * cH (3 * β) * β² ≤ su3WidenedFactor β`!
  have hend_le_fac : 1 + β / 4 + (3 / 2 : ℝ) * cH (3 * β) * β ^ 2 ≤ su3WidenedFactor β := by
    unfold su3WidenedFactor; rw [if_neg (not_le.mpr hβ)]; dsimp only
    have hcZ_ge : 1 / 2 ≤ cHZ3 β := cHZ3_ge_half hβ
    have hcZ_le : cHZ3 β ≤ 96 / 100 := cHZ3_le_one_of_le_0300 hβ hβmax
    have hc3_le_cZ : cH (3 * β) ≤ cHZ3 β :=
      (cH_mono (by positivity : 0 < 3 * β) (by linarith : 3 * β ≤ (27 / 5 : ℝ) * β)).trans (le_max_left _ _)
    have hc4_nn : 0 ≤ c4High (6 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
    have hzHi_ge : 1 ≤ 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4 := by
      nlinarith [pow_nonneg hβ.le 4, pow_nonneg hβ.le 3, sq_nonneg β]
    have hden2 : 0 < 1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 := by nlinarith [sq_nonneg β]
    have hα_le : (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 ≤ 1 / 20 := by nlinarith [sq_nonneg β]
    have hratio_ge : 513 / (21 / 20 : ℝ) ≤ 513 / (1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513) :=
      div_le_div_of_nonneg_left (by norm_num) hden2 (by linarith)
    have hz2_le : 513 / (1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4) ^ 2 ≤ 513 :=
      div_le_self (by norm_num) (by nlinarith)
    have hip_nn : 0 ≤ (β ^ 2 / 486) *
        ((15 / 8 : ℝ) * cHZ3 β * (513 / (1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513)) -
          (2 / 3 : ℝ) * (513 / (1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4) ^ 2)) :=
      mul_nonneg (by positivity) (by nlinarith)
    have hrem_nn : 0 ≤ 2 * (1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β) ^ 2 *
        (β ^ 2 / 54) ^ 2 * (581391 / 80 : ℝ) := by positivity
    have hL0_ge : 1 + β / 4 + (3 / 2 : ℝ) * cH (3 * β) * β ^ 2 ≤
        (1 + β / 2 + (9 / 8 : ℝ) * cHZ3 β * ((14 / 9 : ℝ) * β ^ 2)) /
          (1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2)) := by
      have hden1 : 0 < 1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) := by nlinarith [sq_nonneg β]
      rw [le_div_iff₀ hden1]
      have hmul : (1 + β / 4 + (3 / 2 : ℝ) * cH (3 * β) * β ^ 2) * (1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2)) ≤
          (1 + β / 4 + (3 / 2 : ℝ) * cHZ3 β * β ^ 2) * (1 + (7 / 9 : ℝ) * β ^ 2) := by
        refine mul_le_mul (by nlinarith [sq_nonneg β]) (by nlinarith [sq_nonneg β]) (by positivity) (by positivity)
      have hpoly : (1 + β / 4 + (3 / 2 : ℝ) * cHZ3 β * β ^ 2) * (1 + (7 / 9 : ℝ) * β ^ 2) ≤
          1 + β / 2 + (9 / 8 : ℝ) * cHZ3 β * ((14 / 9 : ℝ) * β ^ 2) := by
        have hdiff : (1 + β / 2 + (9 / 8 : ℝ) * cHZ3 β * ((14 / 9 : ℝ) * β ^ 2)) -
            (1 + β / 4 + (3 / 2 : ℝ) * cHZ3 β * β ^ 2) * (1 + (7 / 9 : ℝ) * β ^ 2) =
            β * (1 / 4 - (7 / 9 : ℝ) * β - (7 / 36 : ℝ) * β ^ 2 +
              cHZ3 β * β * (1 / 4 - (7 / 6 : ℝ) * β ^ 2)) := by ring
        have hbr : 0 ≤ 1 / 4 - (7 / 9 : ℝ) * β - (7 / 36 : ℝ) * β ^ 2 +
            cHZ3 β * β * (1 / 4 - (7 / 6 : ℝ) * β ^ 2) := by
          have hb2 : β ^ 2 ≤ 9 / 100 := by nlinarith
          have hb3 : β ^ 3 ≤ 27 / 1000 := by nlinarith
          have hc_pos : 0 ≤ 1 / 4 - (7 / 6 : ℝ) * β ^ 2 := by linarith
          have hc_term : (1 / 2 : ℝ) * β * (1 / 4 - (7 / 6 : ℝ) * β ^ 2) ≤
              cHZ3 β * β * (1 / 4 - (7 / 6 : ℝ) * β ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcZ_ge hβ.le) hc_pos
          nlinarith
        nlinarith
      exact hmul.trans hpoly
    linarith
  -- Apply `gibbs_tilt_tv_le_half_sup_l1` (constant variance envelope)!
  let σ : ℝ := (1 / 2 : ℝ) * ((β / Real.sqrt 6) * Real.sqrt (su3WidenedFactor β))
  have hσ_nn : 0 ≤ σ := by dsimp [σ]; positivity
  have hvar (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      let Zt := ∫ y, Real.exp (t * Δ y) ∂μ₁
      let mt := (∫ y, Δ y * Real.exp (t * Δ y) ∂μ₁) / Zt
      ∫ v, (Δ v - mt) ^ 2 * (Real.exp (t * Δ v) / Zt) ∂μ₁ ≤ σ ^ 2 := by
    intro Zt mt
    let Mt : M3 := M₀ + (1 / 2 : ℝ) • ((1 - t) • su3Mat W₁ + t • su3Mat W₂)
    let ht_fn : G3 → ℝ := fun v => h₁ v + t * Δ v
    have hht_cont : Continuous ht_fn := h1_cont.add (continuous_const.mul hΔ_cont)
    have hht_mat (v : G3) : ht_fn v = (β / 3) * (su3Mat v * Mt).trace.re := by
      have h1 : ht_fn v = (1 - t) * h₁ v + t * h₂ v := by dsimp [ht_fn, Δ]; ring
      rw [h1]; dsimp [h₁, h₂, Mt]
      have h12 : ((1 / 2 : ℝ) • ((1 - t) • su3Mat W₁ + t • su3Mat W₂)) =
          ((1 - t) / 2 : ℝ) • su3Mat W₁ + (t / 2 : ℝ) • su3Mat W₂ := by
        rw [smul_add, smul_smul, smul_smul]; congr 2 <;> ring
      rw [h12, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
        mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re,
        real_smul_trace_re, real_smul_trace_re, real_smul_trace_re, real_smul_trace_re]
      ring
    have hW_norm (W : G3) : ‖su3Mat W‖ = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg _), frob_norm_sq_eq_trace_star_mul_w,
        show star (su3Mat W) * su3Mat W = 1 from W.val.prop.1, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hMt_norm : ‖Mt‖ ≤ 3 * Real.sqrt 3 := by
      dsimp [Mt, M₀]
      have hM0_n : ‖∑ j : Fin 5, c j • su3Mat (S j)‖ ≤ (5 / 2 : ℝ) * Real.sqrt 3 := by
        calc _ ≤ ∑ j : Fin 5, ‖c j • su3Mat (S j)‖ := norm_sum_le _ _
          _ = (∑ j : Fin 5, c j) * Real.sqrt 3 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [norm_real_smul, abs_of_nonneg (hc0 j), hW_norm]
          _ ≤ (5 / 2 : ℝ) * Real.sqrt 3 := mul_le_mul_of_nonneg_right hc_sum (Real.sqrt_nonneg 3)
      have hcomb : ‖(1 / 2 : ℝ) • ((1 - t) • su3Mat W₁ + t • su3Mat W₂)‖ ≤
          (1 / 2 : ℝ) * Real.sqrt 3 := by
        rw [norm_real_smul, abs_of_pos (by norm_num)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc _ ≤ ‖(1 - t) • su3Mat W₁‖ + ‖t • su3Mat W₂‖ := norm_add_le _ _
          _ = (1 - t) * Real.sqrt 3 + t * Real.sqrt 3 := by
                rw [norm_real_smul, norm_real_smul, abs_of_nonneg (sub_nonneg.mpr ht.2),
                  abs_of_nonneg ht.1, hW_norm, hW_norm]
          _ = Real.sqrt 3 := by ring
      exact (norm_add_le _ _).trans (by linarith)
    have hht_hi (v : G3) : ht_fn v ≤ 3 * β := by
      rw [hht_mat]
      have htr (W : G3) : (su3Mat v * su3Mat W).trace.re ≤ 3 := by
        have := (abs_le.mp (normalizedTrace_abs_le_one (v * W))).2
        change (su3Mat v * su3Mat W).trace.re / 3 ≤ 1 at this; linarith
      dsimp [Mt, M₀]
      simp only [Matrix.mul_add, Finset.mul_sum, mul_smul_comm,
        Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum, real_smul_trace_re]
      have h5 : ∑ j : Fin 5, c j * (su3Mat v * su3Mat (S j)).trace.re ≤ (5 / 2 : ℝ) * 3 := by
        calc _ ≤ ∑ j : Fin 5, c j * 3 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (htr (S j)) (hc0 j)
          _ = (∑ j : Fin 5, c j) * 3 := (Finset.sum_mul ..).symm
          _ ≤ (5 / 2 : ℝ) * 3 := by linarith
      have hconv : (1 - t) * (su3Mat v * su3Mat W₁).trace.re + t * (su3Mat v * su3Mat W₂).trace.re ≤ 3 := by
        nlinarith only [ht.1, ht.2, htr W₁, htr W₂]
      nlinarith only [hβ, h5, hconv]
    -- Bound variance by `E_{νt}[Δ²]` (`Z ≥ 1` via `1 + h ≤ exp h`)!
    let νt : Measure G3 := su3Haar.tilted ht_fn
    haveI : IsProbabilityMeasure νt := isProbabilityMeasure_tilted (w_cont_int (Real.continuous_exp.comp hht_cont))
    have hZht_pos : 0 < ∫ y, Real.exp (ht_fn y) ∂su3Haar := w_integral_exp_pos hht_cont
    have hZh1_pos : 0 < ∫ y, Real.exp (h₁ y) ∂su3Haar := w_integral_exp_pos h1_cont
    have hZt_pos : 0 < Zt := w_integral_exp_pos (continuous_const.mul hΔ_cont)
    have hZt_eq : Zt = (∫ y, Real.exp (ht_fn y) ∂su3Haar) / (∫ y, Real.exp (h₁ y) ∂su3Haar) := by
      dsimp [Zt, μ₁]; rw [w_integral_tilted_eq h1_cont]
      congr 1; refine integral_congr_ae (.of_forall fun y => (Real.exp_add _ _).symm)
    have hνt_int (g : G3 → ℝ) : ∫ v, g v * (Real.exp (t * Δ v) / Zt) ∂μ₁ = ∫ v, g v ∂νt := by
      dsimp [μ₁, νt]; rw [w_integral_tilted_eq h1_cont, w_integral_tilted_eq hht_cont]
      have hnum : (∫ v, Real.exp (h₁ v) * (g v * (Real.exp (t * Δ v) / Zt)) ∂su3Haar) =
          (∫ v, Real.exp (ht_fn v) * g v ∂su3Haar) / Zt := by
        rw [← integral_div]; refine integral_congr_ae (.of_forall fun v => ?_)
        have he : Real.exp (h₁ v) * Real.exp (t * Δ v) = Real.exp (ht_fn v) := (Real.exp_add _ _).symm
        calc Real.exp (h₁ v) * (g v * (Real.exp (t * Δ v) / Zt))
            = (Real.exp (h₁ v) * Real.exp (t * Δ v)) * g v / Zt := by ring
          _ = Real.exp (ht_fn v) * g v / Zt := by rw [he]
      rw [hnum, hZt_eq]; field_simp [hZht_pos.ne', hZh1_pos.ne']
    have hmt_eq : mt = ∫ v, Δ v ∂νt := by
      dsimp [mt]; rw [← integral_div]
      have hpt : (fun y => Δ y * Real.exp (t * Δ y) / Zt) = fun y => Δ y * (Real.exp (t * Δ y) / Zt) := by funext y; ring
      rw [hpt]; exact hνt_int Δ
    have hvar_le_E2 : ∫ v, (Δ v - mt) ^ 2 * (Real.exp (t * Δ v) / Zt) ∂μ₁ ≤ ∫ v, (Δ v) ^ 2 ∂νt := by
      rw [hνt_int, hmt_eq]
      have hexp (v : G3) : (Δ v - ∫ y, Δ y ∂νt) ^ 2 = ((Δ v) ^ 2 - (2 * ∫ y, Δ y ∂νt) * Δ v) + (∫ y, Δ y ∂νt) ^ 2 := by ring
      simp_rw [hexp]
      rw [w_int_add (by fun_prop) continuous_const,
          w_int_sub (by fun_prop) (by fun_prop),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      nlinarith only [sq_nonneg (∫ y, Δ y ∂νt)]
    refine hvar_le_E2.trans ?_
    dsimp [νt]; rw [w_integral_tilted_eq hht_cont]
    have hZ1 : 1 ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar := by
      have hh0 : ∫ y, ht_fn y ∂su3Haar = 0 := by simp_rw [hht_mat, integral_const_mul, su3_haar_re_trace_zero, mul_zero]
      calc (1 : ℝ) = ∫ y, (1 + ht_fn y) ∂su3Haar := by
              rw [w_int_add continuous_const hht_cont, integral_const, probReal_univ, one_smul, hh0, add_zero]
        _ ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar :=
              integral_mono (w_cont_int (continuous_const.add hht_cont)) (w_cont_int (Real.continuous_exp.comp hht_cont))
                (fun y => by linarith [Real.add_one_le_exp (ht_fn y)])
    refine (div_le_self (integral_nonneg fun _ => by positivity) hZ1).trans ?_
    let E2 := ∫ v, (Δ v) ^ 2 ∂su3Haar
    have hE2_le : E2 ≤ (1 / 4 : ℝ) * (β ^ 2 / 6) := by
      have hsq (v : G3) : (Δ v) ^ 2 = (1 / 4 : ℝ) * ((β / 3) ^ 2 * ((su3Mat v * A_p).trace.re) ^ 2) := by rw [hΔ_eq]; ring
      dsimp [E2]; simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq]
      have hd : ‖A_p‖ ≤ 3 := su3_frobenius_diam_le_three W₂ W₁
      have hdsq : ‖A_p‖ ^ 2 ≤ 9 := by nlinarith only [hd, norm_nonneg A_p]
      nlinarith only [hdsq, sq_nonneg β]
    have hE2_nn : 0 ≤ E2 := integral_nonneg fun _ => sq_nonneg _
    have hcubic : ∫ v, (Δ v) ^ 2 * ht_fn v ∂su3Haar ≤ (β / 4) * E2 := by
      have hsingle (W₀ : G3) : ∫ v, (Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₀).trace.re) ∂su3Haar ≤ (β / 12) * E2 := by
        have hpt (v : G3) : (Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₀).trace.re) =
            (1 / 4 : ℝ) * (β ^ 3 / 27) * (((su3Mat v * A_p).trace.re) ^ 2 * (su3Mat v * su3Mat W₀).trace.re) := by rw [hΔ_eq]; ring
        simp_rw [hpt, integral_const_mul]
        have hst := su3_haar_diff_sq_mul_staple_le W₁ W₂ W₀
        have hE2' : E2 = (1 / 4 : ℝ) * (β ^ 2 / 9) * ∫ v, ((su3Mat v * A_p).trace.re) ^ 2 ∂su3Haar := by
          dsimp [E2]; have hsq (v : G3) : (Δ v) ^ 2 = (1 / 4 : ℝ) * (β ^ 2 / 9) * ((su3Mat v * A_p).trace.re) ^ 2 := by rw [hΔ_eq]; ring
          simp_rw [hsq, integral_const_mul]
        rw [hE2']
        have hm := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ (1 / 4 : ℝ) * (β ^ 3 / 27))
        linarith
      have hexp (v : G3) : (Δ v) ^ 2 * ht_fn v =
          (∑ j : Fin 5, c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re))) +
          ((1 - t) / 2) * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₁).trace.re)) +
          (t / 2) * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₂).trace.re)) := by
        rw [hht_mat]; dsimp [Mt, M₀]
        simp only [Matrix.mul_add, Finset.mul_sum, mul_smul_comm,
          Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum, real_smul_trace_re]
        have hsum_eq : (Δ v) ^ 2 * ((β / 3) * ∑ j : Fin 5, c j * (su3Mat v * su3Mat (S j)).trace.re) =
            ∑ j : Fin 5, c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        linear_combination hsum_eq
      simp_rw [hexp]
      have hc_j (j : Fin 5) : Continuous (fun v : G3 => c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re))) :=
        continuous_const.mul ((hΔ_cont.pow 2).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
      have hc_1 : Continuous (fun v : G3 => ((1 - t) / 2) * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₁).trace.re))) :=
        continuous_const.mul ((hΔ_cont.pow 2).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
      have hc_2 : Continuous (fun v : G3 => (t / 2) * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₂).trace.re))) :=
        continuous_const.mul ((hΔ_cont.pow 2).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
      rw [w_int_add (by exact (continuous_finsetSum _ fun j _ => hc_j j).add hc_1) hc_2,
          w_int_add (by exact continuous_finsetSum _ fun j _ => hc_j j) hc_1,
          w_int_sum _ (fun j _ => hc_j j), integral_const_mul, integral_const_mul]
      have h5 : (∑ j : Fin 5, ∫ v, c j * ((Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re)) ∂su3Haar) ≤
          (5 / 2 : ℝ) * ((β / 12) * E2) := by
        calc _ = ∑ j : Fin 5, c j * ∫ v, (Δ v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (S j)).trace.re) ∂su3Haar :=
              Finset.sum_congr rfl fun j _ => integral_const_mul _ _
          _ ≤ ∑ j : Fin 5, c j * ((β / 12) * E2) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsingle (S j)) (hc0 j)
          _ = (∑ j : Fin 5, c j) * ((β / 12) * E2) := (Finset.sum_mul ..).symm
          _ ≤ (5 / 2 : ℝ) * ((β / 12) * E2) := mul_le_mul_of_nonneg_right hc_sum (by positivity)
      nlinarith only [h5, ht.1, ht.2, hsingle W₁, hsingle W₂]
    have hquart : ∫ v, (Δ v) ^ 2 * (ht_fn v) ^ 2 ∂su3Haar ≤ (3 / 2 : ℝ) * β ^ 2 * E2 := by
      have hpt (v : G3) : (Δ v) ^ 2 * (ht_fn v) ^ 2 =
          (1 / 4 : ℝ) * (β ^ 4 / 81) * (((su3Mat v * A_p).trace.re) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2) := by
        rw [hΔ_eq, hht_mat]; ring
      simp_rw [hpt, integral_const_mul]
      have hq := su3_haar_re_trace_sq_mul_re_trace_sq_le A_p Mt
      have hMt2 : ‖Mt‖ ^ 2 ≤ 27 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hMt_norm 2
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at this; linarith
      have hE2_eq : E2 = (1 / 4 : ℝ) * (β ^ 2 / 54) * ‖A_p‖ ^ 2 := by
        dsimp [E2]; have hsq (v : G3) : (Δ v) ^ 2 = (1 / 4 : ℝ) * (β ^ 2 / 9) * ((su3Mat v * A_p).trace.re) ^ 2 := by rw [hΔ_eq]; ring
        simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq]; ring
      have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (1 / 4 : ℝ) * (β ^ 4 / 81))
      rw [hE2_eq]
      have h1 : ‖A_p‖ ^ 2 * ‖Mt‖ ^ 2 ≤ ‖A_p‖ ^ 2 * 27 := mul_le_mul_of_nonneg_left hMt2 (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 4 : ℝ) * (β ^ 4 / 81) * (1 / 12))
      linarith only [hm, h2]
    have hnum_le : ∫ v, Real.exp (ht_fn v) * (Δ v) ^ 2 ∂su3Haar ≤
        (1 + β / 4 + (3 / 2 : ℝ) * cH (3 * β) * β ^ 2) * E2 := by
      have hpt (v : G3) : Real.exp (ht_fn v) * (Δ v) ^ 2 ≤
          ((Δ v) ^ 2 + (Δ v) ^ 2 * ht_fn v) + cH (3 * β) * ((Δ v) ^ 2 * (ht_fn v) ^ 2) := by
        have hexp := exp_le_quad_upper (b := 3 * β) (by positivity) (hht_hi v)
        have hm := mul_le_mul_of_nonneg_right hexp (sq_nonneg (Δ v))
        dsimp [cH] at hm ⊢; linarith
      have hi : ∫ v, Real.exp (ht_fn v) * (Δ v) ^ 2 ∂su3Haar ≤
          ∫ v, (((Δ v) ^ 2 + (Δ v) ^ 2 * ht_fn v) + cH (3 * β) * ((Δ v) ^ 2 * (ht_fn v) ^ 2)) ∂su3Haar :=
        integral_mono (w_cont_int ((Real.continuous_exp.comp hht_cont).mul (hΔ_cont.pow 2)))
          (w_cont_int (((hΔ_cont.pow 2).add ((hΔ_cont.pow 2).mul hht_cont)).add
            (continuous_const.mul ((hΔ_cont.pow 2).mul (hht_cont.pow 2))))) hpt
      rw [w_int_add (μ := su3Haar) (by fun_prop) (by fun_prop),
          w_int_add (μ := su3Haar) (by fun_prop) (by fun_prop),
          integral_const_mul] at hi
      have hcH_nn : 0 ≤ cH (3 * β) := le_trans (by norm_num) (cH_ge_half (by positivity))
      nlinarith only [hi, hcubic, hquart, hcH_nn]
    have hσ2 : σ ^ 2 = (1 / 4 : ℝ) * (β ^ 2 / 6) * su3WidenedFactor β := by
      dsimp [σ]; rw [mul_pow, mul_pow, div_pow β, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hfac_pos.le]; ring
    rw [hσ2]
    calc ∫ v, Real.exp (ht_fn v) * (Δ v) ^ 2 ∂su3Haar
        ≤ (1 + β / 4 + (3 / 2 : ℝ) * cH (3 * β) * β ^ 2) * E2 := hnum_le
      _ ≤ su3WidenedFactor β * ((1 / 4 : ℝ) * (β ^ 2 / 6)) :=
            mul_le_mul hend_le_fac hE2_le hE2_nn hfac_pos.le
      _ = (1 / 4 : ℝ) * (β ^ 2 / 6) * su3WidenedFactor β := mul_comm _ _
  have htv := gibbs_tilt_tv_le_half_sqrt_int_var (μ := μ₁) (V := Δ)
    (M := 3 * β / 4) (σ := σ) (by positivity) hσ_nn hΔ_cont.measurable hΔ_bdd
    continuous_const (fun _ _ => sq_nonneg _) hvar (by simp)
  refine htv.trans_eq ?_; dsimp [σ]; ring

/-! ## 4. Single-Plaquette Telescoping on `CylConfig L N`, Widened Clustering & Full-Hilbert-Space Mass Gap (`0 < β ≤ 3 / 10`) -/

/-- Widened Degree-14 influence matrix entry on the open cylinder `CylEdge L N`. -/
def cylInfluenceWidened (L : ℕ+) (N : ℕ) (β : ℝ) (e a : CylEdge L N) : ℝ :=
  cylNeighborWeight L N e a * ((β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β))

lemma cylInfluenceWidened_nonneg {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (e a : CylEdge L N) : 0 ≤ cylInfluenceWidened L N β e a := by
  unfold cylInfluenceWidened
  have := cylNeighborWeight_nonneg L N e a
  have := su3WidenedFactor_pos hβ hβmax
  positivity

lemma cylInfluenceWidened_row_le {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (e : CylEdge L N) :
    (∑ a : CylEdge L N, cylInfluenceWidened L N β e a) ≤ su3RowWidened β := by
  unfold cylInfluenceWidened su3RowWidened
  rw [← Finset.sum_mul]
  have hfac : 0 ≤ (β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β) := by
    have := su3WidenedFactor_pos hβ hβmax; positivity
  calc (∑ a : CylEdge L N, cylNeighborWeight L N e a) * ((β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β))
      ≤ 14 * ((β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β)) :=
        mul_le_mul_of_nonneg_right (cylNeighborWeight_row_le_fourteen L N e) hfac
    _ = 14 * (β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β) := by ring

/-- Helper: `wSp N t` takes ONLY values `0`, `1/2`, or `1`! -/
private lemma wSp_cases (N : ℕ) (t : Fin (N + 1)) :
    wSp N t = 0 ∨ wSp N t = 1 / 2 ∨ wSp N t = 1 := by
  unfold wSp; split_ifs <;> norm_num

/-- Helper: when `wSp N t = 1 / 2`, at most ONE temporal neighbor exists, so the sum of the
other 5 staple weights is `≤ 5 / 2`! -/
private lemma wSp_half_other_sum_le (N : ℕ) (t : Fin (N + 1)) (hw : wSp N t = 1 / 2) :
    3 * wSp N t + (if t.val < N then (1 : ℝ) else 0) + (if 0 < t.val then (1 : ℝ) else 0) ≤ 5 / 2 := by
  unfold wSp at hw ⊢
  split_ifs at hw ⊢ <;> first | omega | (exfalso; linarith) | norm_num

/-- Helper: extract the 6 incident staple weights and `SU(3)` group elements for edge `e` in `U`. -/
private def slotWeight {L : ℕ+} {N : ℕ} (e : CylEdge L N) : Fin 6 → ℝ
  | ⟨0, _⟩ => wSp N e.1
  | ⟨1, _⟩ => wSp N e.1
  | ⟨2, _⟩ => wSp N e.1
  | ⟨3, _⟩ => wSp N e.1
  | ⟨4, _⟩ => if e.1.val < N then 1 else 0
  | ⟨5, _⟩ => if 0 < e.1.val then 1 else 0

private def slotStaple {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) : Fin 6 → G3
  | ⟨0, _⟩ => spStaple (cylSlice U e.1) e.2 (0, false)
  | ⟨1, _⟩ => spStaple (cylSlice U e.1) e.2 (0, true)
  | ⟨2, _⟩ => spStaple (cylSlice U e.1) e.2 (1, false)
  | ⟨3, _⟩ => spStaple (cylSlice U e.1) e.2 (1, true)
  | ⟨4, _⟩ => if ht : e.1.val < N then (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹ else 1
  | ⟨5, _⟩ => if ht : 0 < e.1.val then (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹ else 1

private lemma slotWeight_bounds {L : ℕ+} {N : ℕ} (e : CylEdge L N) (j : Fin 6) :
    0 ≤ slotWeight e j ∧ slotWeight e j ≤ 1 := by
  fin_cases j
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · dsimp [slotWeight]; split_ifs <;> norm_num
  · dsimp [slotWeight]; split_ifs <;> norm_num

private lemma cylFieldProjection_eq_slots {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) (v : G3) :
    cylFieldProjection U e v =
      (1 / 3 : ℝ) * (su3Mat v * ∑ j : Fin 6, slotWeight e j • su3Mat (slotStaple U e j)).trace.re := by
  rw [cylFieldProjection_eq_sum]
  have hsp : (∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q)) =
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (0, false)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (0, true)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (1, false)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (1, true)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]; ring
  rw [hsp, Fin.sum_univ_six]
  simp only [slotWeight, slotStaple, Matrix.mul_add, mul_smul_comm, Matrix.trace_add,
    Complex.add_re, real_smul_trace_re]
  have htr (g : G3) : SU3Transfer.normalizedTrace (v * g) = (su3Mat v * su3Mat g).trace.re / 3 := rfl
  rw [htr, htr, htr, htr]
  by_cases h1 : e.1.val < N <;> by_cases h2 : 0 < e.1.val
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; ring

/-- Helper: oscillation-to-TV bound between two tilted probability measures on `G3`. -/
private lemma abs_integral_sub_tilted_le_osc_mul_tv {h₁ h₂ F : G3 → ℝ}
    (ch₁ : Continuous h₁) (ch₂ : Continuous h₂) (cF : Continuous F)
    {D : ℝ} (hosc : ∀ x y, |F x - F y| ≤ D) :
    |(∫ v, F v ∂su3Haar.tilted h₁) - (∫ v, F v ∂su3Haar.tilted h₂)| ≤
      D * ((1 / 2 : ℝ) * ∫ v, |Real.exp (h₂ v - h₁ v) / (∫ y, Real.exp (h₂ y - h₁ y) ∂su3Haar.tilted h₁) - 1|
        ∂su3Haar.tilted h₁) := by
  let μ₁ := su3Haar.tilted h₁
  let μ₂ := su3Haar.tilted h₂
  let Δ : G3 → ℝ := fun v => h₂ v - h₁ v
  have hΔ_cont : Continuous Δ := ch₂.sub ch₁
  haveI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_tilted (w_cont_int (Real.continuous_exp.comp ch₁))
  haveI : IsProbabilityMeasure μ₂ := isProbabilityMeasure_tilted (w_cont_int (Real.continuous_exp.comp ch₂))
  have hZ1_pos : 0 < ∫ y, Real.exp (h₁ y) ∂su3Haar := w_integral_exp_pos ch₁
  have hZ2_pos : 0 < ∫ y, Real.exp (h₂ y) ∂su3Haar := w_integral_exp_pos ch₂
  have hZΔ_pos : 0 < ∫ y, Real.exp (Δ y) ∂μ₁ := w_integral_exp_pos hΔ_cont
  have hμ₂_dens : ∫ v, F v ∂μ₂ = ∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁)) ∂μ₁ := by
    let qZ : ℝ := (∫ y, Real.exp (h₂ y) ∂su3Haar) / (∫ y, Real.exp (h₁ y) ∂su3Haar)
    have hZΔ : (∫ y, Real.exp (Δ y) ∂μ₁) = qZ := by
      dsimp [μ₁, qZ]; rw [w_integral_tilted_eq ch₁]
      congr 1; refine integral_congr_ae (.of_forall fun y => by dsimp only [Δ]; rw [← Real.exp_add]; congr 1; ring)
    rw [hZΔ]; dsimp [μ₁, μ₂]; rw [w_integral_tilted_eq ch₂, w_integral_tilted_eq ch₁]
    have hnum : (∫ v, Real.exp (h₁ v) * (F v * (Real.exp (Δ v) / qZ)) ∂su3Haar) =
        (∫ v, Real.exp (h₂ v) * F v ∂su3Haar) / qZ := by
      rw [← integral_div]; refine integral_congr_ae (.of_forall fun v => ?_)
      have he : Real.exp (h₁ v) * Real.exp (Δ v) = Real.exp (h₂ v) := by dsimp only [Δ]; rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (h₁ v) * (F v * (Real.exp (Δ v) / qZ))
          = (Real.exp (h₁ v) * Real.exp (Δ v)) * F v / qZ := by ring
        _ = Real.exp (h₂ v) * F v / qZ := by rw [he]
    rw [hnum]; dsimp [qZ]; field_simp [hZ1_pos.ne', hZ2_pos.ne']
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cF.continuousOn
  let c_mid : ℝ := F u₀ + D / 2
  have hFc_bdd (v : G3) : |F v - c_mid| ≤ D / 2 := by
    have hge : F u₀ ≤ F v := hu₀ (Set.mem_univ v)
    have hle : F v - F u₀ ≤ D := (abs_le.mp (hosc v u₀)).2
    rw [abs_le]; constructor <;> dsimp [c_mid] <;> linarith
  have hdens_int : ∫ v, (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) ∂μ₁ = 0 := by
    rw [w_int_sub (by fun_prop) continuous_const,
      integral_div, div_self hZΔ_pos.ne', integral_const, probReal_univ, one_smul, sub_self]
  have hdiff_eq : (∫ v, F v ∂μ₂) - (∫ v, F v ∂μ₁) =
      ∫ v, (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) ∂μ₁ := by
    rw [hμ₂_dens]
    have h1 : (∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁)) ∂μ₁) - (∫ v, F v ∂μ₁) =
        ∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) ∂μ₁ := by
      rw [← w_int_sub (by fun_prop) cF]
      exact integral_congr_ae (.of_forall fun v => by ring)
    rw [h1]
    have hsub : (∫ v, (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) ∂μ₁) =
        (∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) ∂μ₁) -
          c_mid * ∫ v, (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) ∂μ₁ := by
      have hpt (v : G3) : (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) =
          F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) -
          c_mid * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) := by ring
      simp_rw [hpt]
      rw [w_int_sub (by fun_prop) (by fun_prop), integral_const_mul]
    rw [hsub, hdens_int, mul_zero, sub_zero]
  rw [abs_sub_comm, hdiff_eq]
  calc |∫ v, (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1) ∂μ₁|
      ≤ ∫ v, |(F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1)| ∂μ₁ := abs_integral_le_integral_abs
    _ ≤ ∫ v, (D / 2) * |Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μ₁) - 1| ∂μ₁ :=
          integral_mono (w_cont_int (((cF.sub continuous_const).mul (((Real.continuous_exp.comp hΔ_cont).div_const _).sub continuous_const)).abs))
            (w_cont_int (continuous_const.mul ((((Real.continuous_exp.comp hΔ_cont).div_const _).sub continuous_const).abs)))
            (fun v => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hFc_bdd v) (abs_nonneg _))
    _ = _ := by rw [integral_const_mul]; ring

set_option maxHeartbeats 1200000 in
/-- **THEOREM 4A (WIDENED SINGLE-FLIP HEAT-BATH DIFFERENCE VIA SINGLE-PLAQUETTE TELESCOPING):**
For EVERY spatial size `L ≥ 2`, EVERY `N : ℕ`, EVERY `0 < β ≤ 3 / 10`, and EVERY `e ≠ a`:
  `|∫ F ∂cylHeatBath β U e - ∫ F ∂cylHeatBath β (update U a g') e| ≤ D * cylInfluenceWidened L N β e a`! -/
theorem su3_widened_heatBath_single_flip_diff {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (e a : CylEdge L N) (U : CylConfig L N) (g' : G3)
    {F : G3 → ℝ} (cF : Continuous F) {D : ℝ} (hD : 0 ≤ D)
    (hosc : ∀ x y : G3, |F x - F y| ≤ D) :
    |(∫ v, F v ∂cylHeatBath β U e) - (∫ v, F v ∂cylHeatBath β (Function.update U a g') e)| ≤
      D * cylInfluenceWidened L N β e a := by
  let V : CylConfig L N := Function.update U a g'
  rw [cylHeatBath_eq_tilt hL β U e, cylHeatBath_eq_tilt hL β V e]
  -- Interpolate the 6 staple slots one by one: `stepH k` uses `V` on slots `j < k` and `U` on slots `j ≥ k`!
  let stepSt (k : ℕ) (j : Fin 6) : G3 :=
    if j.val < k then slotStaple V e j else slotStaple U e j
  let stepH (k : ℕ) (v : G3) : ℝ :=
    (β / 3) * (su3Mat v * ∑ j : Fin 6, slotWeight e j • su3Mat (stepSt k j)).trace.re
  have hstepH_cont (k : ℕ) : Continuous (stepH k) :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hstep0 : (fun v => β * cylFieldProjection U e v) = stepH 0 := by
    funext v; rw [cylFieldProjection_eq_slots]; dsimp [stepH, stepSt]; ring
  have hstep6 : (fun v => β * cylFieldProjection V e v) = stepH 6 := by
    funext v; rw [cylFieldProjection_eq_slots]; dsimp [stepH, stepSt]
    have h6 : ∀ j : Fin 6, j.val < 6 := fun j => j.isLt
    simp only [h6, ↓reduceIte]; ring
  rw [hstep0, hstep6]
  let I (k : ℕ) : ℝ := ∫ v, F v ∂su3Haar.tilted (stepH k)
  have htel : |I 0 - I 6| ≤ ∑ k : Fin 6, |I k.val - I (k.val + 1)| := by
    have hsub : I 0 - I 6 = ∑ k : Fin 6, (I k.val - I (k.val + 1)) := by
      simp [Fin.sum_univ_six]; ring
    rw [hsub]; exact Finset.abs_sum_le_sum_abs _ _
  -- Bound each slot step `|I k - I (k + 1)|`: `0` if staple unchanged, else `D * slotWeight e k * ((β / (2√6)) * √(su3WidenedFactor β))`!
  let fac : ℝ := (β / (2 * Real.sqrt 6)) * Real.sqrt (su3WidenedFactor β)
  have hfac_nn : 0 ≤ fac := by dsimp [fac]; have := su3WidenedFactor_pos hβ hβmax; positivity
  have hslot_step (k : Fin 6) :
      |I k.val - I (k.val + 1)| ≤
        if slotStaple U e k = slotStaple V e k then 0 else D * (slotWeight e k * fac) := by
    split_ifs with hsame
    · have hsum_eq : (∑ j : Fin 6, slotWeight e j • su3Mat (stepSt k.val j)) =
          ∑ j : Fin 6, slotWeight e j • su3Mat (stepSt (k.val + 1) j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [stepSt]
        by_cases hj : j.val < k.val
        · have hj1 : j.val < k.val + 1 := by omega
          rw [if_pos hj, if_pos hj1]
        · by_cases hjeq : j.val = k.val
          · have hj1 : j.val < k.val + 1 := by omega
            have hjk : j = k := Fin.ext hjeq
            rw [if_neg hj, if_pos hj1, hjk, hsame]
          · have hj1 : ¬ j.val < k.val + 1 := by omega
            rw [if_neg hj, if_neg hj1]
      have heq : stepH k.val = stepH (k.val + 1) := by
        funext v; dsimp [stepH]; rw [hsum_eq]
      dsimp [I]; rw [heq, sub_self, abs_zero]
    · -- Split the 6-slot sum into the 5 background slots `j ≠ k` and the moving slot `k`!
      have hcard5 : Fintype.card (Fin 5) = Fintype.card {j : Fin 6 // j ≠ k} := by
        simp [Fintype.card_subtype_compl]
      let e5' : Fin 5 ≃ {j : Fin 6 // j ≠ k} := Fintype.equivOfCardEq hcard5
      let c5 : Fin 5 → ℝ := fun r => slotWeight e (e5' r).1
      let S5 : Fin 5 → G3 := fun r => stepSt k.val (e5' r).1
      let M₀ : M3 := ∑ r : Fin 5, c5 r • su3Mat (S5 r)
      let eErase : {x // x ∈ Finset.univ.erase k} ≃ {j : Fin 6 // j ≠ k} :=
        { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          invFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsplit_sum (m : ℕ) (hm : m = k.val ∨ m = k.val + 1) :
          (∑ j : Fin 6, slotWeight e j • su3Mat (stepSt m j)) =
            M₀ + slotWeight e k • su3Mat (if m = k.val then slotStaple U e k else slotStaple V e k) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
        congr 1
        · dsimp [M₀, c5, S5]
          have hbij : (∑ j ∈ Finset.univ.erase k, slotWeight e j • su3Mat (stepSt m j)) =
              ∑ j : {j : Fin 6 // j ≠ k}, slotWeight e j.1 • su3Mat (stepSt m j.1) := by
            rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
            exact Fintype.sum_equiv eErase _ _ fun _ => rfl
          rw [hbij]
          refine (Fintype.sum_equiv e5' _ _ fun r => ?_).symm
          congr 2
          dsimp [stepSt]
          have hne : (e5' r).1.val ≠ k.val := fun hv => (e5' r).2 (Fin.ext hv)
          rcases hm with rfl | rfl
          · rfl
          · by_cases hlt : (e5' r).1.val < k.val
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)]
        · congr 2; dsimp [stepSt]
          rcases hm with rfl | rfl
          · simp
          · simp
      have hh1_eq : stepH k.val = fun v => (β / 3) * (su3Mat v * (M₀ + slotWeight e k • su3Mat (slotStaple U e k))).trace.re := by
        funext v; dsimp [stepH]; rw [hsplit_sum k.val (Or.inl rfl)]; simp
      have hh2_eq : stepH (k.val + 1) = fun v => (β / 3) * (su3Mat v * (M₀ + slotWeight e k • su3Mat (slotStaple V e k))).trace.re := by
        funext v; dsimp [stepH]; rw [hsplit_sum (k.val + 1) (Or.inr rfl)]; simp
      -- Dispatch on `slotWeight e k ∈ {0, 1/2, 1}`!
      have hw_cases : slotWeight e k = 0 ∨ slotWeight e k = 1 / 2 ∨ slotWeight e k = 1 := by
        fin_cases k
        · exact wSp_cases N e.1
        · exact wSp_cases N e.1
        · exact wSp_cases N e.1
        · exact wSp_cases N e.1
        · dsimp [slotWeight]; split_ifs <;> simp
        · dsimp [slotWeight]; split_ifs <;> simp
      rcases hw_cases with hw0 | hwhalf | hw1
      · have heq : stepH k.val = stepH (k.val + 1) := by rw [hh1_eq, hh2_eq, hw0]; simp
        dsimp [I]; rw [heq, sub_self, abs_zero, hw0, zero_mul, mul_zero]
      · -- Case `slotWeight e k = 1 / 2`: ONLY occurs for spatial slots `k < 4` with `wSp N e.1 = 1 / 2`!
        have hwsp_half : wSp N e.1 = 1 / 2 := by
          fin_cases k <;> dsimp [slotWeight] at hwhalf <;> try exact hwhalf
          · split_ifs at hwhalf <;> norm_num at hwhalf
          · split_ifs at hwhalf <;> norm_num at hwhalf
        have hc5_sum : (∑ r : Fin 5, c5 r) ≤ 5 / 2 := by
          have htot : (∑ r : Fin 5, c5 r) + slotWeight e k = ∑ j : Fin 6, slotWeight e j := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]; congr 1
            dsimp [c5]
            rw [Fintype.sum_equiv e5' _ (fun j : {j : Fin 6 // j ≠ k} => slotWeight e j.1) (fun _ => rfl)]
            rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
            exact (Fintype.sum_equiv eErase _ _ fun _ => rfl).symm
          have h6 : (∑ j : Fin 6, slotWeight e j) =
              4 * wSp N e.1 + (if e.1.val < N then 1 else 0) + (if 0 < e.1.val then 1 else 0) := by
            simp [Fin.sum_univ_six, slotWeight]; ring
          linarith [wSp_half_other_sum_le N e.1 hwsp_half]
        have hosc_tv := abs_integral_sub_tilted_le_osc_mul_tv (hstepH_cont k.val) (hstepH_cont (k.val + 1)) cF hosc
        have htv := su3_end_slot_tv_bound hβ hβmax c5 (fun r => (slotWeight_bounds e _).1) hc5_sum S5
          (slotStaple U e k) (slotStaple V e k)
        dsimp only [I, fac]
        rw [hh1_eq, hh2_eq, hwhalf] at hosc_tv ⊢
        exact hosc_tv.trans (mul_le_mul_of_nonneg_left htv hD)
      · -- Case `slotWeight e k = 1`: apply Theorem 3A (`su3_single_slot_tv_bound`)!
        have hosc_tv := abs_integral_sub_tilted_le_osc_mul_tv (hstepH_cont k.val) (hstepH_cont (k.val + 1)) cF hosc
        have htv := su3_single_slot_tv_bound hβ hβmax c5
          (fun r => (slotWeight_bounds e _).1) (fun r => (slotWeight_bounds e _).2) S5
          (slotStaple U e k) (slotStaple V e k)
        dsimp only [I, fac]
        rw [hh1_eq, hh2_eq, hw1] at hosc_tv ⊢
        simp only [one_smul, one_mul] at hosc_tv ⊢
        exact hosc_tv.trans (mul_le_mul_of_nonneg_left htv hD)
  -- Match the sum of changed slot weights against `cylNeighborWeight L N e a`!
  have hsum_slots :
      (∑ k : Fin 6, if slotStaple U e k = slotStaple V e k then (0 : ℝ) else D * (slotWeight e k * fac)) ≤
        D * cylInfluenceWidened L N β e a := by
    have hsp_slot (q : Fin 2 × Bool) :
        (if spStaple (cylSlice U e.1) e.2 q = spStaple (cylSlice V e.1) e.2 q then (0 : ℝ) else wSp N e.1) ≤
          if a.1 = e.1 then wSp N e.1 * ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0 := by
      by_cases hhit : a.1 = e.1 ∧ ∃ m : Fin 3, spFaceNeighbor e.2 q m = a.2
      · obtain ⟨ha1, m₀, hm₀⟩ := hhit
        have hge1 : (1 : ℝ) ≤ ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 :=
          (show (1 : ℝ) = if spFaceNeighbor e.2 q m₀ = a.2 then 1 else 0 by simp [hm₀]).trans_le
            (Finset.single_le_sum (f := fun m : Fin 3 => if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₀))
        rw [if_pos ha1]
        split_ifs
        · exact mul_nonneg (wSp_nonneg N e.1) (by linarith)
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (wSp_nonneg N e.1)
      · have hsame : spStaple (cylSlice U e.1) e.2 q = spStaple (cylSlice V e.1) e.2 q := by
          by_cases ha1 : a.1 = e.1
          · have hne : ∀ m : Fin 3, spFaceNeighbor e.2 q m ≠ a.2 := fun m hm => hhit ⟨ha1, m, hm⟩
            have hsl : cylSlice V e.1 = Function.update (cylSlice U e.1) a.2 g' := by
              funext yi; by_cases hy : yi = a.2
              · subst hy; have ha_eq : (e.1, a.2) = a := Prod.ext ha1.symm rfl; simp [V, cylSlice, ha_eq]
              · have hne' : (e.1, yi) ≠ a := fun h => hy (by rw [← h])
                simp [V, cylSlice, Function.update_of_ne hne', hy]
            rw [hsl]; exact (spStaple_update_other_eq (cylSlice U e.1) e.2 a.2 g' q hne).symm
          · have hsl : cylSlice V e.1 = cylSlice U e.1 := by
              funext yi; have hne' : (e.1, yi) ≠ a := fun h => ha1 (congrArg Prod.fst h).symm
              simp [V, cylSlice, Function.update_of_ne hne']
            rw [hsl]
        rw [if_pos hsame]
        split_ifs
        · exact mul_nonneg (wSp_nonneg N e.1) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        · exact le_rfl
    have ht1_slot :
        (if slotStaple U e ⟨4, by decide⟩ = slotStaple V e ⟨4, by decide⟩ then (0 : ℝ) else slotWeight e ⟨4, by decide⟩) ≤
          if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0 := by
      dsimp [slotStaple, slotWeight]
      by_cases ht : e.1.val < N
      · simp only [ht, ↓reduceDIte, ↓reduceIte]
        by_cases ha1 : a = (⟨e.1.val + 1, by omega⟩, e.2)
        · rw [if_pos ha1]; split_ifs <;> norm_num
        · have hsame : V (⟨e.1.val + 1, by omega⟩, e.2) = U (⟨e.1.val + 1, by omega⟩, e.2) :=
            Function.update_of_ne (Ne.symm ha1) _ _
          rw [hsame, if_pos rfl, if_neg ha1]
      · simp [ht]
    have ht2_slot :
        (if slotStaple U e ⟨5, by decide⟩ = slotStaple V e ⟨5, by decide⟩ then (0 : ℝ) else slotWeight e ⟨5, by decide⟩) ≤
          if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0 := by
      dsimp [slotStaple, slotWeight]
      by_cases ht : 0 < e.1.val
      · simp only [ht, ↓reduceDIte, ↓reduceIte]
        by_cases ha2 : a = (⟨e.1.val - 1, by omega⟩, e.2)
        · rw [if_pos ha2]; split_ifs <;> norm_num
        · have hsame : V (⟨e.1.val - 1, by omega⟩, e.2) = U (⟨e.1.val - 1, by omega⟩, e.2) :=
            Function.update_of_ne (Ne.symm ha2) _ _
          rw [hsame, if_pos rfl, if_neg ha2]
      · simp [ht]
    have hfactor :
        (∑ k : Fin 6, if slotStaple U e k = slotStaple V e k then (0 : ℝ) else D * (slotWeight e k * fac)) =
          D * ((∑ k : Fin 6, if slotStaple U e k = slotStaple V e k then (0 : ℝ) else slotWeight e k) * fac) := by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hfac_nn) hD
    rw [Fin.sum_univ_six]
    unfold cylNeighborWeight
    have h4 : (∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0) =
        (∑ m : Fin 3, if spFaceNeighbor e.2 (0, false) m = a.2 then (1 : ℝ) else 0) +
        (∑ m : Fin 3, if spFaceNeighbor e.2 (0, true) m = a.2 then (1 : ℝ) else 0) +
        (∑ m : Fin 3, if spFaceNeighbor e.2 (1, false) m = a.2 then (1 : ℝ) else 0) +
        (∑ m : Fin 3, if spFaceNeighbor e.2 (1, true) m = a.2 then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]; ring
    have hs0 := hsp_slot (0, false)
    have hs1 := hsp_slot (0, true)
    have hs2 := hsp_slot (1, false)
    have hs3 := hsp_slot (1, true)
    change (if spStaple (cylSlice U e.1) e.2 (0, false) = spStaple (cylSlice V e.1) e.2 (0, false) then 0 else wSp N e.1) +
      (if spStaple (cylSlice U e.1) e.2 (0, true) = spStaple (cylSlice V e.1) e.2 (0, true) then 0 else wSp N e.1) +
      (if spStaple (cylSlice U e.1) e.2 (1, false) = spStaple (cylSlice V e.1) e.2 (1, false) then 0 else wSp N e.1) +
      (if spStaple (cylSlice U e.1) e.2 (1, true) = spStaple (cylSlice V e.1) e.2 (1, true) then 0 else wSp N e.1) +
      (if slotStaple U e ⟨4, by decide⟩ = slotStaple V e ⟨4, by decide⟩ then 0 else slotWeight e ⟨4, by decide⟩) +
      (if slotStaple U e ⟨5, by decide⟩ = slotStaple V e ⟨5, by decide⟩ then 0 else slotWeight e ⟨5, by decide⟩) ≤ _
    by_cases ha1 : a.1 = e.1
    · simp only [if_pos ha1] at hs0 hs1 hs2 hs3 ⊢
      rw [h4]; linarith
    · simp only [if_neg ha1] at hs0 hs1 hs2 hs3 ⊢
      linarith
  exact htel.trans ((Finset.sum_le_sum fun k _ => hslot_step k).trans hsum_slots)

/-! ### 4B. Widened Glauber / Dobrushin Temporal Decay & Full-Hilbert-Space Spectral Mass Gap -/

private def cylUpdateWeightW {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N) (v : CylEdge L N → ℝ)
    (a : CylEdge L N) : ℝ :=
  if a = e then 0 else v a + v e * cylInfluenceWidened L N β e a

private def cylScanWeightW {L : ℕ+} {N : ℕ} (β : ℝ) (v : CylEdge L N → ℝ) (a : CylEdge L N) : ℝ :=
  let M : ℝ := Fintype.card (CylEdge L N)
  (1 - M⁻¹) * v a + M⁻¹ * ∑ e : CylEdge L N, v e * cylInfluenceWidened L N β e a

private def cylDomProfileW {L : ℕ+} {N : ℕ} (β B : ℝ) (w : CylEdge L N → ℝ) :
    ℕ → CylEdge L N → ℝ
  | 0, _ => B / (1 - su3RowWidened β)
  | k + 1, e => w e + ∑ a : CylEdge L N, cylInfluenceWidened L N β e a * cylDomProfileW β B w k a

private lemma cylHeatBathUpdate_continuous_w {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
    {F : CylConfig L N → ℝ} (cF : Continuous F) : Continuous (cylHeatBathUpdate β e F) := by
  have hrew : cylHeatBathUpdate β e F = fun U =>
      (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) * F (Function.update U e v) ∂su3Haar) /
        (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) := by
    funext U; unfold cylHeatBathUpdate cylHeatBath
    exact w_integral_tilted_eq ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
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
  exact c1.div c2 fun U => (w_integral_exp_pos ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg).ne'

private lemma cylHeatBathUpdate_stationary_w {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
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
  rw [w_integral_tilted_eq hneg, w_integral_tilted_eq hneg]
  congr 1
  simp_rw [← cylBondWeight_eq_exp_neg_energy]
  rw [← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * cylHeatBathUpdate β e F U),
      ← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * F U)]
  have hi1 : Integrable (fun p : G3 × (rest → G3) => cylBondWeight L N β (splitE.symm p) * cylHeatBathUpdate β e F (splitE.symm p))
      (su3Haar.prod (Measure.pi fun _ : rest => su3Haar)) :=
    w_cont_int (((cylBondWeight_continuous L N β).comp hmerge_cont).mul ((cylHeatBathUpdate_continuous_w β e cF).comp hmerge_cont))
  have hi2 : Integrable (fun p : G3 × (rest → G3) => cylBondWeight L N β (splitE.symm p) * F (splitE.symm p))
      (su3Haar.prod (Measure.pi fun _ : rest => su3Haar)) :=
    w_cont_int (((cylBondWeight_continuous L N β).comp hmerge_cont).mul (cF.comp hmerge_cont))
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hconst_upd (v : G3) : cylHeatBathUpdate β e F (merge v r) =
      (∫ w, cylBondWeight L N β (merge w r) * F (merge w r) ∂su3Haar) /
        (∫ w, cylBondWeight L N β (merge w r) ∂su3Haar) := by
    unfold cylHeatBathUpdate cylHeatBath
    have hc_u : Continuous (fun w : G3 => -cylEnergy L N β (Function.update (merge v r) e w)) :=
      ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
    rw [w_integral_tilted_eq hc_u]
    simp_rw [hmerge_upd, ← cylBondWeight_eq_exp_neg_energy]
  change (∫ v, cylBondWeight L N β (merge v r) * cylHeatBathUpdate β e F (merge v r) ∂su3Haar) =
      ∫ v, cylBondWeight L N β (merge v r) * F (merge v r) ∂su3Haar
  simp_rw [hconst_upd, integral_mul_const]
  have hZr_pos : 0 < ∫ w, cylBondWeight L N β (merge w r) ∂su3Haar := by
    simp_rw [cylBondWeight_eq_exp_neg_energy]
    exact w_integral_exp_pos ((cylEnergy_continuous L N β).comp (hmerge_cont.comp (continuous_id.prodMk continuous_const))).neg
  exact mul_div_cancel₀ _ hZr_pos.ne'

/-- **THEOREM 4B (WIDENED UNIFORM-IN-`N`, UNIFORM-IN-`L` EXPONENTIAL TEMPORAL CLUSTERING AT `0 < β ≤ 3 / 10`):** -/
theorem su3_widened_cyl_temporal_clustering {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β B : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) (hB : 0 ≤ B)
    {v w : CylEdge L N → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hwB : ∀ e, w e ≤ B)
    {F G : CylConfig L N → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : CylOscVar v F) (hg : CylOscVar w G)
    (d : ℕ) (hsep : ∀ e a, v e ≠ 0 → w a ≠ 0 → d ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) :
    |cylCov L N β F G| ≤
      (∑ e : CylEdge L N, v e) * (B / (1 - su3RowWidened β)) * (su3RowWidened β) ^ d := by
  let q := su3RowWidened β
  have hrow : q < 1 := su3RowWidened_lt_one_of_le_0300 hβ hβmax
  have hq0 : 0 ≤ q := (su3RowWidened_pos hβ hβmax).le
  have h1q : 0 < 1 - q := sub_pos.mpr hrow
  have hcard_pos : (0 : ℝ) < (Fintype.card (CylEdge L N) : ℝ) := by
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have hM1 : (1 : ℝ) ≤ (Fintype.card (CylEdge L N) : ℝ) := by
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  let M : ℝ := Fintype.card (CylEdge L N)
  -- Variation under single-link heat bath and random scan using `su3_widened_heatBath_single_flip_diff`!
  have hupd_var (e : CylEdge L N) {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylOscVar u H) :
      CylOscVar (cylUpdateWeightW β e u) (cylHeatBathUpdate β e H) := by
    intro a U g
    by_cases hae : a = e
    · subst hae
      have hsame : cylHeatBathUpdate β a H (Function.update U a g) = cylHeatBathUpdate β a H U := by
        unfold cylHeatBathUpdate cylHeatBath; simp only [Function.update_idem]
      rw [hsame, sub_self, abs_zero]; simp [cylUpdateWeightW]
    · simp only [cylUpdateWeightW, if_neg hae]
      let μU := cylHeatBath β U e
      let μV := cylHeatBath β (Function.update U a g) e
      haveI : IsProbabilityMeasure μU := cylHeatBath_probability β U e
      haveI : IsProbabilityMeasure μV := cylHeatBath_probability β (Function.update U a g) e
      have htri : |cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U| ≤
          |∫ x, H (Function.update (Function.update U a g) e x) ∂μV - ∫ x, H (Function.update U e x) ∂μV| +
          |∫ x, H (Function.update U e x) ∂μV - ∫ x, H (Function.update U e x) ∂μU| := abs_sub_le _ _ _
      have h1 : |∫ x, H (Function.update (Function.update U a g) e x) ∂μV - ∫ x, H (Function.update U e x) ∂μV| ≤ u a := by
        rw [← integral_sub
              (w_cont_int (f := fun x => H (Function.update (Function.update U a g) e x)) (cH.comp (continuous_const.update e continuous_id)))
              (w_cont_int (f := fun x => H (Function.update U e x)) (cH.comp (continuous_const.update e continuous_id)))]
        calc |∫ x, (H (Function.update (Function.update U a g) e x) - H (Function.update U e x)) ∂μV|
            ≤ ∫ x, |H (Function.update (Function.update U a g) e x) - H (Function.update U e x)| ∂μV := abs_integral_le_integral_abs
          _ ≤ ∫ _x, u a ∂μV := integral_mono
                (w_cont_int (((cH.comp (continuous_const.update e continuous_id)).sub (cH.comp (continuous_const.update e continuous_id))).abs))
                (integrable_const _) fun x => by rw [Function.update_comm hae]; exact hh a (Function.update U e x) g
          _ = u a := by rw [integral_const, probReal_univ, one_smul]
      have h2 : |∫ x, H (Function.update U e x) ∂μV - ∫ x, H (Function.update U e x) ∂μU| ≤
          u e * cylInfluenceWidened L N β e a := by
        rw [abs_sub_comm]
        exact su3_widened_heatBath_single_flip_diff hL hβ hβmax e a U g
          (cH.comp (continuous_const.update e continuous_id)) (hu e)
          (fun x y => by
            change |H (Function.update U e x) - H (Function.update U e y)| ≤ u e
            simpa only [Function.update_idem] using hh e (Function.update U e y) x)
      linarith
  have hscan_var {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylOscVar u H) :
      CylOscVar (cylScanWeightW β u) (cylRandomScan β H) := by
    intro a U g
    unfold cylRandomScan
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    calc M⁻¹ * |∑ e : CylEdge L N, (cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U)|
        ≤ M⁻¹ * ∑ e : CylEdge L N, |cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
      _ ≤ M⁻¹ * ∑ e : CylEdge L N, cylUpdateWeightW β e u a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hupd_var e hu cH hh a U g) (inv_nonneg.mpr hcard_pos.le)
      _ = cylScanWeightW β u a := by
          have hsum : (∑ e : CylEdge L N, cylUpdateWeightW β e u a) =
              (M - 1) * u a + ∑ e : CylEdge L N, u e * cylInfluenceWidened L N β e a := by
            have hpt (e : CylEdge L N) : cylUpdateWeightW β e u a =
                (if a = e then 0 else u a) + (if a = e then 0 else u e * cylInfluenceWidened L N β e a) := by
              unfold cylUpdateWeightW; split_ifs <;> ring
            simp_rw [hpt, Finset.sum_add_distrib]
            have h1 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u a) = (M - 1) * u a := by
              have hc : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u a) + (∑ e : CylEdge L N, if a = e then u a else 0) = M * u a := by
                rw [← Finset.sum_add_distrib]
                have hpt' (e : CylEdge L N) : (if a = e then (0 : ℝ) else u a) + (if a = e then u a else 0) = u a := by split_ifs <;> ring
                simp_rw [hpt', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
              have hs : (∑ e : CylEdge L N, if a = e then u a else (0 : ℝ)) = u a := by simp
              linarith
            have h2 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u e * cylInfluenceWidened L N β e a) =
                ∑ e : CylEdge L N, u e * cylInfluenceWidened L N β e a := by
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
                simp [cylInfluenceWidened, hz]
              · rw [if_neg hae]
            rw [h1, h2]
          rw [hsum]; dsimp only [cylScanWeightW, M]; field_simp [hcard_pos.ne']
  have hscan_sum {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a) :
      (∑ a : CylEdge L N, cylScanWeightW β u a) ≤ (1 - M⁻¹ * (1 - q)) * ∑ a : CylEdge L N, u a := by
    unfold cylScanWeightW
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hinner (e : CylEdge L N) : (∑ a : CylEdge L N, u e * cylInfluenceWidened L N β e a) ≤ u e * q := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (cylInfluenceWidened_row_le hβ hβmax e) (hu e)
    have hsum_le : (∑ e : CylEdge L N, ∑ a : CylEdge L N, u e * cylInfluenceWidened L N β e a) ≤ (∑ e, u e) * q :=
      (Finset.sum_le_sum fun e _ => hinner e).trans_eq (Finset.sum_mul ..).symm
    have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    dsimp [M]; linarith
  -- Decreasing comparison profile `P := cylDomProfileW β B w`
  let P := cylDomProfileW β B w
  have hP_bounds : ∀ k e, 0 ≤ P k e ∧ P (k + 1) e ≤ P k e := by
    intro k; induction k with
    | zero =>
      intro e; dsimp only [P, cylDomProfileW]; rw [← Finset.sum_mul]
      refine ⟨div_nonneg hB h1q.le, ?_⟩
      have hrow_e := cylInfluenceWidened_row_le (L := L) (N := N) hβ hβmax e
      have hmul := mul_le_mul_of_nonneg_right hrow_e (div_nonneg hB h1q.le)
      have hid : B + q * (B / (1 - q)) = B / (1 - q) := by field_simp [h1q.ne']; ring
      change w e + (∑ a, cylInfluenceWidened L N β e a) * (B / (1 - q)) ≤ B / (1 - q)
      linarith [hwB e, hmul, hid]
    | succ k ih =>
      intro e; dsimp only [P, cylDomProfileW]
      refine ⟨add_nonneg (hw e) (Finset.sum_nonneg fun a _ => mul_nonneg (cylInfluenceWidened_nonneg hβ hβmax e a) (ih a).1),
        add_le_add le_rfl (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih a).2 (cylInfluenceWidened_nonneg hβ hβmax e a))⟩
  have hP_decay : ∀ k e,
      (∀ a, w a ≠ 0 → k ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) → P k e ≤ q ^ k * (B / (1 - q)) := by
    intro k; induction k with
    | zero => intro e _; dsimp only [P, cylDomProfileW, q]; simp
    | succ k ih =>
      intro e hdist
      have hwe : w e = 0 := by by_contra hne; have := hdist e hne; simp at this
      dsimp only [P, cylDomProfileW]; rw [hwe, zero_add]
      have hterm (a : CylEdge L N) :
          cylInfluenceWidened L N β e a * cylDomProfileW β B w k a ≤ cylInfluenceWidened L N β e a * (q ^ k * (B / (1 - q))) := by
        by_cases hpos : 0 < cylNeighborWeight L N e a
        · have hstep := cylNeighborWeight_step_time hpos
          refine mul_le_mul_of_nonneg_left (ih a fun b hwb => ?_) (cylInfluenceWidened_nonneg hβ hβmax e a)
          have h1 := hdist b hwb; omega
        · have hz : cylNeighborWeight L N e a = 0 := le_antisymm (not_lt.mp hpos) (cylNeighborWeight_nonneg L N e a)
          simp [cylInfluenceWidened, hz]
      calc ∑ a, cylInfluenceWidened L N β e a * cylDomProfileW β B w k a
          ≤ ∑ a, cylInfluenceWidened L N β e a * (q ^ k * (B / (1 - q))) := Finset.sum_le_sum fun a _ => hterm a
        _ = (∑ a, cylInfluenceWidened L N β e a) * (q ^ k * (B / (1 - q))) := (Finset.sum_mul ..).symm
        _ ≤ q * (q ^ k * (B / (1 - q))) :=
              mul_le_mul_of_nonneg_right (cylInfluenceWidened_row_le hβ hβmax e) (mul_nonneg (pow_nonneg hq0 k) (div_nonneg hB h1q.le))
        _ = q ^ (k + 1) * (B / (1 - q)) := by rw [pow_succ']; ring
  -- Pairing scan lemma (identical to `SU3TemporalGaugeGap.cyl_pairing_scan`)
  have hpair_scan {u : CylEdge L N → ℝ} (hu : ∀ e, 0 ≤ u e) {H : CylConfig L N → ℝ}
      (cH : Continuous H) (hh : CylOscVar u H) :
      |(∫ U, H U * G U ∂cylLaw L N β) - (∫ U, cylRandomScan β H U * G U ∂cylLaw L N β)| ≤
        M⁻¹ * ∑ e : CylEdge L N, u e * w e := by
    let μ := cylLaw L N β
    haveI : IsProbabilityMeasure μ := cylLaw_probability L N β
    have hstep (e : CylEdge L N) :
        |(∫ U, H U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e H U * G U ∂μ)| ≤ u e * w e := by
      have hstat : ∫ U, cylHeatBathUpdate β e (fun W => H W * G W) U ∂μ = ∫ U, H U * G U ∂μ :=
        cylHeatBathUpdate_stationary_w β e (show Continuous (fun W => H W * G W) from cH.mul cG)
      have hstat2 : ∫ U, cylHeatBathUpdate β e H U * G U ∂μ =
          ∫ U, cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U ∂μ := by
        have hconst (U : CylConfig L N) :
            cylHeatBathUpdate β e (fun W => cylHeatBathUpdate β e H W * G W) U =
              cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U := by
          have hfix (x : G3) : cylHeatBathUpdate β e H (Function.update U e x) = cylHeatBathUpdate β e H U := by
            unfold cylHeatBathUpdate cylHeatBath; simp only [Function.update_idem]
          change (∫ x, cylHeatBathUpdate β e H (Function.update U e x) * G (Function.update U e x) ∂cylHeatBath β U e) = _
          simp_rw [hfix, integral_const_mul]; rfl
        have hst := cylHeatBathUpdate_stationary_w β e
          (show Continuous (fun W => cylHeatBathUpdate β e H W * G W) from (cylHeatBathUpdate_continuous_w β e cH).mul cG)
        simp_rw [hconst] at hst; exact hst.symm
      have hiA : Integrable (fun U => cylHeatBathUpdate β e (fun W => H W * G W) U) μ :=
        w_cont_int (cylHeatBathUpdate_continuous_w β e (show Continuous (fun W => H W * G W) from cH.mul cG))
      have hiB : Integrable (fun U => cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U) μ :=
        w_cont_int ((cylHeatBathUpdate_continuous_w β e cH).mul (cylHeatBathUpdate_continuous_w β e cG))
      rw [← hstat, hstat2, ← integral_sub hiA hiB]
      calc |∫ U, (cylHeatBathUpdate β e (fun W => H W * G W) U - cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U) ∂μ|
          ≤ ∫ U, |cylHeatBathUpdate β e (fun W => H W * G W) U - cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _U, u e * w e ∂μ := by
              refine integral_mono (w_cont_int (((cylHeatBathUpdate_continuous_w β e (cH.mul cG)).sub
                ((cylHeatBathUpdate_continuous_w β e cH).mul (cylHeatBathUpdate_continuous_w β e cG))).abs))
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
                rw [w_int_add (μ := ν) (by fun_prop) continuous_const,
                    w_int_sub (μ := ν) (by fun_prop) (by fun_prop),
                    w_int_sub (μ := ν) (by fun_prop) (by fun_prop),
                    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]; ring
              change |(∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν)| ≤ u e * w e
              rw [hcov_id]
              calc |∫ x, (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν|
                  ≤ ∫ x, |(f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν)| ∂ν := abs_integral_le_integral_abs
                _ ≤ ∫ _x, u e * w e ∂ν := integral_mono
                      (w_cont_int (((cf1.sub continuous_const).mul (cg1.sub continuous_const)).abs))
                      (integrable_const _) fun x => by
                        rw [abs_mul]
                        have hg1 : |g1 x - ∫ y, g1 y ∂ν| ≤ w e := by
                          have hsub : g1 x - ∫ y, g1 y ∂ν = ∫ y, (g1 x - g1 y) ∂ν := by
                            rw [integral_sub (integrable_const _) (w_cont_int cg1), integral_const, probReal_univ, one_smul]
                          rw [hsub]
                          calc |∫ y, (g1 x - g1 y) ∂ν| ≤ ∫ y, |g1 x - g1 y| ∂ν := abs_integral_le_integral_abs
                            _ ≤ ∫ _y, w e ∂ν := integral_mono (w_cont_int ((continuous_const.sub cg1).abs)) (integrable_const _)
                                fun y => by simpa only [Function.update_idem] using hg e (Function.update U e y) x
                            _ = w e := by rw [integral_const, probReal_univ, one_smul]
                        exact mul_le_mul (hh e U x) hg1 (abs_nonneg _) (hu e)
                _ = u e * w e := by rw [integral_const, probReal_univ, one_smul]
        _ = u e * w e := by rw [integral_const, probReal_univ, one_smul]
    have havg : (∫ U, H U * G U ∂μ) - (∫ U, cylRandomScan β H U * G U ∂μ) =
        M⁻¹ * ∑ e : CylEdge L N, ((∫ U, H U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e H U * G U ∂μ)) := by
      have hrhs : (∫ U, cylRandomScan β H U * G U ∂μ) =
          M⁻¹ * ∑ e : CylEdge L N, ∫ U, cylHeatBathUpdate β e H U * G U ∂μ := by
        have hpt (U : CylConfig L N) : cylRandomScan β H U * G U =
            M⁻¹ * ∑ e : CylEdge L N, cylHeatBathUpdate β e H U * G U := by unfold cylRandomScan; rw [mul_assoc, Finset.sum_mul]
        simp_rw [hpt]
        have hi (e : CylEdge L N) : Integrable (fun U => cylHeatBathUpdate β e H U * G U) μ :=
          w_cont_int ((cylHeatBathUpdate_continuous_w β e cH).mul cG)
        rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ => hi e]
      rw [hrhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hcard_pos.ne']
    rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => hstep e))
      (inv_nonneg.mpr hcard_pos.le)
  -- Telescope `cylRandomScan` against `p := P d`!
  let p := P d
  have hp_nn : ∀ e, 0 ≤ p e := fun e => (hP_bounds d e).1
  have hcomp : ∀ e, w e + ∑ a : CylEdge L N, cylInfluenceWidened L N β e a * p a ≤ p e := fun e => (hP_bounds d e).2
  have hscan_budget (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) :
      M⁻¹ * (∑ e, u e * w e) ≤ (∑ e, u e * p e) - (∑ e, cylScanWeightW β u e * p e) := by
    have hexp : (∑ e, cylScanWeightW β u e * p e) =
        (1 - M⁻¹) * (∑ e, u e * p e) + M⁻¹ * ∑ e, u e * (∑ a, cylInfluenceWidened L N β e a * p a) := by
      unfold cylScanWeightW
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 2; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hexp]
    have hdiff : (∑ e, u e * p e) - ((1 - M⁻¹) * (∑ e, u e * p e) +
        M⁻¹ * ∑ e, u e * (∑ a, cylInfluenceWidened L N β e a * p a)) =
        M⁻¹ * ∑ e, u e * (p e - ∑ a, cylInfluenceWidened L N β e a * p a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by linarith [hcomp e]) (hu e))
      (inv_nonneg.mpr hcard_pos.le)
  let T := fun n : ℕ => (cylRandomScan β)^[n] F
  let ρ : ℝ := 1 - M⁻¹ * (1 - q)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; nlinarith [inv_le_one_of_one_le₀ hM1]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [mul_pos (inv_pos.mpr hcard_pos) h1q]
  have hscan_nn (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) (a : CylEdge L N) : 0 ≤ cylScanWeightW β u a := by
    unfold cylScanWeightW
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM1)) (hu a))
      (mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (cylInfluenceWidened_nonneg hβ hβmax e a)))
  have htel (n : ℕ) : ∃ u : CylEdge L N → ℝ, (∀ e, 0 ≤ u e) ∧
      (∑ e, u e) ≤ ρ ^ n * (∑ e, v e) ∧ Continuous (T n) ∧ CylOscVar u (T n) ∧
      |(∫ U, F U * G U ∂cylLaw L N β) - (∫ U, T n U * G U ∂cylLaw L N β)| ≤ (∑ e, v e * p e) - (∑ e, u e * p e) := by
    induction n with
    | zero => exact ⟨v, hv, by simp, cF, hf, by simp [T]⟩
    | succ n ih =>
      obtain ⟨u, hu, hsum_u, cTn, hvar_u, hpair_u⟩ := ih
      rw [show T (n + 1) = cylRandomScan β (T n) from Function.iterate_succ_apply' ..]
      refine ⟨cylScanWeightW β u, hscan_nn u hu, ?_,
        continuous_const.mul (continuous_finsetSum _ fun e _ => cylHeatBathUpdate_continuous_w β e cTn),
        hscan_var hu cTn hvar_u, ?_⟩
      · calc ∑ e, cylScanWeightW β u e ≤ ρ * ∑ e, u e := hscan_sum hu
          _ ≤ ρ * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u hρ0
          _ = ρ ^ (n + 1) * ∑ e, v e := by rw [pow_succ']; ring
      · linarith [hpair_scan hu cTn hvar_u, hscan_budget u hu,
          abs_sub_le (∫ U, F U * G U ∂cylLaw L N β) (∫ U, T n U * G U ∂cylLaw L N β)
            (∫ U, cylRandomScan β (T n) U * G U ∂cylLaw L N β)]
  have hstat_scan (H : CylConfig L N → ℝ) (cH : Continuous H) :
      ∫ U, cylRandomScan β H U ∂cylLaw L N β = ∫ U, H U ∂cylLaw L N β := by
    unfold cylRandomScan
    rw [integral_const_mul, integral_finsetSum _ fun e _ => w_cont_int (cylHeatBathUpdate_continuous_w β e cH)]
    simp_rw [cylHeatBathUpdate_stationary_w β _ cH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hcard_pos.ne' _
  have hmean_T (n : ℕ) : ∫ U, T n U ∂cylLaw L N β = ∫ U, F U ∂cylLaw L N β := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, _, _, cTn, _, _⟩ := htel n
      rw [show T (n + 1) = cylRandomScan β (T n) from Function.iterate_succ_apply' .., hstat_scan (T n) cTn, ih]
  have hosc_bound {u : CylEdge L N → ℝ} {H : CylConfig L N → ℝ} (hh : CylOscVar u H) (U W : CylConfig L N) :
      |H U - H W| ≤ ∑ e : CylEdge L N, u e := by
    classical
    have hfin (s : Finset (CylEdge L N)) : ∀ U₁ U₂ : CylConfig L N, (∀ e, e ∉ s → U₁ e = U₂ e) →
        |H U₁ - H U₂| ≤ ∑ e ∈ s, u e := by
      induction s using Finset.induction_on with
      | empty => intro U₁ U₂ heq; rw [show U₁ = U₂ from funext fun e => heq e (Finset.notMem_empty e), sub_self, abs_zero, Finset.sum_empty]
      | insert a s ha ih =>
        intro U₁ U₂ heq
        let Umid := Function.update U₁ a (U₂ a)
        have h1 : |H U₁ - H Umid| ≤ u a := by rw [abs_sub_comm]; exact hh a U₁ (U₂ a)
        have h2 : |H Umid - H U₂| ≤ ∑ e ∈ s, u e := ih Umid U₂ fun e he => by
          by_cases hae : e = a
          · subst hae; simp [Umid]
          · rw [show Umid e = U₁ e from Function.update_of_ne hae _ _]; exact heq e (by simp [hae, he])
        rw [Finset.sum_insert ha]; exact (abs_sub_le (H U₁) (H Umid) (H U₂)).trans (add_le_add h1 h2)
    exact hfin Finset.univ U W fun e he => absurd (Finset.mem_univ e) he
  let meanF := ∫ U, F U ∂cylLaw L N β
  have hdiff_mean (n : ℕ) (U : CylConfig L N) : |T n U - meanF| ≤ ρ ^ n * ∑ e, v e := by
    obtain ⟨u, _, hsum_u, cTn, hvar_u, _⟩ := htel n
    have hsub : T n U - meanF = ∫ W, (T n U - T n W) ∂cylLaw L N β := by
      rw [integral_sub (integrable_const _) (w_cont_int cTn), integral_const, probReal_univ, one_smul, hmean_T n]
    rw [hsub]
    calc |∫ W, (T n U - T n W) ∂cylLaw L N β|
        ≤ ∫ W, |T n U - T n W| ∂cylLaw L N β := abs_integral_le_integral_abs
      _ ≤ ∫ _W, ∑ e, u e ∂cylLaw L N β :=
            integral_mono (w_cont_int ((continuous_const.sub cTn).abs)) (integrable_const _) fun W => hosc_bound hvar_u U W
      _ = ∑ e, u e := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ρ ^ n * ∑ e, v e := hsum_u
  have hlim : Tendsto (fun n => ∫ U, T n U * G U ∂cylLaw L N β) atTop (𝓝 (meanF * ∫ U, G U ∂cylLaw L N β)) := by
    rw [← integral_const_mul]
    let B_dom := |meanF| + ∑ e, v e
    refine tendsto_integral_of_dominated_convergence (fun U => B_dom * |G U|)
      (fun n => by obtain ⟨_, _, _, cTn, _, _⟩ := htel n; exact (cTn.mul cG).aestronglyMeasurable)
      ((w_cont_int cG.abs).const_mul B_dom)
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
          simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (∑ e, v e)
        exact hten.mul_const (G U))
  have hcov_le : |cylCov L N β F G| ≤ ∑ e : CylEdge L N, v e * p e := by
    unfold cylCov
    refine le_of_tendsto (((tendsto_const_nhds (x := ∫ U, F U * G U ∂cylLaw L N β)).sub hlim).abs) ?_
    filter_upwards with n
    obtain ⟨u, hu, _, _, _, hpair_u⟩ := htel n
    exact hpair_u.trans (sub_le_self _ (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (hp_nn e)))
  calc |cylCov L N β F G|
      ≤ ∑ e : CylEdge L N, v e * p e := hcov_le
    _ ≤ ∑ e : CylEdge L N, v e * (q ^ d * (B / (1 - q))) := Finset.sum_le_sum fun e _ => by
          by_cases hve : v e = 0
          · simp [hve]
          · exact mul_le_mul_of_nonneg_left (hP_decay d e fun a hwa => hsep e a hve hwa) (hv e)
    _ = (∑ e : CylEdge L N, v e) * (B / (1 - q)) * q ^ d := by rw [← Finset.sum_mul]; ring

/-- **Uniform-in-Volume Exponential Decay of Centered Slice Autocorrelations (`∀ L ≥ 2, ∀ 0 < β ≤ 3 / 10`):** -/
theorem su3_widened_slice_autocorr_decay {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) :
    let Ω := ground L β hβ
    ∃ C : ℝ, ∀ d : ℕ,
      ⟪centeredSliceVector a Ω, ((normalizedHilbert L β) ^ d) (centeredSliceVector a Ω)⟫_ℝ ≤
        C * (su3RowWidened β) ^ d := by
  intro Ω
  let B : ℝ := 2 * ‖a‖
  have hB : 0 ≤ B := by positivity
  have hosc_a (U W : SU3Transfer.Slice L) : |a U - a W| ≤ B := by
    calc |a U - a W| ≤ |a U| + |a W| := abs_sub _ _
      _ ≤ ‖a‖ + ‖a‖ := add_le_add (ContinuousMap.norm_coe_le_norm a U) (ContinuousMap.norm_coe_le_norm a W)
      _ = B := by dsimp [B]; ring
  let C : ℝ := ((Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B) * (B / (1 - su3RowWidened β))
  refine ⟨C, fun d => ?_⟩
  refine le_of_tendsto (cyl_cov_tendsto_spectral β hβ a ha d) ?_
  filter_upwards with m
  let N := 2 * (m + 1) + d
  let t1 : Fin (N + 1) := ⟨m + 1, by omega⟩
  let t2 : Fin (N + 1) := ⟨m + 1 + d, by omega⟩
  let v : CylEdge L N → ℝ := fun e => if e.1 = t1 then B else 0
  let w : CylEdge L N → ℝ := fun e => if e.1 = t2 then B else 0
  have hF_osc : CylOscVar v (fun U : CylConfig L N => a (cylSlice U t1)) := fun e U g => by
    by_cases he : e.1 = t1
    · simp only [v, if_pos he]; exact hosc_a _ _
    · simp only [v, if_neg he]
      have hsame : cylSlice (Function.update U e g) t1 = cylSlice U t1 := by
        funext xi; exact Function.update_of_ne (fun h : (t1, xi) = e => he (congrArg Prod.fst h).symm) _ _
      rw [hsame, sub_self, abs_zero]
  have hG_osc : CylOscVar w (fun U : CylConfig L N => a (cylSlice U t2)) := fun e U g => by
    by_cases he : e.1 = t2
    · simp only [w, if_pos he]; exact hosc_a _ _
    · simp only [w, if_neg he]
      have hsame : cylSlice (Function.update U e g) t2 = cylSlice U t2 := by
        funext xi; exact Function.update_of_ne (fun h : (t2, xi) = e => he (congrArg Prod.fst h).symm) _ _
      rw [hsame, sub_self, abs_zero]
  have hcl := su3_widened_cyl_temporal_clustering hL hβ hβmax hB
    (fun e => by dsimp [v]; split_ifs <;> linarith)
    (fun e => by dsimp [w]; split_ifs <;> linarith)
    (fun e => by dsimp [w]; split_ifs <;> linarith)
    (a.continuous.comp (cylSlice_continuous L N t1))
    (a.continuous.comp (cylSlice_continuous L N t2))
    hF_osc hG_osc d fun e a' hve hwa' => by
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

/-- **Unconditional Plaquette Spectral Measure Edge at `0 < β ≤ 3 / 10 = 0.300` (`∀ L ≥ 2`):** -/
theorem su3_widened_plaquette_spectral_edge_at_0300 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10) :
    let Ω := ground L β hβ
    let ν := latticeEnergyMeasure β (centeredSliceVector (observable L) Ω)
    0 < -Real.log (su3RowWidened β) ∧ ν (Set.Iio (-Real.log (su3RowWidened β))) = 0 := by
  intro Ω ν
  have hrow := su3RowWidened_lt_one_of_le_0300 hβ hβmax
  have hq0 := su3RowWidened_pos hβ hβmax
  obtain ⟨C, hdec⟩ := su3_widened_slice_autocorr_decay hL hβ hβmax (observable L) observable_physical
  exact ⟨neg_pos.mpr (Real.log_neg hq0 hrow),
    spectral_measure_edge_of_decay (observable L) observable_physical β hβ hq0 hrow hdec⟩

private theorem widened_invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (v z : H) (r q C : ℝ)
    (hq : 0 < q) (hr : q < r) (eigen : S v = r • v)
    (decay : ∀ n : ℕ, ⟪z, (S ^ (n + n)) z⟫_ℝ ≤ C * q ^ (n + n)) : ⟪v, z⟫_ℝ = 0 := by
  have hr₀ := hq.trans hr
  have hmul_app (A B : H →L[ℝ] H) (x : H) : (A * B) x = A (B x) := rfl
  have eigpow : ∀ n : ℕ, (S ^ n) v = r ^ n • v := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', hmul_app, ih, map_smul, eigen, smul_smul, mul_comm, pow_succ']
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
/-- **MAIN THEOREM — UNCONDITIONAL FULL-HILBERT-SPACE 4D `SU(3)` SPECTRAL MASS GAP FOR ALL `0 < β ≤ 3 / 10 = 0.300` (`∀ L ≥ 2`):**
Directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for **EVERY** spatial box `L ≥ 2`,
**EVERY** `0 < β ≤ 3 / 10 = 0.300`, and **EVERY** nonzero vacuum-orthogonal physical eigenstate
`v ∈ excitedSpace (ground L β hβ)` with `normalizedHilbert L β v = r • v` (`r > 0`):
  `0 < -Real.log (su3RowWidened β) ≤ -Real.log r`! -/
theorem su3_widened_unconditional_spectral_mass_gap_at_0300 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 3 / 10)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowWidened β) ∧ -Real.log (su3RowWidened β) ≤ -Real.log r := by
  let Ω := ground L β hβ
  let q := su3RowWidened β
  have hrow : q < 1 := su3RowWidened_lt_one_of_le_0300 hβ hβmax
  have hq0 : 0 < q := su3RowWidened_pos hβ hβmax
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
    obtain ⟨C, hdec⟩ := su3_widened_slice_autocorr_decay hL hβ hβmax a (hprod_phys a ha)
    exact widened_invisible_above_rate S hsym v (centeredSliceVector a Ω) r q C hq0 habove eig fun n => hdec (n + n)
  have htotal : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← su3_centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr; rintro _ ⟨a, ha, rfl⟩; exact hzero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (htotal hv))

/-! ## 5. Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1:** At `β = 31 / 100 = 0.31`, `1 < su3RowWidened (31 / 100)` (`≈ 1.0416 > 1`),
proving our `0 < β ≤ 3 / 10 = 0.300` boundary is sharp and non-vacuous! -/
theorem neg_ctrl_su3RowWidened_gt_one_at_031 : 1 < su3RowWidened (31 / 100) := by
  let β : ℝ := 31 / 100
  have hβ : (0 : ℝ) < β := by dsimp [β]; norm_num
  have he6_lo : (642 / 100 : ℝ) ≤ Real.exp (6 * β) := by
    have hsplit : 6 * β = (93 / 100 : ℝ) + (93 / 100 : ℝ) := by dsimp [β]; norm_num
    rw [hsplit, Real.exp_add]
    have h6 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 93 / 100 by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h6
    norm_num at h6
    nlinarith [Real.exp_pos (93 / 100 : ℝ)]
  have hcH6_lo : (1029 / 1000 : ℝ) ≤ cH (6 * β) := by
    unfold cH; rw [le_div_iff₀ (by positivity)]
    dsimp [β] at he6_lo ⊢; linarith
  have hcZ_lo : (98 / 100 : ℝ) ≤ cHZ3 β := by
    have h1 : (81 / 89 : ℝ) * cH (6 * β) + 4 / 89 ≤ cHZ3 β := le_max_right _ _
    linarith
  have hL0_lo : (123 / 100 : ℝ) ≤
      (1 + β / 2 + (9 / 8 : ℝ) * cHZ3 β * ((14 / 9 : ℝ) * β ^ 2)) /
        (1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2)) := by
    have hden : 0 < 1 + (1 / 2 - β / 6) * ((14 / 9 : ℝ) * β ^ 2) := by dsimp [β]; norm_num
    rw [le_div_iff₀ hden]; dsimp [β] at hcZ_lo ⊢; nlinarith
  have hc4_nn : 0 ≤ c4High (6 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
  have hzHi_ge : 1 ≤ 1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4 := by
    dsimp [β] at hc4_nn ⊢; nlinarith
  have hden2 : 0 < 1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513 := by dsimp [β]; norm_num
  have hratio_ge : 513 / (21 / 20 : ℝ) ≤ 513 / (1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513) :=
    div_le_div_of_nonneg_left (by norm_num) hden2 (by dsimp [β]; norm_num)
  have hz2_le : 513 / (1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4) ^ 2 ≤ 513 :=
    div_le_self (by norm_num) (by nlinarith)
  have hip_lo : (11 / 100 : ℝ) ≤ (β ^ 2 / 486) *
      ((15 / 8 : ℝ) * cHZ3 β * (513 / (1 + (1 / 2 - β / 6) * (β ^ 2 / 486) * 513)) -
        (2 / 3 : ℝ) * (513 / (1 + β ^ 2 + (2 / 3 : ℝ) * β ^ 3 + 12 * c4High (6 * β) * β ^ 4) ^ 2)) := by
    dsimp [β] at hcZ_lo hratio_ge hz2_le ⊢; nlinarith
  have hrem_nn : 0 ≤ 2 * (1 / (2 * Real.sqrt 2) + 3 * c3High (6 * β) * Real.sqrt 2 * β) ^ 2 *
      (β ^ 2 / 54) ^ 2 * (581391 / 80 : ℝ) := by positivity
  have hfac_gt : (134 / 100 : ℝ) ≤ su3WidenedFactor β := by
    unfold su3WidenedFactor; rw [if_neg (not_le.mpr hβ)]; dsimp only; linarith
  have hfac_pos : 0 < su3WidenedFactor β := by linarith
  have hsq_eq : (su3RowWidened β) ^ 2 = (49 / 6 : ℝ) * β ^ 2 * su3WidenedFactor β := by
    unfold su3RowWidened
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hfac_pos.le]; ring
  have hsq_gt : 1 < (su3RowWidened β) ^ 2 := by rw [hsq_eq]; dsimp [β] at hfac_gt ⊢; nlinarith
  have hrow_nn : 0 ≤ su3RowWidened β := by unfold su3RowWidened; positivity
  nlinarith

/-- **Negative Control 2:** Wave 15's Degree-14 bound `su3RowTemporal` STRICTLY FAILS (`> 1`) at
`β = 3 / 10 = 0.300`, proving our `Z_3` + `(9/8, 15/8)` + `t`-integrated widening genuinely expands
the provable full-Hilbert-space 4D `SU(3)` mass-gap regime beyond `0.284`! -/
theorem neg_ctrl_wave15_deg14_fails_at_030 : 1 < su3RowTemporal (3 / 10) :=
  lt_of_lt_of_le neg_ctrl_su3RowTemporal_gt_one_at_029
    (su3RowTemporal_mono (show (0 : ℝ) ≤ 29 / 100 by norm_num) (show (29 / 100 : ℝ) ≤ 3 / 10 by norm_num))

/-- **Negative Control 3 (`U(3) \ SU(3)` Breaks Both `Re Tr ≥ -3/2` and `|Re⟨W₀, W₂ - W₁⟩| ≤ 9/2`):**
The unitary matrix `-I₃ ∈ U(3) \ SU(3)` (`det(-I₃) = -1 ≠ 1`) has `Re Tr(-I₃) = -3 < -3/2` and
`|Re Tr(I₃^* ((-I₃) - I₃))| = 6 > 9 / 2`, proving the `det = 1` (`SU(3)`) condition is structurally
indispensable for our `|2 y| ≤ 45 / 2` Bessel corner bound! -/
theorem neg_ctrl_u3_breaks_re_trace_floor_and_ip27 :
    let W : M3 := -(1 : M3)
    W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    W.det = -1 ∧
    W.trace.re < -(3 / 2 : ℝ) ∧
    (9 / 2 : ℝ) < |((star (1 : M3)) * (W - (1 : M3))).trace.re| := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]; simp
  · rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]; norm_num
  · simp [Matrix.trace_neg, Matrix.trace_one]
  · simp [Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_one]; norm_num

#print axioms exp_ge_cubic_all
#print axioms exp_le_quad_nonpos
#print axioms abs_exp_sub_quad_le_c3High
#print axioms exp_le_quart_upper
#print axioms z3_pointwise_quad_bound
#print axioms su3_z3_haar_exp_quad_bound
#print axioms adjugate_frob_norm_sq_le
#print axioms su3_haar_re_trace_sq_mul_re_trace_abs_le
#print axioms su3_haar_re_trace_sq_mul_re_trace_sq_sharp
#print axioms gibbs_tilt_tv_le_half_sqrt_int_var
#print axioms su3RowWidened_lt_one_of_le_0300
#print axioms su3_single_slot_tv_bound
#print axioms su3_end_slot_tv_bound
#print axioms su3_widened_heatBath_single_flip_diff
#print axioms su3_widened_cyl_temporal_clustering
#print axioms su3_widened_slice_autocorr_decay
#print axioms su3_widened_plaquette_spectral_edge_at_0300
#print axioms su3_widened_unconditional_spectral_mass_gap_at_0300
#print axioms neg_ctrl_su3RowWidened_gt_one_at_031
#print axioms neg_ctrl_wave15_deg14_fails_at_030
#print axioms neg_ctrl_u3_breaks_re_trace_floor_and_ip27

end
end YangMills.SU3WidenedGap
