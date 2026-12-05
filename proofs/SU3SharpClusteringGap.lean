-- SPDX-License-Identifier: Apache-2.0
import SU3LoopDensityAndGap
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Sharp 4D `SU(3)` Cubic + Quartic Weingarten Clustering and Widened Unconditional Mass Gap (`β ≤ 0.235`)

Widens the completely unconditional, volume-uniform, full-Hilbert-space 4D `SU(3)` Wilson
lattice Yang–Mills spectral mass gap from Wave 2 (`β ≤ 33 / 200 = 0.165`) all the way to
`β ≤ 47 / 200 = 0.235` (`+42.4%`, strictly surpassing the Paper #341 polymer radius `0.233`),
directly on unfixed periodic 4D boxes `L³ × N` (`L ≥ 2`) over `PublicWilson.wilsonLaw su3GaugeGroup`:

1. **Exact 2nd-order exponential Taylor bounds** on `[-3β, 6β]` (`exp_le_quad_upper`, `exp_ge_quad_lower`).
2. **Exact cubic `SU(3)` Weingarten identity** (`su3_haar_entry_triple`, `su3_haar_re_trace_sq_mul_re_trace`)
   + **3×3 `SU(3)` diagonal PSD sum-of-squares theorem** (`su3_diag_psd_quad`) yielding the sharp
   one-sided cofactor bound `Re Tr(adj(U - I) W₀) ≤ (1/2) ‖U - I‖_F²` (`su3_adjugate_sub_one_trace_le`).
3. **Exact quartic `(2,2)` `SU(3)` Weingarten identity** (`su3_haar_entry_two_two`)
   + 4-line Hermitian decomposition proving `∫ (Re Tr(v A))² (Re Tr(v B))² dμ ≤ (1/12) ‖A‖_F² ‖B‖_F²`.
4. **Sharp single-flip `SU(3)` heat-bath TV contraction** via Minkowski decomposition over the
   6 incident plaquettes (`su3_sharp_heatBath_single_flip_diff`), yielding the closed-form
   Dobrushin row sum `su3RowSharp β < 1` for all `0 ≤ β ≤ 47 / 200 = 0.235` and the widened
   unconditional full-Hilbert-space 4D `SU(3)` spectral mass gap `su3_sharp_unconditional_spectral_mass_gap_at_0235`.
5. **Broken-model negative controls:**
   - `neg_ctrl_u3_violates_su3_cubic_cofactor_bound`: dropping `det = 1` (`W₀ ∈ U(3) \ SU(3)`) breaks the `1/2` cofactor bound (`9 > 9/2`).
   - `neg_ctrl_su3RowSharp_gt_one_at_024`: `su3RowSharp (6/25) > 1` (sharp Dobrushin threshold boundary).
-/

set_option autoImplicit false

namespace YangMills.SU3SharpGap

open MeasureTheory Matrix Filter Topology
open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Clustering
open YangMills.SU3Gap
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace RealInnerProductSpace

noncomputable section

/-! ## 1. Elementary Second-Order Exponential Bounds on `[-3β, 6β]` -/

def cHigh (β : ℝ) : ℝ := (Real.exp (6 * β) - 1 - 6 * β) / (36 * β ^ 2)

def cLow (β : ℝ) : ℝ := (Real.exp (-3 * β) - 1 + 3 * β) / (9 * β ^ 2)

private lemma exp_gt_quad_of_pos {b : ℝ} (hb : 0 < b) :
    1 + b + b ^ 2 / 2 < Real.exp b := by
  have h := Real.sum_le_exp_of_nonneg hb.le 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h3 : 0 < b ^ 3 / 6 := by positivity
  linarith

private lemma exp_upper_coeff_bounds {b : ℝ} (hb : 0 < b) :
    let c := (Real.exp b - 1 - b) / b ^ 2
    1 / 2 < c ∧ 2 * c < Real.exp b := by
  intro c
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have h1 : 1 / 2 < c := by
    rw [div_lt_div_iff₀ (by norm_num) hb2]
    linarith [exp_gt_quad_of_pos hb]
  have h2 : 2 * c < Real.exp b := by
    let k : ℝ → ℝ := fun t => t ^ 2 * Real.exp t - 2 * (Real.exp t - 1 - t)
    let k' : ℝ → ℝ := fun t => (t ^ 2 + 2 * t - 2) * Real.exp t + 2
    have hdk : ∀ t, HasDerivAt k (k' t) t := by
      intro t
      have h1 := ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_exp t)).sub
        ((((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t)).const_mul 2)
      exact h1.congr_deriv (by dsimp [k']; ring)
    have hdk' : ∀ t, HasDerivAt k' ((t ^ 2 + 4 * t) * Real.exp t) t := by
      intro t
      have h1 := ((((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul 2)).sub
        (hasDerivAt_const t (2 : ℝ))).mul (Real.hasDerivAt_exp t)).add (hasDerivAt_const t (2 : ℝ))
      exact h1.congr_deriv (by simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)
    have hk'_mono : StrictMonoOn k' (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (hdk' t).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdk' t).deriv]
      positivity
    have hk_mono : StrictMonoOn k (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (hdk t).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdk t).deriv]
      have hk0 : k' 0 = 0 := by dsimp [k']; simp
      rw [← hk0]
      exact hk'_mono Set.self_mem_Ici (le_of_lt ht) ht
    have hkpos : 0 < k b := by
      have hk0 : k 0 = 0 := by dsimp [k]; simp
      rw [← hk0]
      exact hk_mono Set.self_mem_Ici hb.le hb
    rw [mul_div_assoc', div_lt_iff₀ hb2]
    dsimp [k] at hkpos
    linarith
  exact ⟨h1, h2⟩

/-- For all `b > 0` and `x ≤ b`: `exp x ≤ 1 + x + ((exp b - 1 - b) / b²) * x²`. -/
theorem exp_le_quad_upper {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ≤ b) :
    Real.exp x ≤ 1 + x + ((Real.exp b - 1 - b) / b ^ 2) * x ^ 2 := by
  set c : ℝ := (Real.exp b - 1 - b) / b ^ 2
  have ⟨hc_gt, hc_lt⟩ := exp_upper_coeff_bounds hb
  have h2c_pos : 0 < 2 * c := by linarith
  set x0 : ℝ := Real.log (2 * c)
  have hx0_pos : 0 < x0 := Real.log_pos (by linarith)
  have hx0_lt_b : x0 < b := by
    rw [← Real.exp_lt_exp, Real.exp_log h2c_pos]
    exact hc_lt
  let g : ℝ → ℝ := fun t => 1 + t + c * t ^ 2 - Real.exp t
  let g' : ℝ → ℝ := fun t => 1 + 2 * c * t - Real.exp t
  have hdg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).const_mul c)).sub (Real.hasDerivAt_exp t)
    exact h.congr_deriv (by dsimp [g']; ring)
  have hdg' : ∀ t, HasDerivAt g' (2 * c - Real.exp t) t := by
    intro t
    have h := ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * c))).sub
      (Real.hasDerivAt_exp t)
    exact h.congr_deriv (by ring)
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hg'0 : g' 0 = 0 := by dsimp [g']; simp
  have hgb : g b = 0 := by
    dsimp [g, c]
    have hb2 : b ^ 2 ≠ 0 := (sq_pos_of_pos hb).ne'
    field_simp [hb2]; ring
  have hg'_mono : MonotoneOn g' (Set.Iic x0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic x0)
      (fun t _ => (hdg' t).continuousAt.continuousWithinAt)
      (fun t _ => (hdg' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Iic, Set.mem_Iio] at ht
    rw [(hdg' t).deriv]
    have hle : Real.exp t ≤ 2 * c := by
      rw [← Real.exp_log h2c_pos]
      exact Real.exp_le_exp.mpr ht.le
    linarith
  have hg'_anti : AntitoneOn g' (Set.Ici x0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x0)
      (fun t _ => (hdg' t).continuousAt.continuousWithinAt)
      (fun t _ => (hdg' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hdg' t).deriv]
    have hge : 2 * c ≤ Real.exp t := by
      rw [← Real.exp_log h2c_pos]
      exact Real.exp_le_exp.mpr ht.le
    linarith
  have hg_nonneg_le_x0 : ∀ t ≤ x0, 0 ≤ g t := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · have hanti : AntitoneOn g (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun u _ => (hdg u).continuousAt.continuousWithinAt)
          (fun u _ => (hdg u).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [interior_Iic, Set.mem_Iio] at hu
        rw [(hdg u).deriv, ← hg'0]
        exact hg'_mono (hu.le.trans hx0_pos.le) hx0_pos.le hu.le
      rw [← hg0]
      exact hanti ht0 Set.self_mem_Iic ht0
    · push Not at ht0
      have hmono : MonotoneOn g (Set.Icc 0 x0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x0)
          (fun u _ => (hdg u).continuousAt.continuousWithinAt)
          (fun u _ => (hdg u).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [interior_Icc, Set.mem_Ioo] at hu
        rw [(hdg u).deriv, ← hg'0]
        exact hg'_mono hx0_pos.le hu.2.le hu.1.le
      rw [← hg0]
      exact hmono ⟨le_rfl, hx0_pos.le⟩ ⟨ht0.le, ht⟩ ht0.le
  suffices hgx : 0 ≤ g x by dsimp [g] at hgx; linarith
  by_cases hxx0 : x ≤ x0
  · exact hg_nonneg_le_x0 x hxx0
  · push Not at hxx0
    have hcont : ContinuousOn g (Set.Icc x0 b) := fun t _ => (hdg t).continuousAt.continuousWithinAt
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hx0_lt_b.le) hcont
    have hgm_le : g m ≤ g x := hm_min ⟨hxx0.le, hx⟩
    suffices h0 : 0 ≤ g m from h0.trans hgm_le
    by_cases hml : m = x0
    · rw [hml]; exact hg_nonneg_le_x0 x0 le_rfl
    · by_cases hmr : m = b
      · rw [hmr, hgb]
      · have hmo : m ∈ Set.Ioo x0 b := ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hml), lt_of_le_of_ne hm_mem.2 hmr⟩
        have hloc : IsLocalMin g m := hm_min.isLocalMin (Icc_mem_nhds hmo.1 hmo.2)
        have hgm' : g' m = 0 := by rw [← (hdg m).deriv]; exact hloc.deriv_eq_zero
        have hanti : AntitoneOn g (Set.Icc m b) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc m b)
            (fun u _ => (hdg u).continuousAt.continuousWithinAt)
            (fun u _ => (hdg u).differentiableAt.differentiableWithinAt) ?_
          intro u hu
          rw [interior_Icc, Set.mem_Ioo] at hu
          rw [(hdg u).deriv, ← hgm']
          exact hg'_anti hmo.1.le (hmo.1.le.trans hu.1.le) hu.1.le
        have hle : g b ≤ g m := hanti ⟨le_rfl, hmo.2.le⟩ ⟨hmo.2.le, le_rfl⟩ hmo.2.le
        linarith [hgb]

private lemma exp_lower_coeff_bounds {a : ℝ} (ha : 0 < a) :
    let c := (Real.exp (-a) - 1 + a) / a ^ 2
    Real.exp (-a) < 2 * c ∧ c < 1 / 2 := by
  intro c
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have h1 : Real.exp (-a) < 2 * c := by
    let q : ℝ → ℝ := fun t => 2 * (1 + (t - 1) * Real.exp t) - t ^ 2
    have hdq : ∀ t, HasDerivAt q (2 * t * (Real.exp t - 1)) t := by
      intro t
      have h := (((hasDerivAt_const t (1 : ℝ)).add
        (((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).mul (Real.hasDerivAt_exp t))).const_mul 2).sub
        (hasDerivAt_pow 2 t)
      exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    have hq_mono : StrictMonoOn q (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (hdq t).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdq t).deriv]
      have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      nlinarith
    have hqpos : 0 < q a := by
      have hq0 : q 0 = 0 := by dsimp [q]; simp
      rw [← hq0]
      exact hq_mono Set.self_mem_Ici ha.le ha
    have hmul : 0 < Real.exp (-a) * q a := mul_pos (Real.exp_pos _) hqpos
    have hexp_mul : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have hrew : Real.exp (-a) * q a = 2 * (Real.exp (-a) - 1 + a) - a ^ 2 * Real.exp (-a) := by
      dsimp [q]
      calc Real.exp (-a) * (2 * (1 + (a - 1) * Real.exp a) - a ^ 2)
          = 2 * Real.exp (-a) + 2 * (a - 1) * (Real.exp (-a) * Real.exp a) - a ^ 2 * Real.exp (-a) := by ring
        _ = 2 * Real.exp (-a) + 2 * (a - 1) * 1 - a ^ 2 * Real.exp (-a) := by rw [hexp_mul]
        _ = 2 * (Real.exp (-a) - 1 + a) - a ^ 2 * Real.exp (-a) := by ring
    rw [hrew] at hmul
    dsimp [c]
    rw [mul_div_assoc', lt_div_iff₀ ha2]
    linarith
  have h2 : c < 1 / 2 := by
    let m : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
    have hdm : ∀ t, HasDerivAt m (-1 + t + Real.exp (-t)) t := by
      intro t
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
      exact h.congr_deriv (by ring)
    have hm_mono : StrictMonoOn m (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (hdm t).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdm t).deriv]
      have := Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
      linarith
    have hmpos : 0 < m a := by
      have hm0 : m 0 = 0 := by dsimp [m]; simp
      rw [← hm0]
      exact hm_mono Set.self_mem_Ici ha.le ha
    dsimp [c, m] at *
    rw [div_lt_div_iff₀ ha2 (by norm_num)]
    linarith
  exact ⟨h1, h2⟩

/-- For all `a > 0` and `x ≥ -a`: `1 + x + ((exp(-a) - 1 + a) / a²) * x² ≤ exp x`. -/
theorem exp_ge_quad_lower {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : -a ≤ x) :
    1 + x + ((Real.exp (-a) - 1 + a) / a ^ 2) * x ^ 2 ≤ Real.exp x := by
  set c : ℝ := (Real.exp (-a) - 1 + a) / a ^ 2
  have ⟨hc_gt, hc_lt⟩ := exp_lower_coeff_bounds ha
  have h2c_pos : 0 < 2 * c := lt_trans (Real.exp_pos _) hc_gt
  set x1 : ℝ := Real.log (2 * c)
  have hx1_neg : x1 < 0 := Real.log_neg h2c_pos (by linarith)
  have hneg_a_lt_x1 : -a < x1 := by
    rw [← Real.exp_lt_exp, Real.exp_log h2c_pos]
    exact hc_gt
  let h : ℝ → ℝ := fun t => Real.exp t - (1 + t + c * t ^ 2)
  let h' : ℝ → ℝ := fun t => Real.exp t - (1 + 2 * c * t)
  have hdh : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have h1 := (Real.hasDerivAt_exp t).sub
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).const_mul c))
    exact h1.congr_deriv (by dsimp [h']; ring)
  have hdh' : ∀ t, HasDerivAt h' (Real.exp t - 2 * c) t := by
    intro t
    have h1 := (Real.hasDerivAt_exp t).sub
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * c)))
    exact h1.congr_deriv (by ring)
  have hh0 : h 0 = 0 := by dsimp [h]; simp
  have hh'0 : h' 0 = 0 := by dsimp [h']; simp
  have hha : h (-a) = 0 := by
    dsimp [h, c]
    have ha2 : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
    field_simp [ha2]; ring
  have hh'_mono : MonotoneOn h' (Set.Ici x1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x1)
      (fun t _ => (hdh' t).continuousAt.continuousWithinAt)
      (fun t _ => (hdh' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hdh' t).deriv]
    have hge : 2 * c ≤ Real.exp t := by
      rw [← Real.exp_log h2c_pos]; exact Real.exp_le_exp.mpr ht.le
    linarith
  have hh'_anti : AntitoneOn h' (Set.Iic x1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic x1)
      (fun t _ => (hdh' t).continuousAt.continuousWithinAt)
      (fun t _ => (hdh' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Iic, Set.mem_Iio] at ht
    rw [(hdh' t).deriv]
    have hle : Real.exp t ≤ 2 * c := by
      rw [← Real.exp_log h2c_pos]; exact Real.exp_le_exp.mpr ht.le
    linarith
  have hh_nonneg_ge_x1 : ∀ t, x1 ≤ t → 0 ≤ h t := by
    intro t ht
    by_cases ht0 : 0 ≤ t
    · have hmono : MonotoneOn h (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hdh u).continuousAt.continuousWithinAt)
          (fun u _ => (hdh u).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [interior_Ici, Set.mem_Ioi] at hu
        rw [(hdh u).deriv, ← hh'0]
        exact hh'_mono hx1_neg.le (hx1_neg.le.trans hu.le) hu.le
      rw [← hh0]
      exact hmono Set.self_mem_Ici ht0 ht0
    · push Not at ht0
      have hanti : AntitoneOn h (Set.Icc x1 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x1 0)
          (fun u _ => (hdh u).continuousAt.continuousWithinAt)
          (fun u _ => (hdh u).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [interior_Icc, Set.mem_Ioo] at hu
        rw [(hdh u).deriv, ← hh'0]
        exact hh'_mono hu.1.le hx1_neg.le hu.2.le
      rw [← hh0]
      exact hanti ⟨ht, ht0.le⟩ ⟨hx1_neg.le, le_rfl⟩ ht0.le
  suffices hhx : 0 ≤ h x by dsimp [h] at hhx; linarith
  by_cases hxx1 : x1 ≤ x
  · exact hh_nonneg_ge_x1 x hxx1
  · push Not at hxx1
    have hcont : ContinuousOn h (Set.Icc (-a) x1) := fun t _ => (hdh t).continuousAt.continuousWithinAt
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hneg_a_lt_x1.le) hcont
    have hhm_le : h m ≤ h x := hm_min ⟨hx, hxx1.le⟩
    suffices h0 : 0 ≤ h m from h0.trans hhm_le
    by_cases hml : m = -a
    · rw [hml, hha]
    · by_cases hmr : m = x1
      · rw [hmr]; exact hh_nonneg_ge_x1 x1 le_rfl
      · have hmo : m ∈ Set.Ioo (-a) x1 := ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hml), lt_of_le_of_ne hm_mem.2 hmr⟩
        have hloc : IsLocalMin h m := hm_min.isLocalMin (Icc_mem_nhds hmo.1 hmo.2)
        have hhm' : h' m = 0 := by rw [← (hdh m).deriv]; exact hloc.deriv_eq_zero
        have hmono : MonotoneOn h (Set.Icc (-a) m) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc (-a) m)
            (fun u _ => (hdh u).continuousAt.continuousWithinAt)
            (fun u _ => (hdh u).differentiableAt.differentiableWithinAt) ?_
          intro u hu
          rw [interior_Icc, Set.mem_Ioo] at hu
          rw [(hdh u).deriv, ← hhm']
          exact hh'_anti (hu.2.le.trans hmo.2.le) hmo.2.le hu.2.le
        have hle : h (-a) ≤ h m := hmono ⟨le_rfl, hmo.1.le⟩ ⟨hmo.1.le, le_rfl⟩ hmo.1.le
        linarith [hha]

/-! ## 2. Exact Cubic `SU(3)` Weingarten Identity & Sharp One-Sided Cofactor Bound -/

private lemma su3_haar_integral_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G3 → E) (hf : Continuous f) (g : G3) :
    (∫ v, f (v * g) ∂su3Haar) = ∫ v, f v ∂su3Haar := by
  have mp : MeasurePreserving (fun v : G3 => v * g) su3Haar su3Haar :=
    ⟨(continuous_mul_const g).measurable, PhaseFour.gaugeImage_haar_map_mul_right su3Haar g⟩
  have h := integral_map mp.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := su3Haar.map (fun v => v * g)))
  rw [mp.map_eq] at h
  exact h.symm

private lemma entry_cont (a b : Fin 3) : Continuous (fun v : G3 => su3Mat v a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp su3Mat_continuous)

/-- Diagonal `SU(3)` phase matrix `diag(z₁, z₂, conj(z₁ * z₂))` for unit-circle `z₁, z₂`. -/
def diagPhaseG (z₁ z₂ : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) : G3 :=
  let d : Fin 3 → ℂ := ![z₁, z₂, conj (z₁ * z₂)]
  have hc1 : z₁ * conj z₁ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
  have hc2 : z₂ * conj z₂ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; norm_num
  have hc3 : conj (z₁ * z₂) * (z₁ * z₂) = 1 := by
    rw [map_mul]; calc conj z₁ * conj z₂ * (z₁ * z₂) = (z₁ * conj z₁) * (z₂ * conj z₂) := by ring
      _ = 1 := by rw [hc1, hc2, mul_one]
  mkG3 (Matrix.diagonal d) (by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, d]
      fin_cases i
      · simp [hc1]
      · simp [hc2]
      · simpa [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.star_def,
          mul_comm] using hc3
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [Ne.symm hij]
      · simp [Ne.symm hki]) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    dsimp [d]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hc3)

private lemma diagPhase_mul_entry (z₁ z₂ : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1)
    (a b : Fin 3) (v : G3) :
    su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) a b = (![z₁, z₂, conj (z₁ * z₂)] a) * su3Mat v a b := by
  change (Matrix.diagonal ![z₁, z₂, conj (z₁ * z₂)] * su3Mat v) a b = _
  rw [Matrix.diagonal_mul]

private lemma mul_diagPhase_entry (z₁ z₂ : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1)
    (a b : Fin 3) (v : G3) :
    su3Mat (v * diagPhaseG z₁ z₂ h1 h2) a b = su3Mat v a b * (![z₁, z₂, conj (z₁ * z₂)] b) := by
  change (su3Mat v * Matrix.diagonal ![z₁, z₂, conj (z₁ * z₂)]) a b = _
  rw [Matrix.mul_diagonal]

/-- Signed swap matrix `S₀₁ ∈ SU(3)` exchanging indices 0 and 1 with determinant `+1`. -/
def swapSignG : G3 :=
  let P : M3 := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  mkG3 P (by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.star_apply]) (by
    simp [P, Matrix.det_fin_three])

private lemma swapSignG_mul_entry (a b : Fin 3) (v : G3) :
    su3Mat (swapSignG * v) a b =
      if a = 0 then -su3Mat v 1 b else if a = 1 then su3Mat v 0 b else su3Mat v 2 b := by
  change (!![(0 : ℂ), -1, 0; 1, 0, 0; 0, 0, 1] * su3Mat v) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> simp

private lemma mul_swapSignG_inv_entry (a b : Fin 3) (v : G3) :
    su3Mat (v * swapSignG⁻¹) a b =
      if b = 0 then -su3Mat v a 1 else if b = 1 then su3Mat v a 0 else su3Mat v a 2 := by
  change (su3Mat v * star !![(0 : ℂ), -1, 0; 1, 0, 0; 0, 0, 1]) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases b <;> simp [Matrix.star_apply]

private lemma cycG_mul_entry' (a b : Fin 3) (v : G3) :
    su3Mat (cycG * v) a b = su3Mat v (a + 1) b := by
  change (!![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0] * su3Mat v) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> simp

private lemma mul_cycG_inv_entry' (a b : Fin 3) (v : G3) :
    su3Mat (v * cycG⁻¹) a b = su3Mat v a (b + 1) := by
  change (su3Mat v * star !![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0]) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases b <;> simp [Matrix.star_apply]

private lemma omegaG_mul_entry' (a b : Fin 3) (v : G3) :
    su3Mat (omegaG * v) a b = omega * su3Mat v a b := by
  change ((omega • (1 : M3)) * su3Mat v) a b = _
  simp

private lemma omega_ne_one : omega ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [omega] at him

/-- 3D Levi-Civita symbol `ε_{abc} ∈ {-1, 0, 1}`. -/
def levi3 (a b c : Fin 3) : ℂ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
  else 0

/-- Every `(2, 1)` monomial `v_{a₁ b₁} v_{a₂ b₂} conj(v_{a₃ b₃})` integrates to `0` on `SU(3)`. -/
theorem su3_haar_entry_two_conj_one_zero (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3) :
    (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * conj (su3Mat v a₃ b₃) ∂su3Haar) = 0 := by
  have h := integral_mul_left_eq_self (μ := su3Haar)
    (fun v : G3 => su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * conj (su3Mat v a₃ b₃)) omegaG
  have hsimp : (fun v : G3 => su3Mat (omegaG * v) a₁ b₁ * su3Mat (omegaG * v) a₂ b₂ *
      conj (su3Mat (omegaG * v) a₃ b₃)) =
      (fun v : G3 => omega * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * conj (su3Mat v a₃ b₃))) := by
    funext v
    simp only [omegaG_mul_entry', map_mul]
    calc (omega * su3Mat v a₁ b₁) * (omega * su3Mat v a₂ b₂) * (conj omega * conj (su3Mat v a₃ b₃))
        = (omega * conj omega) * omega * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * conj (su3Mat v a₃ b₃)) := by ring
      _ = omega * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * conj (su3Mat v a₃ b₃)) := by rw [omega_mul_conj, one_mul]
  rw [hsimp, integral_const_mul] at h
  have hfac : (omega - 1) * (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * conj (su3Mat v a₃ b₃) ∂su3Haar) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma cont_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G3 → E} (hf : Continuous f) : Integrable f su3Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma phase_kill_triple (a b c : Fin 3) (h0 : levi3 a b c = 0) :
    (![Complex.I, -Complex.I, 1] a * ![Complex.I, -Complex.I, 1] b * ![Complex.I, -Complex.I, 1] c ≠ 1) ∨
    (![(1 : ℂ), Complex.I, -Complex.I] a * ![(1 : ℂ), Complex.I, -Complex.I] b * ![(1 : ℂ), Complex.I, -Complex.I] c ≠ 1) := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl
  all_goals
    first
    | (simp [levi3] at h0; done)
    | (left; intro h; simp [Complex.ext_iff] at h <;> (norm_num at h <;> fail))
    | (right; intro h; simp [Complex.ext_iff] at h <;> (norm_num at h <;> fail))

private def su3I3 (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) : ℂ :=
  ∫ v : G3, su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃ ∂su3Haar

/-- **Exact Cubic `SU(3)` Weingarten Identity:**
`∫_{SU(3)} v_{a₁ b₁} v_{a₂ b₂} v_{a₃ b₃} dμ = (1 / 6) * ε_{a₁ a₂ a₃} * ε_{b₁ b₂ b₃}`. -/
theorem su3_haar_entry_triple (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3) :
    (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ ∂su3Haar) =
      (1 / 6 : ℂ) * levi3 a₁ a₂ a₃ * levi3 b₁ b₂ b₃ := by
  have hcont (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) :
      Continuous (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃) :=
    ((entry_cont p₁ q₁).mul (entry_cont p₂ q₂)).mul (entry_cont p₃ q₃)
  have hnormI : ‖Complex.I‖ = 1 := Complex.norm_I
  have hnormNegI : ‖-Complex.I‖ = 1 := by simp
  have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hleft_phase (z₁ z₂ : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) :
      (![z₁, z₂, conj (z₁ * z₂)] p₁ * ![z₁, z₂, conj (z₁ * z₂)] p₂ * ![z₁, z₂, conj (z₁ * z₂)] p₃ - 1) *
        su3I3 p₁ q₁ p₂ q₂ p₃ q₃ = 0 := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃) (diagPhaseG z₁ z₂ h1 h2)
    have hfn : (fun v : G3 => su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) p₁ q₁ *
        su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) p₂ q₂ * su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) p₃ q₃) =
        (fun v : G3 => (![z₁, z₂, conj (z₁ * z₂)] p₁ * ![z₁, z₂, conj (z₁ * z₂)] p₂ *
          ![z₁, z₂, conj (z₁ * z₂)] p₃) * (su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃)) := by
      funext v; simp only [diagPhase_mul_entry]; ring
    rw [hfn, integral_const_mul] at h
    change _ * su3I3 p₁ q₁ p₂ q₂ p₃ q₃ = su3I3 p₁ q₁ p₂ q₂ p₃ q₃ at h
    linear_combination h
  have hright_phase (z₁ z₂ : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) :
      (![z₁, z₂, conj (z₁ * z₂)] q₁ * ![z₁, z₂, conj (z₁ * z₂)] q₂ * ![z₁, z₂, conj (z₁ * z₂)] q₃ - 1) *
        su3I3 p₁ q₁ p₂ q₂ p₃ q₃ = 0 := by
    have h := su3_haar_integral_mul_right
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃) (hcont p₁ q₁ p₂ q₂ p₃ q₃)
      (diagPhaseG z₁ z₂ h1 h2)
    have hfn : (fun v : G3 => su3Mat (v * diagPhaseG z₁ z₂ h1 h2) p₁ q₁ *
        su3Mat (v * diagPhaseG z₁ z₂ h1 h2) p₂ q₂ * su3Mat (v * diagPhaseG z₁ z₂ h1 h2) p₃ q₃) =
        (fun v : G3 => (![z₁, z₂, conj (z₁ * z₂)] q₁ * ![z₁, z₂, conj (z₁ * z₂)] q₂ *
          ![z₁, z₂, conj (z₁ * z₂)] q₃) * (su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃)) := by
      funext v; simp only [mul_diagPhase_entry]; ring
    rw [hfn, integral_const_mul] at h
    change _ * su3I3 p₁ q₁ p₂ q₂ p₃ q₃ = su3I3 p₁ q₁ p₂ q₂ p₃ q₃ at h
    linear_combination h
  have hkillL (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) (h0 : levi3 p₁ p₂ p₃ = 0) : su3I3 p₁ q₁ p₂ q₂ p₃ q₃ = 0 := by
    rcases phase_kill_triple p₁ p₂ p₃ h0 with hne | hne
    · have h := hleft_phase Complex.I (-Complex.I) hnormI hnormNegI p₁ q₁ p₂ q₂ p₃ q₃
      have hd : conj (Complex.I * -Complex.I) = 1 := by simp
      rw [hd] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    · have h := hleft_phase 1 Complex.I hnorm1 hnormI p₁ q₁ p₂ q₂ p₃ q₃
      have hd : conj ((1 : ℂ) * Complex.I) = -Complex.I := by simp
      rw [hd] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hkillR (q₁ q₂ q₃ : Fin 3) (h0 : levi3 q₁ q₂ q₃ = 0) : su3I3 0 q₁ 1 q₂ 2 q₃ = 0 := by
    rcases phase_kill_triple q₁ q₂ q₃ h0 with hne | hne
    · have h := hright_phase Complex.I (-Complex.I) hnormI hnormNegI 0 q₁ 1 q₂ 2 q₃
      have hd : conj (Complex.I * -Complex.I) = 1 := by simp
      rw [hd] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    · have h := hright_phase 1 Complex.I hnorm1 hnormI 0 q₁ 1 q₂ 2 q₃
      have hd : conj ((1 : ℂ) * Complex.I) = -Complex.I := by simp
      rw [hd] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hcycL (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) :
      su3I3 (p₁ + 1) q₁ (p₂ + 1) q₂ (p₃ + 1) q₃ = su3I3 p₁ q₁ p₂ q₂ p₃ q₃ := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃) cycG
    simpa only [su3I3, cycG_mul_entry'] using h
  have hcycR (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) :
      su3I3 p₁ (q₁ + 1) p₂ (q₂ + 1) p₃ (q₃ + 1) = su3I3 p₁ q₁ p₂ q₂ p₃ q₃ := by
    have h := su3_haar_integral_mul_right
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * su3Mat v p₃ q₃) (hcont p₁ q₁ p₂ q₂ p₃ q₃) cycG⁻¹
    simpa only [su3I3, mul_cycG_inv_entry'] using h
  have hswapL0 (q₁ q₂ q₃ : Fin 3) : su3I3 1 q₁ 0 q₂ 2 q₃ = -(su3I3 0 q₁ 1 q₂ 2 q₃) := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v 0 q₁ * su3Mat v 1 q₂ * su3Mat v 2 q₃) swapSignG
    have hfn : (fun v : G3 => su3Mat (swapSignG * v) 0 q₁ * su3Mat (swapSignG * v) 1 q₂ *
        su3Mat (swapSignG * v) 2 q₃) =
        fun v => -(su3Mat v 1 q₁ * su3Mat v 0 q₂ * su3Mat v 2 q₃) := by
      funext v; simp only [swapSignG_mul_entry, ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
    rw [hfn, integral_neg] at h
    change -(su3I3 1 q₁ 0 q₂ 2 q₃) = su3I3 0 q₁ 1 q₂ 2 q₃ at h
    linear_combination -h
  have hswapR0 : su3I3 0 1 1 0 2 2 = -(su3I3 0 0 1 1 2 2) := by
    have h := su3_haar_integral_mul_right
      (fun v : G3 => su3Mat v 0 0 * su3Mat v 1 1 * su3Mat v 2 2) (hcont 0 0 1 1 2 2) swapSignG⁻¹
    have hfn : (fun v : G3 => su3Mat (v * swapSignG⁻¹) 0 0 * su3Mat (v * swapSignG⁻¹) 1 1 *
        su3Mat (v * swapSignG⁻¹) 2 2) =
        fun v => -(su3Mat v 0 1 * su3Mat v 1 0 * su3Mat v 2 2) := by
      funext v; simp only [mul_swapSignG_inv_entry, ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
    rw [hfn, integral_neg] at h
    change -(su3I3 0 1 1 0 2 2) = su3I3 0 0 1 1 2 2 at h
    linear_combination -h
  have hredL (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 3) :
      su3I3 p₁ q₁ p₂ q₂ p₃ q₃ = levi3 p₁ p₂ p₃ * su3I3 0 q₁ 1 q₂ 2 q₃ := by
    by_cases h0 : levi3 p₁ p₂ p₃ = 0
    · rw [h0, zero_mul]; exact hkillL p₁ q₁ p₂ q₂ p₃ q₃ h0
    · rcases fin3_cases p₁ with rfl | rfl | rfl <;>
      rcases fin3_cases p₂ with rfl | rfl | rfl <;>
      rcases fin3_cases p₃ with rfl | rfl | rfl
      all_goals
        first
        | (exfalso; apply h0; simp [levi3]; done)
        | (simp only [levi3, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_false,
             or_true, ↓reduceIte, one_mul, neg_one_mul]
           first
           | done
           | exact hcycL 0 q₁ 1 q₂ 2 q₃
           | exact (hcycL 1 q₁ 2 q₂ 0 q₃).trans (hcycL 0 q₁ 1 q₂ 2 q₃)
           | exact hswapL0 q₁ q₂ q₃
           | exact (hcycL 1 q₁ 0 q₂ 2 q₃).trans (hswapL0 q₁ q₂ q₃)
           | exact (hcycL 2 q₁ 1 q₂ 0 q₃).trans ((hcycL 1 q₁ 0 q₂ 2 q₃).trans (hswapL0 q₁ q₂ q₃)))
  have hredR (q₁ q₂ q₃ : Fin 3) :
      su3I3 0 q₁ 1 q₂ 2 q₃ = levi3 q₁ q₂ q₃ * su3I3 0 0 1 1 2 2 := by
    by_cases h0 : levi3 q₁ q₂ q₃ = 0
    · rw [h0, zero_mul]; exact hkillR q₁ q₂ q₃ h0
    · rcases fin3_cases q₁ with rfl | rfl | rfl <;>
      rcases fin3_cases q₂ with rfl | rfl | rfl <;>
      rcases fin3_cases q₃ with rfl | rfl | rfl
      all_goals
        first
        | (exfalso; apply h0; simp [levi3]; done)
        | (simp only [levi3, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_false,
             or_true, ↓reduceIte, one_mul, neg_one_mul]
           first
           | done
           | exact hcycR 0 0 1 1 2 2
           | exact (hcycR 0 1 1 2 2 0).trans (hcycR 0 0 1 1 2 2)
           | exact hswapR0
           | exact (hcycR 0 1 1 0 2 2).trans hswapR0
           | exact (hcycR 0 2 1 1 2 0).trans ((hcycR 0 1 1 0 2 2).trans hswapR0))
  have hI0 : su3I3 0 0 1 1 2 2 = 1 / 6 := by
    have hdet1 : (∫ v : G3, (su3Mat v).det ∂su3Haar) = 1 := by
      simp_rw [su3Mat_det]
      simp [integral_const, probReal_univ]
    have hdet_exp (v : G3) : (su3Mat v).det =
        su3Mat v 0 0 * su3Mat v 1 1 * su3Mat v 2 2
        - su3Mat v 0 0 * su3Mat v 1 2 * su3Mat v 2 1
        - su3Mat v 0 1 * su3Mat v 1 0 * su3Mat v 2 2
        + su3Mat v 0 1 * su3Mat v 1 2 * su3Mat v 2 0
        + su3Mat v 0 2 * su3Mat v 1 0 * su3Mat v 2 1
        - su3Mat v 0 2 * su3Mat v 1 1 * su3Mat v 2 0 := by
      rw [Matrix.det_fin_three]
    have hc (q₁ q₂ q₃ : Fin 3) :
        Continuous (fun v : G3 => su3Mat v 0 q₁ * su3Mat v 1 q₂ * su3Mat v 2 q₃) :=
      hcont 0 q₁ 1 q₂ 2 q₃
    simp_rw [hdet_exp] at hdet1
    have hsub1 : Continuous (fun v : G3 => su3Mat v 0 0 * su3Mat v 1 1 * su3Mat v 2 2 -
        su3Mat v 0 0 * su3Mat v 1 2 * su3Mat v 2 1) := (hc 0 1 2).sub (hc 0 2 1)
    have hsub2 : Continuous (fun v : G3 => su3Mat v 0 0 * su3Mat v 1 1 * su3Mat v 2 2 -
        su3Mat v 0 0 * su3Mat v 1 2 * su3Mat v 2 1 - su3Mat v 0 1 * su3Mat v 1 0 * su3Mat v 2 2) :=
      hsub1.sub (hc 1 0 2)
    have hadd1 : Continuous (fun v : G3 => su3Mat v 0 0 * su3Mat v 1 1 * su3Mat v 2 2 -
        su3Mat v 0 0 * su3Mat v 1 2 * su3Mat v 2 1 - su3Mat v 0 1 * su3Mat v 1 0 * su3Mat v 2 2 +
        su3Mat v 0 1 * su3Mat v 1 2 * su3Mat v 2 0) := hsub2.add (hc 1 2 0)
    have hadd2 : Continuous (fun v : G3 => su3Mat v 0 0 * su3Mat v 1 1 * su3Mat v 2 2 -
        su3Mat v 0 0 * su3Mat v 1 2 * su3Mat v 2 1 - su3Mat v 0 1 * su3Mat v 1 0 * su3Mat v 2 2 +
        su3Mat v 0 1 * su3Mat v 1 2 * su3Mat v 2 0 + su3Mat v 0 2 * su3Mat v 1 0 * su3Mat v 2 1) :=
      hadd1.add (hc 2 0 1)
    rw [integral_sub (cont_int hadd2) (cont_int (hc 2 1 0)),
      integral_add (cont_int hadd1) (cont_int (hc 2 0 1)),
      integral_add (cont_int hsub2) (cont_int (hc 1 2 0)),
      integral_sub (cont_int hsub1) (cont_int (hc 1 0 2)),
      integral_sub (cont_int (hc 0 1 2)) (cont_int (hc 0 2 1))] at hdet1
    change su3I3 0 0 1 1 2 2 - su3I3 0 0 1 2 2 1 - su3I3 0 1 1 0 2 2 +
      su3I3 0 1 1 2 2 0 + su3I3 0 2 1 0 2 1 - su3I3 0 2 1 1 2 0 = 1 at hdet1
    rw [hredR 0 2 1, hredR 1 0 2, hredR 1 2 0, hredR 2 0 1, hredR 2 1 0] at hdet1
    simp only [levi3, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_false,
      true_or, or_true, ↓reduceIte] at hdet1
    linear_combination (1 / 6 : ℂ) * hdet1
  change su3I3 a₁ b₁ a₂ b₂ a₃ b₃ = _
  rw [hredL, hredR, hI0]
  ring

private lemma trace_as_prod_sum (M A : M3) :
    (M * A).trace = ∑ p : Fin 3 × Fin 3, M p.1 p.2 * A p.2 p.1 := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma sum_mul_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) :
    (∑ a, f a) * (∑ b, g b) * (∑ c, h c) = ∑ p : α × β × γ, f p.1 * g p.2.1 * h p.2.2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum (s := Finset.univ) (a := f a), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

private lemma sum_mul_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) (k : δ → ℂ) :
    (∑ a, f a) * (∑ b, g b) * (∑ c, h c) * (∑ d, k d) =
      ∑ p : α × β × γ × δ, f p.1 * g p.2.1 * h p.2.2.1 * k p.2.2.2 := by
  rw [sum_mul_three]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

/-- **Exact Cubic Trace Moment on `SU(3)`:**
`∫_{SU(3)} (Re Tr(v A))² (Re Tr(v B)) dμ = (1 / 12) * Re Tr(adj(A) * B)`. -/
theorem su3_haar_re_trace_sq_mul_re_trace (A B : M3) :
    (∫ v : G3, ((su3Mat v * A).trace.re) ^ 2 * (su3Mat v * B).trace.re ∂su3Haar) =
      (1 / 12 : ℝ) * (A.adjugate * B).trace.re := by
  have htrA : Continuous (fun v : G3 => (su3Mat v * A).trace) :=
    (su3Mat_continuous.mul continuous_const).matrix_trace
  have htrB : Continuous (fun v : G3 => (su3Mat v * B).trace) :=
    (su3Mat_continuous.mul continuous_const).matrix_trace
  have halg (z w : ℂ) :
      z.re ^ 2 * w.re =
        ((z * z * w).re + (z * z * conj w).re + 2 * (z * conj z * w).re) / 4 := by
    simp [Complex.mul_re]; ring
  have hzzwb : (∫ v : G3, (su3Mat v * A).trace * (su3Mat v * A).trace *
      conj ((su3Mat v * B).trace) ∂su3Haar) = 0 := by
    have hexp (v : G3) : (su3Mat v * A).trace * (su3Mat v * A).trace * conj ((su3Mat v * B).trace) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 * conj (su3Mat v p.2.2.1 p.2.2.2)) *
            (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * conj (B p.2.2.2 p.2.2.1)) := by
      rw [trace_as_prod_sum, trace_as_prod_sum, map_sum, sum_mul_three]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ => by
      have hc : Continuous (fun v : G3 => (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
          conj (su3Mat v p.2.2.1 p.2.2.2)) * (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * conj (B p.2.2.2 p.2.2.1))) :=
        (((entry_cont _ _).mul (entry_cont _ _)).mul (Complex.continuous_conj.comp (entry_cont _ _))).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_mul_const, su3_haar_entry_two_conj_one_zero, zero_mul]
  have hzzbw : (∫ v : G3, (su3Mat v * A).trace * conj ((su3Mat v * A).trace) *
      (su3Mat v * B).trace ∂su3Haar) = 0 := by
    have hexp (v : G3) : (su3Mat v * A).trace * conj ((su3Mat v * A).trace) * (su3Mat v * B).trace =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.2.1 p.2.2.2 * conj (su3Mat v p.2.1.1 p.2.1.2)) *
            (A p.1.2 p.1.1 * conj (A p.2.1.2 p.2.1.1) * B p.2.2.2 p.2.2.1) := by
      rw [trace_as_prod_sum, trace_as_prod_sum, map_sum, sum_mul_three]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ => by
      have hc : Continuous (fun v : G3 => (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.2.1 p.2.2.2 *
          conj (su3Mat v p.2.1.1 p.2.1.2)) * (A p.1.2 p.1.1 * conj (A p.2.1.2 p.2.1.1) * B p.2.2.2 p.2.2.1)) :=
        (((entry_cont _ _).mul (entry_cont _ _)).mul (Complex.continuous_conj.comp (entry_cont _ _))).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_mul_const, su3_haar_entry_two_conj_one_zero, zero_mul]
  have hsum_levi (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
      (∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, levi3 a₁ a₂ a₃ * f a₁ a₂ a₃) =
        f 0 1 2 + f 1 2 0 + f 2 0 1 - f 0 2 1 - f 2 1 0 - f 1 0 2 := by
    simp only [Fin.sum_univ_three, levi3, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, or_false, false_or, true_or, or_true, ↓reduceIte]
    ring
  have hzzw : (∫ v : G3, (su3Mat v * A).trace * (su3Mat v * A).trace *
      (su3Mat v * B).trace ∂su3Haar) = (1 / 3 : ℂ) * (A.adjugate * B).trace := by
    have hexp (v : G3) : (su3Mat v * A).trace * (su3Mat v * A).trace * (su3Mat v * B).trace =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 * su3Mat v p.2.2.1 p.2.2.2) *
            (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * B p.2.2.2 p.2.2.1) := by
      rw [trace_as_prod_sum, trace_as_prod_sum, sum_mul_three]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ => by
      have hc : Continuous (fun v : G3 => (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
          su3Mat v p.2.2.1 p.2.2.2) * (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * B p.2.2.2 p.2.2.1)) :=
        (((entry_cont _ _).mul (entry_cont _ _)).mul (entry_cont _ _)).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_mul_const, su3_haar_entry_triple]
    have hreord :
        (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (1 / 6 : ℂ) * levi3 p.1.1 p.2.1.1 p.2.2.1 * levi3 p.1.2 p.2.1.2 p.2.2.2 *
            (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * B p.2.2.2 p.2.2.1)) =
        (1 / 6 : ℂ) * ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, levi3 a₁ a₂ a₃ *
          (∑ b₁ : Fin 3, ∑ b₂ : Fin 3, ∑ b₃ : Fin 3, levi3 b₁ b₂ b₃ *
            (A b₁ a₁ * A b₂ a₂ * B b₃ a₃)) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      conv_lhs =>
        arg 2; ext b₁
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₃ _ => by ring
    rw [hreord]
    simp_rw [hsum_levi]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.adjugate_fin_three,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hint1 : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace * (su3Mat v * B).trace) su3Haar :=
    ((htrA.mul htrA).mul htrB).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace * conj ((su3Mat v * B).trace)) su3Haar :=
    ((htrA.mul htrA).mul (Complex.continuous_conj.comp htrB)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint3 : Integrable (fun v : G3 => (su3Mat v * A).trace * conj ((su3Mat v * A).trace) * (su3Mat v * B).trace) su3Haar :=
    ((htrA.mul (Complex.continuous_conj.comp htrA)).mul htrB).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre1 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace * (su3Mat v * B).trace).re ∂su3Haar) =
      (1 / 3 : ℝ) * (A.adjugate * B).trace.re := by
    have h := Complex.reCLM.integral_comp_comm hint1
    simp only [Complex.reCLM_apply] at h
    rw [h, hzzw]
    simp [Complex.mul_re]
  have hre2 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace * conj ((su3Mat v * B).trace)).re ∂su3Haar) = 0 := by
    have h := Complex.reCLM.integral_comp_comm hint2
    simpa [hzzwb] using h
  have hre3 : (∫ v : G3, ((su3Mat v * A).trace * conj ((su3Mat v * A).trace) * (su3Mat v * B).trace).re ∂su3Haar) = 0 := by
    have h := Complex.reCLM.integral_comp_comm hint3
    simpa [hzzbw] using h
  simp_rw [halg]
  rw [integral_div, integral_add, integral_add, integral_const_mul, hre1, hre2, hre3]
  · ring
  · exact (Complex.continuous_re.comp ((htrA.mul htrA).mul htrB)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (Complex.continuous_re.comp ((htrA.mul htrA).mul (Complex.continuous_conj.comp htrB))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((Complex.continuous_re.comp ((htrA.mul htrA).mul htrB)).add
      (Complex.continuous_re.comp ((htrA.mul htrA).mul (Complex.continuous_conj.comp htrB)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul (Complex.continuous_re.comp
      ((htrA.mul (Complex.continuous_conj.comp htrA)).mul htrB))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **Diagonal `SU(3)` Cofactor Inequality:** For every `V ∈ SU(3)`, its three diagonal entries
`z₀ = V₀₀, z₁ = V₁₁, z₂ = V₂₂` satisfy `1 + 2 Re(z₀ z₁ z₂) - |z₀|² - |z₁|² - |z₂|² ≥ 0`. -/
theorem su3_diag_det_nonneg (V : G3) :
    let A := su3Mat V
    0 ≤ 1 + 2 * (A 0 0 * A 1 1 * A 2 2).re - ‖A 0 0‖ ^ 2 - ‖A 1 1‖ ^ 2 - ‖A 2 2‖ ^ 2 := by
  intro A
  have hadj : A.adjugate = star A := by
    have hm : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, su3Mat_det V, one_smul]
    calc A.adjugate = (star A * A) * A.adjugate := by rw [(su3Mat_unitary V).1, Matrix.one_mul]
      _ = star A * (A * A.adjugate) := by rw [Matrix.mul_assoc]
      _ = star A * 1 := by rw [hm]
      _ = star A := Matrix.mul_one _
  have hcof00 : A 1 1 * A 2 2 - A 1 2 * A 2 1 = conj (A 0 0) := by
    have h := congrArg (fun M : M3 => M 0 0) hadj
    simpa [Matrix.adjugate_fin_three, Matrix.star_apply] using h
  have hdiff : A 1 1 * A 2 2 - conj (A 0 0) = A 1 2 * A 2 1 := by linear_combination hcof00
  have hrow1 : ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 + ‖A 1 2‖ ^ 2 = 1 := by
    have h := congrArg (fun M : M3 => (M 1 1).re) (su3Mat_unitary V).2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.add_re] at h
    have ht (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simpa [ht] using h
  have hrow2 : ‖A 2 0‖ ^ 2 + ‖A 2 1‖ ^ 2 + ‖A 2 2‖ ^ 2 = 1 := by
    have h := congrArg (fun M : M3 => (M 2 2).re) (su3Mat_unitary V).2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.add_re] at h
    have ht (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simpa [ht] using h
  have h12 : ‖A 1 2‖ ^ 2 ≤ 1 - ‖A 1 1‖ ^ 2 := by nlinarith [sq_nonneg ‖A 1 0‖]
  have h21 : ‖A 2 1‖ ^ 2 ≤ 1 - ‖A 2 2‖ ^ 2 := by nlinarith [sq_nonneg ‖A 2 0‖]
  have hprod_le : ‖A 1 2 * A 2 1‖ ^ 2 ≤ (1 - ‖A 1 1‖ ^ 2) * (1 - ‖A 2 2‖ ^ 2) := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul h12 h21 (sq_nonneg _) (by nlinarith [sq_nonneg ‖A 1 0‖, sq_nonneg ‖A 1 2‖])
  rw [← hdiff] at hprod_le
  have hexp : ‖A 1 1 * A 2 2 - conj (A 0 0)‖ ^ 2 =
      ‖A 1 1‖ ^ 2 * ‖A 2 2‖ ^ 2 + ‖A 0 0‖ ^ 2 - 2 * (A 0 0 * A 1 1 * A 2 2).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [hexp] at hprod_le
  nlinarith

private lemma su3_diag_norm_sq_le_one (V : G3) (i : Fin 3) : ‖su3Mat V i i‖ ^ 2 ≤ 1 := by
  let A : M3 := su3Mat V
  have h := congrArg (fun M : M3 => (M i i).re) (su3Mat_unitary V).2
  change ((A * star A) i i).re = ((1 : M3) i i).re at h
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq, Complex.one_re, Complex.add_re, Complex.add_re] at h
  have ht (j : Fin 3) : (A i j * (star A) j i).re = ‖A i j‖ ^ 2 := by
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [ht 0, ht 1, ht 2] at h
  change ‖A i i‖ ^ 2 ≤ 1
  rcases fin3_cases i with rfl | rfl | rfl <;>
    nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 0 2‖,
      sq_nonneg ‖A 1 0‖, sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 2‖,
      sq_nonneg ‖A 2 0‖, sq_nonneg ‖A 2 1‖, sq_nonneg ‖A 2 2‖]

/-- **Sum-of-Three-Squares `SU(3)` Diagonal PSD Theorem:**
For every `V ∈ SU(3)` and all real `x, y, z`,
`0 ≤ x² + y² + z² + 2 y z Re(V₀₀) + 2 z x Re(V₁₁) + 2 x y Re(V₂₂)`. -/
theorem su3_diag_psd_quad (V : G3) (x y z : ℝ) :
    0 ≤ x ^ 2 + y ^ 2 + z ^ 2 +
      2 * y * z * (su3Mat V 0 0).re +
      2 * z * x * (su3Mat V 1 1).re +
      2 * x * y * (su3Mat V 2 2).re := by
  let z1 : ℂ := su3Mat V 0 0
  let z2 : ℂ := su3Mat V 1 1
  let z3 : ℂ := su3Mat V 2 2
  have hdet := su3_diag_det_nonneg V
  change 0 ≤ 1 + 2 * (z1 * z2 * z3).re - ‖z1‖ ^ 2 - ‖z2‖ ^ 2 - ‖z3‖ ^ 2 at hdet
  have h3le : ‖z3‖ ^ 2 ≤ 1 := su3_diag_norm_sq_le_one V 2
  have h2le : ‖z2‖ ^ 2 ≤ 1 := su3_diag_norm_sq_le_one V 1
  set Q : ℝ := x ^ 2 + y ^ 2 + z ^ 2 + 2 * y * z * z1.re + 2 * z * x * z2.re + 2 * x * y * z3.re
  change 0 ≤ Q
  by_cases h3lt : ‖z3‖ ^ 2 < 1
  · have hpos : 0 < 1 - ‖z3‖ ^ 2 := sub_pos.mpr h3lt
    have hid : (1 - ‖z3‖ ^ 2) * Q =
        (1 - ‖z3‖ ^ 2) * ‖(x : ℂ) + z3 * (y : ℂ) + conj z2 * (z : ℂ)‖ ^ 2 +
        ‖((1 - ‖z3‖ ^ 2 : ℝ) : ℂ) * (y : ℂ) + (z1 - conj z3 * conj z2) * (z : ℂ)‖ ^ 2 +
        (1 + 2 * (z1 * z2 * z3).re - ‖z1‖ ^ 2 - ‖z2‖ ^ 2 - ‖z3‖ ^ 2) * z ^ 2 := by
      simp only [Q, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hrhs : 0 ≤ (1 - ‖z3‖ ^ 2) * Q := by
      rw [hid]
      positivity
    nlinarith
  · have h3eq : ‖z3‖ ^ 2 = 1 := le_antisymm h3le (not_lt.mp h3lt)
    have heq_z1 : z1 = conj (z2 * z3) := by
      have hnsq : ‖z1 - conj (z2 * z3)‖ ^ 2 =
          ‖z1‖ ^ 2 + ‖z2‖ ^ 2 * ‖z3‖ ^ 2 - 2 * (z1 * z2 * z3).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
        ring
      have hle0 : ‖z1 - conj (z2 * z3)‖ ^ 2 ≤ 0 := by
        rw [hnsq, h3eq, mul_one]
        linarith
      have h0 : ‖z1 - conj (z2 * z3)‖ = 0 := by nlinarith [norm_nonneg (z1 - conj (z2 * z3))]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hid : Q = ‖(x : ℂ) + z3 * (y : ℂ) + conj z2 * (z : ℂ)‖ ^ 2 + (1 - ‖z2‖ ^ 2) * z ^ 2 := by
      have hz1re : z1.re = (z2 * z3).re := by rw [heq_z1, Complex.conj_re]
      simp only [Q, hz1re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] at h3eq ⊢
      nlinarith
    rw [hid]
    have h12 : 0 ≤ 1 - ‖z2‖ ^ 2 := sub_nonneg.mpr h2le
    positivity

/-- Explicit unitary diagonalization of `SU(3)` via cross-product orthonormal extension + 2×2 eigenvector. -/
theorem su3_unitary_diag (U : G3) :
    ∃ (P : G3) (z : Fin 3 → ℂ), (∀ i, ‖z i‖ = 1) ∧ z 0 * z 1 * z 2 = 1 ∧
      su3Mat (P⁻¹ * U * P) = Matrix.diagonal z := by
  let A : M3 := su3Mat U
  have hcard : A.charpoly.roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]; simp
  obtain ⟨z0, hz0_mem⟩ : ∃ z0 : ℂ, z0 ∈ A.charpoly.roots :=
    Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hz0_root : Polynomial.IsRoot A.charpoly z0 := Polynomial.isRoot_of_mem_roots hz0_mem
  have hdet0 : (z0 • (1 : M3) - A).det = 0 := by
    have h := Matrix.eval_charpoly A z0
    rw [Polynomial.IsRoot.def] at hz0_root
    rw [hz0_root] at h
    have hsc : Matrix.scalar (Fin 3) z0 = z0 • (1 : M3) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc] at h; exact h.symm
  obtain ⟨w1, hw1_ne, hw1_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hAw1 : A *ᵥ w1 = z0 • w1 := by
    have hsub : (z0 • (1 : M3)) *ᵥ w1 - A *ᵥ w1 = 0 := by simpa [Matrix.sub_mulVec] using hw1_eq
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  let n1sq : ℝ := ‖w1 0‖ ^ 2 + ‖w1 1‖ ^ 2 + ‖w1 2‖ ^ 2
  have hn1sq_pos : 0 < n1sq := by
    by_contra hle; push Not at hle
    have h0 : ‖w1 0‖ ^ 2 = 0 ∧ ‖w1 1‖ ^ 2 = 0 ∧ ‖w1 2‖ ^ 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ‖w1 0‖, sq_nonneg ‖w1 1‖, sq_nonneg ‖w1 2‖]
    apply hw1_ne; ext i; fin_cases i
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.1)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.2.1)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.2.2)
  let r1 : ℝ := Real.sqrt n1sq
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr hn1sq_pos
  let v1 : Fin 3 → ℂ := fun i => (r1⁻¹ : ℂ) * w1 i
  have hv1_norm : ∑ i : Fin 3, conj (v1 i) * v1 i = 1 := by
    rw [Fin.sum_univ_three]
    have hterm (z : ℂ) : conj ((r1⁻¹ : ℂ) * z) * ((r1⁻¹ : ℂ) * z) = ((r1⁻¹ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_inv₀, Complex.conj_ofReal]
      calc (r1⁻¹ : ℂ) * conj z * ((r1⁻¹ : ℂ) * z) = ((r1⁻¹ : ℂ) ^ 2) * (z * conj z) := by ring
        _ = ((r1⁻¹ : ℂ) ^ 2) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = _ := by push_cast; ring
    simp only [v1, hterm]
    norm_cast
    have hr1sq : r1 ^ 2 = n1sq := Real.sq_sqrt hn1sq_pos.le
    dsimp [n1sq] at hr1sq ⊢
    field_simp [hr1_pos.ne']
    nlinarith [hr1sq]
  have hAv1 : A *ᵥ v1 = z0 • v1 := by
    have hv1_eq : v1 = (r1⁻¹ : ℂ) • w1 := by ext i; rfl
    rw [hv1_eq, Matrix.mulVec_smul, hAw1, smul_comm]
  let s12sq : ℝ := ‖v1 0‖ ^ 2 + ‖v1 1‖ ^ 2
  let u2 : Fin 3 → ℂ :=
    if h : 0 < s12sq then
      let s := Real.sqrt s12sq
      ![-(conj (v1 1)) / (s : ℂ), conj (v1 0) / (s : ℂ), 0]
    else ![1, 0, 0]
  have hu2_norm : ∑ i : Fin 3, conj (u2 i) * u2 i = 1 := by
    rw [Fin.sum_univ_three]
    by_cases h : 0 < s12sq
    · simp only [u2, dif_pos h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_zero, mul_zero, add_zero]
      set s := Real.sqrt s12sq
      have hspos : 0 < s := Real.sqrt_pos.mpr h
      have hssq : s ^ 2 = s12sq := Real.sq_sqrt h.le
      have hc (z : ℂ) : conj (conj z / (s : ℂ)) * (conj z / (s : ℂ)) = ((‖z‖ ^ 2 / s ^ 2 : ℝ) : ℂ) := by
        rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
        calc z / (s : ℂ) * (conj z / (s : ℂ)) = (z * conj z) / ((s : ℂ) ^ 2) := by ring
          _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / ((s : ℂ) ^ 2) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          _ = _ := by push_cast; ring
      have hcneg : conj (-conj (v1 1) / (s : ℂ)) * (-conj (v1 1) / (s : ℂ)) =
          conj (conj (v1 1) / (s : ℂ)) * (conj (v1 1) / (s : ℂ)) := by
        rw [neg_div, map_neg, neg_mul_neg]
      rw [hcneg, hc, hc]
      norm_cast
      dsimp [s12sq] at hssq ⊢
      field_simp [hspos.ne']
      linarith
    · simp [u2, dif_neg h]
  have hv1u2 : ∑ i : Fin 3, conj (v1 i) * u2 i = 0 := by
    rw [Fin.sum_univ_three]
    by_cases h : 0 < s12sq
    · simp only [u2, dif_pos h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      ring
    · have h0 : s12sq ≤ 0 := not_lt.mp h
      have hv0 : v1 0 = 0 := by
        have : ‖v1 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v1 0‖, sq_nonneg ‖v1 1‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      simp [u2, dif_neg h, hv0]
  let u3 : Fin 3 → ℂ :=
    ![conj (v1 1 * u2 2 - v1 2 * u2 1),
      conj (v1 2 * u2 0 - v1 0 * u2 2),
      conj (v1 0 * u2 1 - v1 1 * u2 0)]
  have hv1u3 : ∑ i : Fin 3, conj (v1 i) * u3 i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul]
    ring
  have hu2u3 : ∑ i : Fin 3, conj (u2 i) * u3 i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul]
    ring
  have hu3_norm : ∑ i : Fin 3, conj (u3 i) * u3 i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul, Complex.conj_conj]
    have h1 := hv1_norm; rw [Fin.sum_univ_three] at h1
    have h2 := hu2_norm; rw [Fin.sum_univ_three] at h2
    have h12 := hv1u2; rw [Fin.sum_univ_three] at h12
    have h21 : v1 0 * conj (u2 0) + v1 1 * conj (u2 1) + v1 2 * conj (u2 2) = 0 := by
      have h := congrArg conj h12
      simp only [map_add, map_mul, Complex.conj_conj, map_zero] at h
      exact h
    have hlag :
        (v1 1 * u2 2 - v1 2 * u2 1) * (conj (v1 1) * conj (u2 2) - conj (v1 2) * conj (u2 1)) +
        (v1 2 * u2 0 - v1 0 * u2 2) * (conj (v1 2) * conj (u2 0) - conj (v1 0) * conj (u2 2)) +
        (v1 0 * u2 1 - v1 1 * u2 0) * (conj (v1 0) * conj (u2 1) - conj (v1 1) * conj (u2 0)) =
        (conj (v1 0) * v1 0 + conj (v1 1) * v1 1 + conj (v1 2) * v1 2) *
          (conj (u2 0) * u2 0 + conj (u2 1) * u2 1 + conj (u2 2) * u2 2) -
        (conj (v1 0) * u2 0 + conj (v1 1) * u2 1 + conj (v1 2) * u2 2) *
          (v1 0 * conj (u2 0) + v1 1 * conj (u2 1) + v1 2 * conj (u2 2)) := by ring
    rw [hlag, h1, h2, h12, h21]; ring
  let Q1M : M3 := Matrix.of fun i j => match j with | 0 => v1 i | 1 => u2 i | 2 => u3 i
  have hQ1U : Q1M ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, Q1M, Matrix.of_apply, Matrix.one_apply]
    have hsym (f g : Fin 3 → ℂ) (h : ∑ k : Fin 3, conj (f k) * g k = 0) :
        ∑ k : Fin 3, conj (g k) * f k = 0 := by
      have h' := congrArg conj h
      simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at h'
      simpa [mul_comm] using h'
    fin_cases i <;> fin_cases j
    · simpa [Complex.star_def] using hv1_norm
    · simpa [Complex.star_def] using hv1u2
    · simpa [Complex.star_def] using hv1u3
    · simpa [Complex.star_def] using hsym v1 u2 hv1u2
    · simpa [Complex.star_def] using hu2_norm
    · simpa [Complex.star_def] using hu2u3
    · simpa [Complex.star_def] using hsym v1 u3 hv1u3
    · simpa [Complex.star_def] using hsym u2 u3 hu2u3
    · simpa [Complex.star_def] using hu3_norm
  have hQ1det : Q1M.det = 1 := by
    rw [Matrix.det_fin_three]
    have h3 := hu3_norm; rw [Fin.sum_univ_three] at h3
    simp only [Q1M, Matrix.of_apply, u3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul,
      Complex.conj_conj] at h3 ⊢
    linear_combination h3
  let Q1 : G3 := mkG3 Q1M hQ1U hQ1det
  let B : M3 := su3Mat (Q1⁻¹ * U * Q1)
  have hBcol0 : ∀ i : Fin 3, B i 0 = if i = 0 then z0 else 0 := by
    intro i
    have hmul (k : Fin 3) : (A * Q1M) k 0 = z0 * v1 k := by
      have hv := congrFun hAv1 k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q1M] using hv
    have hB_eq : B i 0 = ∑ k : Fin 3, conj (Q1M k i) * (A * Q1M) k 0 := by
      change ((star Q1M * A) * Q1M) i 0 = _
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rfl
    rw [hB_eq]
    simp_rw [hmul, mul_left_comm _ z0, ← Finset.mul_sum]
    have hsym (f g : Fin 3 → ℂ) (h : ∑ k : Fin 3, conj (f k) * g k = 0) :
        ∑ k : Fin 3, conj (g k) * f k = 0 := by
      have h' := congrArg conj h
      simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at h'
      simpa [mul_comm] using h'
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [Q1M, Matrix.of_apply, ↓reduceIte]; rw [hv1_norm, mul_one]
    · simp only [Q1M, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; rw [hsym v1 u2 hv1u2, mul_zero]
    · simp only [Q1M, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; rw [hsym v1 u3 hv1u3, mul_zero]
  have hz0_norm : ‖z0‖ = 1 := by
    have h := congrArg (fun M : M3 => (M 0 0).re) (su3Mat_unitary (Q1⁻¹ * U * Q1)).1
    change ((star B * B) 0 0).re = 1 at h
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h
    simp only [Matrix.star_apply, hBcol0, ↓reduceIte, Fin.reduceEq, map_zero, mul_zero,
      add_zero] at h
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h
    nlinarith [norm_nonneg z0]
  have hBrow0 : ∀ j : Fin 3, B 0 j = if j = 0 then z0 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact hBcol0 0
    · rw [if_neg hj]
      have h := congrArg (fun M : M3 => (M 0 0).re) (su3Mat_unitary (Q1⁻¹ * U * Q1)).2
      change ((B * star B) 0 0).re = 1 at h
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h
      simp only [Matrix.star_apply, hBcol0 0, ↓reduceIte, Complex.add_re] at h
      have ht (w : ℂ) : (w * star w).re = ‖w‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp only [ht, hz0_norm, one_pow] at h
      fin_cases j
      · exact (hj rfl).elim
      · have hsq0 : ‖B 0 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B 0 1‖, sq_nonneg ‖B 0 2‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · have hsq0 : ‖B 0 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B 0 1‖, sq_nonneg ‖B 0 2‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let B2 : Matrix (Fin 2) (Fin 2) ℂ := !![B 1 1, B 1 2; B 2 1, B 2 2]
  have hcard2 : B2.charpoly.roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]; simp
  obtain ⟨z1, hz1_mem⟩ : ∃ z1 : ℂ, z1 ∈ B2.charpoly.roots :=
    Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hdet2 : (z1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B2).det = 0 := by
    have h := Matrix.eval_charpoly B2 z1
    have hr := Polynomial.isRoot_of_mem_roots hz1_mem
    rw [Polynomial.IsRoot.def] at hr; rw [hr] at h
    have hsc : Matrix.scalar (Fin 2) z1 = z1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc] at h; exact h.symm
  obtain ⟨u, hu_ne, hu_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet2
  have hB2u : B2 *ᵥ u = z1 • u := by
    have hsub : (z1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ u - B2 *ᵥ u = 0 := by
      simpa [Matrix.sub_mulVec] using hu_eq
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  let n2sq : ℝ := ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2
  have hn2sq_pos : 0 < n2sq := by
    by_contra hle; push Not at hle
    have h0 : ‖u 0‖ ^ 2 = 0 ∧ ‖u 1‖ ^ 2 = 0 := ⟨by nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖],
      by nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖]⟩
    apply hu_ne; ext i; fin_cases i
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.1)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.2)
  let r2 : ℝ := Real.sqrt n2sq
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr hn2sq_pos
  let a : ℂ := (r2⁻¹ : ℂ) * u 0
  let b : ℂ := (r2⁻¹ : ℂ) * u 1
  have hab : a * conj a + b * conj b = 1 := by
    have ht (z : ℂ) : (r2⁻¹ : ℂ) * z * conj ((r2⁻¹ : ℂ) * z) = ((r2⁻¹ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_inv₀, Complex.conj_ofReal]
      calc (r2⁻¹ : ℂ) * z * ((r2⁻¹ : ℂ) * conj z) = ((r2⁻¹ : ℂ) ^ 2) * (z * conj z) := by ring
        _ = ((r2⁻¹ : ℂ) ^ 2) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = _ := by push_cast; ring
    dsimp [a, b]; rw [ht, ht]; norm_cast
    have hr2sq : r2 ^ 2 = n2sq := Real.sq_sqrt hn2sq_pos.le
    dsimp [n2sq] at hr2sq ⊢; field_simp [hr2_pos.ne']; nlinarith
  have hB2ab0 : B 1 1 * a + B 1 2 * b = z1 * a := by
    have h := congrFun hB2u 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul] at h
    dsimp [a, b]; linear_combination (r2⁻¹ : ℂ) * h
  have hB2ab1 : B 2 1 * a + B 2 2 * b = z1 * b := by
    have h := congrFun hB2u 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul] at h
    dsimp [a, b]; linear_combination (r2⁻¹ : ℂ) * h
  let Q2M : M3 := !![1, 0, 0; 0, a, -conj b; 0, b, conj a]
  have hQ2U : Q2M ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Q2M, Matrix.star_apply, Complex.star_def]
    · linear_combination hab
    · ring
    · ring
    · linear_combination hab
  have hQ2det : Q2M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [Q2M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination hab
  let Q2 : G3 := mkG3 Q2M hQ2U hQ2det
  let P : G3 := Q1 * Q2
  let D : M3 := su3Mat (P⁻¹ * U * P)
  have hD_eq : D = star Q2M * B * Q2M := by
    have hinv : P⁻¹ * U * P = Q2⁻¹ * (Q1⁻¹ * U * Q1) * Q2 := by dsimp [P]; group
    change su3Mat (P⁻¹ * U * P) = _
    rw [hinv]; rfl
  have hD0 : ∀ j : Fin 3, D 0 j = if j = 0 then z0 else 0 := by
    intro j; rw [hD_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Q2M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hBrow0]
    fin_cases j <;> simp
  have hDcol0 : ∀ i : Fin 3, D i 0 = if i = 0 then z0 else 0 := by
    intro i; rw [hD_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Q2M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hBcol0]
    fin_cases i <;> simp
  have hDcol1 : D 1 1 = z1 ∧ D 2 1 = 0 := by
    constructor
    · rw [hD_eq, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Q2M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hBrow0, Complex.star_def, map_zero, zero_mul, mul_zero, zero_add, add_zero]
      calc (conj a * B 1 1 + conj b * B 2 1) * a + (conj a * B 1 2 + conj b * B 2 2) * b
          = conj a * (B 1 1 * a + B 1 2 * b) + conj b * (B 2 1 * a + B 2 2 * b) := by ring
        _ = conj a * (z1 * a) + conj b * (z1 * b) := by rw [hB2ab0, hB2ab1]
        _ = z1 * (a * conj a + b * conj b) := by ring
        _ = z1 := by rw [hab, mul_one]
    · rw [hD_eq, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Q2M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hBrow0, Complex.star_def, map_neg, map_zero, Complex.conj_conj,
        zero_mul, mul_zero, zero_add, add_zero]
      calc (-b * B 1 1 + a * B 2 1) * a + (-b * B 1 2 + a * B 2 2) * b
          = -b * (B 1 1 * a + B 1 2 * b) + a * (B 2 1 * a + B 2 2 * b) := by ring
        _ = -b * (z1 * a) + a * (z1 * b) := by rw [hB2ab0, hB2ab1]
        _ = 0 := by ring
  have hz1_norm : ‖z1‖ = 1 := by
    have h := congrArg (fun M : M3 => (M 1 1).re) (su3Mat_unitary (P⁻¹ * U * P)).1
    change ((star D * D) 1 1).re = 1 at h
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h
    simp only [Matrix.star_apply, hD0 1, hDcol1.1, hDcol1.2, Fin.reduceEq, ↓reduceIte,
      map_zero, mul_zero, zero_add, add_zero] at h
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h
    nlinarith [norm_nonneg z1]
  have hD12 : D 1 2 = 0 := by
    have h := congrArg (fun M : M3 => (M 1 1).re) (su3Mat_unitary (P⁻¹ * U * P)).2
    change ((D * star D) 1 1).re = 1 at h
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h
    simp only [Matrix.star_apply, hDcol0 1, hDcol1.1, Fin.reduceEq, ↓reduceIte, map_zero,
      mul_zero, zero_add, Complex.add_re] at h
    have ht (w : ℂ) : (w * star w).re = ‖w‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [ht, hz1_norm, one_pow] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖D 1 2‖]))
  let z2 : ℂ := D 2 2
  have hDdiag : D = Matrix.diagonal ![z0, z1, z2] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [hD0 0]
    · simp [hD0 1]
    · simp [hD0 2]
    · simp [hDcol0 1]
    · simp [hDcol1.1]
    · simp [hD12]
    · simp [hDcol0 2]
    · simp [hDcol1.2]
    · simp [z2]
  have hz2_norm : ‖z2‖ = 1 := by
    have h := congrArg (fun M : M3 => (M 2 2).re) (su3Mat_unitary (P⁻¹ * U * P)).1
    change ((star D * D) 2 2).re = 1 at h
    rw [hDdiag, Matrix.mul_apply, Fin.sum_univ_three] at h
    simp only [Matrix.star_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, map_zero,
      mul_zero, zero_add, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h
    nlinarith [norm_nonneg z2]
  have hdet_prod : z0 * z1 * z2 = 1 := by
    have h := su3Mat_det (P⁻¹ * U * P)
    change D.det = 1 at h
    rw [hDdiag, Matrix.det_diagonal, Fin.prod_univ_three] at h
    simpa [mul_assoc] using h
  refine ⟨P, ![z0, z1, z2], ?_, hdet_prod, hDdiag⟩
  intro i; fin_cases i
  · exact hz0_norm
  · exact hz1_norm
  · exact hz2_norm

/-- **Sharp One-Sided `SU(3)` Cofactor Bound:**
For ALL `U, W₀ ∈ SU(3)`, `Re Tr(adj(U - I) * W₀) ≤ (1 / 2) * ‖U - I‖_F²`
(half the naive `U(3)` spectral-norm bound `‖U - I‖_F²`, strictly using `det W₀ = 1`!). -/
theorem su3_adjugate_sub_one_trace_le (U W₀ : G3) :
    ((su3Mat U - 1).adjugate * su3Mat W₀).trace.re ≤ (1 / 2 : ℝ) * ‖su3Mat U - 1‖ ^ 2 := by
  obtain ⟨P, z, hznorm, hzprod, hPdiag⟩ := su3_unitary_diag U
  let D : M3 := Matrix.diagonal z
  have hU_eq : su3Mat U = su3Mat P * D * su3Mat P⁻¹ := by
    calc su3Mat U = su3Mat (P * (P⁻¹ * U * P) * P⁻¹) := by group
      _ = su3Mat P * su3Mat (P⁻¹ * U * P) * su3Mat P⁻¹ := by simp only [su3Mat_mul]
      _ = su3Mat P * D * su3Mat P⁻¹ := by rw [hPdiag]
  have hsub_eq : su3Mat U - 1 = su3Mat P * (D - 1) * su3Mat P⁻¹ := by
    rw [hU_eq]
    have hPP : su3Mat P * su3Mat P⁻¹ = 1 := (su3Mat_unitary P).2
    calc su3Mat P * D * su3Mat P⁻¹ - 1
        = su3Mat P * D * su3Mat P⁻¹ - su3Mat P * (1 : M3) * su3Mat P⁻¹ := by rw [Matrix.mul_one, hPP]
      _ = su3Mat P * (D - 1) * su3Mat P⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hadj_P : (su3Mat P).adjugate = su3Mat P⁻¹ := by
    have hm : su3Mat P * (su3Mat P).adjugate = 1 := by rw [Matrix.mul_adjugate, su3Mat_det P, one_smul]
    calc (su3Mat P).adjugate = (su3Mat P⁻¹ * su3Mat P) * (su3Mat P).adjugate := by
          rw [← su3Mat_mul, inv_mul_cancel, su3Mat_one, Matrix.one_mul]
      _ = su3Mat P⁻¹ * (su3Mat P * (su3Mat P).adjugate) := Matrix.mul_assoc _ _ _
      _ = su3Mat P⁻¹ := by rw [hm, Matrix.mul_one]
  have hadj_Pinv : (su3Mat P⁻¹).adjugate = su3Mat P := by
    have hm : su3Mat P⁻¹ * (su3Mat P⁻¹).adjugate = 1 := by
      rw [Matrix.mul_adjugate, su3Mat_det P⁻¹, one_smul]
    calc (su3Mat P⁻¹).adjugate = (su3Mat P * su3Mat P⁻¹) * (su3Mat P⁻¹).adjugate := by
          rw [← su3Mat_mul, mul_inv_cancel, su3Mat_one, Matrix.one_mul]
      _ = su3Mat P * (su3Mat P⁻¹ * (su3Mat P⁻¹).adjugate) := Matrix.mul_assoc _ _ _
      _ = su3Mat P := by rw [hm, Matrix.mul_one]
  have hadj_sub : (su3Mat U - 1).adjugate = su3Mat P * (D - 1).adjugate * su3Mat P⁻¹ := by
    rw [hsub_eq, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj_P, hadj_Pinv,
      Matrix.mul_assoc]
  let W1 : G3 := P⁻¹ * W₀ * P
  have htr_eq : ((su3Mat U - 1).adjugate * su3Mat W₀).trace =
      ((D - 1).adjugate * su3Mat W1).trace := by
    rw [hadj_sub]
    have : su3Mat P * (D - 1).adjugate * su3Mat P⁻¹ * su3Mat W₀ =
        su3Mat P * ((D - 1).adjugate * (su3Mat P⁻¹ * su3Mat W₀)) := by simp [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    congr 1
    simp only [W1, su3Mat_mul, Matrix.mul_assoc]
  have hnorm_eq : ‖su3Mat U - 1‖ ^ 2 = ‖D - 1‖ ^ 2 := by
    rw [hsub_eq, (frobenius_norm_mul_unitary _ P⁻¹).1, (frobenius_norm_mul_unitary _ P).2]
  rw [htr_eq, hnorm_eq]
  let c0 : ℂ := (z 1 - 1) * (z 2 - 1)
  let c1 : ℂ := (z 2 - 1) * (z 0 - 1)
  let c2 : ℂ := (z 0 - 1) * (z 1 - 1)
  have hadjD : (D - 1).adjugate = Matrix.diagonal ![c0, c1, c2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, c0, c1, c2, Matrix.adjugate_fin_three, Matrix.diagonal_apply] <;> ring
  have hDnorm : ‖D - 1‖ ^ 2 = ‖z 0 - 1‖ ^ 2 + ‖z 1 - 1‖ ^ 2 + ‖z 2 - 1‖ ^ 2 := by
    rw [frobenius_norm_sq, Fin.sum_univ_three]
    simp [D, Fin.sum_univ_three, Matrix.diagonal_apply]
  rw [hadjD, hDnorm]
  by_cases hdeg : z 0 = 1 ∨ z 1 = 1 ∨ z 2 = 1
  · have htr_diag : (Matrix.diagonal ![c0, c1, c2] * su3Mat W1).trace =
        c0 * su3Mat W1 0 0 + c1 * su3Mat W1 1 1 + c2 * su3Mat W1 2 2 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    rw [htr_diag]
    have hWle (i : Fin 3) : ‖su3Mat W1 i i‖ ≤ 1 := by
      have hsq := su3_diag_norm_sq_le_one W1 i
      nlinarith [norm_nonneg (su3Mat W1 i i)]
    rcases hdeg with hz0 | hz1 | hz2
    · have hc1 : c1 = 0 := by simp [c1, hz0]
      have hc2 : c2 = 0 := by simp [c2, hz0]
      rw [hc1, hc2, zero_mul, zero_mul, add_zero, add_zero, hz0, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      have hre : (c0 * su3Mat W1 0 0).re ≤ ‖c0 * su3Mat W1 0 0‖ := Complex.re_le_norm _
      have hnc : ‖c0 * su3Mat W1 0 0‖ ≤ ‖z 1 - 1‖ * ‖z 2 - 1‖ := by
        rw [norm_mul, show ‖c0‖ = ‖z 1 - 1‖ * ‖z 2 - 1‖ from norm_mul _ _]
        exact mul_le_of_le_one_right (by positivity) (hWle 0)
      nlinarith [sq_nonneg (‖z 1 - 1‖ - ‖z 2 - 1‖)]
    · have hc0 : c0 = 0 := by simp [c0, hz1]
      have hc2 : c2 = 0 := by simp [c2, hz1]
      rw [hc0, hc2, zero_mul, zero_mul, zero_add, add_zero, hz1, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      have hre : (c1 * su3Mat W1 1 1).re ≤ ‖c1 * su3Mat W1 1 1‖ := Complex.re_le_norm _
      have hnc : ‖c1 * su3Mat W1 1 1‖ ≤ ‖z 2 - 1‖ * ‖z 0 - 1‖ := by
        rw [norm_mul, show ‖c1‖ = ‖z 2 - 1‖ * ‖z 0 - 1‖ from norm_mul _ _]
        exact mul_le_of_le_one_right (by positivity) (hWle 1)
      nlinarith [sq_nonneg (‖z 2 - 1‖ - ‖z 0 - 1‖)]
    · have hc0 : c0 = 0 := by simp [c0, hz2]
      have hc1 : c1 = 0 := by simp [c1, hz2]
      rw [hc0, hc1, zero_mul, zero_mul, zero_add, zero_add, hz2, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      have hre : (c2 * su3Mat W1 2 2).re ≤ ‖c2 * su3Mat W1 2 2‖ := Complex.re_le_norm _
      have hnc : ‖c2 * su3Mat W1 2 2‖ ≤ ‖z 0 - 1‖ * ‖z 1 - 1‖ := by
        rw [norm_mul, show ‖c2‖ = ‖z 0 - 1‖ * ‖z 1 - 1‖ from norm_mul _ _]
        exact mul_le_of_le_one_right (by positivity) (hWle 2)
      nlinarith [sq_nonneg (‖z 0 - 1‖ - ‖z 1 - 1‖)]
  · push Not at hdeg
    obtain ⟨h0ne, h1ne, h2ne⟩ := hdeg
    have hs0 : 0 < ‖z 0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0ne)
    have hs1 : 0 < ‖z 1 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1ne)
    have hs2 : 0 < ‖z 2 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2ne)
    have hnc0 : ‖c0‖ = ‖z 1 - 1‖ * ‖z 2 - 1‖ := norm_mul _ _
    have hnc1 : ‖c1‖ = ‖z 2 - 1‖ * ‖z 0 - 1‖ := norm_mul _ _
    have hnc2 : ‖c2‖ = ‖z 0 - 1‖ * ‖z 1 - 1‖ := norm_mul _ _
    let a0 : ℂ := -c0 / (‖c0‖ : ℂ)
    let a1 : ℂ := -c1 / (‖c1‖ : ℂ)
    let a2 : ℂ := -c2 / (‖c2‖ : ℂ)
    have ha0_norm : ‖a0‖ = 1 := by
      dsimp [a0]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (by rw [hnc0]; positivity)]
    have ha1_norm : ‖a1‖ = 1 := by
      dsimp [a1]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (by rw [hnc1]; positivity)]
    have hsq_unit (w : ℂ) (hw : ‖w‖ = 1) : (w - 1) ^ 2 = -w * ((‖w - 1‖ ^ 2 : ℝ) : ℂ) := by
      have hwc : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
      have hnsq : ((‖w - 1‖ ^ 2 : ℝ) : ℂ) = (w - 1) * (conj w - 1) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]
      rw [hnsq]
      calc (w - 1) ^ 2 = (w - 1) * (w - 1) := sq _
        _ = (w - 1) * (w - w * conj w) := by rw [hwc]
        _ = -w * ((w - 1) * (conj w - 1)) := by ring
    have hprod_c : (-c0) * (-c1) * (-c2) = ((‖c0‖ * ‖c1‖ * ‖c2‖ : ℝ) : ℂ) := by
      have h1 : (-c0) * (-c1) * (-c2) = -((z 0 - 1) ^ 2 * (z 1 - 1) ^ 2 * (z 2 - 1) ^ 2) := by
        dsimp [c0, c1, c2]; ring
      rw [h1, hsq_unit (z 0) (hznorm 0), hsq_unit (z 1) (hznorm 1), hsq_unit (z 2) (hznorm 2)]
      push_cast
      calc -(-z 0 * (‖z 0 - 1‖ : ℂ) ^ 2 * (-z 1 * (‖z 1 - 1‖ : ℂ) ^ 2) * (-z 2 * (‖z 2 - 1‖ : ℂ) ^ 2))
          = (z 0 * z 1 * z 2) * (((‖z 1 - 1‖ * ‖z 2 - 1‖) * (‖z 2 - 1‖ * ‖z 0 - 1‖) *
              (‖z 0 - 1‖ * ‖z 1 - 1‖) : ℝ) : ℂ) := by push_cast; ring
        _ = 1 * ((‖c0‖ * ‖c1‖ * ‖c2‖ : ℝ) : ℂ) := by rw [hzprod, hnc0, hnc1, hnc2]
        _ = _ := by push_cast; ring
    have ha_prod : a0 * a1 * a2 = 1 := by
      dsimp [a0, a1, a2]
      have hne0 : (‖c0‖ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖c0‖ by rw [hnc0]; positivity).ne'
      have hne1 : (‖c1‖ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖c1‖ by rw [hnc1]; positivity).ne'
      have hne2 : (‖c2‖ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖c2‖ by rw [hnc2]; positivity).ne'
      calc (-c0 / (‖c0‖ : ℂ)) * (-c1 / (‖c1‖ : ℂ)) * (-c2 / (‖c2‖ : ℂ))
          = ((-c0) * (-c1) * (-c2)) / ((‖c0‖ * ‖c1‖ * ‖c2‖ : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hprod_c, div_self (by push_cast; exact mul_ne_zero (mul_ne_zero hne0 hne1) hne2)]
    have ha2_eq : a2 = conj (a0 * a1) := by
      have hc01 : conj (a0 * a1) * (a0 * a1) = 1 := by
        rw [map_mul]
        have h0c : a0 * conj a0 = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha0_norm]; norm_num
        have h1c : a1 * conj a1 = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha1_norm]; norm_num
        calc conj a0 * conj a1 * (a0 * a1) = (a0 * conj a0) * (a1 * conj a1) := by ring
          _ = 1 := by rw [h0c, h1c, mul_one]
      calc a2 = conj (a0 * a1) * (a0 * a1 * a2) := by rw [← mul_assoc, hc01, one_mul]
        _ = conj (a0 * a1) := by rw [ha_prod, mul_one]
    let Dphase : G3 := diagPhaseG a0 a1 ha0_norm ha1_norm
    let V : G3 := Dphase * W1
    have hV0 : su3Mat V 0 0 = a0 * su3Mat W1 0 0 := by
      simpa [V, Dphase] using diagPhase_mul_entry a0 a1 ha0_norm ha1_norm 0 0 W1
    have hV1 : su3Mat V 1 1 = a1 * su3Mat W1 1 1 := by
      simpa [V, Dphase] using diagPhase_mul_entry a0 a1 ha0_norm ha1_norm 1 1 W1
    have hV2 : su3Mat V 2 2 = a2 * su3Mat W1 2 2 := by
      rw [ha2_eq]; simpa [V, Dphase] using diagPhase_mul_entry a0 a1 ha0_norm ha1_norm 2 2 W1
    have hc0_eq : c0 = -((‖c0‖ : ℝ) : ℂ) * a0 := by
      dsimp [a0]
      have hne0 : (‖c0‖ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖c0‖ by rw [hnc0]; positivity).ne'
      field_simp [hne0]
    have hc1_eq : c1 = -((‖c1‖ : ℝ) : ℂ) * a1 := by
      dsimp [a1]
      have hne1 : (‖c1‖ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖c1‖ by rw [hnc1]; positivity).ne'
      field_simp [hne1]
    have hc2_eq : c2 = -((‖c2‖ : ℝ) : ℂ) * a2 := by
      dsimp [a2]
      have hne2 : (‖c2‖ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖c2‖ by rw [hnc2]; positivity).ne'
      field_simp [hne2]
    have htr_V : (Matrix.diagonal ![c0, c1, c2] * su3Mat W1).trace.re =
        -(‖z 1 - 1‖ * ‖z 2 - 1‖ * (su3Mat V 0 0).re +
          ‖z 2 - 1‖ * ‖z 0 - 1‖ * (su3Mat V 1 1).re +
          ‖z 0 - 1‖ * ‖z 1 - 1‖ * (su3Mat V 2 2).re) := by
      have htr_diag : (Matrix.diagonal ![c0, c1, c2] * su3Mat W1).trace =
          c0 * su3Mat W1 0 0 + c1 * su3Mat W1 1 1 + c2 * su3Mat W1 2 2 := by
        simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
      rw [htr_diag, hc0_eq, hc1_eq, hc2_eq]
      simp only [mul_assoc, ← hV0, ← hV1, ← hV2, neg_mul, Complex.add_re, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnc0, hnc1, hnc2]
      ring
    rw [htr_V]
    have hpsd := su3_diag_psd_quad V ‖z 0 - 1‖ ‖z 1 - 1‖ ‖z 2 - 1‖
    linarith

/-- **Sharp Cubic Moment Bound for a Single `SU(3)` Plaquette Difference:**
For all `W₁, W₂, W₀ ∈ SU(3)`, writing `A = su3Mat W₂ - su3Mat W₁`,
`∫ (Re Tr(v A))² (Re Tr(v W₀)) dμ ≤ (1 / 4) * ∫ (Re Tr(v A))² dμ`. -/
theorem su3_haar_diff_sq_mul_staple_le (W₁ W₂ W₀ : G3) :
    (∫ v : G3, ((su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re) ^ 2 *
      (su3Mat v * su3Mat W₀).trace.re ∂su3Haar) ≤
    (1 / 4 : ℝ) * ∫ v : G3, ((su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re) ^ 2 ∂su3Haar := by
  rw [su3_haar_re_trace_sq_mul_re_trace, su3_haar_re_trace_sq]
  let U : G3 := W₁⁻¹ * W₂
  have hA : su3Mat W₂ - su3Mat W₁ = su3Mat W₁ * (su3Mat U - 1) := by
    have : W₁ * U = W₂ := by dsimp [U]; group
    rw [← this, su3Mat_mul, Matrix.mul_sub, Matrix.mul_one]
  have hadj_W1 : (su3Mat W₁).adjugate = su3Mat W₁⁻¹ := by
    have hm : su3Mat W₁ * (su3Mat W₁).adjugate = 1 := by rw [Matrix.mul_adjugate, su3Mat_det W₁, one_smul]
    calc (su3Mat W₁).adjugate = (su3Mat W₁⁻¹ * su3Mat W₁) * (su3Mat W₁).adjugate := by
          rw [← su3Mat_mul, inv_mul_cancel, su3Mat_one, Matrix.one_mul]
      _ = su3Mat W₁⁻¹ * (su3Mat W₁ * (su3Mat W₁).adjugate) := Matrix.mul_assoc _ _ _
      _ = su3Mat W₁⁻¹ := by rw [hm, Matrix.mul_one]
  have htr : ((su3Mat W₂ - su3Mat W₁).adjugate * su3Mat W₀).trace =
      ((su3Mat U - 1).adjugate * su3Mat (W₁⁻¹ * W₀)).trace := by
    rw [hA, Matrix.adjugate_mul_distrib, hadj_W1, Matrix.mul_assoc, ← su3Mat_mul]
  have hnorm : ‖su3Mat W₂ - su3Mat W₁‖ = ‖su3Mat U - 1‖ := by
    rw [hA, (frobenius_norm_mul_unitary _ W₁).2]
  rw [htr, hnorm]
  have hle := su3_adjugate_sub_one_trace_le U (W₁⁻¹ * W₀)
  linarith

/-! ## 3. Exact Quartic `(2, 2)` `SU(3)` Weingarten Identity & Sharp `K = 3` Bound -/

private def zeta53 : ℂ := ⟨3 / 5, 4 / 5⟩

private lemma zeta53_norm : ‖zeta53‖ = 1 := by
  have hnsq : ‖zeta53‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [zeta53, Complex.normSq_apply]; norm_num
  nlinarith [norm_nonneg zeta53]

/-- Orthogonal 2D rotation in `SU(3)` (`R₀₁(π/4)`), proving `∫ |v₀₀|⁴ = 2 ∫ |v₀₀|² |v₁₀|²`. -/
def rotG : G3 :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let R : M3 := !![s, -s, 0; s, s, 0; 0, 0, 1]
  have hs2 : s * s = (1 / 2 : ℂ) := by
    dsimp [s]; norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsc : conj s = s := Complex.conj_ofReal _
  mkG3 R (by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.star_apply, hsc]
    · linear_combination 2 * hs2
    · linear_combination 2 * hs2) (by
    rw [Matrix.det_fin_three]
    simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination 2 * hs2)

theorem su3_haar_entry_four_zero (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Fin 3) :
    (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * su3Mat v a₄ b₄ ∂su3Haar) = 0 := by
  have h := integral_mul_left_eq_self (μ := su3Haar)
    (fun v : G3 => su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * su3Mat v a₄ b₄) omegaG
  have hfn : (fun v : G3 => su3Mat (omegaG * v) a₁ b₁ * su3Mat (omegaG * v) a₂ b₂ *
      su3Mat (omegaG * v) a₃ b₃ * su3Mat (omegaG * v) a₄ b₄) =
      (fun v : G3 => omega * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * su3Mat v a₄ b₄)) := by
    funext v; simp only [omegaG_mul_entry']
    calc (omega * su3Mat v a₁ b₁) * (omega * su3Mat v a₂ b₂) * (omega * su3Mat v a₃ b₃) * (omega * su3Mat v a₄ b₄)
        = (omega ^ 3) * omega * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * su3Mat v a₄ b₄) := by ring
      _ = omega * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * su3Mat v a₄ b₄) := by
          rw [omega_pow_three, one_mul]
  rw [hfn, integral_const_mul] at h
  have hfac : (omega - 1) * (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ *
      su3Mat v a₃ b₃ * su3Mat v a₄ b₄ ∂su3Haar) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)

theorem su3_haar_entry_three_conj_one_zero (a₁ b₁ a₂ b₂ a₃ b₃ c d : Fin 3) :
    (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * conj (su3Mat v c d) ∂su3Haar) = 0 := by
  have h := integral_mul_left_eq_self (μ := su3Haar)
    (fun v : G3 => su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * conj (su3Mat v c d)) omegaG
  have hfn : (fun v : G3 => su3Mat (omegaG * v) a₁ b₁ * su3Mat (omegaG * v) a₂ b₂ *
      su3Mat (omegaG * v) a₃ b₃ * conj (su3Mat (omegaG * v) c d)) =
      (fun v : G3 => omega ^ 2 * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * conj (su3Mat v c d))) := by
    funext v; simp only [omegaG_mul_entry', map_mul]
    calc (omega * su3Mat v a₁ b₁) * (omega * su3Mat v a₂ b₂) * (omega * su3Mat v a₃ b₃) *
            (conj omega * conj (su3Mat v c d))
        = (omega ^ 3) * conj omega * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * conj (su3Mat v c d)) := by ring
      _ = omega ^ 2 * (su3Mat v a₁ b₁ * su3Mat v a₂ b₂ * su3Mat v a₃ b₃ * conj (su3Mat v c d)) := by
          rw [omega_pow_three, one_mul, omega_sq_eq_conj]
  rw [hfn, integral_const_mul] at h
  have hfac : (omega ^ 2 - 1) * (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ *
      su3Mat v a₃ b₃ * conj (su3Mat v c d) ∂su3Haar) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_sq_ne_one)

set_option maxHeartbeats 800000 in
private lemma phase_kill_quad (p₁ p₂ r₁ r₂ : Fin 3)
    (hneq : ¬((p₁ = r₁ ∧ p₂ = r₂) ∨ (p₁ = r₂ ∧ p₂ = r₁))) :
    (![zeta53, conj zeta53, 1] p₁ * ![zeta53, conj zeta53, 1] p₂ *
      conj (![zeta53, conj zeta53, 1] r₁) * conj (![zeta53, conj zeta53, 1] r₂) ≠ 1) ∨
    (![(1 : ℂ), zeta53, conj zeta53] p₁ * ![(1 : ℂ), zeta53, conj zeta53] p₂ *
      conj (![(1 : ℂ), zeta53, conj zeta53] r₁) * conj (![(1 : ℂ), zeta53, conj zeta53] r₂) ≠ 1) := by
  rcases fin3_cases p₁ with rfl | rfl | rfl <;>
  rcases fin3_cases p₂ with rfl | rfl | rfl <;>
  rcases fin3_cases r₁ with rfl | rfl | rfl <;>
  rcases fin3_cases r₂ with rfl | rfl | rfl
  all_goals
    first
    | (exfalso; apply hneq; simp; done)
    | (left; intro h0; simp [zeta53, Complex.ext_iff] at h0 <;> (norm_num at h0 <;> fail))
    | (right; intro h0; simp [zeta53, Complex.ext_iff] at h0 <;> (norm_num at h0 <;> fail))

private def su3J4 (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3) : ℂ :=
  ∫ v : G3, su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂) ∂su3Haar

set_option maxHeartbeats 800000 in
/-- **Exact Quartic `(2, 2)` `SU(3)` Weingarten Identity:**
`∫ v_{a₁ b₁} v_{a₂ b₂} conj(v_{c₁ d₁}) conj(v_{c₂ d₂}) dμ =
  (1/8)(δ_{a₁c₁}δ_{a₂c₂}δ_{b₁d₁}δ_{b₂d₂} + δ_{a₁c₂}δ_{a₂c₁}δ_{b₁d₂}δ_{b₂d₁})
- (1/24)(δ_{a₁c₁}δ_{a₂c₂}δ_{b₁d₂}δ_{b₂d₁} + δ_{a₁c₂}δ_{a₂c₁}δ_{b₁d₁}δ_{b₂d₂})`. -/
theorem su3_haar_entry_two_two (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : Fin 3) :
    (∫ v : G3, su3Mat v a₁ b₁ * su3Mat v a₂ b₂ *
      conj (su3Mat v c₁ d₁) * conj (su3Mat v c₂ d₂) ∂su3Haar) =
      (1 / 8 : ℂ) * ((if a₁ = c₁ ∧ a₂ = c₂ ∧ b₁ = d₁ ∧ b₂ = d₂ then 1 else 0) +
                     (if a₁ = c₂ ∧ a₂ = c₁ ∧ b₁ = d₂ ∧ b₂ = d₁ then 1 else 0)) -
      (1 / 24 : ℂ) * ((if a₁ = c₁ ∧ a₂ = c₂ ∧ b₁ = d₂ ∧ b₂ = d₁ then 1 else 0) +
                      (if a₁ = c₂ ∧ a₂ = c₁ ∧ b₁ = d₁ ∧ b₂ = d₂ then 1 else 0)) := by
  let J := su3J4
  have hcont (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3) :
      Continuous (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ *
        conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂)) :=
    (((entry_cont p₁ q₁).mul (entry_cont p₂ q₂)).mul
      (Complex.continuous_conj.comp (entry_cont r₁ s₁))).mul
      (Complex.continuous_conj.comp (entry_cont r₂ s₂))
  have hsym2 (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3) :
      J p₁ q₁ p₂ q₂ r₂ s₂ r₁ s₁ = J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ := by
    dsimp [J]; refine integral_congr_ae (.of_forall fun v => by ring)
  have hzeta_conj_norm : ‖conj zeta53‖ = 1 := by simp [zeta53_norm]
  have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hLphase (z₁ z₂ : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3) :
      let d := ![z₁, z₂, conj (z₁ * z₂)]
      (d p₁ * d p₂ * conj (d r₁) * conj (d r₂) - 1) * J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ = 0 := by
    intro d
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂))
      (diagPhaseG z₁ z₂ h1 h2)
    have hfn : (fun v : G3 => su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) p₁ q₁ *
        su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) p₂ q₂ *
        conj (su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) r₁ s₁) *
        conj (su3Mat (diagPhaseG z₁ z₂ h1 h2 * v) r₂ s₂)) =
        (fun v : G3 => (d p₁ * d p₂ * conj (d r₁) * conj (d r₂)) *
          (su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂))) := by
      funext v; simp only [diagPhase_mul_entry, map_mul, d]; ring
    rw [hfn, integral_const_mul] at h
    change _ * J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ = J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ at h
    linear_combination h
  have hRphase (z₁ z₂ : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3) :
      let d := ![z₁, z₂, conj (z₁ * z₂)]
      (d q₁ * d q₂ * conj (d s₁) * conj (d s₂) - 1) * J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ = 0 := by
    intro d
    have h := su3_haar_integral_mul_right
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂))
      (hcont p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂) (diagPhaseG z₁ z₂ h1 h2)
    have hfn : (fun v : G3 => su3Mat (v * diagPhaseG z₁ z₂ h1 h2) p₁ q₁ *
        su3Mat (v * diagPhaseG z₁ z₂ h1 h2) p₂ q₂ *
        conj (su3Mat (v * diagPhaseG z₁ z₂ h1 h2) r₁ s₁) *
        conj (su3Mat (v * diagPhaseG z₁ z₂ h1 h2) r₂ s₂)) =
        (fun v : G3 => (d q₁ * d q₂ * conj (d s₁) * conj (d s₂)) *
          (su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂))) := by
      funext v; simp only [mul_diagPhase_entry, map_mul, d]; ring
    rw [hfn, integral_const_mul] at h
    change _ * J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ = J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ at h
    linear_combination h
  have hzero_row (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3)
      (hneq : ¬((p₁ = r₁ ∧ p₂ = r₂) ∨ (p₁ = r₂ ∧ p₂ = r₁))) :
      J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ = 0 := by
    rcases phase_kill_quad p₁ p₂ r₁ r₂ hneq with hne | hne
    · have hA := hLphase zeta53 (conj zeta53) zeta53_norm hzeta_conj_norm p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂
      have hc : conj (zeta53 * conj zeta53) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zeta53_norm]; simp
      dsimp only at hA; rw [hc] at hA
      exact (mul_eq_zero.mp hA).resolve_left (sub_ne_zero.mpr hne)
    · have hB := hLphase 1 zeta53 hnorm1 zeta53_norm p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂
      have hc : conj ((1 : ℂ) * zeta53) = conj zeta53 := by simp
      dsimp only at hB; rw [hc] at hB
      exact (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr hne)
  have hzero_col (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3)
      (hneq : ¬((q₁ = s₁ ∧ q₂ = s₂) ∨ (q₁ = s₂ ∧ q₂ = s₁))) :
      J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ = 0 := by
    rcases phase_kill_quad q₁ q₂ s₁ s₂ hneq with hne | hne
    · have hA := hRphase zeta53 (conj zeta53) zeta53_norm hzeta_conj_norm p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂
      have hc : conj (zeta53 * conj zeta53) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zeta53_norm]; simp
      dsimp only at hA; rw [hc] at hA
      exact (mul_eq_zero.mp hA).resolve_left (sub_ne_zero.mpr hne)
    · have hB := hRphase 1 zeta53 hnorm1 zeta53_norm p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂
      have hc : conj ((1 : ℂ) * zeta53) = conj zeta53 := by simp
      dsimp only at hB; rw [hc] at hB
      exact (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr hne)
  have hcycL (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3) :
      J (p₁ + 1) q₁ (p₂ + 1) q₂ (r₁ + 1) s₁ (r₂ + 1) s₂ = J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂)) cycG
    simp only [cycG_mul_entry'] at h
    exact h
  have hcycR (p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Fin 3) :
      J p₁ (q₁ + 1) p₂ (q₂ + 1) r₁ (s₁ + 1) r₂ (s₂ + 1) = J p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ := by
    have h := su3_haar_integral_mul_right
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ s₁) * conj (su3Mat v r₂ s₂))
      (hcont p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂) cycG⁻¹
    simp only [mul_cycG_inv_entry'] at h
    exact h
  have hswapL_pair (p₁ p₂ q₁ q₂ s₁ s₂ : Fin 3) :
      let sw : Fin 3 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
      J (sw p₁) q₁ (sw p₂) q₂ (sw p₁) s₁ (sw p₂) s₂ = J p₁ q₁ p₂ q₂ p₁ s₁ p₂ s₂ := by
    intro sw
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v p₁ s₁) * conj (su3Mat v p₂ s₂))
      swapSignG
    rcases fin3_cases p₁ with rfl | rfl | rfl <;> rcases fin3_cases p₂ with rfl | rfl | rfl
    all_goals
      simp only [sw, swapSignG_mul_entry, ↓reduceIte, Fin.isValue, Fin.reduceEq, map_neg,
        neg_mul, mul_neg, neg_neg] at h ⊢
      try exact h
  have hswapR_pair (p₁ p₂ r₁ r₂ q₁ q₂ : Fin 3) :
      let sw : Fin 3 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
      J p₁ (sw q₁) p₂ (sw q₂) r₁ (sw q₁) r₂ (sw q₂) = J p₁ q₁ p₂ q₂ r₁ q₁ r₂ q₂ := by
    intro sw
    have h := su3_haar_integral_mul_right
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v r₁ q₁) * conj (su3Mat v r₂ q₂))
      (hcont p₁ q₁ p₂ q₂ r₁ q₁ r₂ q₂) swapSignG⁻¹
    rcases fin3_cases q₁ with rfl | rfl | rfl <;> rcases fin3_cases q₂ with rfl | rfl | rfl
    all_goals
      simp only [sw, mul_swapSignG_inv_entry, ↓reduceIte, Fin.isValue, Fin.reduceEq, map_neg,
        neg_mul, mul_neg, neg_neg] at h ⊢
      try exact h
  have hswapR_cross (p₁ p₂ q₁ q₂ : Fin 3) :
      let sw : Fin 3 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
      J p₁ (sw q₁) p₂ (sw q₂) p₁ (sw q₂) p₂ (sw q₁) = J p₁ q₁ p₂ q₂ p₁ q₂ p₂ q₁ := by
    intro sw
    have h := su3_haar_integral_mul_right
      (fun v : G3 => su3Mat v p₁ q₁ * su3Mat v p₂ q₂ * conj (su3Mat v p₁ q₂) * conj (su3Mat v p₂ q₁))
      (hcont p₁ q₁ p₂ q₂ p₁ q₂ p₂ q₁) swapSignG⁻¹
    rcases fin3_cases q₁ with rfl | rfl | rfl <;> rcases fin3_cases q₂ with rfl | rfl | rfl
    all_goals
      simp only [sw, mul_swapSignG_inv_entry, ↓reduceIte, Fin.isValue, Fin.reduceEq, map_neg,
        neg_mul, mul_neg, neg_neg] at h ⊢
      try exact h
  set α : ℂ := J 0 0 0 0 0 0 0 0
  set γR : ℂ := J 0 0 0 1 0 0 0 1
  set γC : ℂ := J 0 0 1 0 0 0 1 0
  set δ : ℂ := J 0 0 1 1 0 0 1 1
  set ε : ℂ := J 0 0 1 1 0 1 1 0
  have h_all_α (i j : Fin 3) : J i j i j i j i j = α := by
    have hr : J i j i j i j i j = J 0 j 0 j 0 j 0 j := by
      fin_cases i
      · rfl
      · simpa using hcycL 0 j 0 j 0 j 0 j
      · exact (by simpa using hcycL 1 j 1 j 1 j 1 j : J 2 j 2 j 2 j 2 j = J 1 j 1 j 1 j 1 j).trans
          (by simpa using hcycL 0 j 0 j 0 j 0 j)
    rw [hr]
    fin_cases j
    · rfl
    · simpa using hcycR 0 0 0 0 0 0 0 0
    · exact (by simpa using hcycR 0 1 0 1 0 1 0 1 : J 0 2 0 2 0 2 0 2 = J 0 1 0 1 0 1 0 1).trans
        (by simpa using hcycR 0 0 0 0 0 0 0 0)
  have h_all_γR (i j₁ j₂ : Fin 3) (hne : j₁ ≠ j₂) : J i j₁ i j₂ i j₁ i j₂ = γR := by
    have hr : J i j₁ i j₂ i j₁ i j₂ = J 0 j₁ 0 j₂ 0 j₁ 0 j₂ := by
      fin_cases i
      · rfl
      · simpa using hcycL 0 j₁ 0 j₂ 0 j₁ 0 j₂
      · exact (hcycL 1 j₁ 1 j₂ 1 j₁ 1 j₂).trans (hcycL 0 j₁ 0 j₂ 0 j₁ 0 j₂)
    rw [hr]
    fin_cases j₁ <;> fin_cases j₂
    · exact (hne rfl).elim
    · rfl
    · have h1 := hswapR_pair 0 0 0 0 1 2; simp at h1
      have h2 := hcycR 0 0 0 1 0 0 0 1; simp at h2
      exact h1.trans h2
    · have h := hswapR_pair 0 0 0 0 0 1; simp at h; exact h
    · exact (hne rfl).elim
    · simpa using hcycR 0 0 0 1 0 0 0 1
    · have h1 := hcycR 0 1 0 2 0 1 0 2; simp at h1
      have h2 := hcycR 0 0 0 1 0 0 0 1; simp at h2
      exact h1.trans h2
    · have h1 := hswapR_pair 0 0 0 0 2 0; simp at h1
      have h2 := hcycR 0 1 0 2 0 1 0 2; simp at h2
      have h3 := hcycR 0 0 0 1 0 0 0 1; simp at h3
      exact h1.trans (h2.trans h3)
    · exact (hne rfl).elim
  have h_all_γC (i₁ i₂ j : Fin 3) (hne : i₁ ≠ i₂) : J i₁ j i₂ j i₁ j i₂ j = γC := by
    have hc : J i₁ j i₂ j i₁ j i₂ j = J i₁ 0 i₂ 0 i₁ 0 i₂ 0 := by
      fin_cases j
      · rfl
      · simpa using hcycR i₁ 0 i₂ 0 i₁ 0 i₂ 0
      · exact (hcycR i₁ 1 i₂ 1 i₁ 1 i₂ 1).trans (hcycR i₁ 0 i₂ 0 i₁ 0 i₂ 0)
    rw [hc]
    fin_cases i₁ <;> fin_cases i₂
    · exact (hne rfl).elim
    · rfl
    · have h1 := hswapL_pair 1 2 0 0 0 0; simp at h1
      have h2 := hcycL 0 0 1 0 0 0 1 0; simp at h2
      exact h1.trans h2
    · have h := hswapL_pair 0 1 0 0 0 0; simp at h; exact h
    · exact (hne rfl).elim
    · simpa using hcycL 0 0 1 0 0 0 1 0
    · have h1 := hcycL 1 0 2 0 1 0 2 0; simp at h1
      have h2 := hcycL 0 0 1 0 0 0 1 0; simp at h2
      exact h1.trans h2
    · have h1 := hswapL_pair 2 0 0 0 0 0; simp at h1
      have h2 := hcycL 1 0 2 0 1 0 2 0; simp at h2
      have h3 := hcycL 0 0 1 0 0 0 1 0; simp at h3
      exact h1.trans (h2.trans h3)
    · exact (hne rfl).elim
  have h_all_δ (i₁ i₂ j₁ j₂ : Fin 3) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
      J i₁ j₁ i₂ j₂ i₁ j₁ i₂ j₂ = δ := by
    have hr : J i₁ j₁ i₂ j₂ i₁ j₁ i₂ j₂ = J 0 j₁ 1 j₂ 0 j₁ 1 j₂ := by
      fin_cases i₁ <;> fin_cases i₂
      · exact (hi rfl).elim
      · rfl
      · have h1 := hswapL_pair 1 2 j₁ j₂ j₁ j₂; simp at h1
        have h2 := hcycL 0 j₁ 1 j₂ 0 j₁ 1 j₂; simp at h2
        exact h1.trans h2
      · have h := hswapL_pair 0 1 j₁ j₂ j₁ j₂; simp at h; exact h
      · exact (hi rfl).elim
      · simpa using hcycL 0 j₁ 1 j₂ 0 j₁ 1 j₂
      · have h1 := hcycL 1 j₁ 2 j₂ 1 j₁ 2 j₂; simp at h1
        have h2 := hcycL 0 j₁ 1 j₂ 0 j₁ 1 j₂; simp at h2
        exact h1.trans h2
      · have h1 := hswapL_pair 2 0 j₁ j₂ j₁ j₂; simp at h1
        have h2 := hcycL 1 j₁ 2 j₂ 1 j₁ 2 j₂; simp at h2
        have h3 := hcycL 0 j₁ 1 j₂ 0 j₁ 1 j₂; simp at h3
        exact h1.trans (h2.trans h3)
      · exact (hi rfl).elim
    rw [hr]
    fin_cases j₁ <;> fin_cases j₂
    · exact (hj rfl).elim
    · rfl
    · have h1 := hswapR_pair 0 1 0 1 1 2; simp at h1
      have h2 := hcycR 0 0 1 1 0 0 1 1; simp at h2
      exact h1.trans h2
    · have h := hswapR_pair 0 1 0 1 0 1; simp at h; exact h
    · exact (hj rfl).elim
    · simpa using hcycR 0 0 1 1 0 0 1 1
    · have h1 := hcycR 0 1 1 2 0 1 1 2; simp at h1
      have h2 := hcycR 0 0 1 1 0 0 1 1; simp at h2
      exact h1.trans h2
    · have h1 := hswapR_pair 0 1 0 1 2 0; simp at h1
      have h2 := hcycR 0 1 1 2 0 1 1 2; simp at h2
      have h3 := hcycR 0 0 1 1 0 0 1 1; simp at h3
      exact h1.trans (h2.trans h3)
    · exact (hj rfl).elim
  have h_all_ε (i₁ i₂ j₁ j₂ : Fin 3) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
      J i₁ j₁ i₂ j₂ i₁ j₂ i₂ j₁ = ε := by
    have hr : J i₁ j₁ i₂ j₂ i₁ j₂ i₂ j₁ = J 0 j₁ 1 j₂ 0 j₂ 1 j₁ := by
      fin_cases i₁ <;> fin_cases i₂
      · exact (hi rfl).elim
      · rfl
      · have h1 := hswapL_pair 1 2 j₁ j₂ j₂ j₁; simp at h1
        have h2 := hcycL 0 j₁ 1 j₂ 0 j₂ 1 j₁; simp at h2
        exact h1.trans h2
      · have h := hswapL_pair 0 1 j₁ j₂ j₂ j₁; simp at h; exact h
      · exact (hi rfl).elim
      · simpa using hcycL 0 j₁ 1 j₂ 0 j₂ 1 j₁
      · have h1 := hcycL 1 j₁ 2 j₂ 1 j₂ 2 j₁; simp at h1
        have h2 := hcycL 0 j₁ 1 j₂ 0 j₂ 1 j₁; simp at h2
        exact h1.trans h2
      · have h1 := hswapL_pair 2 0 j₁ j₂ j₂ j₁; simp at h1
        have h2 := hcycL 1 j₁ 2 j₂ 1 j₂ 2 j₁; simp at h2
        have h3 := hcycL 0 j₁ 1 j₂ 0 j₂ 1 j₁; simp at h3
        exact h1.trans (h2.trans h3)
      · exact (hi rfl).elim
    rw [hr]
    fin_cases j₁ <;> fin_cases j₂
    · exact (hj rfl).elim
    · rfl
    · have h1 := hswapR_cross 0 1 1 2; simp at h1
      have h2 := hcycR 0 0 1 1 0 1 1 0; simp at h2
      exact h1.trans h2
    · have h := hswapR_cross 0 1 0 1; simp at h; exact h
    · exact (hj rfl).elim
    · simpa using hcycR 0 0 1 1 0 1 1 0
    · have h1 := hcycR 0 1 1 2 0 2 1 1; simp at h1
      have h2 := hcycR 0 0 1 1 0 1 1 0; simp at h2
      exact h1.trans h2
    · have h1 := hswapR_cross 0 1 2 0; simp at h1
      have h2 := hcycR 0 1 1 2 0 2 1 1; simp at h2
      have h3 := hcycR 0 0 1 1 0 1 1 0; simp at h3
      exact h1.trans (h2.trans h3)
    · exact (hj rfl).elim
  have heq1 : α + 2 * γR = 1 / 3 := by
    have h2nd := su3_haar_entry_conj_mul 0 0 0 0
    simp only [and_self, ↓reduceIte] at h2nd
    have hunit (v : G3) : su3Mat v 0 0 * conj (su3Mat v 0 0) =
        ∑ j : Fin 3, su3Mat v 0 0 * su3Mat v 0 j * conj (su3Mat v 0 0) * conj (su3Mat v 0 j) := by
      have hr : ∑ j : Fin 3, su3Mat v 0 j * conj (su3Mat v 0 j) = 1 := by
        have h := congrArg (fun M : M3 => M 0 0) (su3Mat_unitary v).2
        simpa [Matrix.mul_apply, Matrix.star_apply] using h
      calc su3Mat v 0 0 * conj (su3Mat v 0 0)
          = (su3Mat v 0 0 * conj (su3Mat v 0 0)) * ∑ j : Fin 3, su3Mat v 0 j * conj (su3Mat v 0 j) := by rw [hr, mul_one]
        _ = ∑ j : Fin 3, su3Mat v 0 0 * su3Mat v 0 j * conj (su3Mat v 0 0) * conj (su3Mat v 0 j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hunit] at h2nd
    rw [integral_finsetSum _ (fun j _ => (hcont 0 0 0 j 0 0 0 j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), Fin.sum_univ_three] at h2nd
    change J 0 0 0 0 0 0 0 0 + J 0 0 0 1 0 0 0 1 + J 0 0 0 2 0 0 0 2 = 1 / 3 at h2nd
    rw [h_all_γR 0 0 2 (by decide)] at h2nd
    linear_combination h2nd
  have heq2 : α + 2 * γC = 1 / 3 := by
    have h2nd := su3_haar_entry_conj_mul 0 0 0 0
    simp only [and_self, ↓reduceIte] at h2nd
    have hunit (v : G3) : su3Mat v 0 0 * conj (su3Mat v 0 0) =
        ∑ i : Fin 3, su3Mat v 0 0 * su3Mat v i 0 * conj (su3Mat v 0 0) * conj (su3Mat v i 0) := by
      have hc : ∑ i : Fin 3, conj (su3Mat v i 0) * su3Mat v i 0 = 1 := by
        have h := congrArg (fun M : M3 => M 0 0) (su3Mat_unitary v).1
        simpa [Matrix.mul_apply, Matrix.star_apply, Complex.star_def] using h
      calc su3Mat v 0 0 * conj (su3Mat v 0 0)
          = (su3Mat v 0 0 * conj (su3Mat v 0 0)) * ∑ i : Fin 3, conj (su3Mat v i 0) * su3Mat v i 0 := by rw [hc, mul_one]
        _ = ∑ i : Fin 3, su3Mat v 0 0 * su3Mat v i 0 * conj (su3Mat v 0 0) * conj (su3Mat v i 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hunit] at h2nd
    rw [integral_finsetSum _ (fun i _ => (hcont 0 0 i 0 0 0 i 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), Fin.sum_univ_three] at h2nd
    change J 0 0 0 0 0 0 0 0 + J 0 0 1 0 0 0 1 0 + J 0 0 2 0 0 0 2 0 = 1 / 3 at h2nd
    rw [h_all_γC 0 2 0 (by decide)] at h2nd
    linear_combination h2nd
  have heq3 : γR + 2 * δ = 1 / 3 := by
    have h2nd := su3_haar_entry_conj_mul 0 0 0 0
    simp only [and_self, ↓reduceIte] at h2nd
    have hunit (v : G3) : su3Mat v 0 0 * conj (su3Mat v 0 0) =
        ∑ i : Fin 3, su3Mat v 0 0 * su3Mat v i 1 * conj (su3Mat v 0 0) * conj (su3Mat v i 1) := by
      have hc : ∑ i : Fin 3, conj (su3Mat v i 1) * su3Mat v i 1 = 1 := by
        have h := congrArg (fun M : M3 => M 1 1) (su3Mat_unitary v).1
        simpa [Matrix.mul_apply, Matrix.star_apply, Complex.star_def] using h
      calc su3Mat v 0 0 * conj (su3Mat v 0 0)
          = (su3Mat v 0 0 * conj (su3Mat v 0 0)) * ∑ i : Fin 3, conj (su3Mat v i 1) * su3Mat v i 1 := by rw [hc, mul_one]
        _ = ∑ i : Fin 3, su3Mat v 0 0 * su3Mat v i 1 * conj (su3Mat v 0 0) * conj (su3Mat v i 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hunit] at h2nd
    rw [integral_finsetSum _ (fun i _ => (hcont 0 0 i 1 0 0 i 1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), Fin.sum_univ_three] at h2nd
    change J 0 0 0 1 0 0 0 1 + J 0 0 1 1 0 0 1 1 + J 0 0 2 1 0 0 2 1 = 1 / 3 at h2nd
    rw [h_all_δ 0 2 0 1 (by decide) (by decide)] at h2nd
    linear_combination h2nd
  have heq4 : γC + 2 * ε = 0 := by
    have hzero_int : (∫ v : G3, (∑ j : Fin 3, su3Mat v 0 j * conj (su3Mat v 1 j)) *
        conj (∑ k : Fin 3, su3Mat v 0 k * conj (su3Mat v 1 k)) ∂su3Haar) = 0 := by
      have h0 (v : G3) : ∑ j : Fin 3, su3Mat v 0 j * conj (su3Mat v 1 j) = 0 := by
        have h := congrArg (fun M : M3 => M 0 1) (su3Mat_unitary v).2
        simpa [Matrix.mul_apply, Matrix.star_apply] using h
      simp [h0]
    have hexp (v : G3) : (∑ j : Fin 3, su3Mat v 0 j * conj (su3Mat v 1 j)) *
        conj (∑ k : Fin 3, su3Mat v 0 k * conj (su3Mat v 1 k)) =
        ∑ p : Fin 3 × Fin 3, su3Mat v 0 p.1 * su3Mat v 1 p.2 * conj (su3Mat v 0 p.2) * conj (su3Mat v 1 p.1) := by
      simp only [map_sum, map_mul, Complex.conj_conj, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp] at hzero_int
    rw [integral_finsetSum _ (fun p _ => (hcont 0 p.1 1 p.2 0 p.2 1 p.1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at hzero_int
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three] at hzero_int
    change (J 0 0 1 0 0 0 1 0 + J 0 0 1 1 0 1 1 0 + J 0 0 1 2 0 2 1 0) +
           (J 0 1 1 0 0 0 1 1 + J 0 1 1 1 0 1 1 1 + J 0 1 1 2 0 2 1 1) +
           (J 0 2 1 0 0 0 1 2 + J 0 2 1 1 0 1 1 2 + J 0 2 1 2 0 2 1 2) = 0 at hzero_int
    rw [h_all_γC 0 1 1 (by decide), h_all_γC 0 1 2 (by decide),
      h_all_ε 0 1 0 2 (by decide) (by decide), h_all_ε 0 1 1 0 (by decide) (by decide),
      h_all_ε 0 1 1 2 (by decide) (by decide), h_all_ε 0 1 2 0 (by decide) (by decide),
      h_all_ε 0 1 2 1 (by decide) (by decide)] at hzero_int
    linear_combination (1 / 3 : ℂ) * hzero_int
  have heq5 : α = 2 * γC := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0)) rotG
    have hrot (v : G3) : su3Mat (rotG * v) 0 0 = ((Real.sqrt 2)⁻¹ : ℝ) * (su3Mat v 0 0 - su3Mat v 1 0) := by
      change (!![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), 0;
                 (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), 0; 0, 0, 1] * su3Mat v) 0 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp; ring
    have hs4 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 4 = (1 / 4 : ℂ) := by
      norm_cast
      have : ((Real.sqrt 2)⁻¹) ^ 4 = (((Real.sqrt 2) ^ 2) ^ 2)⁻¹ := by ring
      rw [this, Real.sq_sqrt (by norm_num)]; norm_num
    have hexp (v : G3) :
        su3Mat (rotG * v) 0 0 * su3Mat (rotG * v) 0 0 *
        conj (su3Mat (rotG * v) 0 0) * conj (su3Mat (rotG * v) 0 0) =
        (1 / 4 : ℂ) * (
          (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0))
          - 2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0))
          + (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0))
          - 2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0))
          + 4 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0))
          - 2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0))
          + (su3Mat v 1 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0))
          - 2 * (su3Mat v 1 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0))
          + (su3Mat v 1 0 * su3Mat v 1 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0))) := by
      rw [hrot, map_mul, Complex.conj_ofReal, map_sub]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (su3Mat v 0 0 - su3Mat v 1 0) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (su3Mat v 0 0 - su3Mat v 1 0)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (conj (su3Mat v 0 0) - conj (su3Mat v 1 0))) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (conj (su3Mat v 0 0) - conj (su3Mat v 1 0)))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4) *
              ((su3Mat v 0 0 - su3Mat v 1 0) ^ 2 * (conj (su3Mat v 0 0) - conj (su3Mat v 1 0)) ^ 2) := by ring
        _ = (1 / 4 : ℂ) * _ := by rw [hs4]; ring
    simp_rw [hexp] at h
    rw [integral_const_mul] at h
    have hc (p₁ p₂ r₁ r₂ : Fin 3) :
        Continuous (fun v : G3 => su3Mat v p₁ 0 * su3Mat v p₂ 0 * conj (su3Mat v r₁ 0) * conj (su3Mat v r₂ 0)) :=
      hcont p₁ 0 p₂ 0 r₁ 0 r₂ 0
    have ha1 : Continuous (fun v : G3 =>
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0))) :=
      (hc 0 0 0 0).sub (continuous_const.mul (hc 0 0 0 1))
    have ha2 : Continuous (fun v : G3 =>
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) +
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0)) :=
      ha1.add (hc 0 0 1 1)
    have ha3 : Continuous (fun v : G3 =>
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) +
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0))) :=
      ha2.sub (continuous_const.mul (hc 0 1 0 0))
    have ha4 : Continuous (fun v : G3 =>
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) +
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0)) +
        4 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0))) :=
      ha3.add (continuous_const.mul (hc 0 1 0 1))
    have ha5 : Continuous (fun v : G3 =>
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) +
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0)) +
        4 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0))) :=
      ha4.sub (continuous_const.mul (hc 0 1 1 1))
    have ha6 : Continuous (fun v : G3 =>
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) +
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0)) +
        4 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0)) +
        su3Mat v 1 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0)) :=
      ha5.add (hc 1 1 0 0)
    have ha7 : Continuous (fun v : G3 =>
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) +
        su3Mat v 0 0 * su3Mat v 0 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0)) +
        4 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0)) -
        2 * (su3Mat v 0 0 * su3Mat v 1 0 * conj (su3Mat v 1 0) * conj (su3Mat v 1 0)) +
        su3Mat v 1 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 0 0) -
        2 * (su3Mat v 1 0 * su3Mat v 1 0 * conj (su3Mat v 0 0) * conj (su3Mat v 1 0))) :=
      ha6.sub (continuous_const.mul (hc 1 1 0 1))
    rw [integral_add (cont_int ha7) (cont_int (hc 1 1 1 1)),
      integral_sub (cont_int ha6) ((cont_int (hc 1 1 0 1)).const_mul 2),
      integral_add (cont_int ha5) (cont_int (hc 1 1 0 0)),
      integral_sub (cont_int ha4) ((cont_int (hc 0 1 1 1)).const_mul 2),
      integral_add (cont_int ha3) ((cont_int (hc 0 1 0 1)).const_mul 4),
      integral_sub (cont_int ha2) ((cont_int (hc 0 1 0 0)).const_mul 2),
      integral_add (cont_int ha1) (cont_int (hc 0 0 1 1)),
      integral_sub (cont_int (hc 0 0 0 0)) ((cont_int (hc 0 0 0 1)).const_mul 2)] at h
    simp only [integral_const_mul] at h
    change (1 / 4 : ℂ) * (J 0 0 0 0 0 0 0 0 - 2 * J 0 0 0 0 0 0 1 0 + J 0 0 0 0 1 0 1 0 -
      2 * J 0 0 1 0 0 0 0 0 + 4 * J 0 0 1 0 0 0 1 0 - 2 * J 0 0 1 0 1 0 1 0 +
      J 1 0 1 0 0 0 0 0 - 2 * J 1 0 1 0 0 0 1 0 + J 1 0 1 0 1 0 1 0) = α at h
    rw [hzero_row 0 0 0 0 0 0 1 0 (by decide), hzero_row 0 0 0 0 1 0 1 0 (by decide),
      hzero_row 0 0 1 0 0 0 0 0 (by decide), hzero_row 0 0 1 0 1 0 1 0 (by decide),
      hzero_row 1 0 1 0 0 0 0 0 (by decide), hzero_row 1 0 1 0 0 0 1 0 (by decide),
      h_all_α 1 0] at h
    linear_combination -2 * h
  have hα : α = 1 / 6 := by linear_combination (1 / 2 : ℂ) * heq2 + (1 / 2 : ℂ) * heq5
  have hγC : γC = 1 / 12 := by linear_combination (1 / 4 : ℂ) * heq2 - (1 / 4 : ℂ) * heq5
  have hγR : γR = 1 / 12 := by linear_combination (1 / 2 : ℂ) * heq1 - (1 / 2 : ℂ) * hα
  have hδ : δ = 1 / 8 := by linear_combination (1 / 2 : ℂ) * heq3 - (1 / 2 : ℂ) * hγR
  have hε : ε = -(1 / 24 : ℂ) := by linear_combination (1 / 2 : ℂ) * heq4 - (1 / 2 : ℂ) * hγC
  change J a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ = _
  by_cases hrow : (a₁ = c₁ ∧ a₂ = c₂) ∨ (a₁ = c₂ ∧ a₂ = c₁)
  · by_cases hcol : (b₁ = d₁ ∧ b₂ = d₂) ∨ (b₁ = d₂ ∧ b₂ = d₁)
    · rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases ha : a₁ = a₂
          · subst ha; by_cases hb : b₁ = b₂
            · subst hb; rw [h_all_α, hα]; simp; ring
            · rw [h_all_γR _ _ _ hb, hγR]; simp [hb, Ne.symm hb]; ring
          · by_cases hb : b₁ = b₂
            · subst hb; rw [h_all_γC _ _ _ ha, hγC]; simp [ha, Ne.symm ha]; ring
            · rw [h_all_δ _ _ _ _ ha hb, hδ]; simp [ha, hb]
        · by_cases ha : a₁ = a₂
          · subst ha; by_cases hb : b₁ = b₂
            · subst hb; rw [h_all_α, hα]; simp; ring
            · rw [hsym2, h_all_γR _ _ _ hb, hγR]; simp [hb, Ne.symm hb]; ring
          · by_cases hb : b₁ = b₂
            · subst hb; rw [h_all_γC _ _ _ ha, hγC]; simp [ha, Ne.symm ha]; ring
            · rw [h_all_ε _ _ _ _ ha hb, hε]; simp [ha, hb, Ne.symm hb]
      · rcases hcol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases ha : a₁ = a₂
          · subst ha; by_cases hb : b₁ = b₂
            · subst hb; rw [h_all_α, hα]; simp; ring
            · rw [h_all_γR _ _ _ hb, hγR]; simp [hb, Ne.symm hb]; ring
          · by_cases hb : b₁ = b₂
            · subst hb; rw [hsym2, h_all_γC _ _ _ ha, hγC]; simp [ha, Ne.symm ha]; ring
            · rw [hsym2, h_all_ε _ _ _ _ ha hb, hε]; simp [ha, Ne.symm ha, hb]
        · by_cases ha : a₁ = a₂
          · subst ha; by_cases hb : b₁ = b₂
            · subst hb; rw [h_all_α, hα]; simp; ring
            · rw [hsym2, h_all_γR _ _ _ hb, hγR]; simp [hb, Ne.symm hb]; ring
          · by_cases hb : b₁ = b₂
            · subst hb; rw [hsym2, h_all_γC _ _ _ ha, hγC]; simp [ha, Ne.symm ha]; ring
            · rw [hsym2, h_all_δ _ _ _ _ ha hb, hδ]; simp [ha, Ne.symm ha, hb, Ne.symm hb]
    · rw [hzero_col _ _ _ _ _ _ _ _ hcol]
      have h1 : ¬(a₁ = c₁ ∧ a₂ = c₂ ∧ b₁ = d₁ ∧ b₂ = d₂) := fun h => hcol (Or.inl ⟨h.2.2.1, h.2.2.2⟩)
      have h2 : ¬(a₁ = c₂ ∧ a₂ = c₁ ∧ b₁ = d₂ ∧ b₂ = d₁) := fun h => hcol (Or.inr ⟨h.2.2.1, h.2.2.2⟩)
      have h3 : ¬(a₁ = c₁ ∧ a₂ = c₂ ∧ b₁ = d₂ ∧ b₂ = d₁) := fun h => hcol (Or.inr ⟨h.2.2.1, h.2.2.2⟩)
      have h4 : ¬(a₁ = c₂ ∧ a₂ = c₁ ∧ b₁ = d₁ ∧ b₂ = d₂) := fun h => hcol (Or.inl ⟨h.2.2.1, h.2.2.2⟩)
      simp [h1, h2, h3, h4]
  · rw [hzero_row _ _ _ _ _ _ _ _ hrow]
    have h1 : ¬(a₁ = c₁ ∧ a₂ = c₂ ∧ b₁ = d₁ ∧ b₂ = d₂) := fun h => hrow (Or.inl ⟨h.1, h.2.1⟩)
    have h2 : ¬(a₁ = c₂ ∧ a₂ = c₁ ∧ b₁ = d₂ ∧ b₂ = d₁) := fun h => hrow (Or.inr ⟨h.1, h.2.1⟩)
    have h3 : ¬(a₁ = c₁ ∧ a₂ = c₂ ∧ b₁ = d₂ ∧ b₂ = d₁) := fun h => hrow (Or.inl ⟨h.1, h.2.1⟩)
    have h4 : ¬(a₁ = c₂ ∧ a₂ = c₁ ∧ b₁ = d₁ ∧ b₂ = d₂) := fun h => hrow (Or.inr ⟨h.1, h.2.1⟩)
    simp [h1, h2, h3, h4]

private lemma frob_trace_sq_le_three_norm_sq (X : M3) :
    ‖X.trace‖ ^ 2 ≤ 3 * ‖X‖ ^ 2 := by
  have htr : ‖X.trace‖ ≤ ‖X 0 0‖ + ‖X 1 1‖ + ‖X 2 2‖ := by
    rw [Matrix.trace, Fin.sum_univ_three]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsq : (‖X 0 0‖ + ‖X 1 1‖ + ‖X 2 2‖) ^ 2 ≤ 3 * (‖X 0 0‖ ^ 2 + ‖X 1 1‖ ^ 2 + ‖X 2 2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖X 0 0‖ - ‖X 1 1‖), sq_nonneg (‖X 1 1‖ - ‖X 2 2‖), sq_nonneg (‖X 2 2‖ - ‖X 0 0‖)]
  have hdiag : ‖X 0 0‖ ^ 2 + ‖X 1 1‖ ^ 2 + ‖X 2 2‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 0 2‖, sq_nonneg ‖X 1 0‖,
      sq_nonneg ‖X 1 2‖, sq_nonneg ‖X 2 0‖, sq_nonneg ‖X 2 1‖]
  have h1 : ‖X.trace‖ ^ 2 ≤ (‖X 0 0‖ + ‖X 1 1‖ + ‖X 2 2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htr 2
  linarith

private lemma frob_norm_sq_eq_trace_star_mul (X : M3) :
    ‖X‖ ^ 2 = (star X * X).trace.re := by
  rw [frobenius_norm_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma frob_inner_le (A B : M3) :
    ‖(star A * B).trace‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have hsum : (star A * B).trace = ∑ p : Fin 3 × Fin 3, conj (A p.1 p.2) * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hsum]
  have hcs : (∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ * ‖B p.1 p.2‖) ^ 2 ≤
      (∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ ^ 2) * (∑ p : Fin 3 × Fin 3, ‖B p.1 p.2‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin 3 × Fin 3 => ‖conj (A p.1 p.2)‖)
      (fun p : Fin 3 × Fin 3 => ‖B p.1 p.2‖)
  have htri : ‖∑ p : Fin 3 × Fin 3, conj (A p.1 p.2) * B p.1 p.2‖ ≤
      ∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ * ‖B p.1 p.2‖ := by
    calc ‖∑ p : Fin 3 × Fin 3, conj (A p.1 p.2) * B p.1 p.2‖
        ≤ ∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2) * B p.1 p.2‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
  have hA : ∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq, Fintype.sum_prod_type]; simp
  have hB : ∑ p : Fin 3 × Fin 3, ‖B p.1 p.2‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [frobenius_norm_sq, Fintype.sum_prod_type]
  rw [hA, hB] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

set_option maxHeartbeats 800000 in
/-- **Sharp Quartic `SU(3)` Trace Moment Bound (`K = 3`):**
For ALL 3×3 complex matrices `A, B`:
`∫_{SU(3)} (Re Tr(v A))² (Re Tr(v B))² dμ ≤ (1 / 12) * ‖A‖_F² * ‖B‖_F²`
`= 3 * (∫ (Re Tr(v A))² dμ) * (∫ (Re Tr(v B))² dμ)`. -/
theorem su3_haar_re_trace_sq_mul_re_trace_sq_le (A B : M3) :
    (∫ v : G3, ((su3Mat v * A).trace.re) ^ 2 * ((su3Mat v * B).trace.re) ^ 2 ∂su3Haar) ≤
      (1 / 12 : ℝ) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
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
      rw [trace_as_prod_sum, trace_as_prod_sum, sum_mul_four]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ => by
      have hc : Continuous (fun v : G3 => (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
          su3Mat v p.2.2.1.1 p.2.2.1.2 * su3Mat v p.2.2.2.1 p.2.2.2.2) *
          (A p.1.2 p.1.1 * A p.2.1.2 p.2.1.1 * B p.2.2.1.2 p.2.2.1.1 * B p.2.2.2.2 p.2.2.2.1)) :=
        ((((entry_cont _ _).mul (entry_cont _ _)).mul (entry_cont _ _)).mul (entry_cont _ _)).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_mul_const, su3_haar_entry_four_zero, zero_mul]
  have h31_aux (C₁ C₂ C₃ C₄ : M3) :
      (∫ v : G3, (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
        (su3Mat v * C₃).trace * conj ((su3Mat v * C₄).trace) ∂su3Haar) = 0 := by
    have hexp (v : G3) : (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
        (su3Mat v * C₃).trace * conj ((su3Mat v * C₄).trace) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           su3Mat v p.2.2.1.1 p.2.2.1.2 * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 * C₃ p.2.2.1.2 p.2.2.1.1 * conj (C₄ p.2.2.2.2 p.2.2.2.1)) := by
      rw [trace_as_prod_sum, trace_as_prod_sum, trace_as_prod_sum, trace_as_prod_sum, map_sum, sum_mul_four]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ => by
      have hc : Continuous (fun v : G3 => (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
          su3Mat v p.2.2.1.1 p.2.2.1.2 * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 * C₃ p.2.2.1.2 p.2.2.1.1 * conj (C₄ p.2.2.2.2 p.2.2.2.1))) :=
        ((((entry_cont _ _).mul (entry_cont _ _)).mul (entry_cont _ _)).mul
          (Complex.continuous_conj.comp (entry_cont _ _))).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_mul_const, su3_haar_entry_three_conj_one_zero, zero_mul]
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
      rw [trace_as_prod_sum, trace_as_prod_sum, trace_as_prod_sum, trace_as_prod_sum, map_sum, map_sum, sum_mul_four]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul, map_mul]; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ => by
      have hc : Continuous (fun v : G3 => (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
          conj (su3Mat v p.2.2.1.1 p.2.2.1.2) * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (C₁ p.1.2 p.1.1 * C₂ p.2.1.2 p.2.1.1 * conj (D₁ p.2.2.1.2 p.2.2.1.1) * conj (D₂ p.2.2.2.2 p.2.2.2.1))) :=
        ((((entry_cont _ _).mul (entry_cont _ _)).mul
          (Complex.continuous_conj.comp (entry_cont _ _))).mul
          (Complex.continuous_conj.comp (entry_cont _ _))).mul continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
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
        rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
        simp
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => by ring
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
        rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
        simp
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => by ring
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
        rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
        simp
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
        rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
        simp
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
  have hAA : (star A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    have him : (star A * A).trace.im = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    apply Complex.ext
    · rw [frob_norm_sq_eq_trace_star_mul A, Complex.ofReal_re]
    · rw [him, Complex.ofReal_im]
  have hBB : (star B * B).trace = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    have him : (star B * B).trace.im = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    apply Complex.ext
    · rw [frob_norm_sq_eq_trace_star_mul B, Complex.ofReal_re]
    · rw [him, Complex.ofReal_im]
  have htrace_star (Z : M3) : (star Z).trace = conj Z.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
  have hBA_conj : (star A * B).trace = conj X.trace := by
    have hst : star X = star A * B := by dsimp [X]; simp [star_mul]
    rw [← hst, htrace_star]
  have htrY_norm : (A * star B * B * star A).trace.re = ‖Y‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace_star_mul Y]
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
    rw [frob_norm_sq_eq_trace_star_mul X]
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
      (((htrA.mul htrB).mul (Complex.continuous_conj.comp htrA)).mul
        (Complex.continuous_conj.comp htrB)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    rw [h, hI1, hAA, hBB, hBA_conj]
    have hXprod : (star B * A).trace * conj X.trace = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) := by
      change X.trace * conj X.trace = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hXprod]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, zero_div,
      zero_mul, sub_zero, htrY_norm, htrX_norm]
  have hre_I2 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace *
      conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)).re ∂su3Haar) =
      (1 / 4 : ℝ) * (X.trace * X.trace).re - (1 / 12 : ℝ) * (X * X).trace.re := by
    have hint : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace *
        conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)) su3Haar :=
      (((htrA.mul htrA).mul (Complex.continuous_conj.comp htrB)).mul
        (Complex.continuous_conj.comp htrB)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    rw [h, hI2, htrX2]
    change ((1 / 8 : ℂ) * (X.trace * X.trace + X.trace * X.trace) -
      (1 / 24 : ℂ) * ((X * X).trace + (X * X).trace)).re = _
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]
    norm_num
    ring
  have hre_40 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace *
      (su3Mat v * B).trace * (su3Mat v * B).trace).re ∂su3Haar) = 0 := by
    have hint : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace *
        (su3Mat v * B).trace * (su3Mat v * B).trace) su3Haar :=
      (((htrA.mul htrA).mul htrB).mul htrB).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa [h40] using Complex.reCLM.integral_comp_comm hint
  have hre_31a : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace *
      (su3Mat v * B).trace * conj ((su3Mat v * B).trace)).re ∂su3Haar) = 0 := by
    have hint : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace *
        (su3Mat v * B).trace * conj ((su3Mat v * B).trace)) su3Haar :=
      (((htrA.mul htrA).mul htrB).mul (Complex.continuous_conj.comp htrB)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa [h31_aux A A B B] using Complex.reCLM.integral_comp_comm hint
  have hre_31b : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * B).trace *
      (su3Mat v * B).trace * conj ((su3Mat v * A).trace)).re ∂su3Haar) = 0 := by
    have hint : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * B).trace *
        (su3Mat v * B).trace * conj ((su3Mat v * A).trace)) su3Haar :=
      (((htrA.mul htrB).mul htrB).mul (Complex.continuous_conj.comp htrA)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa [h31_aux A B B A] using Complex.reCLM.integral_comp_comm hint
  -- Assemble the exact real quartic integral `Q`
  have hQ_eq : (∫ v : G3, ((su3Mat v * A).trace.re) ^ 2 * ((su3Mat v * B).trace.re) ^ 2 ∂su3Haar) =
      (1 / 32 : ℝ) * ‖A‖ ^ 2 * ‖B‖ ^ 2 + (1 / 16 : ℝ) * (X.trace.re) ^ 2 -
      (1 / 96 : ℝ) * (‖Y‖ ^ 2 + ‖X‖ ^ 2 + (X * X).trace.re) := by
    simp_rw [halg]
    have hc1 : Continuous (fun v : G3 => 4 * ((su3Mat v * A).trace * (su3Mat v * B).trace *
        conj ((su3Mat v * A).trace) * conj ((su3Mat v * B).trace)).re) :=
      continuous_const.mul (Complex.continuous_re.comp (((htrA.mul htrB).mul
        (Complex.continuous_conj.comp htrA)).mul (Complex.continuous_conj.comp htrB)))
    have hc2 : Continuous (fun v : G3 => 2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
        conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)).re) :=
      continuous_const.mul (Complex.continuous_re.comp (((htrA.mul htrA).mul
        (Complex.continuous_conj.comp htrB)).mul (Complex.continuous_conj.comp htrB)))
    have hc3 : Continuous (fun v : G3 => 2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
        (su3Mat v * B).trace * (su3Mat v * B).trace).re) :=
      continuous_const.mul (Complex.continuous_re.comp (((htrA.mul htrA).mul htrB).mul htrB))
    have hc4 : Continuous (fun v : G3 => 4 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
        (su3Mat v * B).trace * conj ((su3Mat v * B).trace)).re) :=
      continuous_const.mul (Complex.continuous_re.comp (((htrA.mul htrA).mul htrB).mul
        (Complex.continuous_conj.comp htrB)))
    have hc5 : Continuous (fun v : G3 => 4 * ((su3Mat v * A).trace * (su3Mat v * B).trace *
        (su3Mat v * B).trace * conj ((su3Mat v * A).trace)).re) :=
      continuous_const.mul (Complex.continuous_re.comp (((htrA.mul htrB).mul htrB).mul
        (Complex.continuous_conj.comp htrA)))
    have hc12 : Continuous (fun v : G3 =>
        4 * ((su3Mat v * A).trace * (su3Mat v * B).trace *
          conj ((su3Mat v * A).trace) * conj ((su3Mat v * B).trace)).re +
        2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
          conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)).re) := hc1.add hc2
    have hc123 : Continuous (fun v : G3 =>
        4 * ((su3Mat v * A).trace * (su3Mat v * B).trace *
          conj ((su3Mat v * A).trace) * conj ((su3Mat v * B).trace)).re +
        2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
          conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)).re +
        2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
          (su3Mat v * B).trace * (su3Mat v * B).trace).re) := hc12.add hc3
    have hc1234 : Continuous (fun v : G3 =>
        4 * ((su3Mat v * A).trace * (su3Mat v * B).trace *
          conj ((su3Mat v * A).trace) * conj ((su3Mat v * B).trace)).re +
        2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
          conj ((su3Mat v * B).trace) * conj ((su3Mat v * B).trace)).re +
        2 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
          (su3Mat v * B).trace * (su3Mat v * B).trace).re +
        4 * ((su3Mat v * A).trace * (su3Mat v * A).trace *
          (su3Mat v * B).trace * conj ((su3Mat v * B).trace)).re) := hc123.add hc4
    rw [integral_div,
      integral_add (cont_int hc1234) (cont_int hc5),
      integral_add (cont_int hc123) (cont_int hc4),
      integral_add (cont_int hc12) (cont_int hc3),
      integral_add (cont_int hc1) (cont_int hc2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hre_I1, hre_I2, hre_40, hre_31a, hre_31b]
    have hXre2 : ‖X.trace‖ ^ 2 + (X.trace * X.trace).re = 2 * (X.trace.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]; ring
    linear_combination (1 / 32 : ℝ) * hXre2
  -- 4-line Hermitian decomposition bound: `‖Y‖² + ‖X‖² + Re Tr(X²) ≥ (Re Tr X)²`!
  let H : M3 := (1 / 2 : ℂ) • (X + star X)
  have hHstar : star H = H := by
    dsimp [H]
    rw [star_smul, star_add, star_star, add_comm]
    have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [h12]
  have hHnorm : 2 * ‖H‖ ^ 2 = ‖X‖ ^ 2 + (X * X).trace.re := by
    rw [frob_norm_sq_eq_trace_star_mul H, hHstar, frob_norm_sq_eq_trace_star_mul X]
    have hHH : H * H = (1 / 4 : ℂ) • (X * X + X * star X + star X * X + star X * star X) := by
      dsimp [H]
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add]
      have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [h14]
      congr 1; abel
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
    dsimp [H]
    rw [Matrix.trace_smul, Matrix.trace_add, htrace_star]
    simp [Complex.mul_re]; ring
  have hHbound : (2 / 3 : ℝ) * (X.trace.re) ^ 2 ≤ ‖X‖ ^ 2 + (X * X).trace.re := by
    have h1 := frob_trace_sq_le_three_norm_sq H
    have h2 : (X.trace.re) ^ 2 ≤ ‖H.trace‖ ^ 2 := by
      rw [← hHtr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg H.trace.im]
    linarith
  have hYbound : (1 / 3 : ℝ) * (X.trace.re) ^ 2 ≤ ‖Y‖ ^ 2 := by
    have h1 := frob_trace_sq_le_three_norm_sq Y
    have hYtr : Y.trace = X.trace := Matrix.trace_mul_comm A (star B)
    have h2 : (X.trace.re) ^ 2 ≤ ‖Y.trace‖ ^ 2 := by
      rw [hYtr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg X.trace.im]
    linarith
  have hXre_le : (X.trace.re) ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    have h1 : (X.trace.re) ^ 2 ≤ ‖X.trace‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg X.trace.im]
    have h2 := frob_inner_le B A
    change ‖X.trace‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖A‖ ^ 2 at h2
    linarith
  rw [hQ_eq]
  linarith

/-! ## 4. Sharp 4D `SU(3)` Single-Flip TV Contraction & Widened Unconditional Mass Gap (`β ≤ 0.235`) -/

/-- Exact lower bound on the real trace of any `SU(3)` matrix (`Re Tr(U) ≥ -3/2`),
obtained in one line from `su3_diag_psd_quad U 1 1 1`! -/
theorem su3_re_trace_ge_neg_three_halves (U : G3) : -(3 / 2 : ℝ) ≤ (su3Mat U).trace.re := by
  have h := su3_diag_psd_quad U 1 1 1
  have htr : (su3Mat U).trace.re = (su3Mat U 0 0).re + (su3Mat U 1 1).re + (su3Mat U 2 2).re := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  linarith

/-- Normalized real trace of any `SU(3)` element is bounded below by `-1 / 2`. -/
theorem su3_normalizedTrace_ge_neg_half (U : G3) : -(1 / 2 : ℝ) ≤ SU3Transfer.normalizedTrace U := by
  have h := su3_re_trace_ge_neg_three_halves U
  change -(1 / 2 : ℝ) ≤ (su3Mat U).trace.re / 3
  linarith

/-- Sharp second-order cubic+quartic `SU(3)` heat-bath amplification factor:
`su3SharpFactor β = 3 * (5 - 3 * β + exp (6 * β)) / (14 + 12 * β + 4 * exp (-3 * β))`. -/
def su3SharpFactor (β : ℝ) : ℝ :=
  3 * (5 - 3 * β + Real.exp (6 * β)) / (14 + 12 * β + 4 * Real.exp (-3 * β))

/-- Widened 4D `SU(3)` Dobrushin contraction row sum:
`su3RowSharp β = (3 * √6 / 2) * β * √(su3SharpFactor β)`.
Strictly `< 1` for every `0 ≤ β ≤ 47 / 200 = 0.235` (`su3RowSharp (47 / 200) ≈ 0.999225 < 1`). -/
def su3RowSharp (β : ℝ) : ℝ :=
  (3 * Real.sqrt 6 / 2) * β * Real.sqrt (su3SharpFactor β)

/-- Widened 4D `SU(3)` Dobrushin influence matrix entry on any periodic box `dims`. -/
def su3InfluenceSharp {dims : Axis → ℕ+} (β : ℝ) (e a : BoxEdge dims) : ℝ :=
  (β / (2 * Real.sqrt 6)) * Real.sqrt (su3SharpFactor β) * (boxNeighborIncidenceCount e a : ℝ)

theorem su3SharpFactor_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < su3SharpFactor β := by
  unfold su3SharpFactor
  have hnum : 0 < 3 * (5 - 3 * β + Real.exp (6 * β)) := by
    have he := Real.add_one_le_exp (6 * β)
    linarith
  have hden : 0 < 14 + 12 * β + 4 * Real.exp (-3 * β) := by
    have he := Real.exp_pos (-3 * β)
    linarith
  exact div_pos hnum hden

theorem su3SharpFactor_mono {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (h12 : β₁ ≤ β₂) :
    su3SharpFactor β₁ ≤ su3SharpFactor β₂ := by
  let N : ℝ → ℝ := fun t => 5 - 3 * t + Real.exp (6 * t)
  let D : ℝ → ℝ := fun t => 14 + 12 * t + 4 * Real.exp (-3 * t)
  have hDpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < D t := fun t ht => by
    have h0 : 0 ≤ t := ht
    have he := Real.exp_pos (-3 * t)
    dsimp [D]; linarith
  have hdN (t : ℝ) : HasDerivAt N (-3 + 6 * Real.exp (6 * t)) t := by
    have he := (Real.hasDerivAt_exp (6 * t)).comp t ((hasDerivAt_id t).const_mul 6)
    have h := ((hasDerivAt_const t (5 : ℝ)).sub ((hasDerivAt_id t).const_mul 3)).add he
    exact h.congr_deriv (by ring)
  have hdD (t : ℝ) : HasDerivAt D (12 - 12 * Real.exp (-3 * t)) t := by
    have he := (Real.hasDerivAt_exp (-3 * t)).comp t ((hasDerivAt_id t).const_mul (-3))
    have h := ((hasDerivAt_const t (14 : ℝ)).add ((hasDerivAt_id t).const_mul 12)).add (he.const_mul 4)
    exact h.congr_deriv (by ring)
  have hf_eq (t : ℝ) : su3SharpFactor t = 3 * (N t / D t) := by
    unfold su3SharpFactor; dsimp [N, D]; ring
  rw [hf_eq β₁, hf_eq β₂]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hmono : MonotoneOn (fun t => N t / D t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => ((hdN t).div (hdD t) (hDpos t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht => ((hdN t).div (hdD t) (hDpos t (interior_subset ht)).ne').differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hDt := hDpos t ht.le
    change 0 ≤ deriv (N / D) t
    rw [((hdN t).div (hdD t) hDt.ne').deriv]
    apply div_nonneg _ (sq_nonneg _)
    have heprod : Real.exp (6 * t) * Real.exp (-3 * t) = Real.exp (3 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he6 : 1 ≤ Real.exp (6 * t) := Real.one_le_exp (by linarith)
    have he3 : 1 ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith)
    have hem3_pos : 0 < Real.exp (-3 * t) := Real.exp_pos _
    have hem3_le : Real.exp (-3 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hident : (-3 + 6 * Real.exp (6 * t)) * D t - N t * (12 - 12 * Real.exp (-3 * t)) =
        72 * Real.exp (6 * t) + 36 * t * (2 * Real.exp (6 * t) - Real.exp (-3 * t)) +
        36 * (Real.exp (6 * t) * Real.exp (-3 * t)) + 48 * Real.exp (-3 * t) - 102 := by
      dsimp [N, D]; ring
    rw [hident, heprod]
    nlinarith
  exact hmono h1 (h1.trans h12) h12

theorem su3RowSharp_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ su3RowSharp β := by
  unfold su3RowSharp; positivity

theorem su3RowSharp_pos {β : ℝ} (hβ : 0 < β) : 0 < su3RowSharp β := by
  unfold su3RowSharp
  have h1 : 0 < Real.sqrt (su3SharpFactor β) := Real.sqrt_pos.mpr (su3SharpFactor_pos hβ.le)
  positivity

theorem su3RowSharp_mono {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (h12 : β₁ ≤ β₂) :
    su3RowSharp β₁ ≤ su3RowSharp β₂ := by
  unfold su3RowSharp
  have h2 : 0 ≤ β₂ := h1.trans h12
  have hfac : Real.sqrt (su3SharpFactor β₁) ≤ Real.sqrt (su3SharpFactor β₂) :=
    Real.sqrt_le_sqrt (su3SharpFactor_mono h1 h12)
  have hmul : (3 * Real.sqrt 6 / 2) * β₁ ≤ (3 * Real.sqrt 6 / 2) * β₂ :=
    mul_le_mul_of_nonneg_left h12 (by positivity)
  exact mul_le_mul hmul hfac (Real.sqrt_nonneg _) (by positivity)

theorem su3InfluenceSharp_nonneg {dims : Axis → ℕ+} {β : ℝ} (hβ : 0 ≤ β) (e a : BoxEdge dims) :
    0 ≤ su3InfluenceSharp β e a := by
  unfold su3InfluenceSharp; positivity

theorem su3InfluenceSharp_row {dims : Axis → ℕ+} (hdims : ∀ μ, 1 < (dims μ).val)
    (β : ℝ) (e : BoxEdge dims) :
    ∑ a : BoxEdge dims, su3InfluenceSharp β e a = su3RowSharp β := by
  simp only [su3InfluenceSharp, ← Finset.mul_sum, box_incidence_row hdims, su3RowSharp]
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h6]
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem su3InfluenceSharp_self {dims : Axis → ℕ+} (hdims : ∀ μ, 1 < (dims μ).val)
    (β : ℝ) (e : BoxEdge dims) :
    su3InfluenceSharp β e e = 0 := by
  simp [su3InfluenceSharp, box_incidence_self hdims]

/-- **Explicit Rigorous Witness (`β = 47 / 200 = 0.235`):**
`su3RowSharp (47 / 200) < 1`, unconditionally widening the 4D `SU(3)` strong-coupling
full-Hilbert-space mass-gap window by `+42.4%` over Wave 2 (`0.165`) and strictly surpassing
Paper #341's polymer radius (`0.233`). -/
theorem su3RowSharp_at_0235_lt_one : su3RowSharp (47 / 200) < 1 := by
  have he_half_hi : Real.exp (141 / 200 : ℝ) ≤ 202387 / 100000 := by
    have h := Real.exp_bound (x := 141 / 200) (n := 8) (by norm_num) (by norm_num)
    rw [abs_le] at h
    have h2 := h.2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
    norm_num at h2
    linarith
  have he6_hi : Real.exp (6 * (47 / 200 : ℝ)) ≤ 40961 / 10000 := by
    have hsplit : Real.exp (6 * (47 / 200 : ℝ)) = Real.exp (141 / 200 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hsq : Real.exp (141 / 200 : ℝ) ^ 2 ≤ (202387 / 100000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le he_half_hi 2
    linarith [show (202387 / 100000 : ℝ) ^ 2 ≤ 40961 / 10000 by norm_num]
  have hem3_lo : (4940 / 10000 : ℝ) ≤ Real.exp (-3 * (47 / 200 : ℝ)) := by
    have h := Real.exp_bound (x := -(141 / 200)) (n := 8) (by norm_num) (by norm_num)
    rw [abs_le] at h
    have h1 := h.1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    norm_num at h1
    have heq : -3 * (47 / 200 : ℝ) = -(141 / 200 : ℝ) := by norm_num
    rw [heq]; linarith
  have hfac_hi : su3SharpFactor (47 / 200) ≤
      3 * (5 - 3 * (47 / 200 : ℝ) + 40961 / 10000) / (14 + 12 * (47 / 200 : ℝ) + 4 * (4940 / 10000)) := by
    unfold su3SharpFactor
    have hnum_nn : 0 ≤ 3 * (5 - 3 * (47 / 200 : ℝ) + Real.exp (6 * (47 / 200 : ℝ))) := by
      have := Real.exp_pos (6 * (47 / 200 : ℝ)); linarith
    have hden_pos : 0 < 14 + 12 * (47 / 200 : ℝ) + 4 * (4940 / 10000 : ℝ) := by norm_num
    exact div_le_div₀ (by linarith [Real.exp_pos (6 * (6 / 25 : ℝ))]) (by linarith) hden_pos (by linarith)
  have hsq_lt : (su3RowSharp (47 / 200)) ^ 2 < 1 := by
    unfold su3RowSharp
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (su3SharpFactor_pos (by norm_num)).le]
    nlinarith [hfac_hi]
  have hnn : 0 ≤ su3RowSharp (47 / 200) := su3RowSharp_nonneg (by norm_num)
  nlinarith

theorem su3RowSharp_lt_one_of_le_0235 {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 47 / 200) :
    su3RowSharp β < 1 :=
  lt_of_le_of_lt (su3RowSharp_mono hβ0 hβ) su3RowSharp_at_0235_lt_one

theorem su3RowSharp_at_0233_lt_one : su3RowSharp (233 / 1000) < 1 :=
  su3RowSharp_lt_one_of_le_0235 (by norm_num) (by norm_num)

/-! ### Minkowski `L²` Triangle Inequality & Sharp Single-Flip TV Contraction -/

private lemma integral_mul_le_sqrt_mul_sqrt (ν : Measure G3) [IsProbabilityMeasure ν]
    {g h : G3 → ℝ} (hg : Continuous g) (hh : Continuous h) :
    ∫ x, g x * h x ∂ν ≤ Real.sqrt (∫ x, g x ^ 2 ∂ν) * Real.sqrt (∫ x, h x ^ 2 ∂ν) := by
  let A : ℝ := ∫ x, g x ^ 2 ∂ν
  let B : ℝ := ∫ x, g x * h x ∂ν
  let C : ℝ := ∫ x, h x ^ 2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun x => sq_nonneg _
  have hint_g2 : Integrable (fun x => g x ^ 2) ν :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_gh : Integrable (fun x => g x * h x) ν :=
    (hg.mul hh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_h2 : Integrable (fun x => h x ^ 2) ν :=
    (hh.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hnn : 0 ≤ ∫ x, (t * g x - h x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    have hexp (x : G3) : (t * g x - h x) ^ 2 = (t ^ 2 * g x ^ 2 - 2 * t * (g x * h x)) + h x ^ 2 := by ring
    simp_rw [hexp] at hnn
    have h1 : Integrable (fun x => t ^ 2 * g x ^ 2 - 2 * t * (g x * h x)) ν :=
      (hint_g2.const_mul (t ^ 2)).sub (hint_gh.const_mul (2 * t))
    rw [integral_add h1 hint_h2, integral_sub (hint_g2.const_mul (t ^ 2)) (hint_gh.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have h := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub] at h
        have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp [hApos.ne']; ring
      rw [hsimp] at h
      have hle : B ^ 2 / A ≤ C := by linarith
      rwa [div_le_iff₀ hApos, mul_comm] at hle
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hB2

private lemma sqrt_integral_add_sq_le (ν : Measure G3) [IsProbabilityMeasure ν]
    {g h : G3 → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Real.sqrt (∫ x, (g x + h x) ^ 2 ∂ν) ≤
      Real.sqrt (∫ x, g x ^ 2 ∂ν) + Real.sqrt (∫ x, h x ^ 2 ∂ν) := by
  have hint_g2 : Integrable (fun x => g x ^ 2) ν :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_gh : Integrable (fun x => g x * h x) ν :=
    (hg.mul hh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_h2 : Integrable (fun x => h x ^ 2) ν :=
    (hh.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g2_2gh : Integrable (fun x => g x ^ 2 + 2 * (g x * h x)) ν :=
    ((hg.pow 2).add (continuous_const.mul (hg.mul hh))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp (x : G3) : (g x + h x) ^ 2 = (g x ^ 2 + 2 * (g x * h x)) + h x ^ 2 := by ring
  have hsum : ∫ x, (g x + h x) ^ 2 ∂ν =
      (∫ x, g x ^ 2 ∂ν) + 2 * (∫ x, g x * h x ∂ν) + (∫ x, h x ^ 2 ∂ν) := by
    simp_rw [hexp]
    rw [integral_add hint_g2_2gh hint_h2,
      integral_add hint_g2 (hint_gh.const_mul 2), integral_const_mul]
  have hcs := integral_mul_le_sqrt_mul_sqrt ν hg hh
  have hA : 0 ≤ ∫ x, g x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have hC : 0 ≤ ∫ x, h x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hsum, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC]
  linarith

private lemma sqrt_integral_sum_sq_le {ι : Type*} (s : Finset ι)
    (f : ι → G3 → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (ν : Measure G3) [IsProbabilityMeasure ν] :
    Real.sqrt (∫ x, (∑ i ∈ s, f i x) ^ 2 ∂ν) ≤ ∑ i ∈ s, Real.sqrt (∫ x, (f i x) ^ 2 ∂ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : Continuous (fun x => ∑ j ∈ s, f j x) :=
      continuous_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hrew : (fun x => (∑ j ∈ insert i s, f j x) ^ 2) = fun x => (f i x + ∑ j ∈ s, f j x) ^ 2 := by
      funext x; rw [Finset.sum_insert hi]
    rw [hrew, Finset.sum_insert hi]
    exact (sqrt_integral_add_sq_le ν hfi hfs).trans
      (add_le_add le_rfl (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma cHigh_cLow_ratio_le {β s : ℝ} (hβ : 0 < β) (hs0 : 0 ≤ s) (hs : s ≤ 2 * β ^ 2) :
    (1 + β / 2 + 3 * cHigh β * s) / (1 + cLow β * s) ≤ su3SharpFactor β := by
  have ⟨hcH_gt, _⟩ := exp_upper_coeff_bounds (b := 6 * β) (by positivity)
  have ⟨hcL_gt, hcL_lt⟩ := exp_lower_coeff_bounds (a := 3 * β) (by positivity)
  have hcH_eq : cHigh β = (Real.exp (6 * β) - 1 - 6 * β) / (6 * β) ^ 2 := by unfold cHigh; ring
  have hcL_eq : cLow β = (Real.exp (-(3 * β)) - 1 + 3 * β) / (3 * β) ^ 2 := by
    unfold cLow
    rw [show -3 * β = -(3 * β) by ring, show (3 * β) ^ 2 = 9 * β ^ 2 by ring]
  have hcH_half : 1 / 2 < cHigh β := by rw [hcH_eq]; exact hcH_gt
  have hcL_pos : 0 < cLow β := by
    rw [hcL_eq]
    have he := Real.exp_pos (-(3 * β))
    linarith
  have hcL_half : cLow β < 1 / 2 := by rw [hcL_eq]; exact hcL_lt
  have hslope : (1 + β / 2) * cLow β < 3 * cHigh β := by
    by_cases h4 : β ≤ 4
    · nlinarith
    · push Not at h4
      have he1 : Real.exp (-3 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hcL_inv : cLow β < 1 / (3 * β) := by
        unfold cLow
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h1 : (1 + β / 2) * cLow β < (1 + β / 2) * (1 / (3 * β)) :=
        mul_lt_mul_of_pos_left hcL_inv (by linarith)
      have h2 : (1 + β / 2) * (1 / (3 * β)) < 1 / 4 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hden_s : 0 < 1 + cLow β * s := by nlinarith
  have hden_2 : 0 < 1 + cLow β * (2 * β ^ 2) := by nlinarith [sq_pos_of_pos hβ]
  have hfrac_le : (1 + β / 2 + 3 * cHigh β * s) / (1 + cLow β * s) ≤
      (1 + β / 2 + 3 * cHigh β * (2 * β ^ 2)) / (1 + cLow β * (2 * β ^ 2)) := by
    rw [div_le_div_iff₀ hden_s hden_2]
    nlinarith
  have hident : (1 + β / 2 + 3 * cHigh β * (2 * β ^ 2)) / (1 + cLow β * (2 * β ^ 2)) =
      su3SharpFactor β := by
    unfold cHigh cLow su3SharpFactor
    have hb2 : β ^ 2 ≠ 0 := (sq_pos_of_pos hβ).ne'
    have hden_ne : 14 + 12 * β + 4 * Real.exp (-3 * β) ≠ 0 := by
      have := Real.exp_pos (-3 * β); linarith
    have hnum_eq : 1 + β / 2 + 3 * ((Real.exp (6 * β) - 1 - 6 * β) / (36 * β ^ 2)) * (2 * β ^ 2) =
        (5 - 3 * β + Real.exp (6 * β)) / 6 := by
      field_simp [hb2]; ring
    have hden_eq : 1 + ((Real.exp (-3 * β) - 1 + 3 * β) / (9 * β ^ 2)) * (2 * β ^ 2) =
        (14 + 12 * β + 4 * Real.exp (-3 * β)) / 18 := by
      field_simp [hb2]; ring
    rw [hnum_eq, hden_eq]
    field_simp [hden_ne]
    ring
  rwa [hident] at hfrac_le

private lemma integral_tilted_eq_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h f : Ω → ℝ}
    (hh_meas : Measurable h) (hexp_int : Integrable (fun x => Real.exp (h x)) μ) :
    (∫ x, f x ∂(μ.tilted h)) =
      (∫ x, Real.exp (h x) * f x ∂μ) / (∫ y, Real.exp (h y) ∂μ) := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := integral_exp_pos hexp_int
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh_meas).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]

private lemma boxStaple_eq_of_neighbor_absent {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) (U : BoxConfig dims) (e a : BoxEdge dims) (g' : G3)
    (p : BoxFace dims) (hp : p ∈ boxIncidentFaces e)
    (habs : ∀ j : Fin 3, (boxNeighbor e p j).1 ≠ a) :
    boxStaple (Function.update (Function.update U a g') e 1) e p =
      boxStaple (Function.update U e 1) e p := by
  unfold boxStaple
  have htr (j : Fin 3) :
      (if (boxNeighbor e p j).2 then ((Function.update (Function.update U a g') e 1) (boxNeighbor e p j).1)⁻¹
        else (Function.update (Function.update U a g') e 1) (boxNeighbor e p j).1) =
      (if (boxNeighbor e p j).2 then ((Function.update U e 1) (boxNeighbor e p j).1)⁻¹
        else (Function.update U e 1) (boxNeighbor e p j).1) := by
    have hne_e : (boxNeighbor e p j).1 ≠ e := box_neighbor_ne_self hdims hp j
    have hne_a : (boxNeighbor e p j).1 ≠ a := habs j
    simp [Function.update_of_ne hne_e, Function.update_of_ne hne_a]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (htr 0) (htr 1)) (htr 2)

set_option maxHeartbeats 1200000 in
/-- **Core Theorem (Sharp Single-Flip `SU(3)` Heat-Bath TV Contraction):**
Using the exact cubic and quartic `SU(3)` Weingarten bounds + Minkowski decomposition over
the 6 incident plaquettes, flipping a single neighbor link `a` changes the single-link 4D
`SU(3)` heat-bath expectation of any continuous `f : G3 → ℝ` with oscillation `≤ D` by at most
`D * su3InfluenceSharp β e a`, for EVERY unfixed box `dims` with `dims μ ≥ 2` and EVERY `β ≥ 0`. -/
theorem su3_sharp_heatBath_single_flip_diff {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    (U : BoxConfig dims) (e a : BoxEdge dims) (g' : G3)
    (f : G3 → ℝ) (hf : Continuous f) {D : ℝ} (hD : 0 ≤ D) (hosc : ∀ u w, |f u - f w| ≤ D) :
    |∫ v, f v ∂boxHeatBath β U e - ∫ v, f v ∂boxHeatBath β (Function.update U a g') e| ≤
      D * su3InfluenceSharp β e a := by
  by_cases hβ0 : β = 0
  · subst hβ0
    have h0U : boxHeatBath 0 U e = su3Haar := by
      rw [boxHeatBath_eq_tilt hdims 0 U e]
      simp [Measure.tilted]
    have h0V : boxHeatBath 0 (Function.update U a g') e = su3Haar := by
      rw [boxHeatBath_eq_tilt hdims 0 (Function.update U a g') e]
      simp [Measure.tilted]
    rw [h0U, h0V, sub_self, abs_zero]
    exact mul_nonneg hD (su3InfluenceSharp_nonneg le_rfl e a)
  have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
  by_cases hae : a = e
  · subst hae
    have hsame : boxHeatBath β (Function.update U a g') a = boxHeatBath β U a := by
      unfold boxHeatBath; simp only [Function.update_idem]
    rw [hsame, sub_self, abs_zero]
    exact mul_nonneg hD (su3InfluenceSharp_nonneg hβ a a)
  let V := Function.update U a g'
  let hU : G3 → ℝ := fun v => β * boxFieldProjection U e v
  let hV : G3 → ℝ := fun v => β * boxFieldProjection V e v
  let Δ : G3 → ℝ := fun v => hV v - hU v
  let μU : Measure G3 := boxHeatBath β U e
  let μV : Measure G3 := boxHeatBath β V e
  haveI : IsProbabilityMeasure μU := boxHeatBath_probability β U e
  haveI : IsProbabilityMeasure μV := boxHeatBath_probability β V e
  have hμU_eq : μU = su3Haar.tilted hU := boxHeatBath_eq_tilt hdims β U e
  have hμV_eq : μV = su3Haar.tilted hV := boxHeatBath_eq_tilt hdims β V e
  have hU_cont : Continuous hU := continuous_const.mul ((Complex.continuous_re.comp
    ((su3Mat_continuous.mul continuous_const).matrix_trace)).div_const _)
  have hV_cont : Continuous hV := continuous_const.mul ((Complex.continuous_re.comp
    ((su3Mat_continuous.mul continuous_const).matrix_trace)).div_const _)
  have hΔ_cont : Continuous Δ := hV_cont.sub hU_cont
  have hU_bdd (v : G3) : |hU v| ≤ 6 * β := by
    rw [abs_mul, abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left (box_fieldProjection_abs_le_six U e v) hβ).trans_eq (mul_comm _ _)
  have hV_bdd (v : G3) : |hV v| ≤ 6 * β := by
    rw [abs_mul, abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left (box_fieldProjection_abs_le_six V e v) hβ).trans_eq (mul_comm _ _)
  have hΔ_bdd (v : G3) : |Δ v| ≤ 12 * β := by
    calc |hV v - hU v| ≤ |hV v| + |hU v| := abs_sub _ _
      _ ≤ 6 * β + 6 * β := add_le_add (hV_bdd v) (hU_bdd v)
      _ = 12 * β := by ring
  have hproj_ge (W : BoxConfig dims) (v : G3) : -(3 : ℝ) ≤ boxFieldProjection W e v := by
    have hsum : boxFieldProjection W e v =
        ∑ p ∈ boxIncidentFaces e, SU3Transfer.normalizedTrace (v * boxStaple (Function.update W e 1) e p) := by
      simp only [boxFieldProjection, boxStapleMatrix, Finset.mul_sum, Matrix.trace_sum,
        Complex.re_sum, Finset.sum_div, SU3Transfer.normalizedTrace]; rfl
    rw [hsum]
    calc -(3 : ℝ) = -(1 / 2 : ℝ) * 6 := by ring
      _ ≤ -(1 / 2 : ℝ) * ((boxIncidentFaces e).card : ℝ) := by
            have hc : ((boxIncidentFaces e).card : ℝ) ≤ 6 := by exact_mod_cast box_incident_faces_le_six e
            linarith
      _ = ∑ _p ∈ boxIncidentFaces e, (-(1 / 2 : ℝ)) := by simp [mul_comm]
      _ ≤ ∑ p ∈ boxIncidentFaces e, SU3Transfer.normalizedTrace (v * boxStaple (Function.update W e 1) e p) :=
            Finset.sum_le_sum fun p _ => su3_normalizedTrace_ge_neg_half _
  have hU_ge (v : G3) : -(3 * β) ≤ hU v := by
    have := mul_le_mul_of_nonneg_left (hproj_ge U v) hβ; dsimp [hU]; linarith
  have hV_ge (v : G3) : -(3 * β) ≤ hV v := by
    have := mul_le_mul_of_nonneg_left (hproj_ge V v) hβ; dsimp [hV]; linarith
  let σ : ℝ := (boxNeighborIncidenceCount e a : ℝ) * (β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)
  have hσ_nn : 0 ≤ σ := by unfold σ; positivity
  -- Apply `WilsonPolymer.gibbs_tilt_tv_le_half_sup_sqrt_var` to `μU` and `Δ`!
  have hTV : (1 / 2 : ℝ) * ∫ x, |Real.exp (Δ x) / (∫ y, Real.exp (Δ y) ∂μU) - 1| ∂μU ≤
      (1 / 2 : ℝ) * σ := by
    refine WilsonPolymer.gibbs_tilt_tv_le_half_sup_sqrt_var (μ := μU) (V := Δ)
      (M := 12 * β) (σ := σ) (by positivity) hσ_nn hΔ_cont.measurable hΔ_bdd ?_
    intro t ht
    dsimp only
    set Zt : ℝ := ∫ y, Real.exp (t * Δ y) ∂μU
    set mt : ℝ := (∫ y, Δ y * Real.exp (t * Δ y) ∂μU) / Zt
    have hZt_pos : 0 < Zt := integral_exp_pos
      ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    -- Step A: `Var ≤ E[Δ²]`
    have hvar_le : ∫ x, (Δ x - mt) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU ≤
        ∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU := by
      have hint_p : Integrable (fun x => Real.exp (t * Δ x) / Zt) μU :=
        ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_dp : Integrable (fun x => Δ x * (Real.exp (t * Δ x) / Zt)) μU :=
        (hΔ_cont.mul ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).div_const _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_d2p : Integrable (fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt)) μU :=
        ((hΔ_cont.pow 2).mul ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).div_const _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_sub : Integrable (fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) -
          2 * mt * (Δ x * (Real.exp (t * Δ x) / Zt))) μU :=
        hint_d2p.sub (hint_dp.const_mul (2 * mt))
      have hint_m2p : Integrable (fun x => mt ^ 2 * (Real.exp (t * Δ x) / Zt)) μU :=
        hint_p.const_mul (mt ^ 2)
      have hint_2dp : Integrable (fun x => 2 * mt * (Δ x * (Real.exp (t * Δ x) / Zt))) μU :=
        hint_dp.const_mul (2 * mt)
      have hexp_sq (x : G3) : (Δ x - mt) ^ 2 * (Real.exp (t * Δ x) / Zt) =
          ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) - 2 * mt * (Δ x * (Real.exp (t * Δ x) / Zt))) +
          mt ^ 2 * (Real.exp (t * Δ x) / Zt) := by ring
      simp_rw [hexp_sq]
      rw [integral_add hint_sub hint_m2p,
        integral_sub hint_d2p hint_2dp, integral_const_mul, integral_const_mul]
      have hp1 : ∫ x, Real.exp (t * Δ x) / Zt ∂μU = 1 := by rw [integral_div, div_self hZt_pos.ne']
      have hdp : ∫ x, Δ x * (Real.exp (t * Δ x) / Zt) ∂μU = mt := by
        simp_rw [mul_div_assoc', integral_div]; rfl
      rw [hp1, hdp]
      nlinarith [sq_nonneg mt]
    apply hvar_le.trans
    -- Step B: Write `∫ Δ² dν_t` with `ν_t = su3Haar.tilted ht_fn`!
    let ht_fn : G3 → ℝ := fun x => hU x + t * Δ x
    have hht_cont : Continuous ht_fn := hU_cont.add (continuous_const.mul hΔ_cont)
    let νt : Measure G3 := su3Haar.tilted ht_fn
    have hht_exp_int : Integrable (fun y => Real.exp (ht_fn y)) su3Haar :=
      cont_int (Real.continuous_exp.comp hht_cont)
    have hht_Zpos : 0 < ∫ y, Real.exp (ht_fn y) ∂su3Haar := integral_exp_pos hht_exp_int
    haveI : IsProbabilityMeasure νt := by
      refine ⟨?_⟩
      unfold νt Measure.tilted
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hnn (x : G3) : 0 ≤ Real.exp (ht_fn x) / ∫ y, Real.exp (ht_fn y) ∂su3Haar :=
        div_nonneg (Real.exp_pos _).le hht_Zpos.le
      rw [← ofReal_integral_eq_lintegral_ofReal (hht_exp_int.div_const _) (ae_of_all _ hnn),
        integral_div, div_self hht_Zpos.ne', ENNReal.ofReal_one]
    have hZU_pos : 0 < ∫ y, Real.exp (hU y) ∂su3Haar :=
      integral_exp_pos (cont_int (Real.continuous_exp.comp hU_cont))
    have hexpU_int : Integrable (fun y => Real.exp (hU y)) su3Haar :=
      cont_int (Real.continuous_exp.comp hU_cont)
    have hZt_haar : Zt = (∫ y, Real.exp (ht_fn y) ∂su3Haar) / (∫ y, Real.exp (hU y) ∂su3Haar) := by
      rw [show Zt = ∫ y, Real.exp (t * Δ y) ∂(su3Haar.tilted hU) by rw [← hμU_eq]]
      rw [integral_tilted_eq_sharp (f := fun y => Real.exp (t * Δ y)) hU_cont.measurable hexpU_int]
      congr 1; refine integral_congr_ae (.of_forall fun y => (Real.exp_add (hU y) (t * Δ y)).symm)
    have hE_eq : (∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU) = ∫ x, (Δ x) ^ 2 ∂νt := by
      rw [show (∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU) =
          ∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂(su3Haar.tilted hU) by rw [← hμU_eq]]
      rw [integral_tilted_eq_sharp (f := fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt))
        hU_cont.measurable hexpU_int]
      have hsimp : (∫ x, Real.exp (hU x) * ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt)) ∂su3Haar) =
          (∫ x, Real.exp (ht_fn x) * (Δ x) ^ 2 ∂su3Haar) / Zt := by
        rw [← integral_div]
        refine integral_congr_ae (.of_forall fun x => ?_)
        have he : Real.exp (hU x) * Real.exp (t * Δ x) = Real.exp (ht_fn x) := (Real.exp_add _ _).symm
        calc Real.exp (hU x) * ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt))
            = (Real.exp (hU x) * Real.exp (t * Δ x)) * (Δ x) ^ 2 / Zt := by ring
          _ = Real.exp (ht_fn x) * (Δ x) ^ 2 / Zt := by rw [he]
      rw [hsimp, hZt_haar, integral_tilted_eq_sharp (f := fun x => (Δ x) ^ 2) hht_cont.measurable hht_exp_int]
      field_simp [hht_Zpos.ne', hZU_pos.ne']
    rw [hE_eq]
    -- Step C: Decompose `Δ = ∑ p ∈ boxIncidentFaces e, Δp p` and bound via Minkowski `L²`!
    let W1 : BoxFace dims → G3 := fun p => boxStaple (Function.update U e 1) e p
    let W2 : BoxFace dims → G3 := fun p => boxStaple (Function.update V e 1) e p
    let Δp : BoxFace dims → G3 → ℝ := fun p v =>
      (β / 3) * (su3Mat v * (su3Mat (W2 p) - su3Mat (W1 p))).trace.re
    have hΔp_cont (p : BoxFace dims) : Continuous (Δp p) :=
      continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
    have hΔ_decomp (v : G3) : Δ v = ∑ p ∈ boxIncidentFaces e, Δp p v := by
      have h1 : Δ v = (β / 3) * (su3Mat v * (boxStapleMatrix V e - boxStapleMatrix U e)).trace.re := by
        simp only [Δ, hU, hV, boxFieldProjection, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
      rw [h1]
      unfold boxStapleMatrix
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    have hMink : Real.sqrt (∫ v, (Δ v) ^ 2 ∂νt) ≤ ∑ p ∈ boxIncidentFaces e, Real.sqrt (∫ v, (Δp p v) ^ 2 ∂νt) := by
      simp_rw [hΔ_decomp]
      exact sqrt_integral_sum_sq_le (boxIncidentFaces e) Δp (fun p _ => hΔp_cont p) νt
    -- Bounds on `ht_fn` and its Haar variance `s`
    let Mt : M3 := (((1 - t : ℝ) : ℂ) • boxStapleMatrix U e) + ((t : ℝ) : ℂ) • boxStapleMatrix V e
    have hht_mat (v : G3) : ht_fn v = (β / 3) * (su3Mat v * Mt).trace.re := by
      simp only [ht_fn, Δ, hU, hV, Mt, boxFieldProjection, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hht_le (v : G3) : ht_fn v ≤ 6 * β := by
      have h1 : ht_fn v = (1 - t) * hU v + t * hV v := by dsimp [ht_fn, Δ]; ring
      rw [h1]; nlinarith [ht.1, ht.2, (abs_le.mp (hU_bdd v)).2, (abs_le.mp (hV_bdd v)).2]
    have hht_ge (v : G3) : -(3 * β) ≤ ht_fn v := by
      have h1 : ht_fn v = (1 - t) * hU v + t * hV v := by dsimp [ht_fn, Δ]; ring
      rw [h1]; nlinarith [ht.1, ht.2, hU_ge v, hV_ge v]
    have hht_mean0 : (∫ v, ht_fn v ∂su3Haar) = 0 := by
      simp_rw [hht_mat, integral_const_mul, su3_haar_re_trace_zero, mul_zero]
    let s : ℝ := ∫ v, (ht_fn v) ^ 2 ∂su3Haar
    have hs_eq : s = (β ^ 2 / 54) * ‖Mt‖ ^ 2 := by
      have hsq (v : G3) : (ht_fn v) ^ 2 = (β / 3) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2 := by
        rw [hht_mat, mul_pow]
      dsimp [s]; simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq]; ring
    have hs_nn : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
    have hMt_norm : ‖Mt‖ ≤ 6 * Real.sqrt 3 := by
      have hmat_norm (W : BoxConfig dims) : ‖boxStapleMatrix W e‖ ≤ 6 * Real.sqrt 3 := by
        unfold boxStapleMatrix
        apply (norm_sum_le _ _).trans
        calc ∑ p ∈ boxIncidentFaces e, ‖su3Mat (boxStaple (Function.update W e 1) e p)‖
            = ∑ _p ∈ boxIncidentFaces e, Real.sqrt 3 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                have h3 : ‖su3Mat (boxStaple (Function.update W e 1) e p)‖ ^ 2 = 3 := by
                  rw [frob_norm_sq_eq_trace_star_mul, (su3Mat_unitary _).1, Matrix.trace_one, Fintype.card_fin]
                  simp
                have := congrArg Real.sqrt h3
                rwa [Real.sqrt_sq (norm_nonneg _)] at this
          _ = ((boxIncidentFaces e).card : ℝ) * Real.sqrt 3 := by simp
          _ ≤ 6 * Real.sqrt 3 := mul_le_mul_of_nonneg_right
                (by exact_mod_cast box_incident_faces_le_six e) (Real.sqrt_nonneg 3)
      dsimp [Mt]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      apply (norm_add_le _ _).trans
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      nlinarith [hmat_norm U, hmat_norm V, ht.1, ht.2]
    have hs_le : s ≤ 2 * β ^ 2 := by
      rw [hs_eq]
      have hsq : ‖Mt‖ ^ 2 ≤ (6 * Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMt_norm 2
      have h3 : (6 * Real.sqrt 3) ^ 2 = 108 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h3] at hsq
      nlinarith [sq_nonneg β]
    -- Lower bound on denominator `∫ exp(ht_fn) ∂su3Haar ≥ 1 + cLow β * s`
    have hden_ge : 1 + cLow β * s ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar := by
      have hlow_pt (y : G3) : 1 + ht_fn y + cLow β * (ht_fn y) ^ 2 ≤ Real.exp (ht_fn y) := by
        have h := exp_ge_quad_lower (a := 3 * β) (by positivity) (hht_ge y)
        have hc : (Real.exp (-(3 * β)) - 1 + 3 * β) / (3 * β) ^ 2 = cLow β := by
          unfold cLow; rw [show -3 * β = -(3 * β) by ring, show (3 * β) ^ 2 = 9 * β ^ 2 by ring]
        rwa [hc] at h
      have h12 : Continuous (fun y : G3 => 1 + ht_fn y) := continuous_const.add hht_cont
      have h3 : Continuous (fun y : G3 => cLow β * (ht_fn y) ^ 2) := continuous_const.mul (hht_cont.pow 2)
      calc 1 + cLow β * s
          = (1 + ∫ y, ht_fn y ∂su3Haar) + cLow β * ∫ y, (ht_fn y) ^ 2 ∂su3Haar := by rw [hht_mean0, add_zero]
        _ = ∫ y, (1 + ht_fn y + cLow β * (ht_fn y) ^ 2) ∂su3Haar := by
              rw [integral_add (cont_int h12) (cont_int h3),
                integral_add (integrable_const 1) (cont_int hht_cont),
                integral_const_mul, integral_const, probReal_univ, one_smul]
        _ ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar :=
              integral_mono (cont_int (h12.add h3)) hht_exp_int hlow_pt
    have hden_pos : 0 < 1 + cLow β * s := by
      have ⟨hcL_gt, _⟩ := exp_lower_coeff_bounds (a := 3 * β) (by positivity)
      have hcL_eq : cLow β = (Real.exp (-(3 * β)) - 1 + 3 * β) / (3 * β) ^ 2 := by
        unfold cLow; rw [show -3 * β = -(3 * β) by ring, show (3 * β) ^ 2 = 9 * β ^ 2 by ring]
      have hcL_pos : 0 < cLow β := by rw [hcL_eq]; linarith [Real.exp_pos (-(3 * β))]
      nlinarith
    -- Per-face bound `Real.sqrt (∫ (Δp p)² dνt) ≤ (if a on p then 1 else 0) * (β / √6) * √(su3SharpFactor β)`
    have hface_bound (p : BoxFace dims) (hp : p ∈ boxIncidentFaces e) :
        Real.sqrt (∫ v, (Δp p v) ^ 2 ∂νt) ≤
          (∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0) *
            ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := by
      by_cases hex : ∃ j : Fin 3, (boxNeighbor e p j).1 = a
      · obtain ⟨j₀, hj₀⟩ := hex
        have hsum_ge_one : (1 : ℝ) ≤ ∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = if (boxNeighbor e p j₀).1 = a then (1 : ℝ) else 0 := by simp [hj₀]
            _ ≤ ∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun j : Fin 3 => if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0)
                    (fun j _ => by split <;> norm_num) (Finset.mem_univ j₀)
        suffices hsq_le : ∫ v, (Δp p v) ^ 2 ∂νt ≤ (β ^ 2 / 6) * su3SharpFactor β by
          have hsqrt : Real.sqrt (∫ v, (Δp p v) ^ 2 ∂νt) ≤ (β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β) := by
            have h1 := Real.sqrt_le_sqrt hsq_le
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg β), Real.sqrt_sq hβ] at h1
            exact h1
          exact hsqrt.trans (by
            have hfac_nn : 0 ≤ (β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β) := by positivity
            nlinarith)
        rw [integral_tilted_eq_sharp (f := fun v => (Δp p v) ^ 2) hht_cont.measurable hht_exp_int]
        let A_p : M3 := su3Mat (W2 p) - su3Mat (W1 p)
        let E2 : ℝ := ∫ v, (Δp p v) ^ 2 ∂su3Haar
        have hE2_eq : E2 = (β ^ 2 / 54) * ‖A_p‖ ^ 2 := by
          have hsq (v : G3) : (Δp p v) ^ 2 = (β / 3) ^ 2 * ((su3Mat v * A_p).trace.re) ^ 2 := by
            dsimp [Δp, A_p]; rw [mul_pow]
          dsimp [E2]; simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq]; ring
        have hE2_le : E2 ≤ β ^ 2 / 6 := by
          rw [hE2_eq]
          have hd : ‖A_p‖ ≤ 3 := su3_frobenius_diam_le_three (W2 p) (W1 p)
          have hdsq : ‖A_p‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg A_p]
          nlinarith [sq_nonneg β]
        have hE2_nn : 0 ≤ E2 := integral_nonneg fun _ => sq_nonneg _
        -- Cubic term: `∫ (Δp p)² * ht_fn ≤ (β / 2) * E2`
        have hcubic : ∫ v, (Δp p v) ^ 2 * ht_fn v ∂su3Haar ≤ (β / 2) * E2 := by
          have hht_sum (v : G3) : ht_fn v = ∑ q ∈ boxIncidentFaces e,
              (β / 3) * ((1 - t) * (su3Mat v * su3Mat (W1 q)).trace.re +
                t * (su3Mat v * su3Mat (W2 q)).trace.re) := by
            have hUsum : hU v = ∑ q ∈ boxIncidentFaces e, (β / 3) * (su3Mat v * su3Mat (W1 q)).trace.re := by
              simp only [hU, boxFieldProjection, boxStapleMatrix, Finset.mul_sum, Matrix.trace_sum,
                Complex.re_sum, Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by dsimp [W1]; ring
            have hVsum : hV v = ∑ q ∈ boxIncidentFaces e, (β / 3) * (su3Mat v * su3Mat (W2 q)).trace.re := by
              simp only [hV, boxFieldProjection, boxStapleMatrix, Finset.mul_sum, Matrix.trace_sum,
                Complex.re_sum, Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by dsimp [W2]; ring
            have hconv : ht_fn v = (1 - t) * hU v + t * hV v := by dsimp [ht_fn, Δ]; ring
            rw [hconv, hUsum, hVsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => by ring
          have hmul_sum (v : G3) : (Δp p v) ^ 2 * ht_fn v = ∑ q ∈ boxIncidentFaces e,
              ((β / 3) * (1 - t) * ((Δp p v) ^ 2 * (su3Mat v * su3Mat (W1 q)).trace.re) +
               (β / 3) * t * ((Δp p v) ^ 2 * (su3Mat v * su3Mat (W2 q)).trace.re)) := by
            rw [hht_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          have hc_term (W : G3) : Continuous (fun v : G3 => (Δp p v) ^ 2 * (su3Mat v * su3Mat W).trace.re) :=
            ((hΔp_cont p).pow 2).mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
          have h1staple (W : G3) :
              ∫ v, (Δp p v) ^ 2 * (su3Mat v * su3Mat W).trace.re ∂su3Haar ≤ (1 / 4 : ℝ) * E2 := by
            have hraw := su3_haar_diff_sq_mul_staple_le (W1 p) (W2 p) W
            have hrew1 (v : G3) : (Δp p v) ^ 2 * (su3Mat v * su3Mat W).trace.re =
                (β / 3) ^ 2 * (((su3Mat v * (su3Mat (W2 p) - su3Mat (W1 p))).trace.re) ^ 2 *
                  (su3Mat v * su3Mat W).trace.re) := by dsimp [Δp]; ring
            have hrew2 (v : G3) : (Δp p v) ^ 2 =
                (β / 3) ^ 2 * ((su3Mat v * (su3Mat (W2 p) - su3Mat (W1 p))).trace.re) ^ 2 := by
              dsimp [Δp]; ring
            simp_rw [hrew1, integral_const_mul]
            have hE2_rew : E2 = (β / 3) ^ 2 * ∫ v, ((su3Mat v * (su3Mat (W2 p) - su3Mat (W1 p))).trace.re) ^ 2 ∂su3Haar := by
              dsimp [E2]; simp_rw [hrew2, integral_const_mul]
            rw [hE2_rew]
            nlinarith [sq_nonneg (β / 3), hraw]
          have hint_q (q : BoxFace dims) : Integrable (fun v : G3 =>
              (β / 3) * (1 - t) * ((Δp p v) ^ 2 * (su3Mat v * su3Mat (W1 q)).trace.re) +
              (β / 3) * t * ((Δp p v) ^ 2 * (su3Mat v * su3Mat (W2 q)).trace.re)) su3Haar :=
            cont_int ((continuous_const.mul (hc_term (W1 q))).add (continuous_const.mul (hc_term (W2 q))))
          simp_rw [hmul_sum]
          rw [integral_finsetSum _ (fun q _ => hint_q q)]
          calc ∑ q ∈ boxIncidentFaces e, ∫ v,
                ((β / 3) * (1 - t) * ((Δp p v) ^ 2 * (su3Mat v * su3Mat (W1 q)).trace.re) +
                 (β / 3) * t * ((Δp p v) ^ 2 * (su3Mat v * su3Mat (W2 q)).trace.re)) ∂su3Haar
              ≤ ∑ _q ∈ boxIncidentFaces e, ((β / 12) * E2) := by
                  refine Finset.sum_le_sum fun q _ => ?_
                  rw [integral_add ((cont_int (hc_term (W1 q))).const_mul _)
                    ((cont_int (hc_term (W2 q))).const_mul _),
                    integral_const_mul, integral_const_mul]
                  have hq1 := h1staple (W1 q)
                  have hq2 := h1staple (W2 q)
                  have h1t : 0 ≤ (β / 3) * (1 - t) := mul_nonneg (by positivity) (by linarith [ht.2])
                  have h2t : 0 ≤ (β / 3) * t := mul_nonneg (by positivity) ht.1
                  nlinarith
            _ = ((boxIncidentFaces e).card : ℝ) * ((β / 12) * E2) := by simp
            _ ≤ 6 * ((β / 12) * E2) := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast box_incident_faces_le_six e) (by positivity)
            _ = (β / 2) * E2 := by ring
        -- Quartic term: `∫ (Δp p)² * ht_fn² ≤ 3 * E2 * s`
        have hquartic : ∫ v, (Δp p v) ^ 2 * (ht_fn v) ^ 2 ∂su3Haar ≤ 3 * E2 * s := by
          have hrew (v : G3) : (Δp p v) ^ 2 * (ht_fn v) ^ 2 =
              (β / 3) ^ 4 * (((su3Mat v * A_p).trace.re) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2) := by
            rw [hht_mat]; dsimp [Δp, A_p]; ring
          simp_rw [hrew, integral_const_mul]
          have h4 := su3_haar_re_trace_sq_mul_re_trace_sq_le A_p Mt
          have hprod : 3 * E2 * s = (β / 3) ^ 4 * ((1 / 12 : ℝ) * ‖A_p‖ ^ 2 * ‖Mt‖ ^ 2) := by
            rw [hE2_eq, hs_eq]; ring
          rw [hprod]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
        -- Assemble numerator bound via `exp_le_quad_upper`
        have hnum_le : ∫ v, Real.exp (ht_fn v) * (Δp p v) ^ 2 ∂su3Haar ≤
            (1 + β / 2 + 3 * cHigh β * s) * E2 := by
          have hup_pt (v : G3) : Real.exp (ht_fn v) * (Δp p v) ^ 2 ≤
              (Δp p v) ^ 2 + (Δp p v) ^ 2 * ht_fn v + cHigh β * ((Δp p v) ^ 2 * (ht_fn v) ^ 2) := by
            have h := exp_le_quad_upper (b := 6 * β) (by positivity) (hht_le v)
            have hc : (Real.exp (6 * β) - 1 - 6 * β) / (6 * β) ^ 2 = cHigh β := by unfold cHigh; ring
            rw [hc] at h
            have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg (Δp p v))
            linarith
          have hc1 : Continuous (fun v : G3 => (Δp p v) ^ 2) := (hΔp_cont p).pow 2
          have hc2 : Continuous (fun v : G3 => (Δp p v) ^ 2 * ht_fn v) := hc1.mul hht_cont
          have hc3 : Continuous (fun v : G3 => cHigh β * ((Δp p v) ^ 2 * (ht_fn v) ^ 2)) :=
            continuous_const.mul (hc1.mul (hht_cont.pow 2))
          have hc12 : Continuous (fun v : G3 => (Δp p v) ^ 2 + (Δp p v) ^ 2 * ht_fn v) := hc1.add hc2
          have hch_nn : 0 ≤ cHigh β := by
            have ⟨h1, _⟩ := exp_upper_coeff_bounds (b := 6 * β) (by positivity)
            have hc : cHigh β = (Real.exp (6 * β) - 1 - 6 * β) / (6 * β) ^ 2 := by unfold cHigh; ring
            rw [hc]; linarith
          calc ∫ v, Real.exp (ht_fn v) * (Δp p v) ^ 2 ∂su3Haar
              ≤ ∫ v, ((Δp p v) ^ 2 + (Δp p v) ^ 2 * ht_fn v +
                  cHigh β * ((Δp p v) ^ 2 * (ht_fn v) ^ 2)) ∂su3Haar :=
                integral_mono (cont_int ((Real.continuous_exp.comp hht_cont).mul hc1))
                  (cont_int (hc12.add hc3)) hup_pt
            _ = E2 + (∫ v, (Δp p v) ^ 2 * ht_fn v ∂su3Haar) +
                  cHigh β * (∫ v, (Δp p v) ^ 2 * (ht_fn v) ^ 2 ∂su3Haar) := by
                rw [integral_add (cont_int hc12) (cont_int hc3),
                  integral_add (cont_int hc1) (cont_int hc2), integral_const_mul]
            _ ≤ E2 + (β / 2) * E2 + cHigh β * (3 * E2 * s) := by nlinarith [hcubic, hquartic]
            _ = (1 + β / 2 + 3 * cHigh β * s) * E2 := by ring
        calc (∫ v, Real.exp (ht_fn v) * (Δp p v) ^ 2 ∂su3Haar) / (∫ y, Real.exp (ht_fn y) ∂su3Haar)
            ≤ ((1 + β / 2 + 3 * cHigh β * s) * E2) / (1 + cLow β * s) :=
              div_le_div₀ (by
                have ⟨h1, _⟩ := exp_upper_coeff_bounds (b := 6 * β) (by positivity)
                have hc : cHigh β = (Real.exp (6 * β) - 1 - 6 * β) / (6 * β) ^ 2 := by unfold cHigh; ring
                have : 0 ≤ 1 + β / 2 + 3 * cHigh β * s := by rw [hc]; nlinarith
                exact mul_nonneg this hE2_nn) hnum_le hden_pos hden_ge
          _ = ((1 + β / 2 + 3 * cHigh β * s) / (1 + cLow β * s)) * E2 := by rw [mul_div_right_comm]
          _ ≤ su3SharpFactor β * (β ^ 2 / 6) :=
              mul_le_mul (cHigh_cLow_ratio_le hβpos hs_nn hs_le) hE2_le hE2_nn
                (su3SharpFactor_pos hβ).le
          _ = (β ^ 2 / 6) * su3SharpFactor β := mul_comm _ _
      · push Not at hex
        have hW : W2 p = W1 p := boxStaple_eq_of_neighbor_absent hdims U e a g' p hp hex
        have hzero : (fun v : G3 => (Δp p v) ^ 2) = fun _ => 0 := by
          funext v; simp [Δp, hW]
        rw [hzero, integral_zero, Real.sqrt_zero]
        have h0sum : ∑ j : Fin 3, (if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j _; rw [if_neg (hex j)]
        rw [h0sum, zero_mul]
    have hsqrt_le : Real.sqrt (∫ v, (Δ v) ^ 2 ∂νt) ≤ σ := by
      apply hMink.trans
      calc ∑ p ∈ boxIncidentFaces e, Real.sqrt (∫ v, (Δp p v) ^ 2 ∂νt)
          ≤ ∑ p ∈ boxIncidentFaces e,
              (∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0) *
                ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) :=
            Finset.sum_le_sum fun p hp => hface_bound p hp
        _ = (∑ p ∈ boxIncidentFaces e, ∑ j : Fin 3,
              if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0) *
              ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := by rw [← Finset.sum_mul]
        _ = σ := by
            have hcnt : (boxNeighborIncidenceCount e a : ℝ) =
                ∑ p ∈ boxIncidentFaces e, ∑ j : Fin 3,
                  if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0 := by
              simp only [boxNeighborIncidenceCount, boxIncidences, Nat.cast_sum, Nat.cast_ite,
                Nat.cast_one, Nat.cast_zero, Finset.sum_product]
            rw [← hcnt]; dsimp [σ]; ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  -- Convert TV bound on `dμV/dμU` into `|∫ f dμU - ∫ f dμV| ≤ D * ((1/2) * σ) = D * su3InfluenceSharp β e a`
  have hμV_tilt : μV = μU.tilted Δ := by
    have hZU_pos : 0 < ∫ y, Real.exp (hU y) ∂su3Haar := integral_exp_pos (cont_int (Real.continuous_exp.comp hU_cont))
    have hZV_pos : 0 < ∫ y, Real.exp (hV y) ∂su3Haar := integral_exp_pos (cont_int (Real.continuous_exp.comp hV_cont))
    have hZΔ_eq : (∫ y, Real.exp (Δ y) ∂μU) =
        (∫ y, Real.exp (hV y) ∂su3Haar) / (∫ y, Real.exp (hU y) ∂su3Haar) := by
      rw [hμU_eq, integral_tilted_eq_sharp (f := fun y => Real.exp (Δ y)) hU_cont.measurable
        (cont_int (Real.continuous_exp.comp hU_cont))]
      congr 1; refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; dsimp [Δ]; ring
    rw [hμV_eq, hμU_eq]; unfold Measure.tilted
    have hmU : Measurable (fun x : G3 => ENNReal.ofReal (Real.exp (hU x) / ∫ y, Real.exp (hU y) ∂su3Haar)) :=
      ((Real.continuous_exp.comp hU_cont).measurable.div_const _).ennreal_ofReal
    have hmΔ : Measurable (fun x : G3 => ENNReal.ofReal (Real.exp (Δ x) /
        ∫ y, Real.exp (Δ y) ∂(su3Haar.withDensity fun x => ENNReal.ofReal (Real.exp (hU x) /
          ∫ y, Real.exp (hU y) ∂su3Haar)))) :=
      ((Real.continuous_exp.comp hΔ_cont).measurable.div_const _).ennreal_ofReal
    rw [← withDensity_mul su3Haar hmU hmΔ]; congr 1; funext x
    change ENNReal.ofReal (_ / _) = ENNReal.ofReal (_ / _) * ENNReal.ofReal (_ / _)
    rw [hμU_eq] at hZΔ_eq; unfold Measure.tilted at hZΔ_eq; rw [hZΔ_eq]
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZU_pos.le)]; congr 1
    have hexp : Real.exp (hU x) * Real.exp (Δ x) = Real.exp (hV x) := by
      rw [← Real.exp_add]; congr 1; dsimp [Δ]; ring
    field_simp [hZU_pos.ne', hZV_pos.ne']; rw [← hexp]
  obtain ⟨umin, _, hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := G3)) hf.continuousOn
  obtain ⟨umax, _, hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := G3)) hf.continuousOn
  let c : ℝ := (f umin + f umax) / 2
  have hfc (x : G3) : |f x - c| ≤ D / 2 := by
    have hlo : f umin ≤ f x := hmin (Set.mem_univ x)
    have hhi : f x ≤ f umax := hmax (Set.mem_univ x)
    have hspan : f umax - f umin ≤ D := (le_abs_self _).trans (hosc umax umin)
    rw [abs_le]; dsimp [c]; constructor <;> linarith
  let r : G3 → ℝ := fun x => Real.exp (Δ x) / ∫ y, Real.exp (Δ y) ∂μU
  have hZΔ_pos : 0 < ∫ y, Real.exp (Δ y) ∂μU :=
    integral_exp_pos ((Real.continuous_exp.comp hΔ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hr_cont : Continuous r := (Real.continuous_exp.comp hΔ_cont).div_const _
  have hr_int1 : ∫ x, r x ∂μU = 1 := by unfold r; rw [integral_div, div_self hZΔ_pos.ne']
  have hdiff_eq : (∫ v, f v ∂μU) - (∫ v, f v ∂μV) = ∫ x, (f x - c) * (1 - r x) ∂μU := by
    have hfV : (∫ v, f v ∂μV) = ∫ x, r x * f x ∂μU := by
      rw [hμV_tilt]
      have h := integral_tilted_eq_sharp (μ := μU) (h := Δ) (f := f) hΔ_cont.measurable
        ((Real.continuous_exp.comp hΔ_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [h, ← integral_div]
      refine integral_congr_ae (.of_forall fun x => by dsimp [r]; ring)
    rw [hfV]
    have h1 : Integrable (fun x => f x * (1 - r x)) μU :=
      (hf.mul (continuous_const.sub hr_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x => c * (1 - r x)) μU :=
      (continuous_const.mul (continuous_const.sub hr_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc0 : ∫ x, c * (1 - r x) ∂μU = 0 := by
      rw [integral_const_mul, integral_sub (integrable_const 1)
        (hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_const, probReal_univ, one_smul, hr_int1, sub_self, mul_zero]
    have hsub : (fun x => (f x - c) * (1 - r x)) = fun x => f x * (1 - r x) - c * (1 - r x) := by funext x; ring
    rw [hsub, integral_sub h1 h2, hc0, sub_zero]
    have hsub2 : (fun x => f x * (1 - r x)) = fun x => f x - r x * f x := by funext x; ring
    have hrf : Integrable (fun x => r x * f x) μU :=
      (hr_cont.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hsub2, integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hrf]
  have hσ_eq : (1 / 2 : ℝ) * σ = su3InfluenceSharp β e a := by unfold σ su3InfluenceSharp; ring
  rw [hdiff_eq]
  calc |∫ x, (f x - c) * (1 - r x) ∂μU|
      ≤ ∫ x, |(f x - c) * (1 - r x)| ∂μU := abs_integral_le_integral_abs
    _ ≤ ∫ x, (D / 2) * |r x - 1| ∂μU := by
          refine integral_mono
            (((hf.sub continuous_const).mul (continuous_const.sub hr_cont)).abs.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul (hr_cont.sub continuous_const).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun x => ?_
          rw [abs_mul, abs_sub_comm 1 (r x)]
          exact mul_le_mul_of_nonneg_right (hfc x) (abs_nonneg _)
    _ = D * ((1 / 2 : ℝ) * ∫ x, |r x - 1| ∂μU) := by rw [integral_const_mul]; ring
    _ ≤ D * ((1 / 2 : ℝ) * σ) := mul_le_mul_of_nonneg_left hTV hD
    _ = D * su3InfluenceSharp β e a := by rw [hσ_eq]

/-! ### Widened Random-Scan Contraction, Spatial Clustering & Full-Hilbert-Space Mass Gap -/

private lemma sharp_boxHeatBath_diff_on_finset {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    (e : BoxEdge dims) (f : G3 → ℝ) (hf : Continuous f) {D : ℝ} (hD : 0 ≤ D)
    (hosc : ∀ u w, |f u - f w| ≤ D)
    (s : Finset (BoxEdge dims)) (U V : BoxConfig dims) (hagree : ∀ a ∉ s, U a = V a) :
    |∫ v, f v ∂boxHeatBath β U e - ∫ v, f v ∂boxHeatBath β V e| ≤
      D * ∑ a ∈ s, su3InfluenceSharp β e a * linkDist (U a) (V a) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hUV : U = V := funext fun a => hagree a (Finset.notMem_empty a)
    subst hUV; simp
  | insert a s ha ih =>
    let W : BoxConfig dims := Function.update U a (V a)
    have hWagree : ∀ b ∉ s, W b = V b := by
      intro b hb
      by_cases hba : b = a
      · subst hba; simp [W]
      · simp only [W, Function.update_of_ne hba]; exact hagree b (by simp [hba, hb])
    have hstep1 : |∫ v, f v ∂boxHeatBath β U e - ∫ v, f v ∂boxHeatBath β W e| ≤
        D * (su3InfluenceSharp β e a * linkDist (U a) (V a)) := by
      by_cases hUVa : U a = V a
      · have hWU : W = U := by
          funext b; by_cases hba : b = a
          · subst hba; simp [W, hUVa]
          · simp [W, Function.update_of_ne hba]
        rw [hWU, sub_self, abs_zero, linkDist, if_pos hUVa, mul_zero, mul_zero]
      · rw [linkDist, if_neg hUVa, mul_one]
        exact su3_sharp_heatBath_single_flip_diff hdims hβ U e a (V a) f hf hD hosc
    have hstep2 := ih W hWagree
    have hsum_eq : ∑ b ∈ s, su3InfluenceSharp β e b * linkDist (W b) (V b) =
        ∑ b ∈ s, su3InfluenceSharp β e b * linkDist (U b) (V b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      simp [W, Function.update_of_ne hba]
    rw [hsum_eq] at hstep2
    rw [Finset.sum_insert ha, mul_add]
    exact (abs_sub_le _ (∫ v, f v ∂boxHeatBath β W e) _).trans (add_le_add hstep1 hstep2)

private def sharpUpdateWeight {dims : Axis → ℕ+} (β : ℝ) (v : BoxEdge dims → ℝ) (e a : BoxEdge dims) : ℝ :=
  (if a = e then 0 else v a) + v e * su3InfluenceSharp β e a

private def sharpScanWeight {dims : Axis → ℕ+} (β : ℝ) (v : BoxEdge dims → ℝ) (a : BoxEdge dims) : ℝ :=
  (∑ e, sharpUpdateWeight β v e a) / boxEdgeCount dims

private def sharpRandomScanRate (dims : Axis → ℕ+) (β : ℝ) : ℝ :=
  (boxEdgeCount dims - 1 + su3RowSharp β) / boxEdgeCount dims

private theorem sharp_heatBathUpdate_variation {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) (e : BoxEdge dims) :
    OscVariation (sharpUpdateWeight β v e) (boxHeatBathUpdate β e F) := by
  intro U V
  let μU := boxHeatBath β U e
  let μV := boxHeatBath β V e
  haveI : IsProbabilityMeasure μU := boxHeatBath_probability β U e
  haveI : IsProbabilityMeasure μV := boxHeatBath_probability β V e
  let fU : G3 → ℝ := fun u => F (Function.update U e u)
  let fV : G3 → ℝ := fun u => F (Function.update V e u)
  have cfU : Continuous fU := cF.comp (continuous_const.update (f := fun _ : G3 => U) e continuous_id)
  have cfV : Continuous fV := cF.comp (continuous_const.update (f := fun _ : G3 => V) e continuous_id)
  have h1 : |∫ u, fU u ∂μU - ∫ u, fV u ∂μU| ≤
      ∑ a, (if a = e then 0 else v a) * linkDist (U a) (V a) := by
    rw [← integral_sub (cfU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cfV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc |∫ u, (fU u - fV u) ∂μU| ≤ ∫ u, |fU u - fV u| ∂μU := abs_integral_le_integral_abs
      _ ≤ ∫ _u, (∑ a, (if a = e then 0 else v a) * linkDist (U a) (V a)) ∂μU := by
            refine integral_mono
              ((cfU.sub cfV).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun u => ?_
            apply (hf (Function.update U e u) (Function.update V e u)).trans_eq
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a = e <;> simp [ha, linkDist]
      _ = _ := by simp
  have hoscV (u w : G3) : |fV u - fV w| ≤ v e := by
    apply (hf (Function.update V e u) (Function.update V e w)).trans
    calc ∑ a, v a * linkDist (Function.update V e u a) (Function.update V e w a)
        = ∑ a, if a = e then v e * linkDist u w else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a = e <;> simp [ha, linkDist]
      _ = v e * linkDist u w := by simp
      _ ≤ v e * 1 := mul_le_mul_of_nonneg_left (by unfold linkDist; split <;> norm_num) (hv e)
      _ = v e := mul_one _
  have h2 : |∫ u, fV u ∂μU - ∫ u, fV u ∂μV| ≤
      v e * ∑ a, su3InfluenceSharp β e a * linkDist (U a) (V a) :=
    sharp_boxHeatBath_diff_on_finset hdims hβ e fV cfV (hv e) hoscV Finset.univ U V
      (fun a ha => (ha (Finset.mem_univ a)).elim)
  change |∫ u, fU u ∂μU - ∫ u, fV u ∂μV| ≤ _
  apply (abs_sub_le _ (∫ u, fV u ∂μU) _).trans
  apply (add_le_add h1 h2).trans_eq
  simp only [sharpUpdateWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem sharp_randomScan_variation {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) :
    OscVariation (sharpScanWeight β v) (boxRandomScan β F) := by
  intro U V
  rw [boxRandomScan, boxRandomScan, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (boxEdgeCount_pos _)]
  calc _ ≤ (∑ e, |boxHeatBathUpdate β e F U - boxHeatBathUpdate β e F V|) / boxEdgeCount dims :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (boxEdgeCount_pos _).le
    _ ≤ (∑ e : BoxEdge dims, ∑ a : BoxEdge dims, sharpUpdateWeight β v e a * linkDist (U a) (V a)) /
          boxEdgeCount dims :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ =>
            sharp_heatBathUpdate_variation hdims hβ hv cF hf e U V) (boxEdgeCount_pos _).le
    _ = _ := by
          rw [Finset.sum_comm, Finset.sum_div]
          simp only [sharpScanWeight, Finset.sum_mul, div_mul_eq_mul_div]

private theorem sharp_scanWeight_nonneg {dims : Axis → ℕ+} {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) (a : BoxEdge dims) :
    0 ≤ sharpScanWeight β v a :=
  div_nonneg (Finset.sum_nonneg fun e _ => add_nonneg (by split <;> simp [hv])
    (mul_nonneg (hv e) (su3InfluenceSharp_nonneg hβ e a))) (boxEdgeCount_pos _).le

private theorem sharp_scanWeight_sum {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) (β : ℝ) (v : BoxEdge dims → ℝ) :
    ∑ a, sharpScanWeight β v a = sharpRandomScanRate dims β * ∑ a, v a := by
  have out (e : BoxEdge dims) : (∑ a, if a = e then 0 else v a) = (∑ a, v a) - v e := by
    have singled : (∑ a : BoxEdge dims, if a = e then v a else 0) = v e := by simp
    rw [eq_sub_iff_add_eq, ← singled, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; split <;> simp_all
  simp only [sharpScanWeight, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [sharpUpdateWeight, Finset.sum_add_distrib, out, ← Finset.mul_sum,
    su3InfluenceSharp_row hdims, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_mul, sharpRandomScanRate, boxEdgeCount]
  ring

private theorem sharp_randomScanRate_subunit {dims : Axis → ℕ+} {β : ℝ}
    (hβ : 0 ≤ β) (hrow : su3RowSharp β < 1) :
    0 ≤ sharpRandomScanRate dims β ∧ sharpRandomScanRate dims β < 1 := by
  have hn := boxEdgeCount_pos dims
  have h1 : 1 ≤ boxEdgeCount dims := by unfold boxEdgeCount; exact_mod_cast (Fintype.card_pos (α := BoxEdge dims))
  have hr : 0 ≤ su3RowSharp β := su3RowSharp_nonneg hβ
  unfold sharpRandomScanRate
  exact ⟨div_nonneg (by linarith) hn.le, (div_lt_one hn).2 (by linarith)⟩

private theorem sharp_iterate_variation {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) (k : ℕ) :
    ∃ w : BoxEdge dims → ℝ, (∀ a, 0 ≤ w a) ∧ Continuous ((boxRandomScan β)^[k] F) ∧
      OscVariation w ((boxRandomScan β)^[k] F) ∧
      ∑ a, w a = (sharpRandomScanRate dims β) ^ k * ∑ a, v a := by
  induction k with
  | zero => exact ⟨v, hv, cF, hf, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, cFk, hFk, hs⟩ := ih
    refine ⟨sharpScanWeight β w, sharp_scanWeight_nonneg hβ hw, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact boxRandomScan_continuous β cFk
    · rw [Function.iterate_succ_apply']; exact sharp_randomScan_variation hdims hβ hw cFk hFk
    · rw [sharp_scanWeight_sum hdims, hs]; ring

private theorem sharp_randomScan_stationary {dims : Axis → ℕ+} (β : ℝ)
    {F : BoxConfig dims → ℝ} (cF : Continuous F) :
    (∫ U, boxRandomScan β F U ∂boxWilsonLaw dims β) = ∫ U, F U ∂boxWilsonLaw dims β := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  have hi (e : BoxEdge dims) : Integrable (boxHeatBathUpdate β e F) μ :=
    (boxHeatBathUpdate_continuous β e cF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, (∑ e, boxHeatBathUpdate β e F U) / boxEdgeCount dims ∂μ) = _
  rw [integral_div, integral_finsetSum _ (fun e _ => hi e)]
  have h (e : BoxEdge dims) : (∫ U, boxHeatBathUpdate β e F U ∂μ) = ∫ U, F U ∂μ :=
    boxHeatBathUpdate_stationary β e cF
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [show (Fintype.card (BoxEdge dims) : ℝ) ≠ 0 from (boxEdgeCount_pos dims).ne', boxEdgeCount]
  rfl

private theorem sharp_randomScan_mean_bound {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) (k : ℕ) (U : BoxConfig dims) :
    |((boxRandomScan β)^[k] F) U - ∫ W, F W ∂boxWilsonLaw dims β| ≤
      (sharpRandomScanRate dims β) ^ k * ∑ a, v a := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  have stat (n : ℕ) : (∫ W, ((boxRandomScan β)^[n] F) W ∂μ) = ∫ W, F W ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, _, cFn, _, _⟩ := sharp_iterate_variation hdims hβ hv cF hf n
      rw [Function.iterate_succ_apply', sharp_randomScan_stationary β cFn]; exact ih
  obtain ⟨w, hw, cFk, hFk, hs⟩ := sharp_iterate_variation hdims hβ hv cF hf k
  let T := (boxRandomScan β)^[k] F
  have hi : Integrable T μ := cFk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid : T U - ∫ W, F W ∂μ = ∫ W, T U - T W ∂μ := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul, ← stat k]
  rw [hid]
  calc |∫ W, T U - T W ∂μ| ≤ ∫ W, |T U - T W| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _W, (sharpRandomScanRate dims β) ^ k * ∑ a, v a ∂μ := by
          refine integral_mono ((integrable_const _).sub hi).abs (integrable_const _) fun W => ?_
          apply (hFk U W).trans
          calc ∑ a, w a * linkDist (U a) (W a) ≤ ∑ a, w a * 1 :=
                Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                  (by unfold linkDist; split <;> norm_num) (hw a)
            _ = ∑ a, w a := by simp
            _ = _ := hs
    _ = _ := by simp

private def sharpPairing {dims : Axis → ℕ+} (β : ℝ) (F G : BoxConfig dims → ℝ) : ℝ :=
  ∫ U, F U * G U ∂boxWilsonLaw dims β

private theorem sharp_update_diff {dims : Axis → ℕ+} {v : BoxEdge dims → ℝ} {F : BoxConfig dims → ℝ}
    (hv : ∀ a, 0 ≤ v a) (hf : OscVariation v F) (U : BoxConfig dims) (e : BoxEdge dims) (u : G3) :
    |F U - F (Function.update U e u)| ≤ v e := by
  apply (hf U (Function.update U e u)).trans
  calc ∑ a, v a * linkDist (U a) (Function.update U e u a)
      = ∑ a, if a = e then v e * linkDist (U e) u else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a = e <;> simp [ha, linkDist]
    _ = v e * linkDist (U e) u := by simp
    _ ≤ v e * 1 := mul_le_mul_of_nonneg_left (by unfold linkDist; split <;> norm_num) (hv e)
    _ = v e := mul_one _

private theorem sharp_pairing_update {dims : Axis → ℕ+} (β : ℝ) {v w : BoxEdge dims → ℝ}
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) {F G : BoxConfig dims → ℝ}
    (cF : Continuous F) (cG : Continuous G) (hf : OscVariation v F) (hg : OscVariation w G)
    (e : BoxEdge dims) :
    |sharpPairing β F G - sharpPairing β (boxHeatBathUpdate β e F) G| ≤ v e * w e := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  let P := boxHeatBathUpdate β e F
  let H := fun U : BoxConfig dims => G (Function.update U e 1)
  have cP : Continuous P := boxHeatBathUpdate_continuous β e cF
  have cH : Continuous H := cG.comp (continuous_id.update e continuous_const)
  have hi {f : BoxConfig dims → ℝ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have station := boxHeatBathUpdate_stationary β e (cF.mul cH)
  have factor (U : BoxConfig dims) : boxHeatBathUpdate β e (F * H) U = P U * H U := by
    change (∫ u, F (Function.update U e u) * G (Function.update (Function.update U e u) e 1) ∂boxHeatBath β U e) = _
    simp only [Function.update_idem, integral_mul_const]; rfl
  change (∫ U, boxHeatBathUpdate β e (F * H) U ∂μ) = ∫ U, F U * H U ∂μ at station
  simp_rw [factor] at station
  have center : (∫ U, (F U - P U) * H U ∂μ) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (f := fun U => F U * H U) (g := fun U => P U * H U)
      (hi (cF.mul cH)) (hi (cP.mul cH)), station, sub_self]
  have hid : sharpPairing β F G - sharpPairing β P G = ∫ U, (F U - P U) * (G U - H U) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun U => (F U - P U) * G U) (g := fun U => (F U - P U) * H U)
      (hi ((cF.sub cP).mul cG)) (hi ((cF.sub cP).mul cH)), center, sub_zero]
    simp_rw [sub_mul]
    rw [integral_sub (f := fun U => F U * G U) (g := fun U => P U * G U)
      (hi (cF.mul cG)) (hi (cP.mul cG))]
    rfl
  have hdrift (U : BoxConfig dims) : |F U - P U| ≤ v e := by
    let ν := boxHeatBath β U e
    haveI : IsProbabilityMeasure ν := boxHeatBath_probability β U e
    have hiF : Integrable (fun u => F (Function.update U e u)) ν :=
      (cF.comp (continuous_const.update (f := fun _ : G3 => U) e continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hidU : F U - P U = ∫ u, (F U - F (Function.update U e u)) ∂ν := by
      rw [integral_sub (integrable_const _) hiF, integral_const, probReal_univ, one_smul]; rfl
    rw [hidU]
    calc |∫ u, (F U - F (Function.update U e u)) ∂ν| ≤ ∫ u, |F U - F (Function.update U e u)| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _u, v e ∂ν := integral_mono ((integrable_const _).sub hiF).abs (integrable_const _)
            (fun u => sharp_update_diff hv hf U e u)
      _ = v e := by simp
  change |sharpPairing β F G - sharpPairing β P G| ≤ _
  rw [hid]
  calc |∫ U, (F U - P U) * (G U - H U) ∂μ| ≤ ∫ U, |(F U - P U) * (G U - H U)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _U, v e * w e ∂μ := by
          apply integral_mono (hi (((cF.sub cP).mul (cG.sub cH)).abs)) (integrable_const _)
          intro U; change |(F U - P U) * (G U - H U)| ≤ _; rw [abs_mul]
          exact mul_le_mul (hdrift U) (sharp_update_diff hw hg U e 1) (abs_nonneg _) (hv e)
    _ = v e * w e := by simp

private theorem sharp_pairing_scan {dims : Axis → ℕ+} (β : ℝ) {v w : BoxEdge dims → ℝ}
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) {F G : BoxConfig dims → ℝ}
    (cF : Continuous F) (cG : Continuous G) (hf : OscVariation v F) (hg : OscVariation w G) :
    |sharpPairing β F G - sharpPairing β (boxRandomScan β F) G| ≤ (∑ e, v e * w e) / boxEdgeCount dims := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  have hi (e : BoxEdge dims) : Integrable (fun U => boxHeatBathUpdate β e F U * G U) μ :=
    ((boxHeatBathUpdate_continuous β e cF).mul cG).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hscan : sharpPairing β (boxRandomScan β F) G =
      (∑ e, sharpPairing β (boxHeatBathUpdate β e F) G) / boxEdgeCount dims := by
    unfold sharpPairing boxRandomScan
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [integral_div, integral_finsetSum _ (fun e _ => hi e)]
  have hav : sharpPairing β F G = (∑ _e : BoxEdge dims, sharpPairing β F G) / boxEdgeCount dims := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ = boxEdgeCount dims * _ / boxEdgeCount dims
    field_simp [(boxEdgeCount_pos dims).ne']
  rw [hscan]
  conv_lhs => arg 1; lhs; rw [hav]
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (boxEdgeCount_pos _)]
  apply div_le_div_of_nonneg_right _ (boxEdgeCount_pos _).le
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum fun e _ => sharp_pairing_update β hv hw cF cG hf hg e

private def sharpWeightPair {dims : Axis → ℕ+} (v p : BoxEdge dims → ℝ) : ℝ := ∑ e, v e * p e

private theorem sharp_scan_budget {dims : Axis → ℕ+} (β : ℝ) {v w p : BoxEdge dims → ℝ} (hv : ∀ e, 0 ≤ v e)
    (hp : ∀ e, w e + ∑ a, su3InfluenceSharp β e a * p a ≤ p e) :
    sharpWeightPair v w / boxEdgeCount dims ≤
      sharpWeightPair v p - sharpWeightPair (sharpScanWeight β v) p := by
  have hout (e : BoxEdge dims) :
      (∑ a, (if a = e then 0 else v a) * p a) = sharpWeightPair v p - v e * p e := by
    have hsingle : (∑ a : BoxEdge dims, if a = e then v a * p a else 0) = v e * p e := by simp
    rw [eq_sub_iff_add_eq, ← hsingle, ← Finset.sum_add_distrib]
    unfold sharpWeightPair; apply Finset.sum_congr rfl; intro a _; split <;> simp_all
  have hdual : sharpWeightPair (sharpScanWeight β v) p =
      ((boxEdgeCount dims - 1) * sharpWeightPair v p + ∑ e, v e * ∑ a, su3InfluenceSharp β e a * p a) /
        boxEdgeCount dims := by
    change (∑ a, ((∑ e, sharpUpdateWeight β v e a) / boxEdgeCount dims) * p a) = _
    simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [sharpUpdateWeight, add_mul, Finset.sum_add_distrib, hout, mul_assoc, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold sharpWeightPair boxEdgeCount; ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => mul_le_mul_of_nonneg_left (hp e) (hv e))
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [hdual, le_sub_iff_add_le, ← add_div, div_le_iff₀ (boxEdgeCount_pos _)]
  unfold sharpWeightPair at *; linarith only [h]

private theorem sharp_box_covariance_comparison {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    (hrow : su3RowSharp β < 1) {v w p : BoxEdge dims → ℝ}
    (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hp : ∀ e, 0 ≤ p e)
    (hcomp : ∀ e, w e + ∑ a, su3InfluenceSharp β e a * p a ≤ p e)
    {F G : BoxConfig dims → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : OscVariation v F) (hg : OscVariation w G) :
    |boxWilsonCovariance dims β F G| ≤ ∑ e, v e * p e := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  let T := fun n : ℕ => (boxRandomScan β)^[n] F
  have tel (n : ℕ) : ∃ u : BoxEdge dims → ℝ, (∀ e, 0 ≤ u e) ∧ Continuous (T n) ∧
      OscVariation u (T n) ∧
      |sharpPairing β F G - sharpPairing β (T n) G| ≤ sharpWeightPair v p - sharpWeightPair u p := by
    induction n with
    | zero => exact ⟨v, hv, cF, hf, by simp [T]⟩
    | succ n ih =>
      obtain ⟨u, hu, cTn, ht, hstep⟩ := ih
      have he : T (n + 1) = boxRandomScan β (T n) := Function.iterate_succ_apply' ..
      rw [he]
      refine ⟨sharpScanWeight β u, sharp_scanWeight_nonneg hβ hu, boxRandomScan_continuous β cTn,
        sharp_randomScan_variation hdims hβ hu cTn ht, ?_⟩
      have hs := sharp_pairing_scan β hu hw cTn cG ht hg
      have hb := sharp_scan_budget β hu hcomp
      have ha := abs_sub_le (sharpPairing β F G) (sharpPairing β (T n) G) (sharpPairing β (boxRandomScan β (T n)) G)
      apply ha.trans ((add_le_add hstep (hs.trans hb)).trans_eq ?_); ring
  let M := ∫ U, F U ∂μ
  let B := |M| + ∑ e, v e
  have hlim : Tendsto (fun n => sharpPairing β (T n) G) atTop (𝓝 (M * ∫ U, G U ∂μ)) := by
    rw [← integral_const_mul]
    apply tendsto_integral_of_dominated_convergence (fun U => B * |G U|)
    · intro n; obtain ⟨_, _, cTn, _, _⟩ := tel n; exact (cTn.mul cG).aestronglyMeasurable
    · exact (cG.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul B
    · intro n; apply ae_of_all; intro U
      have h := sharp_randomScan_mean_bound hdims hβ hv cF hf n U
      change |T n U - M| ≤ _ at h
      have hq := sharp_randomScanRate_subunit (dims := dims) hβ hrow
      have hp1 := pow_le_one₀ hq.1 hq.2.le (n := n)
      have hsum : 0 ≤ ∑ e, v e := Finset.sum_nonneg fun e _ => hv e
      have hrate := mul_le_mul_of_nonneg_right hp1 hsum
      have ht : |T n U| ≤ B := by
        have hadd := abs_add_le (T n U - M) M
        rw [sub_add_cancel] at hadd; unfold B; linarith only [h, hadd, hrate]
      change ‖T n U * G U‖ ≤ _; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    · apply ae_of_all; intro U
      have hq := sharp_randomScanRate_subunit (dims := dims) hβ hrow
      have hten : Tendsto (fun n : ℕ => T n U) atTop (𝓝 M) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        apply squeeze_zero (fun _ => dist_nonneg)
          (fun n => by simpa only [Real.dist_eq] using sharp_randomScan_mean_bound hdims hβ hv cF hf n U)
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const (∑ e, v e)
      exact hten.mul_const (G U)
  apply le_of_tendsto (((tendsto_const_nhds (x := sharpPairing β F G)).sub hlim).abs)
  filter_upwards with n
  obtain ⟨u, hu, _, _, ht⟩ := tel n
  exact ht.trans (sub_le_self _ (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (hp e)))

private def sharpComparisonProfile {dims : Axis → ℕ+} (β B : ℝ) (w : BoxEdge dims → ℝ) :
    ℕ → BoxEdge dims → ℝ
  | 0, _ => B / (1 - su3RowSharp β)
  | k + 1, e => w e + ∑ a, su3InfluenceSharp β e a * sharpComparisonProfile β B w k a

private theorem sharpComparisonProfile_bounds {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β B : ℝ}
    (hβ : 0 ≤ β) (hrow : su3RowSharp β < 1) (hB : 0 ≤ B) {w : BoxEdge dims → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hb : ∀ e, w e ≤ B) (k : ℕ) (e : BoxEdge dims) :
    0 ≤ sharpComparisonProfile β B w k e ∧
      sharpComparisonProfile β B w (k + 1) e ≤ sharpComparisonProfile β B w k e := by
  induction k generalizing e with
  | zero =>
    simp only [sharpComparisonProfile, ← Finset.sum_mul, su3InfluenceSharp_row hdims]
    refine ⟨div_nonneg hB (by linarith), ?_⟩
    have hid : B + su3RowSharp β * (B / (1 - su3RowSharp β)) = B / (1 - su3RowSharp β) := by
      field_simp [(sub_pos.mpr hrow).ne']; ring
    linarith only [hid, hb e]
  | succ k ih =>
    constructor
    · exact add_nonneg (hw e) (Finset.sum_nonneg fun a _ =>
        mul_nonneg (su3InfluenceSharp_nonneg hβ e a) (ih a).1)
    · exact add_le_add le_rfl (Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (ih a).2 (su3InfluenceSharp_nonneg hβ e a))

private theorem sharpComparisonProfile_separated {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β B : ℝ}
    (hβ : 0 ≤ β) (w : BoxEdge dims → ℝ) (k : ℕ) (e : BoxEdge dims)
    (hsep : ∀ j < k, ∀ a, BoxIncidencePath j e a → w a = 0) :
    sharpComparisonProfile β B w k e ≤ B / (1 - su3RowSharp β) * (su3RowSharp β) ^ k := by
  induction k generalizing e with
  | zero => simp [sharpComparisonProfile]
  | succ k ih =>
    rw [sharpComparisonProfile, hsep 0 (Nat.zero_lt_succ _) e rfl, zero_add]
    calc _ ≤ ∑ a : BoxEdge dims, su3InfluenceSharp β e a *
              (B / (1 - su3RowSharp β) * (su3RowSharp β) ^ k) := by
            apply Finset.sum_le_sum; intro a _
            by_cases hadj : 0 < boxNeighborIncidenceCount e a
            · apply mul_le_mul_of_nonneg_left (ih a ?_) (su3InfluenceSharp_nonneg hβ e a)
              intro j hj b hpath
              exact hsep (j + 1) (Nat.succ_lt_succ hj) b ⟨a, hadj, hpath⟩
            · have h0 : boxNeighborIncidenceCount e a = 0 := Nat.eq_zero_of_not_pos hadj
              simp [su3InfluenceSharp, h0]
      _ = (∑ a : BoxEdge dims, su3InfluenceSharp β e a) *
            (B / (1 - su3RowSharp β) * (su3RowSharp β) ^ k) := (Finset.sum_mul ..).symm
      _ = B / (1 - su3RowSharp β) * (su3RowSharp β) ^ (k + 1) := by
            rw [su3InfluenceSharp_row hdims, pow_succ]; ring

/-- **Widened Volume-Uniform Exponential Spatial Clustering on Arbitrary Periodic 4D `SU(3)` Boxes:**
For EVERY periodic box `dims` (`dims μ ≥ 2`) and EVERY `0 ≤ β` with `su3RowSharp β < 1`
(covering all `0 ≤ β ≤ 47 / 200 = 0.235`), connected correlations decay exponentially at the
sharp rate `su3RowSharp β < 1`. -/
theorem su3_sharp_box_spatial_clustering {dims : Axis → ℕ+}
    (hdims : ∀ μ, 1 < (dims μ).val) {β B : ℝ}
    (hβ : 0 ≤ β) (hrow : su3RowSharp β < 1) (hB : 0 ≤ B)
    {v w : BoxEdge dims → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hwB : ∀ e, w e ≤ B)
    {F G : BoxConfig dims → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : OscVariation v F) (hg : OscVariation w G)
    (k : ℕ) (hsep : BoxSupportsSeparated v w k) :
    |boxWilsonCovariance dims β F G| ≤
      ((∑ e, v e) * B / (1 - su3RowSharp β)) * (su3RowSharp β) ^ k := by
  let p := sharpComparisonProfile β B w k
  have hp0 (e : BoxEdge dims) : 0 ≤ p e := (sharpComparisonProfile_bounds hdims hβ hrow hB hw hwB k e).1
  have hcomp (e : BoxEdge dims) : w e + ∑ a, su3InfluenceSharp β e a * p a ≤ p e :=
    (sharpComparisonProfile_bounds hdims hβ hrow hB hw hwB k e).2
  apply (sharp_box_covariance_comparison hdims hβ hrow hv hw hp0 hcomp cF cG hf hg).trans
  calc ∑ e, v e * p e
      ≤ ∑ e, v e * (B / (1 - su3RowSharp β) * (su3RowSharp β) ^ k) := by
          apply Finset.sum_le_sum; intro e _
          by_cases hve : v e = 0
          · simp [hve]
          · exact mul_le_mul_of_nonneg_left
              (sharpComparisonProfile_separated hdims hβ w k e (hsep e hve)) (hv e)
    _ = ((∑ e, v e) * B / (1 - su3RowSharp β)) * (su3RowSharp β) ^ k := by
          rw [← Finset.sum_mul]; ring

/-- **Widened Public Wilson Plaquette Clustering (`β ≤ 47 / 200 = 0.235`):**
Directly over `PublicWilson.wilsonLaw su3GaugeGroup l β su3Haar` for EVERY `l ≥ 2` and EVERY
`0 ≤ β` with `su3RowSharp β < 1` (covering ALL `0 ≤ β ≤ 47 / 200 = 0.235`). -/
theorem su3_sharp_public_wilson_plaquette_clustering {l : ℕ+} (hl : 1 < l.val) {β : ℝ}
    (hβ : 0 ≤ β) (hrow : su3RowSharp β < 1) (t : Axis) (p q : Site l × Directions)
    (hpi : t ≠ p.2.val.1) (hpj : t ≠ p.2.val.2) (hqi : t ≠ q.2.val.1) (hqj : t ≠ q.2.val.2) :
    |(∫ U, su3PlaquetteTrace p U * su3PlaquetteTrace q U ∂wilsonLaw su3GaugeGroup l β su3Haar) -
      (∫ U, su3PlaquetteTrace p U ∂wilsonLaw su3GaugeGroup l β su3Haar) *
      (∫ U, su3PlaquetteTrace q U ∂wilsonLaw su3GaugeGroup l β su3Haar)| ≤
      (16 / (1 - su3RowSharp β)) * (su3RowSharp β) ^ ((q.1 t - p.1 t).valMinAbs.natAbs) := by
  have hdims : ∀ μ : Axis, 1 < ((fun _ : Axis => l) μ).val := fun _ => hl
  have hslice (f : Site l × Directions) (hi : t ≠ f.2.val.1) (hj : t ≠ f.2.val.2)
      (e : Site l × Axis) (he : su3PlaquetteWeight f e ≠ 0) : e.1 t = f.1 t := by
    let c := boxCorners (dims := fun _ => l) f
    by_cases h1 : e = c.1
    · rw [h1]; rfl
    by_cases h2 : e = c.2.1
    · rw [h2]; change (f.1 + Pi.single f.2.val.1 (1 : ZMod l.val) : Site l) t = f.1 t; simp [hi]
    by_cases h3 : e = c.2.2.1
    · rw [h3]; change (f.1 + Pi.single f.2.val.2 (1 : ZMod l.val) : Site l) t = f.1 t; simp [hj]
    by_cases h4 : e = c.2.2.2
    · rw [h4]; rfl
    simp [su3PlaquetteWeight, c, h1, h2, h3, h4] at he
  have hsep : BoxSupportsSeparated (dims := fun _ => l)
      (su3PlaquetteWeight p) (su3PlaquetteWeight q) ((q.1 t - p.1 t).valMinAbs.natAbs) := by
    apply boxSupportsSeparated_of_axis hdims t
    intro e a he ha
    simp [boxAxisDistance, hslice p hpi hpj e he, hslice q hqi hqj a ha]
  have hbounds (f : Site l × Directions) (e : Site l × Axis) :
      0 ≤ su3PlaquetteWeight f e ∧ su3PlaquetteWeight f e ≤ 2 := by
    have hdist := box_corners_distinct hdims f
    unfold su3PlaquetteWeight
    generalize boxCorners (dims := fun _ => l) f = Q at hdist ⊢
    obtain ⟨a, b, c, d⟩ := Q
    obtain ⟨ab, ac, ad, bc, bd, cd⟩ := hdist
    dsimp only at ⊢
    constructor
    · positivity
    · by_cases h1 : e = a
      · subst h1; simp [ab, ac, ad]
      · by_cases h2 : e = b
        · subst h2; simp [h1, bc, bd]
        · by_cases h3 : e = c
          · subst h3; simp [h1, h2, cd]
          · by_cases h4 : e = d
            · subst h4; simp [h1, h2, h3]
            · simp [h1, h2, h3, h4]
  have hsum : ∑ e : Site l × Axis, su3PlaquetteWeight p e = 8 := by
    simp [su3PlaquetteWeight, Finset.sum_add_distrib]; norm_num
  have hcont (f : Site l × Directions) : Continuous (su3PlaquetteTrace f) := by
    unfold su3PlaquetteTrace plaquette
    exact SU3Transfer.trace_continuous.comp (by fun_prop)
  have hcov := su3_sharp_box_spatial_clustering (dims := fun _ => l) hdims hβ hrow (B := 2) (by norm_num)
    (fun e => (hbounds p e).1) (fun e => (hbounds q e).1) (fun e => (hbounds q e).2)
    (hcont p) (hcont q) (su3PlaquetteTrace_variation p) (su3PlaquetteTrace_variation q)
    ((q.1 t - p.1 t).valMinAbs.natAbs) hsep
  rw [boxWilsonCovariance, boxWilsonLaw_isotropic, su3WilsonLaw, hsum] at hcov
  simpa [show (8 : ℝ) * 2 = 16 by norm_num] using hcov

/-- Widened rectangular `L^3 × (d + r + 1)` slice-observable clustering at sharp rate `su3RowSharp β`. -/
theorem su3_sharp_rect_slice_clustering {L : ℕ+} (hL : 1 < L.val) {β B : ℝ}
    (hβ : 0 ≤ β) (hrow : su3RowSharp β < 1) (hB : 0 ≤ B)
    (a : PlaquetteTransfer.V (SU3Transfer.Slice L))
    (vs : SU3Transfer.Space L × Fin 3 → ℝ)
    (hvs0 : ∀ e, 0 ≤ vs e) (hvsB : ∀ e, vs e ≤ B)
    (hosc : ∀ U W : SU3Transfer.Slice L, |a U - a W| ≤ ∑ e, vs e * linkDist (U e) (W e))
    (d r : ℕ) (hr1 : 1 ≤ r) (hrd : d ≤ r) :
    |SU3Transfer.connectedSlice (N := SU3Transfer.extent d r) a
      (SU3Transfer.wilsonMoment (L := L) β su3Haar) d| ≤
      ((∑ e, vs e) * B / (1 - su3RowSharp β)) * (su3RowSharp β) ^ d := by
  let N := SU3Transfer.extent d r
  have hN : 1 < N.val := by change 1 < r + d + 1; omega
  have hdims : ∀ μ : Axis, 1 < (rectDims L N μ).val := by
    intro μ; fin_cases μ <;> first | exact hL | exact hN
  let liftW (t : SU3Transfer.Time N) : BoxEdge (rectDims L N) → ℝ := fun e =>
    match e.2 with
    | ⟨0, _⟩ => if rectTimeOf e.1 = t then vs (rectSpaceOf e.1, 0) else 0
    | ⟨1, _⟩ => if rectTimeOf e.1 = t then vs (rectSpaceOf e.1, 1) else 0
    | ⟨2, _⟩ => if rectTimeOf e.1 = t then vs (rectSpaceOf e.1, 2) else 0
    | ⟨3, _⟩ => 0
  have hlift_osc (t : SU3Transfer.Time N) :
      OscVariation (liftW t) (fun W : BoxConfig (rectDims L N) => a (rectSlice t W)) := by
    intro U V
    apply (hosc (rectSlice t U) (rectSlice t V)).trans_eq
    symm
    let eEdge (e : SU3Transfer.Space L × Fin 3) : BoxEdge (rectDims L N) :=
      (rectSiteOf e.1 t, e.2.castSucc)
    have hfilt : (∑ b : BoxEdge (rectDims L N), liftW t b * linkDist (U b) (V b)) =
        ∑ b ∈ Finset.univ.image eEdge, liftW t b * linkDist (U b) (V b) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb; rcases b with ⟨s, μ⟩; fin_cases μ
      · by_cases ht : rectTimeOf s = t
        · exfalso; apply hb; rw [Finset.mem_image]
          exact ⟨(rectSpaceOf s, 0), Finset.mem_univ _, by simp [eEdge, ← ht, rectSiteOf_inv]⟩
        · simp [liftW, ht]
      · by_cases ht : rectTimeOf s = t
        · exfalso; apply hb; rw [Finset.mem_image]
          exact ⟨(rectSpaceOf s, 1), Finset.mem_univ _, by simp [eEdge, ← ht, rectSiteOf_inv]⟩
        · simp [liftW, ht]
      · by_cases ht : rectTimeOf s = t
        · exfalso; apply hb; rw [Finset.mem_image]
          exact ⟨(rectSpaceOf s, 2), Finset.mem_univ _, by simp [eEdge, ← ht, rectSiteOf_inv]⟩
        · simp [liftW, ht]
      · simp [liftW]
    rw [hfilt, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨x, i⟩
      fin_cases i <;> simp [eEdge, liftW, rectSiteOf_time, rectSiteOf_space, rectSlice]
    · intro e1 _ e2 _ heq
      exact Prod.ext (by simpa [eEdge, rectSiteOf_space] using congrArg rectSpaceOf (congrArg Prod.fst heq))
        (Fin.castSucc_injective 3 (congrArg Prod.snd heq))
  have hlift_sum (t : SU3Transfer.Time N) : ∑ b : BoxEdge (rectDims L N), liftW t b = ∑ e, vs e := by
    let eEdge (e : SU3Transfer.Space L × Fin 3) : BoxEdge (rectDims L N) :=
      (rectSiteOf e.1 t, e.2.castSucc)
    have hfilt : (∑ b : BoxEdge (rectDims L N), liftW t b) =
        ∑ b ∈ Finset.univ.image eEdge, liftW t b := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb; rcases b with ⟨s, μ⟩; fin_cases μ
      · by_cases ht : rectTimeOf s = t
        · exfalso; apply hb; rw [Finset.mem_image]
          exact ⟨(rectSpaceOf s, 0), Finset.mem_univ _, by simp [eEdge, ← ht, rectSiteOf_inv]⟩
        · simp [liftW, ht]
      · by_cases ht : rectTimeOf s = t
        · exfalso; apply hb; rw [Finset.mem_image]
          exact ⟨(rectSpaceOf s, 1), Finset.mem_univ _, by simp [eEdge, ← ht, rectSiteOf_inv]⟩
        · simp [liftW, ht]
      · by_cases ht : rectTimeOf s = t
        · exfalso; apply hb; rw [Finset.mem_image]
          exact ⟨(rectSpaceOf s, 2), Finset.mem_univ _, by simp [eEdge, ← ht, rectSiteOf_inv]⟩
        · simp [liftW, ht]
      · simp [liftW]
    rw [hfilt, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨x, i⟩
      fin_cases i <;> simp [eEdge, liftW, rectSiteOf_time, rectSiteOf_space]
    · intro e1 _ e2 _ heq
      exact Prod.ext (by simpa [eEdge, rectSiteOf_space] using congrArg rectSpaceOf (congrArg Prod.fst heq))
        (Fin.castSucc_injective 3 (congrArg Prod.snd heq))
  have hlift_nn (t : SU3Transfer.Time N) (b : BoxEdge (rectDims L N)) : 0 ≤ liftW t b := by
    rcases b with ⟨s, μ⟩; fin_cases μ <;> simp [liftW] <;> split <;> first | exact hvs0 _ | exact le_rfl
  have hlift_B (t : SU3Transfer.Time N) (b : BoxEdge (rectDims L N)) : liftW t b ≤ B := by
    rcases b with ⟨s, μ⟩; fin_cases μ <;> simp [liftW] <;> (try split) <;> first | exact hvsB _ | exact hB
  have hlift_time (t : SU3Transfer.Time N) (b : BoxEdge (rectDims L N)) (hb : liftW t b ≠ 0) :
      b.1 (Fin.last 3) = (t.val : ZMod N.val) := by
    rcases b with ⟨s, μ⟩
    have ht : rectTimeOf s = t := by
      fin_cases μ <;> simp [liftW] at hb
      · exact hb.1
      · exact hb.1
      · exact hb.1
    rw [← ht]; exact (ZMod.natCast_zmod_val (s (Fin.last 3))).symm
  let td : SU3Transfer.Time N := Fin.ofNat N.val d
  have htd_val : td.val = d := Nat.mod_eq_of_lt (show d < r + d + 1 by omega)
  have hsep : BoxSupportsSeparated (liftW 0) (liftW td) d := by
    apply boxSupportsSeparated_of_axis hdims (Fin.last 3)
    intro e b he hb
    rw [boxAxisDistance, hlift_time 0 e he, hlift_time td b hb, htd_val]
    have hhalf : d ≤ N.val / 2 := by change d ≤ (r + d + 1) / 2; omega
    have hmin := ZMod.valMinAbs_natCast_of_le_half (n := N.val) (a := d) hhalf
    change d ≤ ((d : ZMod N.val) - ((0 : Fin N.val).val : ZMod N.val)).valMinAbs.natAbs
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, hmin]; simp
  have hcont (t : SU3Transfer.Time N) :
      Continuous (fun W : BoxConfig (rectDims L N) => a (rectSlice t W)) :=
    a.continuous.comp (continuous_pi fun e => continuous_apply (rectSiteOf e.1 t, e.2.castSucc))
  rw [connectedSlice_eq_rectCovariance a β d r]
  have hcov := su3_sharp_box_spatial_clustering hdims hβ hrow hB
    (hlift_nn 0) (hlift_nn td) (hlift_B td)
    (hcont 0) (hcont td) (hlift_osc 0) (hlift_osc td) d hsep
  rwa [hlift_sum 0] at hcov

private theorem sharp_loopProduct_bounded_oscillation {L : ℕ+}
    (a : PlaquetteTransfer.V (SU3Transfer.Slice L)) (ha : a ∈ loopProducts L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U W : SU3Transfer.Slice L,
      |a U - a W| ≤ ∑ e : SU3Transfer.Space L × Fin 3, B * linkDist (U e) (W e) := by
  have habs : ∀ U : SU3Transfer.Slice L, |a U| ≤ 1 := by
    induction ha using Submonoid.closure_induction with
    | mem f hf => obtain ⟨q, rfl⟩ := hf; exact loopObs_abs_le_one q.1 q.2
    | one => intro U; simp
    | mul f g _ _ ih jh =>
      intro U; change |f U * g U| ≤ 1; rw [abs_mul]
      exact (mul_le_mul (ih U) (jh U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨2, by norm_num, fun U W => ?_⟩
  by_cases hUW : U = W
  · subst hUW; simp [linkDist]
  · have hex : ∃ e : SU3Transfer.Space L × Fin 3, U e ≠ W e := by
      by_contra hall; push Not at hall; exact hUW (funext hall)
    obtain ⟨e₀, he₀⟩ := hex
    have hdiff : |a U - a W| ≤ 2 := (abs_sub _ _).trans (by linarith [habs U, habs W])
    have hsingle : (2 : ℝ) ≤ ∑ e : SU3Transfer.Space L × Fin 3, 2 * linkDist (U e) (W e) := by
      calc (2 : ℝ) = 2 * linkDist (U e₀) (W e₀) := by simp [linkDist, he₀]
        _ ≤ ∑ e : SU3Transfer.Space L × Fin 3, 2 * linkDist (U e) (W e) :=
              Finset.single_le_sum (f := fun e => 2 * linkDist (U e) (W e))
                (fun e _ => mul_nonneg (by norm_num) (by unfold linkDist; split <;> norm_num))
                (Finset.mem_univ e₀)
    exact hdiff.trans hsingle

private theorem sharp_invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hs : S.IsSymmetric) (v z : H) (r q C : ℝ)
    (hq : 0 < q) (hr : q < r) (eigen : S v = r • v)
    (decay : ∀ n : ℕ, ⟪z, (S ^ (n + n)) z⟫_ℝ ≤ C * q ^ (n + n)) : ⟪v, z⟫_ℝ = 0 := by
  have hr₀ := hq.trans hr
  have eigpow (n : ℕ) : (S ^ n) v = r ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, eigen, smul_smul, pow_succ]
  have sym (n : ℕ) : (S ^ n).IsSymmetric := by
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      calc ⟪(S ^ (n + 1)) x, y⟫_ℝ = ⟪S ((S ^ n) x), y⟫_ℝ := by rw [pow_succ', ContinuousLinearMap.mul_apply]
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

/-- **GRAND WIDENED THEOREM (Unconditional Full-Hilbert-Space 4D `SU(3)` Mass Gap up to `su3RowSharp β < 1`):**
For EVERY spatial volume `L ≥ 2`, EVERY coupling `0 < β` with `su3RowSharp β < 1`
(unconditionally covering ALL `0 < β ≤ 47 / 200 = 0.235`), and EVERY nonzero vacuum-orthogonal
physical eigenstate `v ∈ excitedSpace (SU3Transfer.ground L β hβ)` of the actual 4D `SU(3)`
Wilson transfer operator (`SU3Transfer.normalizedHilbert L β v = r • v`, `r > 0`), its energy obeys:
  `0 < -Real.log (su3RowSharp β) ∧ -Real.log (su3RowSharp β) ≤ -Real.log r`! -/
theorem su3_sharp_unconditional_spectral_mass_gap {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hrow : su3RowSharp β < 1)
    (v : SU3Transfer.SliceHilbert L) (hv : v ∈ excitedSpace (SU3Transfer.ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : SU3Transfer.normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowSharp β) ∧ -Real.log (su3RowSharp β) ≤ -Real.log r := by
  let Ω := SU3Transfer.ground L β hβ
  let q := su3RowSharp β
  have hq0 : 0 < q := su3RowSharp_pos hβ
  have hmass_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hrow)
  suffices hle : -Real.log q ≤ -Real.log r from ⟨hmass_pos, hle⟩
  by_contra hbad
  push Not at hbad
  have habove : q < r := (Real.log_lt_log_iff hq0 hr).mp (by linarith)
  let S := SU3Transfer.normalizedHilbert L β
  have hsym : S.IsSymmetric := by
    intro x y
    change ⟪‖SU3Transfer.hilbertTransfer L β‖⁻¹ • SU3Transfer.hilbertTransfer L β x, y⟫_ℝ =
      ⟪x, ‖SU3Transfer.hilbertTransfer L β‖⁻¹ • SU3Transfer.hilbertTransfer L β y⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
    exact congrArg (‖SU3Transfer.hilbertTransfer L β‖⁻¹ * ·) (SU3Transfer.hilbertTransfer_symmetric β x y)
  have hzero (a : PlaquetteTransfer.V (SU3Transfer.Slice L)) (ha : a ∈ loopProducts L) :
      ⟪v, SU3Transfer.centeredSliceVector a Ω⟫_ℝ = 0 := by
    obtain ⟨B, hB, hosc⟩ := sharp_loopProduct_bounded_oscillation a ha
    let C : ℝ := (∑ _e : SU3Transfer.Space L × Fin 3, B) * B / (1 - q)
    apply sharp_invisible_above_rate S hsym v _ r q C hq0 habove eig
    intro n
    have hlim := SU3Transfer.centeredSliceVector_tendsto a β hβ Ω (n + n)
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop (max 1 (n + n))] with k hk
    have hbound := su3_sharp_rect_slice_clustering hL hβ.le hrow hB a (fun _ => B)
      (fun _ => hB) (fun _ => le_rfl) hosc (n + n) k
      (le_trans (le_max_left 1 (n + n)) hk) (le_trans (le_max_right 1 (n + n)) hk)
    exact (le_abs_self _).trans hbound
  have htotal : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← su3_centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩; exact hzero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (htotal hv))

/-- **Explicit Milestone 1D-A Specialization (`0 < β ≤ 47 / 200 = 0.235`):**
Every spatial size `L ≥ 2`, every coupling `0 < β ≤ 47 / 200 = 0.235`, and every excited
physical eigenstate of the 4D `SU(3)` Wilson transfer matrix has strictly positive energy
`≥ -Real.log (su3RowSharp β) > 0` uniformly in `L`. -/
theorem su3_sharp_unconditional_spectral_mass_gap_at_0235 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 47 / 200)
    (v : SU3Transfer.SliceHilbert L) (hv : v ∈ excitedSpace (SU3Transfer.ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : SU3Transfer.normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowSharp β) ∧ -Real.log (su3RowSharp β) ≤ -Real.log r :=
  su3_sharp_unconditional_spectral_mass_gap hL hβ (su3RowSharp_lt_one_of_le_0235 hβ.le hβmax) v hv hne r hr eig

/-! ## 5. Broken-Model Negative Controls -/

/-- **Negative Control 1 (`U(3) \ SU(3)` breaks the `1/2` cubic cofactor theorem by a factor of `2`):**
Taking `U = ω I₃ ∈ SU(3)` and `W₀ = -(conj ω) I₃ ∈ U(3)` (which satisfies `W₀† W₀ = I₃` but
`det W₀ = -1 ≠ 1`), `Re Tr(adj(U - I) * W₀) = 9 > 9/2 = (1/2) * ‖U - I‖_F²`!
This proves the `det = 1` (`SU(3)`, not `U(3)`) group law is genuinely essential to the sharp
cubic Weingarten bound. -/
theorem neg_ctrl_u3_violates_su3_cubic_cofactor_bound :
    let U : G3 := omegaG
    let W₀ : M3 := (-conj omega) • (1 : M3)
    star W₀ * W₀ = 1 ∧ W₀.det = -1 ∧
      (1 / 2 : ℝ) * ‖su3Mat U - 1‖ ^ 2 < ((su3Mat U - 1).adjugate * W₀).trace.re := by
  intro U W₀
  have hom_norm : omega * conj omega = 1 := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    simp only [omega]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp <;> nlinarith
  have hstW : star W₀ = (-omega) • (1 : M3) := by
    dsimp [W₀]; rw [star_smul, star_one]; simp [Complex.star_def]
  have hunit : star W₀ * W₀ = 1 := by
    rw [hstW]; dsimp [W₀]
    rw [smul_mul_smul_comm, mul_one]
    have h1 : (-omega) * (-conj omega) = 1 := by linear_combination hom_norm
    rw [h1, one_smul]
  have hdet : W₀.det = -1 := by
    dsimp [W₀]
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have hc3 : (conj omega) ^ 3 = 1 := by
      have : (conj omega) ^ 3 = conj (omega ^ 3) := (map_pow _ _ _).symm
      rw [this, omega_pow_three, map_one]
    linear_combination -hc3
  have hU_sub : su3Mat U - 1 = (omega - 1) • (1 : M3) := by
    have hU : su3Mat U = omega • (1 : M3) := rfl
    rw [hU, sub_smul, one_smul]
  have hadj : (su3Mat U - 1).adjugate = ((omega - 1) ^ 2) • (1 : M3) := by
    rw [hU_sub]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] <;> ring
  have hsq_om : (omega - 1) ^ 2 = (-3 : ℂ) * omega := by
    have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp only [sq, omega, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im, Complex.mul_im,
        Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    · simp only [sq, omega, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im, Complex.mul_im,
        Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  have htr : ((su3Mat U - 1).adjugate * W₀).trace.re = 9 := by
    rw [hadj]; dsimp [W₀]
    rw [smul_mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have hprod : (omega - 1) ^ 2 * (-conj omega) = 3 := by
      rw [hsq_om]; linear_combination 3 * hom_norm
    rw [hprod]
    simp
    norm_num
  have hnorm : ‖su3Mat U - 1‖ ^ 2 = 9 := by
    rw [hU_sub, frob_norm_sq_eq_trace_star_mul]
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    have hns : (star (omega - 1) * (omega - 1)) = (3 : ℂ) := by
      change conj (omega - 1) * (omega - 1) = 3
      rw [map_sub, map_one]
      have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext <;>
        simp [omega, Complex.mul_re, Complex.mul_im] <;> nlinarith
    rw [hns]
    simp
    norm_num
  refine ⟨hunit, hdet, ?_⟩
  rw [htr, hnorm]
  norm_num

/-- **Negative Control 2 (Sharp Dobrushin Threshold Boundary):**
Just above our widened window at `β = 6 / 25 = 0.24`, `su3RowSharp (6 / 25) > 1` strictly,
proving that the `0.235` window is sharp to within `0.005` (`su3RowSharp (0.235) ≈ 0.9992 < 1 < 1.0263 ≈ su3RowSharp (0.24)`). -/
theorem neg_ctrl_su3RowSharp_gt_one_at_024 : (1 : ℝ) < su3RowSharp (6 / 25) := by
  have he_half_lo : (20506 / 10000 : ℝ) ≤ Real.exp (18 / 25 : ℝ) := by
    have h := Real.exp_bound (x := 18 / 25) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at h
    have h1 := h.1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    norm_num at h1; linarith
  have he6_lo : (4204 / 1000 : ℝ) ≤ Real.exp (6 * (6 / 25 : ℝ)) := by
    have hsplit : Real.exp (6 * (6 / 25 : ℝ)) = Real.exp (18 / 25 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hsq : (20506 / 10000 : ℝ) ^ 2 ≤ Real.exp (18 / 25 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) he_half_lo 2
    linarith [show (4204 / 1000 : ℝ) ≤ (20506 / 10000 : ℝ) ^ 2 by norm_num]
  have hem3_hi : Real.exp (-3 * (6 / 25 : ℝ)) ≤ 491 / 1000 := by
    have h := Real.exp_bound (x := -(18 / 25)) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at h
    have h2 := h.2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
    norm_num at h2
    have heq : -3 * (6 / 25 : ℝ) = -(18 / 25 : ℝ) := by norm_num
    rw [heq]; linarith
  have hfac_lo : 3 * (5 - 3 * (6 / 25 : ℝ) + 4204 / 1000) /
      (14 + 12 * (6 / 25 : ℝ) + 4 * (491 / 1000)) ≤ su3SharpFactor (6 / 25) := by
    unfold su3SharpFactor
    have hden_pos : 0 < 14 + 12 * (6 / 25 : ℝ) + 4 * Real.exp (-3 * (6 / 25 : ℝ)) := by
      have := Real.exp_pos (-3 * (6 / 25 : ℝ)); linarith
    exact div_le_div₀ (by linarith [Real.exp_pos (6 * (6 / 25 : ℝ))]) (by linarith) hden_pos (by linarith)
  have hsq_gt : 1 < (su3RowSharp (6 / 25)) ^ 2 := by
    unfold su3RowSharp
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (su3SharpFactor_pos (by norm_num)).le]
    nlinarith [hfac_lo]
  have hnn : 0 ≤ su3RowSharp (6 / 25) := su3RowSharp_nonneg (by norm_num)
  nlinarith

#print axioms exp_le_quad_upper
#print axioms exp_ge_quad_lower
#print axioms su3_haar_entry_triple
#print axioms su3_haar_re_trace_sq_mul_re_trace
#print axioms su3_diag_psd_quad
#print axioms su3_adjugate_sub_one_trace_le
#print axioms su3_haar_diff_sq_mul_staple_le
#print axioms su3_haar_entry_two_two
#print axioms su3_haar_re_trace_sq_mul_re_trace_sq_le
#print axioms su3_re_trace_ge_neg_three_halves
#print axioms su3SharpFactor_mono
#print axioms su3RowSharp_at_0235_lt_one
#print axioms su3RowSharp_at_0233_lt_one
#print axioms su3_sharp_heatBath_single_flip_diff
#print axioms su3_sharp_box_spatial_clustering
#print axioms su3_sharp_public_wilson_plaquette_clustering
#print axioms su3_sharp_rect_slice_clustering
#print axioms su3_sharp_unconditional_spectral_mass_gap
#print axioms su3_sharp_unconditional_spectral_mass_gap_at_0235
#print axioms neg_ctrl_u3_violates_su3_cubic_cofactor_bound
#print axioms neg_ctrl_su3RowSharp_gt_one_at_024

end
end YangMills.SU3SharpGap
