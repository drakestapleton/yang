-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import FundamentalSU3
import SU3HaarWeingarten
import SU3PlaquetteTransfer
import SU3PlaquettePositivity
import PlaquettePositiveKernel

/-! # First-Principles 4D `SU(3)` Large-Field Peierls Exponential Suppression Theorem

Proves Foundational Balaban Lemma #1 directly on `PublicWilson.wilsonLaw su3GaugeGroup`
for every even 4D periodic hypercubic lattice `(ℤ / (2M)ℤ)⁴` (`M ≥ 1`), every coupling `β > 0`,
every large-field plaquette defect threshold `δ > 0`, and every subset of plaquettes `S`:

1. **Explicit Haar Frobenius-Ball Lower Bound (`su3Haar_frobBall_ge`):**
   Constructive 18D box cover of `SU(3) ⊂ [-1, 1]¹⁸` with `m = ⌈9 / ε⌉` bins per coordinate:
     `(su3Haar {u : G3 | ‖su3Mat u - 1‖ ≤ ε}).toReal ≥ (⌈9 / ε⌉ : ℝ)⁻¹ ^ 18 > 0`.
2. **Volume-Uniform Normalized Partition Function Lower Bound (`su3_wilson_partition_lower_bound`):**
   For all `l : ℕ+`, `β ≥ 0`, `ε > 0`:
     `∫ U, exp(-β * wilsonEnergy U) ∂wilsonPrior l ≥ (haarBallFloor ε ^ 4 * exp(-16 * β * ε²)) ^ |Site l|`.
3. **Abstract FILS / Osterwalder–Seiler Reflection-Positivity Chessboard Inequality (`fils_chessboard_inequality`):**
   Works for EVERY even length `2M` (`M ≥ 1`, not restricted to powers of 2!).
4. **Full 4D Reflection Positivity on `PublicWilson.wilsonLaw`:**
   - *Site-hyperplane reflection positivity* (`site_hyperplane_rp_cs`, Fubini + Cauchy–Schwarz)
     along axes `μ ∈ {α, γ}` in the plaquette plane.
   - *Bond-midpoint reflection positivity* (`bond_midpoint_rp_cs`, single call to
     `PlaquetteTransfer.exp_gram_nonneg` on the gauge-averaged double-cut kernel) along axes
     `μ ∉ {α, γ}` perpendicular to the plaquette plane.
   - Iterated across all 4 axes `(0, 1, 2, 3)` via `permConfig` to prove the full 4D hypercubic
     plaquette chessboard inequality (`su3_4d_plaquette_chessboard`).
5. **Volume-Uniform 4D `SU(3)` Large-Field Peierls Exponential Suppression Theorems:**
   - Single-orientation set `S : Finset (Site (2M))`:
     `(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar {U | ∀ x ∈ S, plaqDefect U x dir.1 dir.2 ≥ δ}).toReal
        ≤ (haarBallFloor ε ^ (-4) * exp(-β * (δ - 16 * ε²))) ^ S.card`,
     completely independent of `M`!
   - Arbitrary mixed-orientation plaquette set `P_S : Finset (Site (2M) × Directions)`:
     `(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar {U | ∀ p ∈ P_S, plaqDefect U p.1 p.2.1 p.2.2 ≥ δ}).toReal
        ≤ (haarBallFloor ε ^ (-4) * exp(-β * (δ - 16 * ε²))) ^ ((P_S.card : ℝ) / 6)`!
   - Explicit weak-coupling exponential decay theorem (`∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀`) AND
     explicit numeric witness at `δ = 1/2, ε = 1/8, β ≥ 1444` (`< exp(-1) < 1`).
6. **Broken-Model Negative Controls (`neg_ctrl_*`):**
   - `neg_ctrl_peierls_delta_zero_prob_one`: at `δ = 0`, defect probability = `1`.
   - `neg_ctrl_peierls_negative_beta_reverses_action`: at `β < 0`, disordered defects strictly
     outweigh the flat vacuum, reversing defect preference.
   - `neg_ctrl_peierls_zero_radius_haar_zero`: at `ε = 0`, `su3Haar {1} = 0`.
-/

set_option autoImplicit false

namespace YangMills.SU3Peierls

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate ENNReal

noncomputable section

/-! ## 1. Explicit Haar Frobenius-Ball Lower Bound & Partition Function Floor -/

/-- Closed Frobenius ball of radius `ε` around `1 ∈ SU(3)`. -/
def frobBall (ε : ℝ) : Set G3 :=
  {u : G3 | ‖su3Mat u - 1‖ ≤ ε}

/-- Explicit positive lower bound on `su3Haar (frobBall ε)` from the constructive 18D box cover:
`haarBallFloor ε = (⌈9 / ε⌉ ^ 18)⁻¹`. -/
def haarBallFloor (ε : ℝ) : ℝ :=
  (((Nat.ceil (9 / ε) : ℝ) ^ 18)⁻¹)

theorem haarBallFloor_pos {ε : ℝ} (hε : 0 < ε) : 0 < haarBallFloor ε := by
  unfold haarBallFloor
  have hceil : 0 < Nat.ceil (9 / ε) := Nat.ceil_pos.mpr (by positivity)
  have hcast : (0 : ℝ) < (Nat.ceil (9 / ε) : ℝ) := Nat.cast_pos.mpr hceil
  positivity

theorem frobBall_isClosed (ε : ℝ) : IsClosed (frobBall ε) :=
  isClosed_le ((su3Mat_continuous.sub continuous_const).norm) continuous_const

theorem frobBall_measurableSet (ε : ℝ) : MeasurableSet (frobBall ε) :=
  (frobBall_isClosed ε).measurableSet

theorem one_mem_frobBall {ε : ℝ} (hε : 0 ≤ ε) : (1 : G3) ∈ frobBall ε := by
  change ‖su3Mat (1 : G3) - 1‖ ≤ ε
  rw [show su3Mat (1 : G3) = 1 from rfl, sub_self, norm_zero]
  exact hε

/-- Exact Frobenius-norm squared identity in terms of the 18 real matrix-entry coordinates. -/
theorem frob_sub_sq_eq_sum_coord (u v : G3) :
    ‖su3Mat u - su3Mat v‖ ^ 2 = ∑ idx : EntryCoord, (coord u idx - coord v idx) ^ 2 := by
  have hnorm : ‖su3Mat u - su3Mat v‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖(su3Mat u - su3Mat v) i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖(su3Mat u - su3Mat v) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Real.rpow_two _
  rw [hnorm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coord, ↓reduceIte, Bool.false_eq_true]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change ((su3Mat u i j).re - (su3Mat v i j).re) * ((su3Mat u i j).re - (su3Mat v i j).re) +
      ((su3Mat u i j).im - (su3Mat v i j).im) * ((su3Mat u i j).im - (su3Mat v i j).im) =
      ((su3Mat u i j).im - (su3Mat v i j).im) ^ 2 + ((su3Mat u i j).re - (su3Mat v i j).re) ^ 2
  ring

/-- Every real matrix-entry coordinate of `u ∈ SU(3)` lies in `[-1, 1]`. -/
theorem coord_abs_le_one (u : G3) (idx : EntryCoord) : |coord u idx| ≤ 1 := by
  have hb : ‖u.val.val idx.1 idx.2.1‖ ≤ 1 := entry_norm_bound_of_unitary u.val.prop idx.1 idx.2.1
  unfold coord
  cases idx.2.2
  · exact (Complex.abs_re_le_norm _).trans hb
  · exact (Complex.abs_im_le_norm _).trans hb

private theorem frob_norm_sq_eq_trace_star_mul (A : M3) :
    ‖A‖ ^ 2 = (star A * A).trace.re := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Left multiplication by a unitary matrix preserves Frobenius norm. -/
theorem frob_norm_mul_left_su3 (g : G3) (A : M3) : ‖su3Mat g * A‖ = ‖A‖ := by
  have h1 : ‖su3Mat g * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace_star_mul, frob_norm_sq_eq_trace_star_mul]
    have hst : star (su3Mat g * A) * (su3Mat g * A) = star A * A := by
      rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (su3Mat g)) (su3Mat g) A]
      have hu : star (su3Mat g) * su3Mat g = 1 := g.val.prop.1
      rw [hu, Matrix.one_mul]
    rw [hst]
  nlinarith [norm_nonneg (su3Mat g * A), norm_nonneg A]

/-- **Theorem 1A (Explicit Positive Lower Bound on the `su3Haar` Measure of a Frobenius Ball):**
For EVERY `ε > 0`, `haarBallFloor ε = (⌈9 / ε⌉ ^ 18)⁻¹ ≤ (su3Haar (frobBall ε)).toReal`. -/
theorem su3Haar_frobBall_ge {ε : ℝ} (hε : 0 < ε) :
    haarBallFloor ε ≤ (su3Haar (frobBall ε)).toReal := by
  classical
  set m : ℕ := Nat.ceil (9 / ε)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ge : 9 / ε ≤ (m : ℝ) := Nat.le_ceil (9 / ε)
  let binOf (x : ℝ) : Fin m :=
    ⟨min (m - 1) (Nat.floor ((x + 1) * (m : ℝ) / 2)), by omega⟩
  have hbin_diff {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (heq : binOf x = binOf y) :
      |x - y| ≤ 2 / (m : ℝ) := by
    have hx_lo : -1 ≤ x := (abs_le.mp hx).1
    have hx_hi : x ≤ 1 := (abs_le.mp hx).2
    have hy_lo : -1 ≤ y := (abs_le.mp hy).1
    have hy_hi : y ≤ 1 := (abs_le.mp hy).2
    let fx : ℝ := (x + 1) * (m : ℝ) / 2
    let fy : ℝ := (y + 1) * (m : ℝ) / 2
    have hfx_nn : 0 ≤ fx := div_nonneg (mul_nonneg (by linarith) hm_real.le) (by norm_num)
    have hfy_nn : 0 ≤ fy := div_nonneg (mul_nonneg (by linarith) hm_real.le) (by norm_num)
    have hfx_le : fx ≤ (m : ℝ) := by dsimp [fx]; nlinarith
    have hfy_le : fy ≤ (m : ℝ) := by dsimp [fy]; nlinarith
    have hval : min (m - 1) (Nat.floor fx) = min (m - 1) (Nat.floor fy) :=
      congrArg Fin.val heq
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
          have : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
          exact_mod_cast this
        exact ⟨h1.trans (Nat.floor_le ht0), htm.trans_eq h2.symm⟩
    obtain ⟨h1x, h2x⟩ := hk_bounds fx hfx_nn hfx_le
    obtain ⟨h1y, h2y⟩ := hk_bounds fy hfy_nn hfy_le
    rw [hval] at h1x h2x
    have hdiff_f : |fx - fy| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hrew : fx - fy = (x - y) * ((m : ℝ) / 2) := by dsimp [fx, fy]; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2)] at hdiff_f
    rw [le_div_iff₀ hm_real]
    linarith
  let cell (u : G3) : EntryCoord → Fin m := fun idx => binOf (coord u idx)
  let S_cells : Finset (EntryCoord → Fin m) := Finset.univ.filter fun c => ∃ u : G3, cell u = c
  let rep (c : EntryCoord → Fin m) : G3 :=
    if h : ∃ u : G3, cell u = c then Classical.choose h else 1
  have hrep_cell {c : EntryCoord → Fin m} (hc : c ∈ S_cells) : cell (rep c) = c := by
    have h : ∃ u : G3, cell u = c := (Finset.mem_filter.mp hc).2
    simp only [rep, dif_pos h]
    exact Classical.choose_spec h
  have hcover : (Set.univ : Set G3) ⊆ ⋃ c ∈ S_cells, (fun w => rep c * w) '' frobBall ε := by
    intro u _
    have hc : cell u ∈ S_cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
    refine Set.mem_biUnion hc ?_
    refine ⟨(rep (cell u))⁻¹ * u, ?_, by group⟩
    change ‖su3Mat ((rep (cell u))⁻¹ * u) - 1‖ ≤ ε
    have hmul : su3Mat (rep (cell u)) * (su3Mat ((rep (cell u))⁻¹ * u) - 1) =
        su3Mat u - su3Mat (rep (cell u)) := by
      have hm : su3Mat (rep (cell u)) * su3Mat ((rep (cell u))⁻¹ * u) = su3Mat u := by
        change (rep (cell u) * ((rep (cell u))⁻¹ * u)).val.val = u.val.val
        simp
      rw [Matrix.mul_sub, Matrix.mul_one, hm]
    rw [← frob_norm_mul_left_su3 (rep (cell u)), hmul]
    have hsq : ‖su3Mat u - su3Mat (rep (cell u))‖ ^ 2 ≤ ε ^ 2 := by
      rw [frob_sub_sq_eq_sum_coord]
      have hterm (idx : EntryCoord) : (coord u idx - coord (rep (cell u)) idx) ^ 2 ≤ (2 / (m : ℝ)) ^ 2 := by
        have hce : binOf (coord u idx) = binOf (coord (rep (cell u)) idx) :=
          congrFun (hrep_cell hc).symm idx
        have hd := hbin_diff (coord_abs_le_one u idx) (coord_abs_le_one (rep (cell u)) idx) hce
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      calc ∑ idx : EntryCoord, (coord u idx - coord (rep (cell u)) idx) ^ 2
          ≤ ∑ _idx : EntryCoord, (2 / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun idx _ => hterm idx
        _ = 18 * (2 / (m : ℝ)) ^ 2 := by
              simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        _ = 72 / (m : ℝ) ^ 2 := by ring
        _ ≤ 81 / (m : ℝ) ^ 2 := by gcongr; norm_num
        _ ≤ ε ^ 2 := by
              rw [div_le_iff₀ (sq_pos_of_pos hm_real)]
              have hmε : 9 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
              nlinarith
    nlinarith [norm_nonneg (su3Mat u - su3Mat (rep (cell u))), hε]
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
  have hcard : S_cells.card ≤ m ^ 18 := by
    calc S_cells.card ≤ Fintype.card (EntryCoord → Fin m) := Finset.card_le_univ S_cells
      _ = m ^ Fintype.card EntryCoord := by rw [Fintype.card_fun, Fintype.card_fin]
      _ = m ^ 18 := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h1' : (1 : ℝ≥0∞) ≤ ((m ^ 18 : ℕ) : ℝ≥0∞) * su3Haar (frobBall ε) :=
    h1.trans (mul_le_mul_left (Nat.cast_le.mpr hcard) _)
  have h1_real : (1 : ℝ) ≤ ((m : ℝ) ^ 18) * (su3Haar (frobBall ε)).toReal := by
    have hfin : ((m ^ 18 : ℕ) : ℝ≥0∞) * su3Haar (frobBall ε) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    have htr := ENNReal.toReal_mono hfin h1'
    simp only [ENNReal.toReal_one, ENNReal.toReal_mul, Nat.cast_pow] at htr
    exact htr
  unfold haarBallFloor
  rw [inv_le_iff_one_le_mul₀ (pow_pos hm_real 18)]
  linarith

/-- Exact identity `1 - (1/3) Re Tr(u) = (1/6) ‖u - I₃‖_F²` for every `u ∈ SU(3)`. -/
theorem one_sub_normalizedTrace_eq_frob_sq (u : G3) :
    1 - normalizedTrace u = (1 / 6 : ℝ) * ‖su3Mat u - 1‖ ^ 2 := by
  rw [frob_norm_sq_eq_trace_star_mul]
  have hu : star (su3Mat u) * su3Mat u = 1 := u.val.prop.1
  have hst : star (su3Mat u - 1) * (su3Mat u - 1) = 2 • (1 : M3) - star (su3Mat u) - su3Mat u := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hu, two_nsmul]
    abel
  rw [hst, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have htr_star : (star (su3Mat u)).trace.re = (su3Mat u).trace.re := by
    change (Matrix.conjTranspose (su3Mat u)).trace.re = (su3Mat u).trace.re
    rw [Matrix.trace_conjTranspose]; rfl
  simp only [Complex.sub_re, htr_star, nsmul_eq_mul, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  change 1 - (su3Mat u).trace.re / 3 = (1 / 6 : ℝ) * (2 * 3 - (su3Mat u).trace.re - (su3Mat u).trace.re)
  ring

/-- Frobenius distance to `1` is invariant under group inversion in `SU(3)`. -/
theorem frob_inv_sub_one (u : G3) : ‖su3Mat u⁻¹ - 1‖ = ‖su3Mat u - 1‖ := by
  have h : su3Mat u * (su3Mat u⁻¹ - 1) = -(su3Mat u - 1) := by
    have hm : su3Mat u * su3Mat u⁻¹ = 1 := u.val.prop.2
    rw [Matrix.mul_sub, Matrix.mul_one, hm]; abel
  rw [← frob_norm_mul_left_su3 u, h, norm_neg]

/-- Subadditivity of Frobenius distance to `1` along `SU(3)` products. -/
theorem frob_mul_sub_one_le (u v : G3) :
    ‖su3Mat (u * v) - 1‖ ≤ ‖su3Mat u - 1‖ + ‖su3Mat v - 1‖ := by
  have hsplit : su3Mat (u * v) - 1 = su3Mat u * (su3Mat v - 1) + (su3Mat u - 1) := by
    have hm : su3Mat (u * v) = su3Mat u * su3Mat v := rfl
    rw [hm, Matrix.mul_sub, Matrix.mul_one]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (by rw [frob_norm_mul_left_su3, add_comm])

/-- If all 4 links of a plaquette lie in `frobBall ε`, then `1 - (1/3) Re Tr(U_p) ≤ (8/3) ε²`. -/
theorem plaquette_defect_le_of_frobBall {ε : ℝ} (_hε : 0 ≤ ε) {u₁ u₂ u₃ u₄ : G3}
    (h1 : u₁ ∈ frobBall ε) (h2 : u₂ ∈ frobBall ε) (h3 : u₃ ∈ frobBall ε) (h4 : u₄ ∈ frobBall ε) :
    1 - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) ≤ (8 / 3 : ℝ) * ε ^ 2 := by
  rw [one_sub_normalizedTrace_eq_frob_sq]
  have hnorm : ‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖ ≤ 4 * ε := by
    calc ‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖
        ≤ ‖su3Mat u₁ - 1‖ + ‖su3Mat (u₂ * (u₃⁻¹ * u₄⁻¹)) - 1‖ := frob_mul_sub_one_le _ _
      _ ≤ ‖su3Mat u₁ - 1‖ + (‖su3Mat u₂ - 1‖ + ‖su3Mat (u₃⁻¹ * u₄⁻¹) - 1‖) :=
            add_le_add le_rfl (frob_mul_sub_one_le _ _)
      _ ≤ ‖su3Mat u₁ - 1‖ + (‖su3Mat u₂ - 1‖ + (‖su3Mat u₃⁻¹ - 1‖ + ‖su3Mat u₄⁻¹ - 1‖)) :=
            add_le_add le_rfl (add_le_add le_rfl (frob_mul_sub_one_le _ _))
      _ = ‖su3Mat u₁ - 1‖ + (‖su3Mat u₂ - 1‖ + (‖su3Mat u₃ - 1‖ + ‖su3Mat u₄ - 1‖)) := by
            rw [frob_inv_sub_one, frob_inv_sub_one]
      _ ≤ ε + (ε + (ε + ε)) := add_le_add h1 (add_le_add h2 (add_le_add h3 h4))
      _ = 4 * ε := by ring
  have hsq : ‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖ ^ 2 ≤ (4 * ε) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

/-- Product Haar prior on `Configuration su3GaugeGroup l`. -/
def wilsonPrior (l : ℕ+) : Measure (Configuration su3GaugeGroup l) :=
  Measure.pi fun _ : Site l × Axis => su3Haar

instance wilsonPrior_isProbability (l : ℕ+) : IsProbabilityMeasure (wilsonPrior l) := by
  unfold wilsonPrior; infer_instance

/-- **Theorem 1B (Volume-Uniform 4D `SU(3)` Normalized Wilson Partition Function Lower Bound):**
Directly on `PublicWilson.wilsonEnergy` over `Configuration su3GaugeGroup l` for EVERY `l : ℕ+`,
EVERY `β ≥ 0`, and EVERY `ε > 0`:
  `(haarBallFloor ε ^ 4 * exp(-16 * β * ε²)) ^ |Site l| ≤ ∫ U, exp(-β * wilsonEnergy U) ∂wilsonPrior l`. -/
theorem su3_wilson_partition_lower_bound (l : ℕ+) {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    (haarBallFloor ε ^ 4 * Real.exp (-16 * β * ε ^ 2)) ^ Fintype.card (Site l) ≤
      ∫ U : Configuration su3GaugeGroup l, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l := by
  let B : Set (Configuration su3GaugeGroup l) := Set.univ.pi fun _ => frobBall ε
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => frobBall_measurableSet ε
  have hcont : Continuous (fun U : Configuration su3GaugeGroup l => Real.exp (-β * wilsonEnergy U)) :=
    Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous l))
  have hint : Integrable (fun U : Configuration su3GaugeGroup l => Real.exp (-β * wilsonEnergy U))
      (wilsonPrior l) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcard_dir : Fintype.card Directions = 6 := by decide
  have hcard_axis : Fintype.card Axis = 4 := by decide
  have henergy_le (U : Configuration su3GaugeGroup l) (hU : U ∈ B) :
      wilsonEnergy U ≤ 16 * (Fintype.card (Site l) : ℝ) * ε ^ 2 := by
    unfold wilsonEnergy
    have hterm (p : Site l × Directions) :
        1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((su3GaugeGroup.n + 1 : ℕ) : ℝ) ≤
          (8 / 3 : ℝ) * ε ^ 2 := by
      have h1 : U (p.1, p.2.val.1) ∈ frobBall ε := hU _ (Set.mem_univ _)
      have h2 : U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ∈ frobBall ε := hU _ (Set.mem_univ _)
      have h3 : U (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∈ frobBall ε := hU _ (Set.mem_univ _)
      have h4 : U (p.1, p.2.val.2) ∈ frobBall ε := hU _ (Set.mem_univ _)
      have hbd := plaquette_defect_le_of_frobBall hε.le h1 h2 h3 h4
      change 1 - normalizedTrace (plaquette U p.1 p.2.val.1 p.2.val.2) ≤ (8 / 3 : ℝ) * ε ^ 2
      exact hbd
    calc ∑ p : Site l × Directions,
            (1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((su3GaugeGroup.n + 1 : ℕ) : ℝ))
        ≤ ∑ _p : Site l × Directions, ((8 / 3 : ℝ) * ε ^ 2) := Finset.sum_le_sum fun p _ => hterm p
      _ = (Fintype.card (Site l × Directions) : ℝ) * ((8 / 3 : ℝ) * ε ^ 2) := by
            simp [Finset.sum_const]
      _ = ((Fintype.card (Site l) : ℝ) * 6) * ((8 / 3 : ℝ) * ε ^ 2) := by
            rw [Fintype.card_prod, hcard_dir, Nat.cast_mul]; norm_num
      _ = 16 * (Fintype.card (Site l) : ℝ) * ε ^ 2 := by ring
  have hmeas_B : (haarBallFloor ε ^ 4) ^ Fintype.card (Site l) ≤ (wilsonPrior l B).toReal := by
    have hpi : wilsonPrior l B = ∏ _e : Site l × Axis, su3Haar (frobBall ε) := by
      unfold wilsonPrior B
      exact Measure.pi_pi (fun _ : Site l × Axis => su3Haar) (fun _ => frobBall ε)
    rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_prod, hcard_axis,
      ENNReal.toReal_pow, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (haarBallFloor_pos hε).le (su3Haar_frobBall_ge hε) 4) _
  let c_exp : ℝ := Real.exp (-β * (16 * (Fintype.card (Site l) : ℝ) * ε ^ 2))
  have hc_eq : c_exp = (Real.exp (-16 * β * ε ^ 2)) ^ Fintype.card (Site l) := by
    dsimp [c_exp]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hrestrict : (wilsonPrior l B).toReal * c_exp ≤
      ∫ U : Configuration su3GaugeGroup l, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l := by
    calc (wilsonPrior l B).toReal * c_exp
        = ∫ _U in B, c_exp ∂wilsonPrior l := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ U in B, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hB_meas ?_
            intro U hU
            exact Real.exp_le_exp.mpr (by nlinarith [henergy_le U hU])
      _ ≤ ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l :=
            setIntegral_le_integral hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
  calc (haarBallFloor ε ^ 4 * Real.exp (-16 * β * ε ^ 2)) ^ Fintype.card (Site l)
      = (haarBallFloor ε ^ 4) ^ Fintype.card (Site l) *
          (Real.exp (-16 * β * ε ^ 2)) ^ Fintype.card (Site l) := mul_pow _ _ _
    _ = (haarBallFloor ε ^ 4) ^ Fintype.card (Site l) * c_exp := by rw [hc_eq]
    _ ≤ (wilsonPrior l B).toReal * c_exp :=
          mul_le_mul_of_nonneg_right hmeas_B (Real.exp_pos _).le
    _ ≤ ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l := hrestrict

/-! ## 2. Abstract FILS / Osterwalder–Seiler Reflection-Positivity Chessboard Inequality -/

/-- Mirror reflection on `ZMod (2 * M)` across the cut between `2M - 1` and `0` (and `M - 1` and `M`):
maps `t ↦ -(t + 1)`. -/
def zmodMirror (M : ℕ+) (t : ZMod (2 * M.val)) : ZMod (2 * M.val) := -(t + 1)

lemma zmodMirror_involutive (M : ℕ+) (t : ZMod (2 * M.val)) :
    zmodMirror M (zmodMirror M t) = t := by
  unfold zmodMirror; ring

/-- Left-half reflection of a `2M`-tuple `f : ZMod (2M) → α`. -/
def reflectLeft {M : ℕ+} {α : Type*} (f : ZMod (2 * M.val) → α) (t : ZMod (2 * M.val)) : α :=
  if t.val < M.val then f t else f (zmodMirror M t)

/-- Right-half reflection of a `2M`-tuple `f : ZMod (2M) → α`. -/
def reflectRight {M : ℕ+} {α : Type*} (f : ZMod (2 * M.val) → α) (t : ZMod (2 * M.val)) : α :=
  if t.val < M.val then f (zmodMirror M t) else f t

private instance evenNeZero (M : ℕ+) : NeZero (2 * M.val) :=
  ⟨Nat.mul_ne_zero (by decide) M.ne_zero⟩

lemma zmodMirror_val {M : ℕ+} (t : ZMod (2 * M.val)) :
    (zmodMirror M t).val = 2 * M.val - 1 - t.val := by
  have ht : t.val < 2 * M.val := t.val_lt
  have hsum : (t.val + (2 * M.val - 1 - t.val) : ℕ) + 1 = 2 * M.val := by omega
  have heq : zmodMirror M t = ((2 * M.val - 1 - t.val : ℕ) : ZMod (2 * M.val)) := by
    unfold zmodMirror
    apply eq_of_sub_eq_zero
    have h1 : -(t + 1) - ((2 * M.val - 1 - t.val : ℕ) : ZMod (2 * M.val)) =
        -(((t.val + (2 * M.val - 1 - t.val) + 1 : ℕ) : ZMod (2 * M.val))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [h1, hsum, ZMod.natCast_self, neg_zero]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 2A (Abstract FILS / Osterwalder–Seiler Chessboard Inequality for EVERY Even `2M ≥ 2`):** -/
theorem fils_chessboard_inequality {M : ℕ+} {α : Type*} [SMul ℝ α]
    (Z : (ZMod (2 * M.val) → α) → ℝ)
    (hshift : ∀ (f : ZMod (2 * M.val) → α) (s : ZMod (2 * M.val)),
      Z (fun t => f (t + s)) = Z f)
    (hscale : ∀ (f : ZMod (2 * M.val) → α) (c : ZMod (2 * M.val) → ℝ),
      Z (fun t => c t • f t) = (∏ t : ZMod (2 * M.val), c t) * Z f)
    (hrp : ∀ f : ZMod (2 * M.val) → α,
      Z f ^ 2 ≤ Z (reflectLeft f) * Z (reflectRight f))
    (hnonneg : ∀ a : α, 0 ≤ Z (fun _ => a))
    (f : ZMod (2 * M.val) → α) :
    |Z f| ^ (2 * M.val) ≤ ∏ t : ZMod (2 * M.val), Z (fun _ => f t) := by
  classical
  have hMpos : 0 < M.val := M.prop
  have h2M_pos : 0 < 2 * M.val := by omega
  have hnorm_bound : ∀ c : ZMod (2 * M.val) → ℝ, (∀ t, 0 < c t) →
      (∀ t, Z (fun _ => f t) ≤ c t ^ (2 * M.val)) → |Z f| ≤ ∏ t, c t := by
    intro c hc hcle
    let g : ZMod (2 * M.val) → α := fun t => (c t)⁻¹ • f t
    have hg_le (i : ZMod (2 * M.val)) : Z (fun _ => g i) ≤ 1 := by
      have hsc : Z (fun _ => g i) = (∏ _t : ZMod (2 * M.val), (c i)⁻¹) * Z (fun _ => f i) :=
        hscale (fun _ => f i) (fun _ => (c i)⁻¹)
      rw [hsc, Finset.prod_const, Finset.card_univ, ZMod.card, inv_pow, inv_mul_le_iff₀ (pow_pos (hc i) _)]
      simpa using hcle i
    have hg_nn (i : ZMod (2 * M.val)) : 0 ≤ Z (fun _ => g i) := hnonneg (g i)
    let Φ (σ : ZMod (2 * M.val) → ZMod (2 * M.val)) : ℝ := |Z (fun t => g (σ t))|
    have hne : (Finset.univ : Finset (ZMod (2 * M.val) → ZMod (2 * M.val))).Nonempty :=
      ⟨id, Finset.mem_univ _⟩
    obtain ⟨σ₀, _, hσ₀_max⟩ := Finset.exists_max_image Finset.univ Φ hne
    set B : ℝ := Φ σ₀
    have hB_ge (σ : ZMod (2 * M.val) → ZMod (2 * M.val)) : Φ σ ≤ B :=
      hσ₀_max σ (Finset.mem_univ σ)
    have hB_le_one : B ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hB_pos : 0 < B := by linarith
      let hasRun (σ : ZMod (2 * M.val) → ZMod (2 * M.val)) (r : ℕ) : Prop :=
        ∃ s k : ZMod (2 * M.val), ∀ j : ℕ, j < r → σ (s + (j : ZMod (2 * M.val))) = k
      let maxSet : Finset (ZMod (2 * M.val) → ZMod (2 * M.val)) :=
        Finset.univ.filter fun σ => Φ σ = B
      have hmax_ne : maxSet.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let runLen (σ : ZMod (2 * M.val) → ZMod (2 * M.val)) : ℕ :=
        Finset.sup ((Finset.range (2 * M.val + 1)).filter (hasRun σ)) id
      have hrun_mem (σ : ZMod (2 * M.val) → ZMod (2 * M.val)) :
          hasRun σ (runLen σ) ∧ runLen σ ≤ 2 * M.val := by
        let S := (Finset.range (2 * M.val + 1)).filter (hasRun σ)
        have h1 : 1 ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, σ 0, fun j hj => ?_⟩⟩
          have : j = 0 := by omega
          subst this; simp
        obtain ⟨r, hrS, hrmax⟩ := Finset.exists_max_image S id ⟨1, h1⟩
        have hsup : runLen σ = r := le_antisymm (Finset.sup_le fun x hx => hrmax x hx)
          (Finset.le_sup (f := id) hrS)
        rw [hsup]
        exact ⟨(Finset.mem_filter.mp hrS).2, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrS).1)⟩
      have hrun_ge (σ : ZMod (2 * M.val) → ZMod (2 * M.val)) {r : ℕ}
          (hr : r ≤ 2 * M.val) (h : hasRun σ r) : r ≤ runLen σ :=
        Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      obtain ⟨σ, hσ_mem, hσ_best⟩ := Finset.exists_max_image maxSet runLen hmax_ne
      have hΦσ : Φ σ = B := (Finset.mem_filter.mp hσ_mem).2
      obtain ⟨⟨s₀, k₀, hrun⟩, hr_le⟩ := hrun_mem σ
      set r := runLen σ
      have hr_pos : 1 ≤ r := hrun_ge σ (by omega) ⟨0, σ 0, fun j hj => by
        have : j = 0 := by omega
        subst this; simp⟩
      by_cases hfull : r = 2 * M.val
      · have hconst : (fun t => g (σ t)) = (fun _ => g k₀) := by
          funext t
          have h1 := hrun ((t - s₀).val) (by rw [hfull]; exact (t - s₀).val_lt)
          rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
          rw [h1]
        have hle1 : Φ σ ≤ 1 := by
          dsimp [Φ]; rw [hconst, abs_of_nonneg (hg_nn k₀)]; exact hg_le k₀
        linarith
      · have hr_lt : r < 2 * M.val := lt_of_le_of_ne hr_le hfull
        by_cases hrM : r ≤ M.val
        · let shift : ZMod (2 * M.val) := s₀ - ((M.val - r : ℕ) : ZMod (2 * M.val))
          let τ : ZMod (2 * M.val) → ZMod (2 * M.val) := fun t => σ (t + shift)
          have hΦτ : Φ τ = B := by
            dsimp [Φ, τ]; rw [hshift (fun t => g (σ t)) shift]; exact hΦσ
          have hrpτ : B ^ 2 ≤ Φ (reflectLeft τ) * Φ (reflectRight τ) := by
            have h1 := hrp (fun t => g (τ t))
            have hl : reflectLeft (fun t => g (τ t)) = fun t => g (reflectLeft τ t) := by
              funext t; unfold reflectLeft; split_ifs <;> rfl
            have hr' : reflectRight (fun t => g (τ t)) = fun t => g (reflectRight τ t) := by
              funext t; unfold reflectRight; split_ifs <;> rfl
            rw [hl, hr'] at h1
            have habs : B ^ 2 = Z (fun t => g (τ t)) ^ 2 := by rw [← hΦτ]; dsimp [Φ]; exact sq_abs _
            rw [habs]
            exact h1.trans (by
              calc Z (fun t => g (reflectLeft τ t)) * Z (fun t => g (reflectRight τ t))
                  ≤ |Z (fun t => g (reflectLeft τ t)) * Z (fun t => g (reflectRight τ t))| := le_abs_self _
                _ = Φ (reflectLeft τ) * Φ (reflectRight τ) := abs_mul _ _)
          have hL_eq : Φ (reflectLeft τ) = B := by
            have hLle := hB_ge (reflectLeft τ)
            have hRle := hB_ge (reflectRight τ)
            nlinarith [abs_nonneg (Z (fun t => g (reflectLeft τ t))),
              abs_nonneg (Z (fun t => g (reflectRight τ t)))]
          have hL_mem : reflectLeft τ ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_eq⟩
          have hrun2r : hasRun (reflectLeft τ) (2 * r) := by
            refine ⟨((M.val - r : ℕ) : ZMod (2 * M.val)), k₀, fun j hj => ?_⟩
            let idx : ZMod (2 * M.val) := ((M.val - r : ℕ) : ZMod (2 * M.val)) + (j : ZMod (2 * M.val))
            have hidx_val : idx.val = M.val - r + j := by
              dsimp [idx]; rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            unfold reflectLeft
            by_cases hjm : j < r
            · have hlt : idx.val < M.val := by omega
              rw [if_pos hlt]
              dsimp [τ, idx, shift]
              have harg : ((M.val - r : ℕ) : ZMod (2 * M.val)) + (j : ZMod (2 * M.val)) +
                  (s₀ - ((M.val - r : ℕ) : ZMod (2 * M.val))) = s₀ + (j : ZMod (2 * M.val)) := by ring
              rw [harg]
              exact hrun j hjm
            · have hge : ¬ idx.val < M.val := by omega
              rw [if_neg hge]
              dsimp [τ]
              have hmir_val : (zmodMirror M idx).val = 2 * M.val - 1 - (M.val - r + j) := by
                rw [zmodMirror_val, hidx_val]
              let j' : ℕ := 2 * r - 1 - j
              have hj'_lt : j' < r := by omega
              have harg : zmodMirror M idx + shift = s₀ + (j' : ZMod (2 * M.val)) := by
                have hcast : zmodMirror M idx = ((M.val - r + j' : ℕ) : ZMod (2 * M.val)) := by
                  rw [← ZMod.natCast_zmod_val (zmodMirror M idx), hmir_val]
                  congr 1; omega
                rw [hcast]; dsimp [shift]; push_cast; ring
              rw [harg]
              exact hrun j' hj'_lt
          have hle_best : runLen (reflectLeft τ) ≤ r := hσ_best (reflectLeft τ) hL_mem
          have hge_2r : 2 * r ≤ runLen (reflectLeft τ) := hrun_ge (reflectLeft τ) (by omega) hrun2r
          omega
        · push Not at hrM
          let τ : ZMod (2 * M.val) → ZMod (2 * M.val) := fun t => σ (t + s₀)
          have hΦτ : Φ τ = B := by
            dsimp [Φ, τ]; rw [hshift (fun t => g (σ t)) s₀]; exact hΦσ
          have hL_const : ∀ t : ZMod (2 * M.val), reflectLeft τ t = k₀ := by
            intro t
            unfold reflectLeft
            by_cases ht : t.val < M.val
            · rw [if_pos ht]; dsimp [τ]
              have h1 := hrun t.val (by omega)
              rwa [ZMod.natCast_zmod_val, add_comm] at h1
            · rw [if_neg ht]; dsimp [τ]
              have hmir : (zmodMirror M t).val < M.val := by
                rw [zmodMirror_val]; have := t.val_lt; omega
              have h1 := hrun (zmodMirror M t).val (by omega)
              rwa [ZMod.natCast_zmod_val, add_comm] at h1
          have hL_le1 : Φ (reflectLeft τ) ≤ 1 := by
            have heq : (fun t => g (reflectLeft τ t)) = fun _ => g k₀ := by funext t; rw [hL_const t]
            dsimp [Φ]; rw [heq, abs_of_nonneg (hg_nn k₀)]; exact hg_le k₀
          have hrpτ : B ^ 2 ≤ Φ (reflectLeft τ) * Φ (reflectRight τ) := by
            have h1 := hrp (fun t => g (τ t))
            have hl : reflectLeft (fun t => g (τ t)) = fun t => g (reflectLeft τ t) := by
              funext t; unfold reflectLeft; split_ifs <;> rfl
            have hr' : reflectRight (fun t => g (τ t)) = fun t => g (reflectRight τ t) := by
              funext t; unfold reflectRight; split_ifs <;> rfl
            rw [hl, hr'] at h1
            have habs : B ^ 2 = Z (fun t => g (τ t)) ^ 2 := by rw [← hΦτ]; dsimp [Φ]; exact sq_abs _
            rw [habs]
            exact h1.trans (by
              calc Z (fun t => g (reflectLeft τ t)) * Z (fun t => g (reflectRight τ t))
                  ≤ |Z (fun t => g (reflectLeft τ t)) * Z (fun t => g (reflectRight τ t))| := le_abs_self _
                _ = Φ (reflectLeft τ) * Φ (reflectRight τ) := abs_mul _ _)
          have hR_leB := hB_ge (reflectRight τ)
          nlinarith [abs_nonneg (Z (fun t => g (reflectRight τ t)))]
    have hid : |Z g| ≤ 1 := (hB_ge id).trans hB_le_one
    have hsc_id : Z g = (∏ t : ZMod (2 * M.val), (c t)⁻¹) * Z f := hscale f (fun t => (c t)⁻¹)
    rw [hsc_id, abs_mul, Finset.prod_inv_distrib,
      abs_of_pos (inv_pos.mpr (Finset.prod_pos fun t _ => hc t)),
      inv_mul_le_iff₀ (Finset.prod_pos fun t _ => hc t)] at hid
    linarith
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      |Z f| ^ (2 * M.val) ≤ ∏ t : ZMod (2 * M.val), (Z (fun _ => f t) + ε) := by
    intro ε hε
    let c : ZMod (2 * M.val) → ℝ := fun t => (Z (fun _ => f t) + ε) ^ ((2 * M.val : ℝ)⁻¹)
    have hc_pos (t : ZMod (2 * M.val)) : 0 < c t :=
      Real.rpow_pos_of_pos (by linarith [hnonneg (f t)]) _
    have hc_pow (t : ZMod (2 * M.val)) : c t ^ (2 * M.val) = Z (fun _ => f t) + ε := by
      dsimp [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hnonneg (f t)])]
      have hne : (2 * M.val : ℝ) ≠ 0 := by positivity
      rw [show ((2 * M.val : ℕ) : ℝ) = (2 * M.val : ℝ) by push_cast; rfl,
        inv_mul_cancel₀ hne, Real.rpow_one]
    have hle := hnorm_bound c hc_pos (fun t => by rw [hc_pow t]; linarith)
    calc |Z f| ^ (2 * M.val)
        ≤ (∏ t : ZMod (2 * M.val), c t) ^ (2 * M.val) := pow_le_pow_left₀ (abs_nonneg _) hle _
      _ = ∏ t : ZMod (2 * M.val), c t ^ (2 * M.val) := (Finset.prod_pow _ _ _).symm
      _ = ∏ t : ZMod (2 * M.val), (Z (fun _ => f t) + ε) :=
            Finset.prod_congr rfl fun t _ => hc_pow t
  have hlim : Tendsto (fun n : ℕ => ∏ t : ZMod (2 * M.val), (Z (fun _ => f t) + ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 (∏ t : ZMod (2 * M.val), Z (fun _ => f t))) := by
    refine tendsto_finsetProd _ fun t _ => ?_
    simpa [one_div, add_zero] using
      (tendsto_const_nhds (x := Z (fun _ => f t))).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hbound_eps _ (by positivity))

/-! ## 3. Full 4D Reflection Positivity on `PublicWilson.wilsonLaw` (`(ℤ / (2M)ℤ)⁴`) -/

/-- Even lattice period `2M` as a positive natural number. -/
abbrev evenSide (M : ℕ+) : ℕ+ := ⟨2 * M.val, Nat.mul_pos (by decide) M.pos⟩

/-- The `SU(3)` normalized plaquette defect `1 - (1/3) Re Tr(U_p) ∈ [0, 3/2]`. -/
def plaqDefect {l : ℕ+} (U : Configuration su3GaugeGroup l) (x : Site l) (i j : Axis) : ℝ :=
  1 - normalizedTrace (plaquette U x i j)

theorem plaqDefect_nonneg {l : ℕ+} (U : Configuration su3GaugeGroup l) (x : Site l) (i j : Axis) :
    0 ≤ plaqDefect U x i j := by
  unfold plaqDefect
  linarith [(abs_le.mp (normalizedTrace_abs_le_one (plaquette U x i j))).2]

theorem plaqDefect_continuous {l : ℕ+} (x : Site l) (i j : Axis) :
    Continuous (fun U : Configuration su3GaugeGroup l => plaqDefect U x i j) := by
  unfold plaqDefect plaquette
  exact continuous_const.sub (trace_continuous.comp (by fun_prop))

theorem plaqDefect_swap {l : ℕ+} (U : Configuration su3GaugeGroup l) (x : Site l) (i j : Axis) :
    plaqDefect U x j i = plaqDefect U x i j := by
  unfold plaqDefect
  congr 1
  rw [← trace_inv (plaquette U x i j)]
  congr 1
  unfold plaquette
  group

theorem wilsonEnergy_eq_sum_plaqDefect {l : ℕ+} (U : Configuration su3GaugeGroup l) :
    wilsonEnergy U = ∑ p : Site l × Directions, plaqDefect U p.1 p.2.val.1 p.2.val.2 := by
  rfl

/-- `su3Haar` is inversion-invariant on the compact group `G3`. -/
theorem su3Haar_measurePreserving_inv : MeasurePreserving (fun u : G3 => u⁻¹) su3Haar su3Haar := by
  refine ⟨continuous_inv.measurable, ?_⟩
  letI : su3Haar.IsMulRightInvariant := ⟨fun g => PhaseFour.gaugeImage_haar_map_mul_right su3Haar g⟩
  letI : su3Haar.inv.IsHaarMeasure := {}
  letI : IsProbabilityMeasure su3Haar.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure su3Haar.inv su3Haar

private lemma cont_int {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Continuous ramp function `ramp δ' δ x ∈ [0, 1]`: equals `1` on `[δ, ∞)` and `0` on `(-∞, δ']`. -/
def ramp (δ' δ x : ℝ) : ℝ :=
  max 0 (min 1 ((x - δ') / (δ - δ')))

theorem ramp_continuous (δ' δ : ℝ) : Continuous (ramp δ' δ) := by
  unfold ramp; fun_prop

theorem ramp_nonneg (δ' δ x : ℝ) : 0 ≤ ramp δ' δ x := le_max_left _ _

theorem ramp_le_one (δ' δ x : ℝ) : ramp δ' δ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem ramp_eq_one_of_ge {δ' δ x : ℝ} (hδ : δ' < δ) (hx : δ ≤ x) : ramp δ' δ x = 1 := by
  unfold ramp
  have h1 : 1 ≤ (x - δ') / (δ - δ') := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

theorem ramp_eq_zero_of_le {δ' δ x : ℝ} (hδ : δ' < δ) (hx : x ≤ δ') : ramp δ' δ x = 0 := by
  unfold ramp
  have h0 : (x - δ') / (δ - δ') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (h0.trans (by norm_num)), max_eq_left h0]

theorem le_of_ramp_pos {δ' δ x : ℝ} (hδ : δ' < δ) (hpos : 0 < ramp δ' δ x) : δ' ≤ x := by
  by_contra hlt; push Not at hlt
  linarith [ramp_eq_zero_of_le hδ hlt.le]

/-! ### 3A. Coordinate-Axis Permutation & Translation Symmetry of `PublicWilson.wilsonEnergy` -/

/-- Permute the 4 spacetime coordinates of a site via `σ : Equiv.Perm Axis`. -/
def permSite {l : ℕ+} (σ : Equiv.Perm Axis) (x : Site l) : Site l :=
  fun ν => x (σ.symm ν)

lemma permSite_single {l : ℕ+} (σ : Equiv.Perm Axis) (x : Site l) (k : Axis) :
    permSite σ (x + Pi.single k 1) = permSite σ x + Pi.single (σ k) 1 := by
  funext ν
  simp only [permSite, Pi.add_apply]
  by_cases h : ν = σ k
  · subst h; simp
  · have h' : σ.symm ν ≠ k := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
    simp [h, h']

/-- Pullback of a 4D configuration under an axis permutation `σ`. -/
def permConfig {l : ℕ+} (σ : Equiv.Perm Axis) (U : Configuration su3GaugeGroup l) :
    Configuration su3GaugeGroup l :=
  fun e => U (permSite σ e.1, σ e.2)

def permConfigEquiv {l : ℕ+} (σ : Equiv.Perm Axis) :
    Configuration su3GaugeGroup l ≃ᵐ Configuration su3GaugeGroup l :=
  (MeasurableEquiv.piCongrLeft (fun _ : Site l × Axis => G3)
    { toFun := fun e => (permSite σ e.1, σ e.2)
      invFun := fun e => (permSite σ.symm e.1, σ.symm e.2)
      left_inv := fun ⟨x, μ⟩ => Prod.ext (funext fun ν => by simp [permSite]) (by simp)
      right_inv := fun ⟨x, μ⟩ => Prod.ext (funext fun ν => by simp [permSite]) (by simp) }).symm

theorem permConfig_measurePreserving {l : ℕ+} (σ : Equiv.Perm Axis) :
    MeasurePreserving (permConfigEquiv (l := l) σ) (wilsonPrior l) (wilsonPrior l) :=
  (measurePreserving_piCongrLeft (fun _ : Site l × Axis => su3Haar) _).symm

theorem plaqDefect_permConfig {l : ℕ+} (σ : Equiv.Perm Axis) (U : Configuration su3GaugeGroup l)
    (x : Site l) (i j : Axis) :
    plaqDefect (permConfig σ U) x i j = plaqDefect U (permSite σ x) (σ i) (σ j) := by
  simp only [plaqDefect, plaquette, permConfig, permSite_single]

/-- Induced permutation on unordered 2-planes `Directions = {p : Axis × Axis // p.1 < p.2}`. -/
def permDir (σ : Equiv.Perm Axis) (d : Directions) : Directions :=
  if h : σ d.val.1 < σ d.val.2 then ⟨(σ d.val.1, σ d.val.2), h⟩
  else ⟨(σ d.val.2, σ d.val.1), lt_of_le_of_ne (not_lt.mp h) (fun heq => d.prop.ne (σ.injective heq.symm))⟩

lemma permDir_involutive_inv (σ : Equiv.Perm Axis) :
    Function.LeftInverse (permDir σ.symm) (permDir σ) := by
  intro d
  apply Subtype.ext
  unfold permDir
  split_ifs with h1 h2 h3
  · simp
  · exfalso; exact h2 (by simpa using d.prop)
  · simp at h3; exfalso; exact (not_lt.mpr d.prop.le) h3
  · simp

theorem wilsonEnergy_permConfig {l : ℕ+} (σ : Equiv.Perm Axis)
    (U : Configuration su3GaugeGroup l) :
    wilsonEnergy (permConfig σ U) = wilsonEnergy U := by
  simp_rw [wilsonEnergy_eq_sum_plaqDefect, plaqDefect_permConfig]
  let eSite : Site l ≃ Site l :=
    { toFun := permSite σ
      invFun := permSite σ.symm
      left_inv := fun x => funext fun ν => by simp [permSite]
      right_inv := fun x => funext fun ν => by simp [permSite] }
  let eDir : Directions ≃ Directions :=
    { toFun := permDir σ
      invFun := permDir σ.symm
      left_inv := permDir_involutive_inv σ
      right_inv := fun d => by simpa [Equiv.symm_symm] using permDir_involutive_inv σ.symm d }
  refine Fintype.sum_equiv (eSite.prodCongr eDir) _ _ fun ⟨x, d⟩ => ?_
  change plaqDefect U (permSite σ x) (σ d.val.1) (σ d.val.2) =
    plaqDefect U (permSite σ x) (permDir σ d).val.1 (permDir σ d).val.2
  unfold permDir
  split_ifs with h
  · rfl
  · exact (plaqDefect_swap U (permSite σ x) (σ d.val.1) (σ d.val.2)).symm

/-- Translation of a configuration by `s` along axis `μ`. -/
def shiftConfig {l : ℕ+} (μ : Axis) (s : ZMod l.val) (U : Configuration su3GaugeGroup l) :
    Configuration su3GaugeGroup l :=
  fun e => U (e.1 + Pi.single μ s, e.2)

def shiftConfigEquiv {l : ℕ+} (μ : Axis) (s : ZMod l.val) :
    Configuration su3GaugeGroup l ≃ᵐ Configuration su3GaugeGroup l :=
  (MeasurableEquiv.piCongrLeft (fun _ : Site l × Axis => G3)
    { toFun := fun e => (e.1 + Pi.single μ s, e.2)
      invFun := fun e => (e.1 - Pi.single μ s, e.2)
      left_inv := fun ⟨_x, _ν⟩ => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun ⟨_x, _ν⟩ => Prod.ext (sub_add_cancel _ _) rfl }).symm

theorem shiftConfig_measurePreserving {l : ℕ+} (μ : Axis) (s : ZMod l.val) :
    MeasurePreserving (shiftConfigEquiv (l := l) μ s) (wilsonPrior l) (wilsonPrior l) :=
  (measurePreserving_piCongrLeft (fun _ : Site l × Axis => su3Haar) _).symm

theorem plaqDefect_shiftConfig {l : ℕ+} (μ : Axis) (s : ZMod l.val)
    (U : Configuration su3GaugeGroup l) (x : Site l) (i j : Axis) :
    plaqDefect (shiftConfig μ s U) x i j = plaqDefect U (x + Pi.single μ s) i j := by
  simp only [plaqDefect, plaquette, shiftConfig]
  rw [add_right_comm x (Pi.single i 1) (Pi.single μ s),
      add_right_comm x (Pi.single j 1) (Pi.single μ s)]

theorem wilsonEnergy_shiftConfig {l : ℕ+} (μ : Axis) (s : ZMod l.val)
    (U : Configuration su3GaugeGroup l) :
    wilsonEnergy (shiftConfig μ s U) = wilsonEnergy U := by
  simp_rw [wilsonEnergy_eq_sum_plaqDefect, plaqDefect_shiftConfig]
  let e : Site l × Directions ≃ Site l × Directions :=
    (Equiv.addRight (Pi.single μ s)).prodCongr (Equiv.refl _)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Exact unnormalized 4D Wilson integral on `(2M)⁴`. -/
def wilsonInt (M : ℕ+) (β : ℝ) (F : Configuration su3GaugeGroup (evenSide M) → ℝ) : ℝ :=
  ∫ U : Configuration su3GaugeGroup (evenSide M), F U * Real.exp (-β * wilsonEnergy U)
    ∂wilsonPrior (evenSide M)

/-! ### 3B. Site-Hyperplane Reflection Positivity & Chessboard Along Axis `μ ∈ {α, γ}` -/

/-- Site reflection across the hyperplanes `x μ = 0` and `x μ = M`: flips coordinate `μ` to `-x μ`. -/
def reflectSite {l : ℕ+} (μ : Axis) (x : Site l) : Site l :=
  Function.update x μ (-x μ)

lemma reflectSite_involutive {l : ℕ+} (μ : Axis) (x : Site l) :
    reflectSite μ (reflectSite μ x) = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [reflectSite]
  · simp [reflectSite, h]

lemma reflectSite_add_single_eq {l : ℕ+} (μ : Axis) (x : Site l) :
    reflectSite μ (x + Pi.single μ 1) = reflectSite μ x - Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [reflectSite]; ring
  · simp [reflectSite, h]

lemma reflectSite_add_single_ne {l : ℕ+} {μ ν : Axis} (h : ν ≠ μ) (x : Site l) :
    reflectSite μ (x + Pi.single ν 1) = reflectSite μ x + Pi.single ν 1 := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [reflectSite, h]
  · simp [reflectSite, hk]

/-- Site-hyperplane reflection of a link edge `(x, ν)` across `x μ = 0` and `x μ = M`. -/
def reflectEdge {l : ℕ+} (μ : Axis) (e : Site l × Axis) : Site l × Axis :=
  if e.2 = μ then (reflectSite μ e.1 - Pi.single μ 1, μ) else (reflectSite μ e.1, e.2)

lemma reflectEdge_involutive {l : ℕ+} (μ : Axis) (e : Site l × Axis) :
    reflectEdge μ (reflectEdge μ e) = e := by
  rcases e with ⟨x, ν⟩
  unfold reflectEdge
  by_cases h : ν = μ
  · subst h; simp only [↓reduceIte, Prod.mk.injEq, and_true]
    funext κ
    by_cases hk : κ = ν
    · subst hk; simp [reflectSite]
    · simp [reflectSite, hk]
  · simp only [if_neg h, Prod.mk.injEq, and_true]
    exact reflectSite_involutive μ x

/-- Partition of edges on `(2M)⁴` relative to site-hyperplanes `x μ = 0` and `x μ = M`:
- `isBoundaryEdge M μ e`: lies inside the mirror hyperplanes `x μ ∈ {0, M}` (`e.2 ≠ μ`).
- `isLeftEdge M μ e`: interior to left half-box `0..M-1` (`e.2 = μ` with `x μ < M`, or `e.2 ≠ μ` with `0 < x μ < M`).
- `isRightEdge M μ e`: interior to right half-box `M..2M-1` (image of `isLeftEdge` under `reflectEdge μ`). -/
def isBoundaryEdge (M : ℕ+) (μ : Axis) (e : Site (evenSide M) × Axis) : Prop :=
  e.2 ≠ μ ∧ ((e.1 μ).val = 0 ∨ (e.1 μ).val = M.val)

def isLeftEdge (M : ℕ+) (μ : Axis) (e : Site (evenSide M) × Axis) : Prop :=
  (e.2 = μ ∧ (e.1 μ).val < M.val) ∨ (e.2 ≠ μ ∧ 0 < (e.1 μ).val ∧ (e.1 μ).val < M.val)

def isRightEdge (M : ℕ+) (μ : Axis) (e : Site (evenSide M) × Axis) : Prop :=
  (e.2 = μ ∧ M.val ≤ (e.1 μ).val) ∨ (e.2 ≠ μ ∧ M.val < (e.1 μ).val)

instance decidable_isBoundaryEdge (M : ℕ+) (μ : Axis) : DecidablePred (isBoundaryEdge M μ) := by
  intro e; unfold isBoundaryEdge; infer_instance

instance decidable_isLeftEdge (M : ℕ+) (μ : Axis) : DecidablePred (isLeftEdge M μ) := by
  intro e; unfold isLeftEdge; infer_instance

instance decidable_isRightEdge (M : ℕ+) (μ : Axis) : DecidablePred (isRightEdge M μ) := by
  intro e; unfold isRightEdge; infer_instance

lemma zmod_neg_val {M : ℕ+} (t : ZMod (2 * M.val)) :
    (-t).val = if t.val = 0 then 0 else 2 * M.val - t.val := by
  split_ifs with h0
  · have ht0 : t = 0 := by rw [← ZMod.natCast_zmod_val t, h0]; simp
    rw [ht0, neg_zero, ZMod.val_zero]
  · have ht : t.val < 2 * M.val := t.val_lt
    have heq : -t = ((2 * M.val - t.val : ℕ) : ZMod (2 * M.val)) := by
      apply eq_of_sub_eq_zero
      have h1 : -t - ((2 * M.val - t.val : ℕ) : ZMod (2 * M.val)) =
          -(((t.val + (2 * M.val - t.val) : ℕ) : ZMod (2 * M.val))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [h1, show t.val + (2 * M.val - t.val) = 2 * M.val by omega, ZMod.natCast_self, neg_zero]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma zmod_add_one_val_of_lt {M : ℕ+} (t : ZMod (2 * M.val)) (ht : t.val < M.val) :
    (t + 1).val = t.val + 1 := by
  have hMpos : 0 < M.val := M.pos
  nth_rw 1 [← ZMod.natCast_zmod_val t]
  rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma even_neg_val {M : ℕ+} (t : ZMod (evenSide M).val) :
    (-t).val = if t.val = 0 then 0 else 2 * M.val - t.val :=
  zmod_neg_val (M := M) t

lemma even_mirror_val {M : ℕ+} (t : ZMod (evenSide M).val) :
    (-t - 1).val = 2 * M.val - 1 - t.val := by
  let t' : ZMod (2 * M.val) := t
  have h : -t' - 1 = zmodMirror M t' := by unfold zmodMirror; ring
  exact (congrArg ZMod.val h).trans (zmodMirror_val (M := M) t')

lemma even_add_one_val {M : ℕ+} (t : ZMod (evenSide M).val) (ht : t.val < M.val) :
    (t + 1).val = t.val + 1 :=
  zmod_add_one_val_of_lt (M := M) t ht

lemma reflectEdge_fixes_boundary {M : ℕ+} (μ : Axis) {e : Site (evenSide M) × Axis}
    (hb : isBoundaryEdge M μ e) : reflectEdge μ e = e := by
  rcases e with ⟨x, ν⟩
  rcases hb with ⟨hne, h0 | hM⟩
  · unfold reflectEdge; rw [if_neg hne]
    refine Prod.ext (funext fun κ => ?_) rfl
    by_cases hk : κ = μ
    · subst hk; simp only [reflectSite, Function.update_self]
      have hx0 : x κ = 0 := by
        rw [← ZMod.natCast_zmod_val (x κ), h0, Nat.cast_zero]
      rw [hx0, neg_zero]
    · simp [reflectSite, hk]
  · unfold reflectEdge; rw [if_neg hne]
    refine Prod.ext (funext fun κ => ?_) rfl
    by_cases hk : κ = μ
    · subst hk; simp only [reflectSite, Function.update_self]
      have hMpos : 0 < M.val := M.pos
      apply ZMod.val_injective
      rw [even_neg_val (x κ)]
      have hne0 : (x κ).val ≠ 0 := by rw [hM]; exact hMpos.ne'
      rw [if_neg hne0, hM]; omega
    · simp [reflectSite, hk]

lemma reflectEdge_left_iff_right {M : ℕ+} (μ : Axis) (e : Site (evenSide M) × Axis) :
    isLeftEdge M μ (reflectEdge μ e) ↔ isRightEdge M μ e := by
  have hMpos : 0 < M.val := M.pos
  rcases e with ⟨x, ν⟩
  by_cases hν : ν = μ
  · subst hν
    have hval : ((reflectSite ν x - (Pi.single ν 1 : Site (evenSide M))) ν).val = 2 * M.val - 1 - (x ν).val := by
      simp only [Pi.sub_apply, reflectSite, Function.update_self, Pi.single_eq_same]
      exact even_mirror_val (x ν)
    have hlt : (x ν).val < 2 * M.val := (x ν).val_lt
    dsimp only [reflectEdge, isLeftEdge, isRightEdge]
    rw [if_pos rfl]
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    rw [hval]; omega
  · have hval : (reflectSite μ x μ).val = if (x μ).val = 0 then 0 else 2 * M.val - (x μ).val := by
      simp only [reflectSite, Function.update_self]
      exact even_neg_val (x μ)
    have hlt : (x μ).val < 2 * M.val := (x μ).val_lt
    dsimp only [reflectEdge, isLeftEdge, isRightEdge]
    rw [if_neg hν]
    simp only [hν, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [hval]
    split_ifs with h0
    · omega
    · omega

/-- Site-hyperplane reflection of a link configuration across `x μ = 0` and `x μ = M`. -/
def reflectConfig {l : ℕ+} (μ : Axis) (U : Configuration su3GaugeGroup l) :
    Configuration su3GaugeGroup l :=
  fun e => if e.2 = μ then (U (reflectEdge μ e))⁻¹ else U (reflectEdge μ e)

lemma plaqDefect_reflectConfig_in_plane {l : ℕ+} {μ ν : Axis} (hν : ν ≠ μ)
    (U : Configuration su3GaugeGroup l) (x : Site l) :
    plaqDefect (reflectConfig μ U) x μ ν =
      plaqDefect U (reflectSite μ x - Pi.single μ 1) μ ν := by
  unfold plaqDefect plaquette reflectConfig reflectEdge
  have h1 : reflectSite μ (x + Pi.single μ 1) = reflectSite μ x - Pi.single μ 1 :=
    reflectSite_add_single_eq μ x
  have h2 : reflectSite μ (x + Pi.single ν 1) = reflectSite μ x + Pi.single ν 1 :=
    reflectSite_add_single_ne hν x
  have h3 : reflectSite μ x - Pi.single μ 1 + Pi.single μ 1 = reflectSite μ x := sub_add_cancel _ _
  have h4 : reflectSite μ x + Pi.single ν 1 - Pi.single μ 1 =
      reflectSite μ x - Pi.single μ 1 + Pi.single ν 1 := (sub_add_eq_add_sub _ _ _).symm
  simp only [↓reduceIte, if_neg hν, h1, h2, h4, inv_inv]
  congr 1
  rw [trace_swap, ← trace_inv]
  congr 1; rw [h3]; group

lemma plaqDefect_reflectConfig_perp {l : ℕ+} {μ α γ : Axis} (hα : α ≠ μ) (hγ : γ ≠ μ)
    (U : Configuration su3GaugeGroup l) (x : Site l) :
    plaqDefect (reflectConfig μ U) x α γ = plaqDefect U (reflectSite μ x) α γ := by
  unfold plaqDefect plaquette reflectConfig reflectEdge
  simp only [if_neg hα, if_neg hγ, reflectSite_add_single_ne hα, reflectSite_add_single_ne hγ]

/-- Left half-box Wilson energy for site-hyperplane reflection across `x μ = 0, M`:
includes all `μ`-plane plaquettes in slabs `0..M-1`, all interior `⊥`-plane plaquettes (`0 < x μ < M`),
and half-weight `⊥`-plane plaquettes on the two mirror hyperplanes `x μ ∈ {0, M}`. -/
def halfSiteEnergy (M : ℕ+) (μ : Axis) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  ∑ p : Site (evenSide M) × Directions,
    let d := p.2.val
    if d.1 = μ ∨ d.2 = μ then
      if (p.1 μ).val < M.val then plaqDefect U p.1 d.1 d.2 else 0
    else
      if 0 < (p.1 μ).val ∧ (p.1 μ).val < M.val then plaqDefect U p.1 d.1 d.2
      else if (p.1 μ).val = 0 ∨ (p.1 μ).val = M.val then (1 / 2 : ℝ) * plaqDefect U p.1 d.1 d.2
      else 0

lemma halfSiteEnergy_continuous (M : ℕ+) (μ : Axis) :
    Continuous (halfSiteEnergy M μ) := by
  unfold halfSiteEnergy
  refine continuous_finsetSum _ fun p _ => ?_
  dsimp only
  split_ifs
  · exact plaqDefect_continuous _ _ _
  · exact continuous_const
  · exact plaqDefect_continuous _ _ _
  · exact continuous_const.mul (plaqDefect_continuous _ _ _)
  · exact continuous_const

/-- Exact energy splitting: `wilsonEnergy U = halfSiteEnergy M μ U + halfSiteEnergy M μ (reflectConfig μ U)`. -/
theorem wilsonEnergy_eq_halfSiteEnergy_add_reflect (M : ℕ+) (μ : Axis)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    wilsonEnergy U = halfSiteEnergy M μ U + halfSiteEnergy M μ (reflectConfig μ U) := by
  have hMpos : 0 < M.val := M.pos
  rw [wilsonEnergy_eq_sum_plaqDefect]
  unfold halfSiteEnergy
  simp_rw [Fintype.sum_prod_type_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d.val.1 = μ ∨ d.val.2 = μ
  · simp only [if_pos hd]
    have hre : (∑ x : Site (evenSide M),
        if (x μ).val < M.val then plaqDefect (reflectConfig μ U) x d.val.1 d.val.2 else 0) =
        ∑ x : Site (evenSide M),
        if ¬ (x μ).val < M.val then plaqDefect U x d.val.1 d.val.2 else 0 := by
      let eS : Site (evenSide M) ≃ Site (evenSide M) :=
        { toFun := fun x => reflectSite μ x - Pi.single μ 1
          invFun := fun x => reflectSite μ x - Pi.single μ 1
          left_inv := fun x => by
            funext κ
            by_cases hk : κ = μ
            · subst hk; simp only [Pi.sub_apply, reflectSite, Function.update_self, Pi.single_eq_same]; ring
            · simp only [Pi.sub_apply, reflectSite, Function.update_of_ne hk, Pi.single_eq_of_ne hk, sub_zero]
          right_inv := fun x => by
            funext κ
            by_cases hk : κ = μ
            · subst hk; simp only [Pi.sub_apply, reflectSite, Function.update_self, Pi.single_eq_same]; ring
            · simp only [Pi.sub_apply, reflectSite, Function.update_of_ne hk, Pi.single_eq_of_ne hk, sub_zero] }
      refine Fintype.sum_equiv eS _ _ fun x => ?_
      have hxval : ((eS x) μ).val = 2 * M.val - 1 - (x μ).val := by
        change ((reflectSite μ x - (Pi.single μ 1 : Site (evenSide M))) μ).val = _
        simp only [Pi.sub_apply, reflectSite, Function.update_self, Pi.single_eq_same]
        exact even_mirror_val (x μ)
      have hlt : (x μ).val < 2 * M.val := (x μ).val_lt
      have hiff : (x μ).val < M.val ↔ ¬ ((eS x) μ).val < M.val := by rw [hxval]; omega
      have hdef : plaqDefect (reflectConfig μ U) x d.val.1 d.val.2 =
          plaqDefect U (eS x) d.val.1 d.val.2 := by
        rcases hd with h1 | h2
        · rw [h1]; exact plaqDefect_reflectConfig_in_plane (by rw [← h1]; exact d.prop.ne') U x
        · rw [h2, plaqDefect_swap, plaqDefect_swap (U := U)]
          exact plaqDefect_reflectConfig_in_plane (by rw [← h2]; exact d.prop.ne) U x
      rw [hdef]; by_cases hltM : (x μ).val < M.val
      · rw [if_pos hltM, if_pos (hiff.mp hltM)]
      · rw [if_neg hltM, if_neg (mt hiff.mpr hltM)]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  · simp only [if_neg hd]
    push Not at hd
    have hre : (∑ x : Site (evenSide M),
        if 0 < (x μ).val ∧ (x μ).val < M.val then plaqDefect (reflectConfig μ U) x d.val.1 d.val.2
        else if (x μ).val = 0 ∨ (x μ).val = M.val then (1 / 2 : ℝ) * plaqDefect (reflectConfig μ U) x d.val.1 d.val.2
        else 0) =
        ∑ x : Site (evenSide M),
        if M.val < (x μ).val then plaqDefect U x d.val.1 d.val.2
        else if (x μ).val = 0 ∨ (x μ).val = M.val then (1 / 2 : ℝ) * plaqDefect U x d.val.1 d.val.2
        else 0 := by
      let eS : Site (evenSide M) ≃ Site (evenSide M) :=
        { toFun := reflectSite μ
          invFun := reflectSite μ
          left_inv := reflectSite_involutive μ
          right_inv := reflectSite_involutive μ }
      refine Fintype.sum_equiv eS _ _ fun x => ?_
      have hxval : ((eS x) μ).val = if (x μ).val = 0 then 0 else 2 * M.val - (x μ).val := by
        change (reflectSite μ x μ).val = _
        simp only [reflectSite, Function.update_self]
        exact zmod_neg_val (M := M) (x μ)
      have hlt : (x μ).val < 2 * M.val := (x μ).val_lt
      have hdef : plaqDefect (reflectConfig μ U) x d.val.1 d.val.2 =
          plaqDefect U (eS x) d.val.1 d.val.2 :=
        plaqDefect_reflectConfig_perp hd.1 hd.2 U x
      rw [hdef]
      have hiff1 : (0 < (x μ).val ∧ (x μ).val < M.val) ↔ M.val < ((eS x) μ).val := by
        rw [hxval]; split_ifs <;> omega
      have hiff2 : ((x μ).val = 0 ∨ (x μ).val = M.val) ↔ (((eS x) μ).val = 0 ∨ ((eS x) μ).val = M.val) := by
        rw [hxval]; split_ifs <;> omega
      by_cases h1 : 0 < (x μ).val ∧ (x μ).val < M.val
      · rw [if_pos h1, if_pos (hiff1.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff1.mpr h1)]
        by_cases h2 : (x μ).val = 0 ∨ (x μ).val = M.val
        · rw [if_pos h2, if_pos (hiff2.mp h2)]
        · rw [if_neg h2, if_neg (mt hiff2.mpr h2)]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hlt : (x μ).val < 2 * M.val := (x μ).val_lt
    by_cases h1 : 0 < (x μ).val ∧ (x μ).val < M.val
    · have h2 : ¬ M.val < (x μ).val := by omega
      have h3 : ¬ ((x μ).val = 0 ∨ (x μ).val = M.val) := by omega
      rw [if_pos h1, if_neg h2, if_neg h3]; ring
    · by_cases h2 : M.val < (x μ).val
      · have h3 : ¬ ((x μ).val = 0 ∨ (x μ).val = M.val) := by omega
        rw [if_neg h1, if_neg h3, if_pos h2]; ring
      · have h3 : (x μ).val = 0 ∨ (x μ).val = M.val := by omega
        rw [if_neg h1, if_pos h3, if_neg h2]; ring

/-- Helper: `halfSiteEnergy M μ` depends ONLY on boundary and left-interior edges (not right-interior edges). -/
lemma halfSiteEnergy_eq_of_eq_left_bnd (M : ℕ+) (μ : Axis)
    {U V : Configuration su3GaugeGroup (evenSide M)}
    (h : ∀ e, ¬ isRightEdge M μ e → U e = V e) :
    halfSiteEnergy M μ U = halfSiteEnergy M μ V := by
  have hMpos : 0 < M.val := M.pos
  unfold halfSiteEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  have hne_right (x : Site (evenSide M)) (ν : Axis) (h1 : ν = μ → (x μ).val < M.val)
      (h2 : ν ≠ μ → (x μ).val ≤ M.val) : U (x, ν) = V (x, ν) := by
    apply h (x, ν)
    unfold isRightEdge; push Not
    exact ⟨fun heq => h1 heq, fun hne => h2 hne⟩
  have hplaq_in (x : Site (evenSide M)) (ν : Axis) (hν : ν ≠ μ) (hx : (x μ).val < M.val) :
      plaqDefect U x μ ν = plaqDefect V x μ ν := by
    have hx1 : ((x + (Pi.single μ 1 : Site (evenSide M))) μ).val = (x μ).val + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      exact even_add_one_val (x μ) hx
    have hxν : ((x + (Pi.single ν 1 : Site (evenSide M))) μ).val = (x μ).val := by
      simp only [Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero]
    unfold plaqDefect plaquette
    rw [hne_right x μ (fun _ => hx) (fun h => (h rfl).elim),
      hne_right (x + Pi.single μ 1) ν (fun h => (hν h).elim) (fun _ => by omega),
      hne_right (x + Pi.single ν 1) μ (fun _ => by omega) (fun h => (h rfl).elim),
      hne_right x ν (fun h => (hν h).elim) (fun _ => by omega)]
  have hplaq_perp (x : Site (evenSide M)) (α γ : Axis) (hα : α ≠ μ) (hγ : γ ≠ μ)
      (hx : (x μ).val ≤ M.val) :
      plaqDefect U x α γ = plaqDefect V x α γ := by
    have hxα : ((x + (Pi.single α 1 : Site (evenSide M))) μ).val = (x μ).val := by
      simp only [Pi.add_apply, Pi.single_eq_of_ne hα.symm, add_zero]
    have hxγ : ((x + (Pi.single γ 1 : Site (evenSide M))) μ).val = (x μ).val := by
      simp only [Pi.add_apply, Pi.single_eq_of_ne hγ.symm, add_zero]
    unfold plaqDefect plaquette
    rw [hne_right x α (fun h => (hα h).elim) (fun _ => hx),
      hne_right (x + Pi.single α 1) γ (fun h => (hγ h).elim) (fun _ => by omega),
      hne_right (x + Pi.single γ 1) α (fun h => (hα h).elim) (fun _ => by omega),
      hne_right x γ (fun h => (hγ h).elim) (fun _ => hx)]
  by_cases hd : p.2.val.1 = μ ∨ p.2.val.2 = μ
  · simp only [if_pos hd]
    split_ifs with hx
    · rcases hd with h1 | h2
      · rw [h1]; exact hplaq_in p.1 p.2.val.2 (by rw [← h1]; exact p.2.prop.ne') hx
      · rw [h2, plaqDefect_swap, plaqDefect_swap (U := V)]
        exact hplaq_in p.1 p.2.val.1 (by rw [← h2]; exact p.2.prop.ne) hx
    · rfl
  · simp only [if_neg hd]
    push Not at hd
    split_ifs with hx1 hx2
    · exact hplaq_perp p.1 p.2.val.1 p.2.val.2 hd.1 hd.2 hx1.2.le
    · exact congrArg ((1 / 2 : ℝ) * ·) (hplaq_perp p.1 p.2.val.1 p.2.val.2 hd.1 hd.2 (by omega))
    · rfl

/-- **Theorem 3A (Site-Hyperplane Reflection-Positivity Cauchy–Schwarz on `(2M)⁴`):**
For any two continuous left-half observables `Φ, Ψ : Configuration su3GaugeGroup (evenSide M) → ℝ`
that do not depend on `isRightEdge M μ` edges:
  `(wilsonInt M β (fun U => Φ U * Ψ (reflectConfig μ U)))²
    ≤ wilsonInt M β (fun U => Φ U * Φ (reflectConfig μ U))
      * wilsonInt M β (fun U => Ψ U * Ψ (reflectConfig μ U))`. -/
theorem site_hyperplane_rp_cs (M : ℕ+) (μ : Axis) (β : ℝ)
    {Φ Ψ : Configuration su3GaugeGroup (evenSide M) → ℝ}
    (cΦ : Continuous Φ) (cΨ : Continuous Ψ)
    (hΦ : ∀ U V, (∀ e, ¬ isRightEdge M μ e → U e = V e) → Φ U = Φ V)
    (hΨ : ∀ U V, (∀ e, ¬ isRightEdge M μ e → U e = V e) → Ψ U = Ψ V) :
    wilsonInt M β (fun U => Φ U * Ψ (reflectConfig μ U)) ^ 2 ≤
      wilsonInt M β (fun U => Φ U * Φ (reflectConfig μ U)) *
        wilsonInt M β (fun U => Ψ U * Ψ (reflectConfig μ U)) := by
  -- Split `Site (evenSide M) × Axis` into `R := {e // isRightEdge M μ e}` and `L_B := {e // ¬ isRightEdge M μ e}`!
  -- Actually split into `B := {e // isBoundaryEdge M μ e}`, `L := {e // isLeftEdge M μ e}`, `R := {e // isRightEdge M μ e}`,
  -- with measure-preserving reflection equivalence `R ≃ L`!
  let E := Site (evenSide M) × Axis
  let NonR := {e : E // ¬ isRightEdge M μ e}
  let RightE := {e : E // isRightEdge M μ e}
  let LeftE := {e : E // isLeftEdge M μ e}
  let BndE := {e : E // isBoundaryEdge M μ e}
  have hpart (e : E) : ¬ isRightEdge M μ e ↔ isBoundaryEdge M μ e ∨ isLeftEdge M μ e := by
    have hMpos : 0 < M.val := M.pos
    have hlt : (e.1 μ).val < 2 * M.val := (e.1 μ).val_lt
    rcases eq_or_ne e.2 μ with h | h
    · simp [isRightEdge, isBoundaryEdge, isLeftEdge, h]
    · simp only [isRightEdge, isBoundaryEdge, isLeftEdge, h, false_and, false_or, ne_eq,
        not_false_eq_true, true_and]
      omega
  have hdisj_BL (e : E) : ¬ (isBoundaryEdge M μ e ∧ isLeftEdge M μ e) := by
    rcases eq_or_ne e.2 μ with h | h
    · simp [isBoundaryEdge, isLeftEdge, h]
    · simp only [isBoundaryEdge, isLeftEdge, h, ne_eq, not_false_eq_true, true_and, false_and,
        false_or]
      omega
  -- Split `Configuration` into `(Bnd, Left) × Right`, and map `Right ≃ Left` via `reflectEdge μ` + inversion on `μ`-links!
  let split1 : Configuration su3GaugeGroup (evenSide M) ≃ᵐ (NonR → G3) × (RightE → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G3) (fun e => isRightEdge M μ e)).trans
      (MeasurableEquiv.prodComm)
  have hmp1 : MeasurePreserving split1 (wilsonPrior (evenSide M))
      ((Measure.pi fun _ : NonR => su3Haar).prod (Measure.pi fun _ : RightE => su3Haar)) :=
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : RightE => su3Haar)
        (ν := Measure.pi fun _ : NonR => su3Haar)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : E => su3Haar) (fun e => isRightEdge M μ e))
  have hsplit1_symm (f : NonR → G3) (g : RightE → G3) (e : E) :
      split1.symm (f, g) e = if hr : isRightEdge M μ e then g ⟨e, hr⟩ else f ⟨e, hr⟩ := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G3) (fun e => isRightEdge M μ e)).symm (g, f) e = _
    by_cases hr : isRightEdge M μ e
    · simp [hr]
    · simp [hr]
  let pBnd : NonR → Prop := fun e => isBoundaryEdge M μ e.1
  let eB : {e : NonR // pBnd e} ≃ BndE :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun b => ⟨⟨b.1, (hpart b.1).mpr (Or.inl b.2)⟩, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eL : {e : NonR // ¬ pBnd e} ≃ LeftE :=
    { toFun := fun x => ⟨x.1.1, ((hpart x.1.1).mp x.1.2).resolve_left x.2⟩
      invFun := fun l => ⟨⟨l.1, (hpart l.1).mpr (Or.inr l.2)⟩, fun hb => hdisj_BL l.1 ⟨hb, l.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let splitNonR : (NonR → G3) ≃ᵐ (BndE → G3) × (LeftE → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NonR => G3) pBnd).trans
      ((MeasurableEquiv.piCongrLeft (fun _ => G3) eB).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ => G3) eL))
  have hmp_nonR : MeasurePreserving splitNonR (Measure.pi fun _ : NonR => su3Haar)
      ((Measure.pi fun _ : BndE => su3Haar).prod (Measure.pi fun _ : LeftE => su3Haar)) :=
    ((measurePreserving_piCongrLeft (fun _ => su3Haar) eB).prod
      (measurePreserving_piCongrLeft (fun _ => su3Haar) eL)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : NonR => su3Haar) pBnd)
  have hsplitNonR_symm (b : BndE → G3) (l : LeftE → G3) (e : NonR) :
      splitNonR.symm (b, l) e =
        if hb : isBoundaryEdge M μ e.1 then b ⟨e.1, hb⟩
        else l ⟨e.1, ((hpart e.1).mp e.2).resolve_left hb⟩ := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NonR => G3) pBnd).symm
        ((MeasurableEquiv.piCongrLeft (fun _ => G3) eB).symm b,
         (MeasurableEquiv.piCongrLeft (fun _ => G3) eL).symm l) e = _
    by_cases hb : isBoundaryEdge M μ e.1
    · rw [dif_pos hb]
      have hp : pBnd e := hb
      simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hp]
      rfl
    · rw [dif_neg hb]
      have hp : ¬ pBnd e := hb
      simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hp]
      rfl
  -- Equivalence `RightE ≃ LeftE` via `reflectEdge μ`
  let eRL : RightE ≃ LeftE :=
    { toFun := fun r => ⟨reflectEdge μ r.1, (reflectEdge_left_iff_right μ r.1).mpr r.2⟩
      invFun := fun l => ⟨reflectEdge μ l.1, by
        rw [← reflectEdge_left_iff_right μ, reflectEdge_involutive]; exact l.2⟩
      left_inv := fun r => Subtype.ext (reflectEdge_involutive μ r.1)
      right_inv := fun l => Subtype.ext (reflectEdge_involutive μ l.1) }
  let mapR : (RightE → G3) ≃ᵐ (LeftE → G3) :=
    { toFun := fun f l => if l.1.2 = μ then (f (eRL.symm l))⁻¹ else f (eRL.symm l)
      invFun := fun f r => if (eRL r).1.2 = μ then (f (eRL r))⁻¹ else f (eRL r)
      left_inv := fun f => by
        funext r; dsimp only
        split_ifs <;> simp [eRL.symm_apply_apply]
      right_inv := fun f => by
        funext l; dsimp only
        rw [eRL.apply_symm_apply]; split_ifs <;> simp
      measurable_toFun := measurable_pi_lambda _ fun l => by
        change Measurable (fun f : RightE → G3 => if l.1.2 = μ then (f (eRL.symm l))⁻¹ else f (eRL.symm l))
        by_cases hl : l.1.2 = μ
        · simp only [hl, ↓reduceIte]; exact measurable_inv.comp (measurable_pi_apply _)
        · simp only [hl, ↓reduceIte]; exact measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun r => by
        change Measurable (fun f : LeftE → G3 => if (eRL r).1.2 = μ then (f (eRL r))⁻¹ else f (eRL r))
        by_cases hr : (eRL r).1.2 = μ
        · simp only [hr, ↓reduceIte]; exact measurable_inv.comp (measurable_pi_apply _)
        · simp only [hr, ↓reduceIte]; exact measurable_pi_apply _ }
  have hmp_mapR : MeasurePreserving mapR (Measure.pi fun _ : RightE => su3Haar)
      (Measure.pi fun _ : LeftE => su3Haar) := by
    let mapR' : (RightE → G3) ≃ᵐ (LeftE → G3) :=
      (MeasurableEquiv.piCongrLeft (fun _ : LeftE => G3) eRL).trans
        (MeasurableEquiv.piCongrRight fun l =>
          if l.1.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
    have heq : (mapR : (RightE → G3) → (LeftE → G3)) = ⇑mapR' := by
      funext f l
      change (if l.1.2 = μ then (f (eRL.symm l))⁻¹ else f (eRL.symm l)) =
        (if l.1.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
          ((MeasurableEquiv.piCongrLeft (fun _ : LeftE => G3) eRL) f l)
      have hcl : (MeasurableEquiv.piCongrLeft (fun _ : LeftE => G3) eRL) f l = f (eRL.symm l) := by
        simpa [MeasurableEquiv.piCongrLeft] using
          Equiv.piCongrLeft_apply_apply (P := fun _ : LeftE => G3) eRL f (eRL.symm l)
      rw [hcl]
      by_cases hl : l.1.2 = μ
      · simp only [hl, ↓reduceIte]; rfl
      · simp only [hl, ↓reduceIte]; rfl
    rw [heq]
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : LeftE => G3) eRL)
        (Measure.pi fun _ : RightE => su3Haar) (Measure.pi fun _ : LeftE => su3Haar) :=
      measurePreserving_piCongrLeft (fun _ : LeftE => su3Haar) eRL
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun l : LeftE =>
        if l.1.2 = μ then MeasurableEquiv.inv G3 else MeasurableEquiv.refl G3)
        (Measure.pi fun _ : LeftE => su3Haar) (Measure.pi fun _ : LeftE => su3Haar) := by
      refine measurePreserving_pi (fun _ => su3Haar) (fun _ => su3Haar) fun l => ?_
      by_cases hl : l.1.2 = μ
      · simp only [hl, ↓reduceIte]; exact su3Haar_measurePreserving_inv
      · simp only [hl, ↓reduceIte]; exact MeasurePreserving.id _
    exact h2.comp h1
  -- Full measure-preserving equivalence `Configuration ≃ᵐ Bnd × (Left × Left)`
  let μB : Measure (BndE → G3) := Measure.pi fun _ => su3Haar
  let μL : Measure (LeftE → G3) := Measure.pi fun _ => su3Haar
  haveI : IsProbabilityMeasure μB := by unfold μB; infer_instance
  haveI : IsProbabilityMeasure μL := by unfold μL; infer_instance
  let fullEq : Configuration su3GaugeGroup (evenSide M) ≃ᵐ (BndE → G3) × ((LeftE → G3) × (LeftE → G3)) :=
    ((split1.trans (splitNonR.prodCongr mapR)).trans MeasurableEquiv.prodAssoc)
  have hmp_full : MeasurePreserving fullEq (wilsonPrior (evenSide M)) (μB.prod (μL.prod μL)) :=
    (MeasureTheory.measurePreserving_prodAssoc μB μL μL).comp ((hmp_nonR.prod hmp_mapR).comp hmp1)
  have hfullEq_symm (b : BndE → G3) (l₁ l₂ : LeftE → G3) :
      fullEq.symm (b, (l₁, l₂)) = split1.symm (splitNonR.symm (b, l₁), mapR.symm l₂) := rfl
  -- Reconstruct a canonical config from `(b, l)` (putting `1` on right edges)
  let mkLeft (b : BndE → G3) (l : LeftE → G3) : Configuration su3GaugeGroup (evenSide M) :=
    split1.symm (splitNonR.symm (b, l), fun _ => 1)
  have hmkLeft_cont : Continuous (fun p : (BndE → G3) × (LeftE → G3) => mkLeft p.1 p.2) := by
    refine continuous_pi fun e => ?_
    by_cases hr : isRightEdge M μ e
    · have : (fun p : (BndE → G3) × (LeftE → G3) => mkLeft p.1 p.2 e) = fun _ => (1 : G3) := by
        funext p; dsimp only [mkLeft]; rw [hsplit1_symm, dif_pos hr]
      rw [this]; exact continuous_const
    · by_cases hb : isBoundaryEdge M μ e
      · have : (fun p : (BndE → G3) × (LeftE → G3) => mkLeft p.1 p.2 e) = fun p => p.1 ⟨e, hb⟩ := by
          funext p; dsimp only [mkLeft]; rw [hsplit1_symm, dif_neg hr, hsplitNonR_symm, dif_pos hb]
        rw [this]; exact (continuous_apply _).comp continuous_fst
      · have hl : isLeftEdge M μ e := ((hpart e).mp hr).resolve_left hb
        have : (fun p : (BndE → G3) × (LeftE → G3) => mkLeft p.1 p.2 e) = fun p => p.2 ⟨e, hl⟩ := by
          funext p; dsimp only [mkLeft]; rw [hsplit1_symm, dif_neg hr, hsplitNonR_symm, dif_neg hb]
        rw [this]; exact (continuous_apply _).comp continuous_snd
  -- Verify how `fullEq.symm (b, (l₁, l₂))` agrees with `mkLeft b l₁` on non-right edges
  -- AND its reflection agrees with `mkLeft b l₂` on non-right edges!
  have hagree_L (b : BndE → G3) (l₁ l₂ : LeftE → G3) (e : E) (hne : ¬ isRightEdge M μ e) :
      fullEq.symm (b, (l₁, l₂)) e = mkLeft b l₁ e := by
    rw [hfullEq_symm]; dsimp only [mkLeft]
    rw [hsplit1_symm, hsplit1_symm, dif_neg hne, dif_neg hne]
  have hagree_R (b : BndE → G3) (l₁ l₂ : LeftE → G3) (e : E) (hne : ¬ isRightEdge M μ e) :
      reflectConfig μ (fullEq.symm (b, (l₁, l₂))) e = mkLeft b l₂ e := by
    by_cases hb : isBoundaryEdge M μ e
    · have heq_e := reflectEdge_fixes_boundary μ hb
      have hneμ : e.2 ≠ μ := hb.1
      simp only [reflectConfig, if_neg hneμ, heq_e]
      rw [hfullEq_symm]; dsimp only [mkLeft]
      rw [hsplit1_symm, hsplit1_symm, dif_neg hne, dif_neg hne,
        hsplitNonR_symm, hsplitNonR_symm, dif_pos hb, dif_pos hb]
    · have hl : isLeftEdge M μ e := ((hpart e).mp hne).resolve_left hb
      have hr : isRightEdge M μ (reflectEdge μ e) := by
        rw [← reflectEdge_left_iff_right μ, reflectEdge_involutive]; exact hl
      have hrefl_full : fullEq.symm (b, (l₁, l₂)) (reflectEdge μ e) =
          mapR.symm l₂ ⟨reflectEdge μ e, hr⟩ := by
        rw [hfullEq_symm, hsplit1_symm, dif_pos hr]
      rw [reflectConfig, hrefl_full]
      have hmk : mkLeft b l₂ e = l₂ ⟨e, hl⟩ := by
        dsimp only [mkLeft]; rw [hsplit1_symm, dif_neg hne, hsplitNonR_symm, dif_neg hb]
      rw [hmk]
      have hinv_e : eRL ⟨reflectEdge μ e, hr⟩ = ⟨e, hl⟩ :=
        Subtype.ext (reflectEdge_involutive μ e)
      change (if e.2 = μ then (if (eRL ⟨reflectEdge μ e, hr⟩).1.2 = μ
          then (l₂ (eRL ⟨reflectEdge μ e, hr⟩))⁻¹ else l₂ (eRL ⟨reflectEdge μ e, hr⟩))⁻¹
        else if (eRL ⟨reflectEdge μ e, hr⟩).1.2 = μ
          then (l₂ (eRL ⟨reflectEdge μ e, hr⟩))⁻¹ else l₂ (eRL ⟨reflectEdge μ e, hr⟩)) = l₂ ⟨e, hl⟩
      rw [hinv_e]
      by_cases hμ : e.2 = μ
      · simp [hμ]
      · simp [hμ]
  -- Define boundary integrals `I_Φ(b) := ∫ l, Φ (mkLeft b l) * exp(-β * halfSiteEnergy M μ (mkLeft b l)) ∂μL`
  let gΦ (b : BndE → G3) (l : LeftE → G3) : ℝ :=
    Φ (mkLeft b l) * Real.exp (-β * halfSiteEnergy M μ (mkLeft b l))
  let gΨ (b : BndE → G3) (l : LeftE → G3) : ℝ :=
    Ψ (mkLeft b l) * Real.exp (-β * halfSiteEnergy M μ (mkLeft b l))
  have cgΦ : Continuous (Function.uncurry gΦ) :=
    (cΦ.comp hmkLeft_cont).mul (Real.continuous_exp.comp (continuous_const.mul ((halfSiteEnergy_continuous M μ).comp hmkLeft_cont)))
  have cgΨ : Continuous (Function.uncurry gΨ) :=
    (cΨ.comp hmkLeft_cont).mul (Real.continuous_exp.comp (continuous_const.mul ((halfSiteEnergy_continuous M μ).comp hmkLeft_cont)))
  let IΦ (b : BndE → G3) : ℝ := ∫ l, gΦ b l ∂μL
  let IΨ (b : BndE → G3) : ℝ := ∫ l, gΨ b l ∂μL
  have cIΦ : Continuous IΦ := by
    simpa [IΦ, MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous cgΦ isCompact_univ
  have cIΨ : Continuous IΨ := by
    simpa [IΨ, MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous cgΨ isCompact_univ
  -- Key factorization lemma: `wilsonInt M β (fun U => A U * B (reflectConfig μ U)) = ∫ b, IA b * IB b ∂μB`!
  have hfactor : ∀ (A B : Configuration su3GaugeGroup (evenSide M) → ℝ),
      Continuous A → Continuous B →
      (∀ U V, (∀ e, ¬ isRightEdge M μ e → U e = V e) → A U = A V) →
      (∀ U V, (∀ e, ¬ isRightEdge M μ e → U e = V e) → B U = B V) →
      wilsonInt M β (fun U => A U * B (reflectConfig μ U)) =
        ∫ b, (∫ l₁, A (mkLeft b l₁) * Real.exp (-β * halfSiteEnergy M μ (mkLeft b l₁)) ∂μL) *
             (∫ l₂, B (mkLeft b l₂) * Real.exp (-β * halfSiteEnergy M μ (mkLeft b l₂)) ∂μL) ∂μB := by
    intro A B cA cB hA hB
    unfold wilsonInt
    rw [← hmp_full.symm.integral_comp']
    have hrew (p : (BndE → G3) × ((LeftE → G3) × (LeftE → G3))) :
        (A (fullEq.symm p) * B (reflectConfig μ (fullEq.symm p))) *
          Real.exp (-β * wilsonEnergy (fullEq.symm p)) =
        (A (mkLeft p.1 p.2.1) * Real.exp (-β * halfSiteEnergy M μ (mkLeft p.1 p.2.1))) *
        (B (mkLeft p.1 p.2.2) * Real.exp (-β * halfSiteEnergy M μ (mkLeft p.1 p.2.2))) := by
      rcases p with ⟨b, ⟨l₁, l₂⟩⟩
      rw [wilsonEnergy_eq_halfSiteEnergy_add_reflect M μ, mul_add, Real.exp_add,
        hA _ _ (hagree_L b l₁ l₂), hB _ _ (hagree_R b l₁ l₂),
        halfSiteEnergy_eq_of_eq_left_bnd M μ (hagree_L b l₁ l₂),
        halfSiteEnergy_eq_of_eq_left_bnd M μ (hagree_R b l₁ l₂)]
      ring
    simp_rw [hrew]
    have hc_prod : Continuous (fun p : (BndE → G3) × ((LeftE → G3) × (LeftE → G3)) =>
        (A (mkLeft p.1 p.2.1) * Real.exp (-β * halfSiteEnergy M μ (mkLeft p.1 p.2.1))) *
        (B (mkLeft p.1 p.2.2) * Real.exp (-β * halfSiteEnergy M μ (mkLeft p.1 p.2.2)))) := by
      have c1 : Continuous (fun p : (BndE → G3) × ((LeftE → G3) × (LeftE → G3)) => mkLeft p.1 p.2.1) :=
        hmkLeft_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have c2 : Continuous (fun p : (BndE → G3) × ((LeftE → G3) × (LeftE → G3)) => mkLeft p.1 p.2.2) :=
        hmkLeft_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact ((cA.comp c1).mul (Real.continuous_exp.comp (continuous_const.mul ((halfSiteEnergy_continuous M μ).comp c1)))).mul
        ((cB.comp c2).mul (Real.continuous_exp.comp (continuous_const.mul ((halfSiteEnergy_continuous M μ).comp c2))))
    rw [integral_prod _ (cont_int hc_prod)]
    refine integral_congr_ae (.of_forall fun b => ?_)
    exact MeasureTheory.integral_prod_mul
      (fun l₁ => A (mkLeft b l₁) * Real.exp (-β * halfSiteEnergy M μ (mkLeft b l₁)))
      (fun l₂ => B (mkLeft b l₂) * Real.exp (-β * halfSiteEnergy M μ (mkLeft b l₂)))
  rw [hfactor Φ Ψ cΦ cΨ hΦ hΨ, hfactor Φ Φ cΦ cΦ hΦ hΦ, hfactor Ψ Ψ cΨ cΨ hΨ hΨ]
  change (∫ b, IΦ b * IΨ b ∂μB) ^ 2 ≤ (∫ b, IΦ b * IΦ b ∂μB) * (∫ b, IΨ b * IΨ b ∂μB)
  -- Elementary Cauchy–Schwarz on `(μB, IΦ, IΨ)` via quadratic discriminant
  let A := ∫ b, IΦ b * IΦ b ∂μB
  let B := ∫ b, IΦ b * IΨ b ∂μB
  let C := ∫ b, IΨ b * IΨ b ∂μB
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    have hnn : 0 ≤ ∫ b, (t * IΦ b + IΨ b) ^ 2 ∂μB := integral_nonneg fun _ => sq_nonneg _
    have hexp (b : BndE → G3) : (t * IΦ b + IΨ b) ^ 2 = (t ^ 2 * (IΦ b * IΦ b) + (2 * t) * (IΦ b * IΨ b)) + IΨ b * IΨ b := by ring
    simp_rw [hexp] at hnn
    have i1 : Integrable (fun b => t ^ 2 * (IΦ b * IΦ b)) μB := cont_int (continuous_const.mul (cIΦ.mul cIΦ))
    have i2 : Integrable (fun b => (2 * t) * (IΦ b * IΨ b)) μB := cont_int (continuous_const.mul (cIΦ.mul cIΨ))
    have i12 : Integrable (fun b => t ^ 2 * (IΦ b * IΦ b) + (2 * t) * (IΦ b * IΨ b)) μB := i1.add i2
    have i3 : Integrable (fun b => IΨ b * IΨ b) μB := cont_int (cIΨ.mul cIΨ)
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := integral_nonneg fun b => mul_self_nonneg _
  change B ^ 2 ≤ A * C
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at h
      have hs : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-B / A)
    have hs : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by field_simp [hApos.ne']; ring
    rw [hs] at h
    have hle : B ^ 2 / A ≤ C := by linarith
    rwa [div_le_iff₀ hApos, mul_comm] at hle

/-! ### 3C. Bond-Midpoint Reflection Positivity Along Axis `3` via `exp_gram_nonneg` -/

/-- Exact gauge-averaged positive-definite representation of `SU3Transfer.kernel β su3Haar`. -/
lemma kernel_eq_double_gauge_freeBond {L : ℕ+} (β : ℝ) (U W : Slice L) :
    let ν : Measure (Vertical L) := Measure.pi fun _ : SU3Transfer.Space L => su3Haar
    kernel β su3Haar U W =
      ∫ g : Vertical L, ∫ h : Vertical L,
        amplitude β U * amplitude β W *
          Real.exp ((β / 3) * ∑ j : Feature L,
            features j (changeGauge g U) * features j (changeGauge h W)) ∂ν ∂ν := by
  intro ν
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hbond_eq (X Y : Slice L) (h : Vertical L) :
      bond β X Y h = amplitude β X * amplitude β Y *
        Real.exp ((β / 3) * ∑ j : Feature L, features j X * features j (changeGauge h Y)) := by
    have hsp : SU3Transfer.spatial (changeGauge h Y) = SU3Transfer.spatial Y := by
      unfold SU3Transfer.spatial; refine Finset.sum_congr rfl fun x _ => ?_
      rw [face_gauge, face_gauge, face_gauge]
    have htp : SU3Transfer.temporal X Y h = (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) -
        (1 / 3 : ℝ) * ∑ j : Feature L, features j X * features j (changeGauge h Y) := by
      have he (x : SU3Transfer.Space L) (i : Fin 3) :
          X (x, i) * h (shift x i) * (Y (x, i))⁻¹ * (h x)⁻¹ = X (x, i) * (changeGauge h Y (x, i))⁻¹ := by
        simp only [changeGauge]; group
      simp only [SU3Transfer.temporal, he, trace_inner, Finset.sum_sub_distrib, Fintype.sum_prod_type,
        features, ContinuousMap.coe_mk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum]
      rw [← Nat.cast_mul, ← Fintype.card_prod]
    simp only [bond, amplitude, ContinuousMap.coe_mk, htp, ← Real.exp_add]
    congr 1; ring
  have hamp_gauge (g : Vertical L) (X : Slice L) : amplitude β (changeGauge g X) = amplitude β X := by
    have hsp : SU3Transfer.spatial (changeGauge g X) = SU3Transfer.spatial X := by
      unfold SU3Transfer.spatial; refine Finset.sum_congr rfl fun x _ => ?_
      rw [face_gauge, face_gauge, face_gauge]
    simp only [amplitude, ContinuousMap.coe_mk, hsp]
  have hinner (g : Vertical L) :
      kernel β su3Haar U W =
        ∫ h : Vertical L, amplitude β U * amplitude β W *
          Real.exp ((β / 3) * ∑ j : Feature L,
            features j (changeGauge g U) * features j (changeGauge h W)) ∂ν := by
    rw [← kernel_gauge_left β g U W]
    unfold kernel
    refine integral_congr_ae (.of_forall fun h => ?_)
    rw [hbond_eq (changeGauge g U) W h, hamp_gauge g U]
  calc kernel β su3Haar U W
      = ∫ _g : Vertical L, kernel β su3Haar U W ∂ν := by rw [integral_const, probReal_univ, one_smul]
    _ = _ := integral_congr_ae (.of_forall hinner)

private lemma kernel_continuous_su3 (L : ℕ+) (β : ℝ) :
    Continuous (fun p : Slice L × Slice L => kernel β su3Haar p.1 p.2) := by
  have heq : (fun p : Slice L × Slice L => kernel β su3Haar p.1 p.2) =
      ⇑(normalizedKernel L β 1) := by
    funext p; simp [normalizedKernel]
  rw [heq]; exact (normalizedKernel L β 1).continuous

private lemma measurePreserving_prod_interchange
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun q : (A × B) × (C × D) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have m1 := MeasureTheory.measurePreserving_prodAssoc μA μB (μC.prod μD)
  have m2 := (MeasurePreserving.id μA).prod (MeasureTheory.measurePreserving_prodAssoc μB μC μD).symm
  have m3 := (MeasurePreserving.id μA).prod ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have m4 := (MeasurePreserving.id μA).prod (MeasureTheory.measurePreserving_prodAssoc μC μB μD)
  have m5 := (MeasureTheory.measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  exact m5.comp (m4.comp (m3.comp (m2.comp m1)))

private lemma bond_midpoint_pair_nonneg_gen
    {S Vg Feat : Type*}
    [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [TopologicalSpace Vg] [CompactSpace Vg] [MeasurableSpace Vg] [BorelSpace Vg] [SecondCountableTopology Vg]
    [Fintype Feat]
    (μS : Measure S) [IsProbabilityMeasure μS]
    (ν : Measure Vg) [IsProbabilityMeasure ν]
    (M : ℕ+) (K : C(S × S, ℝ)) (amp : C(S, ℝ)) (feat : Feat → C(Vg × S, ℝ))
    {c : ℝ} (hc : 0 ≤ c)
    (hK_rep : ∀ x y : S, K (x, y) =
      ∫ g : Vg, ∫ h : Vg, amp x * amp y *
        Real.exp (c * ∑ j : Feat, feat j (g, x) * feat j (h, y)) ∂ν ∂ν)
    (A : V (Fin M.val → S)) :
    let Half := Fin M.val → S
    let μH : Measure Half := Measure.pi fun _ : Fin M.val => μS
    let k0 : Fin M.val := ⟨0, M.prop⟩
    let kLast : Fin M.val := ⟨M.val - 1, Nat.sub_lt M.prop (by decide)⟩
    0 ≤ ∫ p : Half × Half, (A p.1 * A p.2) *
      (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast)) ∂μH.prod μH := by
  intro Half μH k0 kLast
  haveI : IsProbabilityMeasure μH := by unfold μH; infer_instance
  let Ω := Half × (Vg × Vg)
  let μΩ : Measure Ω := μH.prod (ν.prod ν)
  haveI : IsProbabilityMeasure μΩ := by unfold μΩ; infer_instance
  let fΩ : V Ω := ⟨fun ω => A ω.1 * amp (ω.1 k0) * amp (ω.1 kLast), by
    have c1 : Continuous (fun ω : Ω => A ω.1) := A.continuous.comp continuous_fst
    have c2 : Continuous (fun ω : Ω => amp (ω.1 k0)) :=
      amp.continuous.comp ((continuous_apply k0).comp continuous_fst)
    have c3 : Continuous (fun ω : Ω => amp (ω.1 kLast)) :=
      amp.continuous.comp ((continuous_apply kLast).comp continuous_fst)
    exact (c1.mul c2).mul c3⟩
  let hΩ : Feat ⊕ Feat → V Ω := fun s =>
    match s with
    | Sum.inl j => ⟨fun ω => feat j (ω.2.1, ω.1 k0),
        (feat j).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_apply k0).comp continuous_fst))⟩
    | Sum.inr j => ⟨fun ω => feat j (ω.2.2, ω.1 kLast),
        (feat j).continuous.comp ((continuous_snd.comp continuous_snd).prodMk
          ((continuous_apply kLast).comp continuous_fst))⟩
  have hexp_nn : 0 ≤ ∫ q : Ω × Ω, (fΩ q.1 * fΩ q.2) *
      Real.exp (c * ∑ s : Feat ⊕ Feat, hΩ s q.1 * hΩ s q.2) ∂μΩ.prod μΩ :=
    exp_gram_nonneg μΩ hΩ fΩ c hc
  suffices heq :
      (∫ p : Half × Half, (A p.1 * A p.2) *
        (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast)) ∂μH.prod μH) =
      ∫ q : Ω × Ω, (fΩ q.1 * fΩ q.2) *
        Real.exp (c * ∑ s : Feat ⊕ Feat, hΩ s q.1 * hΩ s q.2) ∂μΩ.prod μΩ by
    rw [heq]; exact hexp_nn
  let swap4 : Ω × Ω ≃ᵐ (Half × Half) × ((Vg × Vg) × (Vg × Vg)) :=
    { toFun := fun q => ((q.1.1, q.2.1), ((q.1.2.1, q.2.2.1), (q.1.2.2, q.2.2.2)))
      invFun := fun r => ((r.1.1, (r.2.1.1, r.2.2.1)), (r.1.2, (r.2.1.2, r.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          (((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      measurable_invFun :=
        ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))) }
  have hmp_swap4 : MeasurePreserving swap4 (μΩ.prod μΩ) ((μH.prod μH).prod ((ν.prod ν).prod (ν.prod ν))) := by
    have m1 := measurePreserving_prod_interchange μH (ν.prod ν) μH (ν.prod ν)
    have m2 := (MeasurePreserving.id (μH.prod μH)).prod (measurePreserving_prod_interchange ν ν ν ν)
    exact m2.comp m1
  rw [← hmp_swap4.symm.integral_comp']
  have hcont_rhs : Continuous (fun r : (Half × Half) × ((Vg × Vg) × (Vg × Vg)) =>
      (fΩ (swap4.symm r).1 * fΩ (swap4.symm r).2) *
        Real.exp (c * ∑ s : Feat ⊕ Feat, hΩ s (swap4.symm r).1 * hΩ s (swap4.symm r).2)) := by
    have csw : Continuous swap4.symm :=
      ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact ((fΩ.continuous.comp (continuous_fst.comp csw)).mul (fΩ.continuous.comp (continuous_snd.comp csw))).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun s _ =>
        ((hΩ s).continuous.comp (continuous_fst.comp csw)).mul ((hΩ s).continuous.comp (continuous_snd.comp csw)))))
  rw [integral_prod _ (cont_int hcont_rhs)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have hpt (v : (Vg × Vg) × (Vg × Vg)) :
      (fΩ (swap4.symm (p, v)).1 * fΩ (swap4.symm (p, v)).2) *
        Real.exp (c * ∑ s : Feat ⊕ Feat, hΩ s (swap4.symm (p, v)).1 * hΩ s (swap4.symm (p, v)).2) =
      (A p.1 * A p.2) *
        ((amp (p.1 k0) * amp (p.2 k0) *
            Real.exp (c * ∑ j : Feat, feat j (v.1.1, p.1 k0) * feat j (v.1.2, p.2 k0))) *
         (amp (p.1 kLast) * amp (p.2 kLast) *
            Real.exp (c * ∑ j : Feat, feat j (v.2.1, p.1 kLast) * feat j (v.2.2, p.2 kLast)))) := by
    have hs : swap4.symm (p, v) = ((p.1, (v.1.1, v.2.1)), (p.2, (v.1.2, v.2.2))) := rfl
    rw [hs]
    simp only [fΩ, hΩ, Fintype.sum_sum_type, mul_add, Real.exp_add, ContinuousMap.coe_mk]
    ring
  simp_rw [hpt, integral_const_mul]
  rw [MeasureTheory.integral_prod_mul
    (fun v₁ : Vg × Vg => amp (p.1 k0) * amp (p.2 k0) *
      Real.exp (c * ∑ j : Feat, feat j (v₁.1, p.1 k0) * feat j (v₁.2, p.2 k0)))
    (fun v₂ : Vg × Vg => amp (p.1 kLast) * amp (p.2 kLast) *
      Real.exp (c * ∑ j : Feat, feat j (v₂.1, p.1 kLast) * feat j (v₂.2, p.2 kLast)))]
  congr 1
  have hk_eq (X Y : S) :
      K (X, Y) =
        ∫ g : Vg × Vg,
          amp X * amp Y *
            Real.exp (c * ∑ j : Feat, feat j (g.1, X) * feat j (g.2, Y)) ∂ν.prod ν := by
    rw [hK_rep X Y]
    have hc_g : Continuous (fun g : Vg × Vg =>
        amp X * amp Y * Real.exp (c * ∑ j : Feat, feat j (g.1, X) * feat j (g.2, Y))) := by
      refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun j _ => ?_)))
      exact ((feat j).continuous.comp (continuous_fst.prodMk continuous_const)).mul
        ((feat j).continuous.comp (continuous_snd.prodMk continuous_const))
    exact (integral_prod _ (cont_int hc_g)).symm
  rw [← hk_eq (p.1 k0) (p.2 k0), ← hk_eq (p.1 kLast) (p.2 kLast)]

private lemma bond_midpoint_rp_cs_gen
    {S Vg Feat : Type*}
    [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [TopologicalSpace Vg] [CompactSpace Vg] [MeasurableSpace Vg] [BorelSpace Vg] [SecondCountableTopology Vg]
    [Fintype Feat]
    (μS : Measure S) [IsProbabilityMeasure μS]
    (ν : Measure Vg) [IsProbabilityMeasure ν]
    (M : ℕ+) (K : C(S × S, ℝ)) (hK_sym : ∀ x y : S, K (x, y) = K (y, x))
    (amp : C(S, ℝ)) (feat : Feat → C(Vg × S, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (hK_rep : ∀ x y : S, K (x, y) =
      ∫ g : Vg, ∫ h : Vg, amp x * amp y *
        Real.exp (c * ∑ j : Feat, feat j (g, x) * feat j (h, y)) ∂ν ∂ν)
    (F : ZMod (2 * M.val) → V S) :
    let Z (G : ZMod (2 * M.val) → V S) : ℝ :=
      ∫ U : ZMod (2 * M.val) → S,
        (∏ t : ZMod (2 * M.val), G t (U t)) *
          (∏ t : ZMod (2 * M.val), K (U t, U (t + 1)))
        ∂Measure.pi fun _ : ZMod (2 * M.val) => μS
    Z F ^ 2 ≤ Z (reflectLeft F) * Z (reflectRight F) := by
  intro Z
  have hMpos : 0 < M.val := M.pos
  let Half := Fin M.val → S
  let μH : Measure Half := Measure.pi fun _ : Fin M.val => μS
  haveI : IsProbabilityMeasure μH := by unfold μH; infer_instance
  let idxMap : Fin M.val ⊕ Fin M.val ≃ ZMod (2 * M.val) :=
    { toFun := fun s => match s with
        | Sum.inl k => (k.val : ZMod (2 * M.val))
        | Sum.inr k => zmodMirror M (k.val : ZMod (2 * M.val))
      invFun := fun t =>
        if h : t.val < M.val then Sum.inl ⟨t.val, h⟩
        else Sum.inr ⟨(zmodMirror M t).val, by rw [zmodMirror_val]; have := t.val_lt; omega⟩
      left_inv := fun s => by
        cases s with
        | inl k =>
          have hv : ((k.val : ZMod (2 * M.val))).val = k.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          simp [hv, k.isLt]
        | inr k =>
          have hv : (zmodMirror M (k.val : ZMod (2 * M.val))).val = 2 * M.val - 1 - k.val := by
            rw [zmodMirror_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hge : ¬ (zmodMirror M (k.val : ZMod (2 * M.val))).val < M.val := by omega
          change (if h : (zmodMirror M (k.val : ZMod (2 * M.val))).val < M.val then _ else _) = Sum.inr k
          rw [dif_neg hge]
          apply congrArg Sum.inr
          apply Fin.ext
          dsimp only
          rw [zmodMirror_involutive, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      right_inv := fun t => by
        dsimp only
        split_ifs with h
        · change (t.val : ZMod (2 * M.val)) = t; exact ZMod.natCast_zmod_val t
        · change zmodMirror M ((zmodMirror M t).val : ZMod (2 * M.val)) = t
          rw [ZMod.natCast_zmod_val, zmodMirror_involutive] }
  let splitZ : (ZMod (2 * M.val) → S) ≃ᵐ Half × Half :=
    (MeasurableEquiv.piCongrLeft (fun _ : ZMod (2 * M.val) => S) idxMap).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin M.val ⊕ Fin M.val => S))
  have hmp_split : MeasurePreserving splitZ
      (Measure.pi fun _ : ZMod (2 * M.val) => μS) (μH.prod μH) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin M.val ⊕ Fin M.val => μS)).comp
      (measurePreserving_piCongrLeft (fun _ : ZMod (2 * M.val) => μS) idxMap).symm
  let chainK (X : Half) : ℝ :=
    ∏ k : Fin (M.val - 1), K (X ⟨k.val, by omega⟩, X ⟨k.val + 1, by omega⟩)
  have hchainK_cont : Continuous chainK :=
    continuous_finsetProd _ fun k _ => K.continuous.comp
      ((continuous_apply _).prodMk (continuous_apply _))
  let k0 : Fin M.val := ⟨0, M.prop⟩
  let kLast : Fin M.val := ⟨M.val - 1, by omega⟩
  have hK_factor (X Y : Half) :
      (∏ t : ZMod (2 * M.val), K (splitZ.symm (X, Y) t, splitZ.symm (X, Y) (t + 1))) =
        chainK X * chainK Y * (K (X k0, Y k0) * K (X kLast, Y kLast)) := by
    have hevalL (k : Fin M.val) : splitZ.symm (X, Y) (k.val : ZMod (2 * M.val)) = X k := by
      change (Equiv.piCongrLeft (fun _ : ZMod (2 * M.val) => S) idxMap)
        ((Equiv.sumPiEquivProdPi (fun _ : Fin M.val ⊕ Fin M.val => S)).symm (X, Y)) (idxMap (Sum.inl k)) = X k
      rw [Equiv.piCongrLeft_apply_apply]; rfl
    have hevalR (k : Fin M.val) : splitZ.symm (X, Y) (zmodMirror M (k.val : ZMod (2 * M.val))) = Y k := by
      change (Equiv.piCongrLeft (fun _ : ZMod (2 * M.val) => S) idxMap)
        ((Equiv.sumPiEquivProdPi (fun _ : Fin M.val ⊕ Fin M.val => S)).symm (X, Y)) (idxMap (Sum.inr k)) = Y k
      rw [Equiv.piCongrLeft_apply_apply]; rfl
    rw [← Fintype.prod_equiv idxMap (fun s =>
      K (splitZ.symm (X, Y) (idxMap s), splitZ.symm (X, Y) (idxMap s + 1)))
      (fun t => K (splitZ.symm (X, Y) t, splitZ.symm (X, Y) (t + 1))) (fun _ => rfl),
      Fintype.prod_sum_type]
    have hL_prod : (∏ k : Fin M.val, K (splitZ.symm (X, Y) (idxMap (Sum.inl k)),
        splitZ.symm (X, Y) (idxMap (Sum.inl k) + 1))) =
        chainK X * K (X kLast, Y kLast) := by
      have hsplit_fin : (∏ k : Fin M.val, K (splitZ.symm (X, Y) (idxMap (Sum.inl k)),
          splitZ.symm (X, Y) (idxMap (Sum.inl k) + 1))) =
          (∏ k ∈ Finset.univ.erase kLast, K (splitZ.symm (X, Y) (idxMap (Sum.inl k)),
            splitZ.symm (X, Y) (idxMap (Sum.inl k) + 1))) *
          K (splitZ.symm (X, Y) (idxMap (Sum.inl kLast)), splitZ.symm (X, Y) (idxMap (Sum.inl kLast) + 1)) :=
        (Finset.mul_prod_erase Finset.univ
          (fun k : Fin M.val => K (splitZ.symm (X, Y) (idxMap (Sum.inl k)),
            splitZ.symm (X, Y) (idxMap (Sum.inl k) + 1))) (Finset.mem_univ kLast)).symm.trans (mul_comm _ _)
      rw [hsplit_fin]
      congr 1
      · refine Finset.prod_bij (fun k _ => (⟨k.val, by
            have hk : k.val ≠ M.val - 1 := fun h => (Finset.mem_erase.mp ‹_›).1 (Fin.ext h)
            have := k.isLt; omega⟩ : Fin (M.val - 1)))
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (M.val - 1) → ℕ) h))
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp [kLast] at this; omega, Finset.mem_univ _⟩, rfl⟩) ?_
        intro k hk
        have hkne : k.val ≠ M.val - 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hklt : k.val + 1 < M.val := by have := k.isLt; omega
        have h1 : idxMap (Sum.inl k) = (k.val : ZMod (2 * M.val)) := rfl
        have h2 : idxMap (Sum.inl k) + 1 = (((⟨k.val + 1, hklt⟩ : Fin M.val).val : ℕ) : ZMod (2 * M.val)) := by
          dsimp [idxMap]; push_cast; rfl
        rw [h1, hevalL k]
        rw [show (k.val : ZMod (2 * M.val)) + 1 = ((⟨k.val + 1, hklt⟩ : Fin M.val).val : ZMod (2 * M.val)) from h2,
          hevalL ⟨k.val + 1, hklt⟩]
      · have h1 : idxMap (Sum.inl kLast) = (kLast.val : ZMod (2 * M.val)) := rfl
        have h2 : idxMap (Sum.inl kLast) + 1 = zmodMirror M (kLast.val : ZMod (2 * M.val)) := by
          apply ZMod.val_injective
          have hlv : kLast.val = M.val - 1 := rfl
          have hadd : ((M.val - 1 : ℕ) : ZMod (2 * M.val)) + (1 : ZMod (2 * M.val)) =
              ((M.val : ℕ) : ZMod (2 * M.val)) := by
            have hm : M.val - 1 + 1 = M.val := Nat.sub_add_cancel hMpos
            have h1 : ((M.val - 1 : ℕ) : ZMod (2 * M.val)) + ((1 : ℕ) : ZMod (2 * M.val)) =
                ((M.val : ℕ) : ZMod (2 * M.val)) :=
              (Nat.cast_add (M.val - 1) 1).symm.trans (congrArg (Nat.cast : ℕ → ZMod (2 * M.val)) hm)
            rwa [Nat.cast_one] at h1
          dsimp [idxMap]
          rw [hlv, hadd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            zmodMirror_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [h1, hevalL kLast, show (kLast.val : ZMod (2 * M.val)) + 1 = zmodMirror M (kLast.val : ZMod (2 * M.val)) from h2,
          hevalR kLast]
    have hR_prod : (∏ k : Fin M.val, K (splitZ.symm (X, Y) (idxMap (Sum.inr k)),
        splitZ.symm (X, Y) (idxMap (Sum.inr k) + 1))) =
        chainK Y * K (X k0, Y k0) := by
      have hsplit_fin : (∏ k : Fin M.val, K (splitZ.symm (X, Y) (idxMap (Sum.inr k)),
          splitZ.symm (X, Y) (idxMap (Sum.inr k) + 1))) =
          (∏ k ∈ Finset.univ.erase k0, K (splitZ.symm (X, Y) (idxMap (Sum.inr k)),
            splitZ.symm (X, Y) (idxMap (Sum.inr k) + 1))) *
          K (splitZ.symm (X, Y) (idxMap (Sum.inr k0)), splitZ.symm (X, Y) (idxMap (Sum.inr k0) + 1)) :=
        (Finset.mul_prod_erase Finset.univ
          (fun k : Fin M.val => K (splitZ.symm (X, Y) (idxMap (Sum.inr k)),
            splitZ.symm (X, Y) (idxMap (Sum.inr k) + 1))) (Finset.mem_univ k0)).symm.trans (mul_comm _ _)
      rw [hsplit_fin]
      congr 1
      · refine Finset.prod_bij (fun k _ => (⟨k.val - 1, by
            have hk : k.val ≠ 0 := fun h => (Finset.mem_erase.mp ‹_›).1 (Fin.ext h)
            have := k.isLt; omega⟩ : Fin (M.val - 1)))
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb h => by
            have ha0 : a.val ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
            have hb0 : b.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hb).1 (Fin.ext h0)
            have hval : a.val - 1 = b.val - 1 := congrArg (Fin.val : Fin (M.val - 1) → ℕ) h
            exact Fin.ext (by omega))
          (fun k _ => ⟨⟨k.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp [k0] at this; omega, Finset.mem_univ _⟩,
            Fin.ext (Nat.add_sub_cancel k.val 1)⟩) ?_
        intro k hk
        have hkne : k.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hk).1 (Fin.ext h0)
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero hkne
        have h1 : idxMap (Sum.inr k) = zmodMirror M (k.val : ZMod (2 * M.val)) := rfl
        have h2 : idxMap (Sum.inr k) + 1 = zmodMirror M (((k.val - 1 : ℕ) : ZMod (2 * M.val))) := by
          dsimp [idxMap, zmodMirror]
          have : (k.val : ZMod (2 * M.val)) = ((k.val - 1 : ℕ) : ZMod (2 * M.val)) + 1 := by
            have hk1 : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hkpos
            conv_lhs => rw [← hk1]
            push_cast; rfl
          rw [this]; ring
        rw [h1, hevalR k, show zmodMirror M (k.val : ZMod (2 * M.val)) + 1 =
            zmodMirror M ((⟨k.val - 1, by omega⟩ : Fin M.val).val : ZMod (2 * M.val)) from h2,
          hevalR ⟨k.val - 1, by omega⟩, hK_sym]
        exact congrArg (fun y => K (Y ⟨k.val - 1, by omega⟩, y)) (congrArg Y (Fin.ext (by dsimp; omega)))
      · have h1 : idxMap (Sum.inr k0) = zmodMirror M (k0.val : ZMod (2 * M.val)) := rfl
        have h2 : idxMap (Sum.inr k0) + 1 = (k0.val : ZMod (2 * M.val)) := by
          dsimp [idxMap, zmodMirror, k0]; simp
        rw [h1, hevalR k0, show zmodMirror M (k0.val : ZMod (2 * M.val)) + 1 = (k0.val : ZMod (2 * M.val)) from h2,
          hevalL k0, hK_sym]
    rw [hL_prod, hR_prod]; ring
  let Φ : V Half := ⟨fun X => (∏ k : Fin M.val, F (k.val : ZMod (2 * M.val)) (X k)) * chainK X,
    (continuous_finsetProd _ fun k _ => (F _).continuous.comp (continuous_apply k)).mul hchainK_cont⟩
  let Ψ : V Half := ⟨fun Y => (∏ k : Fin M.val, F (zmodMirror M (k.val : ZMod (2 * M.val))) (Y k)) * chainK Y,
    (continuous_finsetProd _ fun k _ => (F _).continuous.comp (continuous_apply k)).mul hchainK_cont⟩
  let pairForm (A B' : V Half) : ℝ :=
    ∫ p : Half × Half, (A p.1 * B' p.2) *
      (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast)) ∂μH.prod μH
  have hpair_nonneg (A : V Half) : 0 ≤ pairForm A A :=
    bond_midpoint_pair_nonneg_gen μS ν M K amp feat hc hK_rep A
  have hZ_eq (G : ZMod (2 * M.val) → V S) :
      Z G = pairForm
        ⟨fun X => (∏ k : Fin M.val, G (k.val : ZMod (2 * M.val)) (X k)) * chainK X,
          (continuous_finsetProd _ fun k _ => (G _).continuous.comp (continuous_apply k)).mul hchainK_cont⟩
        ⟨fun Y => (∏ k : Fin M.val, G (zmodMirror M (k.val : ZMod (2 * M.val))) (Y k)) * chainK Y,
          (continuous_finsetProd _ fun k _ => (G _).continuous.comp (continuous_apply k)).mul hchainK_cont⟩ := by
    dsimp [Z, pairForm]
    rw [← hmp_split.symm.integral_comp']
    refine integral_congr_ae (.of_forall fun p => ?_)
    rcases p with ⟨X, Y⟩
    dsimp only
    rw [hK_factor X Y]
    have hprodG : (∏ t : ZMod (2 * M.val), G t (splitZ.symm (X, Y) t)) =
        (∏ k : Fin M.val, G (k.val : ZMod (2 * M.val)) (X k)) *
        (∏ k : Fin M.val, G (zmodMirror M (k.val : ZMod (2 * M.val))) (Y k)) := by
      rw [← Fintype.prod_equiv idxMap (fun s => G (idxMap s) (splitZ.symm (X, Y) (idxMap s)))
        (fun t => G t (splitZ.symm (X, Y) t)) (fun _ => rfl),
        Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        have h1 : splitZ.symm (X, Y) (idxMap (Sum.inl k)) = X k := by
          change (Equiv.piCongrLeft (fun _ : ZMod (2 * M.val) => S) idxMap)
            ((Equiv.sumPiEquivProdPi (fun _ : Fin M.val ⊕ Fin M.val => S)).symm (X, Y)) (idxMap (Sum.inl k)) = X k
          rw [Equiv.piCongrLeft_apply_apply]; rfl
        rw [h1]; rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        have h1 : splitZ.symm (X, Y) (idxMap (Sum.inr k)) = Y k := by
          change (Equiv.piCongrLeft (fun _ : ZMod (2 * M.val) => S) idxMap)
            ((Equiv.sumPiEquivProdPi (fun _ : Fin M.val ⊕ Fin M.val => S)).symm (X, Y)) (idxMap (Sum.inr k)) = Y k
          rw [Equiv.piCongrLeft_apply_apply]; rfl
        rw [h1]; rfl
    rw [hprodG]
    ring
  have hZL : Z (reflectLeft F) = pairForm Φ Φ := by
    rw [hZ_eq (reflectLeft F)]
    congr 1
    · ext X; simp only [ContinuousMap.coe_mk, Φ]; congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hv : ((k.val : ZMod (2 * M.val))).val < M.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact k.isLt
      rw [reflectLeft, if_pos hv]
    · ext Y; simp only [ContinuousMap.coe_mk, Φ]; congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hv : ¬ (zmodMirror M (k.val : ZMod (2 * M.val))).val < M.val := by
        rw [zmodMirror_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      rw [reflectLeft, if_neg hv, zmodMirror_involutive]
  have hZR : Z (reflectRight F) = pairForm Ψ Ψ := by
    rw [hZ_eq (reflectRight F)]
    congr 1
    · ext X; simp only [ContinuousMap.coe_mk, Ψ]; congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hv : ((k.val : ZMod (2 * M.val))).val < M.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact k.isLt
      rw [reflectRight, if_pos hv]
    · ext Y; simp only [ContinuousMap.coe_mk, Ψ]; congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hv : ¬ (zmodMirror M (k.val : ZMod (2 * M.val))).val < M.val := by
        rw [zmodMirror_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      rw [reflectRight, if_neg hv]
  rw [hZ_eq F, hZL, hZR]
  have hsym (A B' : V Half) : pairForm A B' = pairForm B' A := by
    dsimp [pairForm]
    have hsw : MeasurePreserving (MeasurableEquiv.prodComm : Half × Half ≃ᵐ Half × Half)
        (μH.prod μH) (μH.prod μH) := Measure.measurePreserving_swap
    rw [← hsw.integral_comp']
    refine integral_congr_ae (.of_forall fun p => ?_)
    have hsw_apply : (MeasurableEquiv.prodComm : Half × Half ≃ᵐ Half × Half) p = (p.2, p.1) := rfl
    dsimp only
    rw [hsw_apply]
    dsimp only
    rw [hK_sym (p.2 k0) (p.1 k0), hK_sym (p.2 kLast) (p.1 kLast)]
    ring
  have hquad_exp (f1 f2 f3 f4 : Half × Half → ℝ) (t : ℝ)
      (h1 : Integrable f1 (μH.prod μH)) (h2 : Integrable f2 (μH.prod μH))
      (h3 : Integrable f3 (μH.prod μH)) (h4 : Integrable f4 (μH.prod μH)) :
      (∫ x, (t ^ 2 * f1 x + t * f2 x + t * f3 x) + f4 x ∂μH.prod μH) =
        t ^ 2 * (∫ x, f1 x ∂μH.prod μH) + t * (∫ x, f2 x ∂μH.prod μH) +
          t * (∫ x, f3 x ∂μH.prod μH) + ∫ x, f4 x ∂μH.prod μH := by
    have h1' : Integrable (fun x => t ^ 2 * f1 x) (μH.prod μH) := h1.const_mul (t ^ 2)
    have h2' : Integrable (fun x => t * f2 x) (μH.prod μH) := h2.const_mul t
    have h3' : Integrable (fun x => t * f3 x) (μH.prod μH) := h3.const_mul t
    have h12 : Integrable (fun x => t ^ 2 * f1 x + t * f2 x) (μH.prod μH) := h1'.add h2'
    have h123 : Integrable (fun x => t ^ 2 * f1 x + t * f2 x + t * f3 x) (μH.prod μH) := h12.add h3'
    rw [integral_add h123 h4, integral_add h12 h3', integral_add h1' h2',
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * pairForm Φ Φ + 2 * t * pairForm Φ Ψ + pairForm Ψ Ψ := by
    have hnn := hpair_nonneg (t • Φ + Ψ)
    let fΦΦ : Half × Half → ℝ := fun p => (Φ p.1 * Φ p.2) * (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast))
    let fΦΨ : Half × Half → ℝ := fun p => (Φ p.1 * Ψ p.2) * (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast))
    let fΨΦ : Half × Half → ℝ := fun p => (Ψ p.1 * Φ p.2) * (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast))
    let fΨΨ : Half × Half → ℝ := fun p => (Ψ p.1 * Ψ p.2) * (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast))
    have hexp (p : Half × Half) :
        ((t • Φ + Ψ) p.1 * (t • Φ + Ψ) p.2) * (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast)) =
        (t ^ 2 * fΦΦ p + t * fΦΨ p + t * fΨΦ p) + fΨΨ p := by
      dsimp only [fΦΦ, fΦΨ, fΨΦ, fΨΨ]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring
    have hk2_cont : Continuous (fun p : Half × Half => K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast)) :=
      (K.continuous.comp (((continuous_apply k0).comp continuous_fst).prodMk ((continuous_apply k0).comp continuous_snd))).mul
        (K.continuous.comp (((continuous_apply kLast).comp continuous_fst).prodMk ((continuous_apply kLast).comp continuous_snd)))
    have iΦΦ : Integrable fΦΦ (μH.prod μH) :=
      cont_int (((Φ.continuous.comp continuous_fst).mul (Φ.continuous.comp continuous_snd)).mul hk2_cont)
    have iΦΨ : Integrable fΦΨ (μH.prod μH) :=
      cont_int (((Φ.continuous.comp continuous_fst).mul (Ψ.continuous.comp continuous_snd)).mul hk2_cont)
    have iΨΦ : Integrable fΨΦ (μH.prod μH) :=
      cont_int (((Ψ.continuous.comp continuous_fst).mul (Φ.continuous.comp continuous_snd)).mul hk2_cont)
    have iΨΨ : Integrable fΨΨ (μH.prod μH) :=
      cont_int (((Ψ.continuous.comp continuous_fst).mul (Ψ.continuous.comp continuous_snd)).mul hk2_cont)
    have hlin : pairForm (t • Φ + Ψ) (t • Φ + Ψ) =
        t ^ 2 * pairForm Φ Φ + t * pairForm Φ Ψ + t * pairForm Ψ Φ + pairForm Ψ Ψ := by
      change (∫ p, ((t • Φ + Ψ) p.1 * (t • Φ + Ψ) p.2) * (K (p.1 k0, p.2 k0) * K (p.1 kLast, p.2 kLast)) ∂μH.prod μH) =
        t ^ 2 * (∫ p, fΦΦ p ∂μH.prod μH) + t * (∫ p, fΦΨ p ∂μH.prod μH) +
          t * (∫ p, fΨΦ p ∂μH.prod μH) + ∫ p, fΨΨ p ∂μH.prod μH
      rw [integral_congr_ae (.of_forall hexp)]
      exact hquad_exp fΦΦ fΦΨ fΨΦ fΨΨ t iΦΦ iΦΨ iΨΦ iΨΨ
    have hsym_eq : pairForm Ψ Φ = pairForm Φ Ψ := hsym Ψ Φ
    rw [hsym_eq] at hlin
    linarith
  have hA_nn : 0 ≤ pairForm Φ Φ := hpair_nonneg Φ
  by_cases hA0 : pairForm Φ Φ = 0
  · have hB0 : pairForm Φ Ψ = 0 := by
      by_contra hne
      have h := hquad (-(pairForm Ψ Ψ + 1) / (2 * pairForm Φ Ψ))
      rw [hA0, mul_zero, zero_add] at h
      have hs : 2 * (-(pairForm Ψ Ψ + 1) / (2 * pairForm Φ Ψ)) * pairForm Φ Ψ = -(pairForm Ψ Ψ + 1) := by
        field_simp [hne]
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < pairForm Φ Φ := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-pairForm Φ Ψ / pairForm Φ Φ)
    have hs : (-pairForm Φ Ψ / pairForm Φ Φ) ^ 2 * pairForm Φ Φ +
        2 * (-pairForm Φ Ψ / pairForm Φ Φ) * pairForm Φ Ψ + pairForm Ψ Ψ =
        pairForm Ψ Ψ - pairForm Φ Ψ ^ 2 / pairForm Φ Φ := by field_simp [hApos.ne']; ring
    rw [hs] at h
    have hle : pairForm Φ Ψ ^ 2 / pairForm Φ Φ ≤ pairForm Ψ Ψ := by linarith
    rwa [div_le_iff₀ hApos, mul_comm] at hle

/-- **Theorem 3B (Bond-Midpoint Double-Cut Reflection-Positivity Cauchy–Schwarz for EVERY `M ≥ 1`):**
Directly over the periodic `2M`-slice transfer-kernel trace `∫ U, (∏ t, F t (U t)) * (∏ t, K(U t, U (t+1)))`:
works uniformly for ALL `M ≥ 1` (including `M = 1`!) and ALL `β ≥ 0` via ONE call to `exp_gram_nonneg`! -/
theorem bond_midpoint_rp_cs (L M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (F : ZMod (2 * M.val) → V (Slice L)) :
    let Z (G : ZMod (2 * M.val) → V (Slice L)) : ℝ :=
      ∫ U : ZMod (2 * M.val) → Slice L,
        (∏ t : ZMod (2 * M.val), G t (U t)) *
          (∏ t : ZMod (2 * M.val), kernel β su3Haar (U t) (U (t + 1)))
        ∂Measure.pi fun _ : ZMod (2 * M.val) => sliceLaw L
    Z F ^ 2 ≤ Z (reflectLeft F) * Z (reflectRight F) := by
  let ν : Measure (Vertical L) := Measure.pi fun _ : SU3Transfer.Space L => su3Haar
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hcg_cont : Continuous (fun p : Vertical L × Slice L => changeGauge p.1 p.2) :=
    continuous_pi fun xi =>
      (((continuous_apply xi.1).comp continuous_fst).mul ((continuous_apply xi).comp continuous_snd)).mul
        (((continuous_apply (shift xi.1 xi.2)).comp continuous_fst).inv)
  let K : C(Slice L × Slice L, ℝ) := ⟨fun p => kernel β su3Haar p.1 p.2, kernel_continuous_su3 L β⟩
  let feat : Feature L → C(Vertical L × Slice L, ℝ) := fun j =>
    ⟨fun p => features j (changeGauge p.1 p.2), (features j).continuous.comp hcg_cont⟩
  exact bond_midpoint_rp_cs_gen (sliceLaw L) ν M K (fun x y => kernel_symmetric β x y)
    (amplitude β) feat (by positivity : (0 : ℝ) ≤ β / 3)
    (fun x y => kernel_eq_double_gauge_freeBond β x y) F

/-! ### 3D. Connecting `PublicWilson` on `(2M)⁴` to `SU3Transfer` Along Axis `3` -/

/-- Exact measure-preserving isomorphism between `Configuration su3GaugeGroup l` and
`(ZMod l → Slice l) × (ZMod l → Vertical l)` splitting spatial links (axes `0, 1, 2`)
and temporal links (axis `3`). -/
def configToSlicesEquiv (l : ℕ+) :
    Configuration su3GaugeGroup l ≃ᵐ (ZMod l.val → Slice l) × (ZMod l.val → Vertical l) where
  toFun U :=
    (fun t xi => U (Fin.snoc xi.1 t, xi.2.castSucc),
     fun t x => U (Fin.snoc x t, Fin.last 3))
  invFun p e :=
    if h : e.2 = Fin.last 3 then p.2 (e.1 (Fin.last 3)) (fun i => e.1 i.castSucc)
    else p.1 (e.1 (Fin.last 3)) (fun i => e.1 i.castSucc,
      ⟨e.2.val, by have hlt := e.2.isLt; have hne : e.2.val ≠ 3 := fun hv => h (Fin.ext hv); omega⟩)
  left_inv U := by
    funext ⟨x, μ⟩; dsimp only
    have hsnoc : Fin.snoc (fun i : Fin 3 => x i.castSucc) (x (Fin.last 3)) = x := by
      funext ν; fin_cases ν <;> rfl
    have hsnoc' : Fin.snoc (fun i : Fin 3 => x i.castSucc) (x 3) = x := hsnoc
    fin_cases μ
    · simp only [Fin.isValue, Fin.last, Fin.mk_zero]
      exact congrArg (fun s => U (s, 0)) hsnoc'
    · simp only [Fin.isValue, Fin.last, Fin.mk_one]
      exact congrArg (fun s => U (s, 1)) hsnoc'
    · simp only [Fin.last]
      exact congrArg (fun s => U (s, 2)) hsnoc'
    · simp only [Fin.last, ↓reduceDIte]
      exact congrArg (fun s => U (s, 3)) hsnoc'
  right_inv p := by
    refine Prod.ext (funext fun t => funext fun ⟨x, i⟩ => ?_) (funext fun t => funext fun x => ?_)
    · have hne : (i.castSucc : Axis) ≠ Fin.last 3 := Fin.castSucc_ne_last i
      dsimp only
      rw [dif_neg hne]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc, Fin.eta]
    · dsimp only
      rw [dif_pos rfl]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
  measurable_toFun := Measurable.prodMk
    (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  measurable_invFun := measurable_pi_lambda _ fun e => by
    change Measurable (fun p : (ZMod l.val → Slice l) × (ZMod l.val → Vertical l) =>
      if h : e.2 = Fin.last 3 then p.2 (e.1 (Fin.last 3)) (fun i => e.1 i.castSucc)
      else p.1 (e.1 (Fin.last 3)) (fun i => e.1 i.castSucc,
        ⟨e.2.val, by have hlt := e.2.isLt; have hne : e.2.val ≠ 3 := fun hv => h (Fin.ext hv); omega⟩))
    by_cases h : e.2 = Fin.last 3
    · simp only [dif_pos h]
      have m1 : Measurable (fun f : ZMod l.val → Vertical l => f (e.1 (Fin.last 3))) := measurable_pi_apply _
      have m2 : Measurable (fun v : Vertical l => v (fun i => e.1 i.castSucc)) := measurable_pi_apply _
      exact (m2.comp m1).comp measurable_snd
    · simp only [dif_neg h]
      have m1 : Measurable (fun f : ZMod l.val → Slice l => f (e.1 (Fin.last 3))) := measurable_pi_apply _
      have m2 : Measurable (fun s : Slice l => s (fun i => e.1 i.castSucc,
        (⟨e.2.val, by have hlt := e.2.isLt; have hne : e.2.val ≠ 3 := fun hv => h (Fin.ext hv); omega⟩ : Fin 3))) :=
        measurable_pi_apply _
      exact (m2.comp m1).comp measurable_fst

private lemma measurePreserving_curry_const {α β γ : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace γ] (μ : Measure γ) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry α β γ)
      (Measure.pi fun _ : α × β => μ)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ) := by
  have hsym : MeasurePreserving (MeasurableEquiv.curry α β γ).symm
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ)
      (Measure.pi fun _ : α × β => μ) := by
    refine ⟨(MeasurableEquiv.curry α β γ).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.curry α β γ).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry α β γ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun a => Set.univ.pi (fun b => s (a, b))) := by
      ext f; simp [Set.mem_pi, MeasurableEquiv.curry]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  exact hsym.symm

theorem configToSlicesEquiv_measurePreserving (l : ℕ+) :
    MeasurePreserving (configToSlicesEquiv l) (wilsonPrior l)
      ((Measure.pi fun _ : ZMod l.val => sliceLaw l).prod
        (Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : SU3Transfer.Space l => su3Haar)) := by
  let E := Site l × Axis
  let isTemp : E → Prop := fun e => e.2 = Fin.last 3
  let eSp : {e : E // ¬ isTemp e} ≃ ZMod l.val × (SU3Transfer.Space l × Fin 3) :=
    { toFun := fun e => (e.1.1 (Fin.last 3), (fun i => e.1.1 i.castSucc,
        ⟨e.1.2.val, by have hlt := e.1.2.isLt; have hne : e.1.2.val ≠ 3 := fun hv => e.2 (Fin.ext hv); omega⟩))
      invFun := fun p => ⟨(Fin.snoc p.2.1 p.1, p.2.2.castSucc), Fin.castSucc_ne_last p.2.2⟩
      left_inv := fun ⟨⟨x, μ⟩, hμ⟩ => by
        apply Subtype.ext; refine Prod.ext ?_ ?_
        · funext ν; fin_cases ν <;> rfl
        · fin_cases μ
          · rfl
          · rfl
          · rfl
          · exact absurd rfl hμ
      right_inv := fun ⟨t, ⟨x, i⟩⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext (by simp)))
        · change Fin.snoc (α := fun _ => ZMod l.val) x t (Fin.last 3) = t
          exact Fin.snoc_last (α := fun _ => ZMod l.val) t x
        · funext j
          change Fin.snoc (α := fun _ => ZMod l.val) x t j.castSucc = x j
          exact Fin.snoc_castSucc (α := fun _ => ZMod l.val) t x j }
  let eTm : {e : E // isTemp e} ≃ ZMod l.val × SU3Transfer.Space l :=
    { toFun := fun e => (e.1.1 (Fin.last 3), fun i => e.1.1 i.castSucc)
      invFun := fun p => ⟨(Fin.snoc p.2 p.1, Fin.last 3), rfl⟩
      left_inv := fun ⟨⟨x, μ⟩, hμ⟩ => by
        apply Subtype.ext; refine Prod.ext ?_ hμ.symm
        funext ν; fin_cases ν <;> rfl
      right_inv := fun ⟨t, x⟩ => by
        refine Prod.ext ?_ ?_
        · change Fin.snoc (α := fun _ => ZMod l.val) x t (Fin.last 3) = t
          exact Fin.snoc_last (α := fun _ => ZMod l.val) t x
        · funext j
          change Fin.snoc (α := fun _ => ZMod l.val) x t j.castSucc = x j
          exact Fin.snoc_castSucc (α := fun _ => ZMod l.val) t x j }
  let eqv :=
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G3) isTemp).trans
      MeasurableEquiv.prodComm).trans
    (((MeasurableEquiv.piCongrLeft (fun _ => G3) eSp).trans
        (MeasurableEquiv.curry (ZMod l.val) (SU3Transfer.Space l × Fin 3) G3)).prodCongr
     ((MeasurableEquiv.piCongrLeft (fun _ => G3) eTm).trans
        (MeasurableEquiv.curry (ZMod l.val) (SU3Transfer.Space l) G3)))
  have heq : (configToSlicesEquiv l : Configuration su3GaugeGroup l → _) = ⇑eqv := by
    funext U
    refine Prod.ext (funext fun t => funext fun ⟨x, i⟩ => ?_) (funext fun t => funext fun x => ?_)
    · change U (eSp.symm (t, (x, i))).1 =
        (Equiv.piCongrLeft (fun _ => G3) eSp (fun e : {e : E // ¬ isTemp e} => U e.1)) (t, (x, i))
      have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ => G3) eSp
        (fun e : {e : E // ¬ isTemp e} => U e.1) (eSp.symm (t, (x, i)))
      rw [eSp.apply_symm_apply] at h1
      exact h1.symm
    · change U (eTm.symm (t, x)).1 =
        (Equiv.piCongrLeft (fun _ => G3) eTm (fun e : {e : E // isTemp e} => U e.1)) (t, x)
      have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ => G3) eTm
        (fun e : {e : E // isTemp e} => U e.1) (eTm.symm (t, x))
      rw [eTm.apply_symm_apply] at h1
      exact h1.symm
  rw [heq]
  have h1 := (Measure.measurePreserving_swap (μ := Measure.pi fun _ : {e : E // isTemp e} => su3Haar)
      (ν := Measure.pi fun _ : {e : E // ¬ isTemp e} => su3Haar)).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : E => su3Haar) isTemp)
  have h2 := (measurePreserving_curry_const (α := ZMod l.val) (β := SU3Transfer.Space l × Fin 3) su3Haar).comp
    (measurePreserving_piCongrLeft (fun _ => su3Haar) eSp)
  have h3 := (measurePreserving_curry_const (α := ZMod l.val) (β := SU3Transfer.Space l) su3Haar).comp
    (measurePreserving_piCongrLeft (fun _ => su3Haar) eTm)
  exact (h2.prod h3).comp h1

/-- Exact identity matching `PublicWilson.wilsonEnergy` with `SU3Transfer.spatial + SU3Transfer.temporal` along axis 3. -/
theorem wilsonEnergy_eq_slice_action (l : ℕ+) (U : ZMod l.val → Slice l) (h : ZMod l.val → Vertical l) :
    wilsonEnergy ((configToSlicesEquiv l).symm (U, h)) =
      ∑ t : ZMod l.val, (SU3Transfer.spatial (U t) + SU3Transfer.temporal (U t) (U (t + 1)) (h t)) := by
  let W := (configToSlicesEquiv l).symm (U, h)
  have hW_sp (x : SU3Transfer.Space l) (t : ZMod l.val) (i : Fin 3) : W (Fin.snoc x t, i.castSucc) = U t (x, i) := by
    have hne : (i.castSucc : Axis) ≠ Fin.last 3 := Fin.castSucc_ne_last i
    change (if h' : (i.castSucc : Axis) = Fin.last 3 then _ else _) = U t (x, i)
    rw [dif_neg hne]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc, Fin.eta]
  have hW_tm (x : SU3Transfer.Space l) (t : ZMod l.val) : W (Fin.snoc x t, Fin.last 3) = h t x := by
    have hright := congrFun (congrFun (congrArg Prod.snd ((configToSlicesEquiv l).right_inv (U, h))) t) x
    exact hright
  have hsnoc_sp (x : SU3Transfer.Space l) (t : ZMod l.val) (i : Fin 3) :
      Fin.snoc (α := fun _ => ZMod l.val) x t + (Pi.single i.castSucc 1 : Site l) =
        Fin.snoc (α := fun _ => ZMod l.val) (SU3Transfer.shift x i) t := by
    funext ν
    refine Fin.lastCases ?_ (fun j => ?_) ν
    · simp only [Pi.add_apply, Fin.snoc_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, add_zero]
    · simp only [Pi.add_apply, Fin.snoc_castSucc, SU3Transfer.shift]
      by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same]
      · have hne : j.castSucc ≠ i.castSucc := fun hc => hji (Fin.castSucc_injective _ hc)
        simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
  have hsnoc_tm (x : SU3Transfer.Space l) (t : ZMod l.val) :
      Fin.snoc (α := fun _ => ZMod l.val) x t + (Pi.single (Fin.last 3) 1 : Site l) =
        Fin.snoc (α := fun _ => ZMod l.val) x (t + 1) := by
    funext ν
    refine Fin.lastCases ?_ (fun j => ?_) ν
    · simp only [Pi.add_apply, Fin.snoc_last, Pi.single_eq_same]
    · simp only [Pi.add_apply, Fin.snoc_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]
  have hface_eq (x : SU3Transfer.Space l) (t : ZMod l.val) (i j : Fin 3) :
      plaqDefect W (Fin.snoc x t) i.castSucc j.castSucc = 1 - face (U t) x i j := by
    simp only [plaqDefect, plaquette, face, hsnoc_sp, hW_sp]
    congr 2; group
  have htemp_eq (x : SU3Transfer.Space l) (t : ZMod l.val) (i : Fin 3) :
      plaqDefect W (Fin.snoc x t) i.castSucc (Fin.last 3) =
        1 - normalizedTrace (U t (x, i) * h t (shift x i) * (U (t + 1) (x, i))⁻¹ * (h t x)⁻¹) := by
    simp only [plaqDefect, plaquette, hsnoc_sp, hsnoc_tm, hW_sp, hW_tm]
    congr 2; group
  rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type]
  -- Split `Site l ≃ ZMod l × Space l`
  let eSite : Site l ≃ ZMod l.val × SU3Transfer.Space l :=
    { toFun := fun s => (s (Fin.last 3), fun i => s i.castSucc)
      invFun := fun p => Fin.snoc p.2 p.1
      left_inv := fun s => by funext ν; fin_cases ν <;> rfl
      right_inv := fun ⟨t, x⟩ => by
        refine Prod.ext ?_ ?_
        · change Fin.snoc (α := fun _ => ZMod l.val) x t (Fin.last 3) = t
          exact Fin.snoc_last (α := fun _ => ZMod l.val) t x
        · funext j
          change Fin.snoc (α := fun _ => ZMod l.val) x t j.castSucc = x j
          exact Fin.snoc_castSucc (α := fun _ => ZMod l.val) t x j }
  rw [Fintype.sum_equiv eSite _ (fun p => ∑ d : Directions, plaqDefect W (Fin.snoc p.2 p.1) d.val.1 d.val.2)
    (fun s => by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hsn : Fin.snoc (fun i : Fin 3 => s i.castSucc) (s (Fin.last 3)) = s := by funext ν; fin_cases ν <;> rfl
      change plaqDefect W s d.val.1 d.val.2 = plaqDefect W (Fin.snoc (fun i : Fin 3 => s i.castSucc) (s (Fin.last 3))) d.val.1 d.val.2
      rw [hsn]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hdir_sum (x : SU3Transfer.Space l) :
      (∑ d : Directions, plaqDefect W (Fin.snoc x t) d.val.1 d.val.2) =
        ((1 - face (U t) x 0 1) + (1 - face (U t) x 0 2) + (1 - face (U t) x 1 2)) +
        ∑ i : Fin 3, (1 - normalizedTrace (U t (x, i) * h t (shift x i) * (U (t + 1) (x, i))⁻¹ * (h t x)⁻¹)) := by
    have huniv : (Finset.univ : Finset Directions) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩,
         ⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Subtype.mk.injEq, Prod.mk.injEq, Fin.reduceEq, and_false, and_true, or_self, not_false_eq_true,
      Fin.sum_univ_three]
    have h01 := hface_eq x t 0 1
    have h02 := hface_eq x t 0 2
    have h12 := hface_eq x t 1 2
    have h03 := htemp_eq x t 0
    have h13 := htemp_eq x t 1
    have h23 := htemp_eq x t 2
    have c0 : (0 : Fin 3).castSucc = (0 : Axis) := rfl
    have c1 : (1 : Fin 3).castSucc = (1 : Axis) := rfl
    have c2 : (2 : Fin 3).castSucc = (2 : Axis) := rfl
    have c3 : Fin.last 3 = (3 : Axis) := rfl
    rw [c0, c1] at h01; rw [c0, c2] at h02; rw [c1, c2] at h12
    rw [c0, c3] at h03; rw [c1, c3] at h13; rw [c2, c3] at h23
    rw [h01, h02, h12, h03, h13, h23]; ring
  simp_rw [hdir_sum, Finset.sum_add_distrib]
  unfold SU3Transfer.spatial SU3Transfer.temporal
  simp only [Finset.sum_add_distrib]

/-! ## 4. Full 4D Hypercubic Plaquette Chessboard Inequality & Large-Field Peierls Theorem -/

/-- Weighted product of per-site continuous plaquette functions for a fixed orientation `dir : Directions`. -/
def plaqProd {M : ℕ+} (dir : Directions) (g : Site (evenSide M) → C(ℝ, ℝ))
    (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  ∏ x : Site (evenSide M), g x (plaqDefect U x dir.val.1 dir.val.2)

lemma plaqProd_continuous {M : ℕ+} (dir : Directions) (g : Site (evenSide M) → C(ℝ, ℝ)) :
    Continuous (plaqProd dir g) :=
  continuous_finsetProd _ fun x _ => (g x).continuous.comp (plaqDefect_continuous x dir.val.1 dir.val.2)

private lemma kernel_cycle_int_pos_gen {S : Type*} [Nonempty S]
    [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (μS : Measure S) [IsProbabilityMeasure μS] (M : ℕ+) (K : C(S × S, ℝ))
    (hK_pos : ∀ x y : S, 0 < K (x, y)) :
    0 < ∫ U : ZMod (2 * M.val) → S,
      ∏ t : ZMod (2 * M.val), K (U t, U (t + 1))
      ∂Measure.pi fun _ : ZMod (2 * M.val) => μS := by
  have hk_pos (U : ZMod (2 * M.val) → S) :
      0 < ∏ t : ZMod (2 * M.val), K (U t, U (t + 1)) :=
    Finset.prod_pos fun t _ => hK_pos _ _
  have hk_cont : Continuous (fun U : ZMod (2 * M.val) → S =>
      ∏ t : ZMod (2 * M.val), K (U t, U (t + 1))) :=
    continuous_finsetProd _ fun t _ =>
      K.continuous.comp ((continuous_apply t).prodMk (continuous_apply (t + 1)))
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hk_cont.continuousOn
  have hle : (∏ t : ZMod (2 * M.val), K (U₀ t, U₀ (t + 1))) ≤
      ∫ U : ZMod (2 * M.val) → S,
        ∏ t : ZMod (2 * M.val), K (U t, U (t + 1))
        ∂Measure.pi fun _ : ZMod (2 * M.val) => μS := by
    calc _ = ∫ _U : ZMod (2 * M.val) → S,
              (∏ t : ZMod (2 * M.val), K (U₀ t, U₀ (t + 1)))
              ∂Measure.pi fun _ : ZMod (2 * M.val) => μS := by
            rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (integrable_const _) (cont_int hk_cont) fun U => hU₀ (Set.mem_univ U)
  exact lt_of_lt_of_le (hk_pos U₀) hle

private lemma kernel_cycle_int_pos (l M : ℕ+) (β : ℝ) :
    0 < ∫ U : ZMod (2 * M.val) → Slice l,
      ∏ t : ZMod (2 * M.val), kernel β su3Haar (U t) (U (t + 1))
      ∂Measure.pi fun _ : ZMod (2 * M.val) => sliceLaw l :=
  kernel_cycle_int_pos_gen (sliceLaw l) M
    ⟨fun p => kernel β su3Haar p.1 p.2, kernel_continuous_su3 l β⟩
    (fun x y => kernel_pos β x y)

set_option maxHeartbeats 1200000 in
/-- 1D Chessboard reduction along ANY axis `μ : Axis` for `wilsonInt M β (plaqProd dir g)`!
Automatically dispatches to Site-Hyperplane RP (`μ ∈ {dir.1, dir.2}`) or Bond-Midpoint RP (`μ ∉ {dir.1, dir.2}`)! -/
theorem su3_axis_plaquette_chessboard (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (dir : Directions) (μ : Axis)
    (g : Site (evenSide M) → C(ℝ, ℝ)) (_hg : ∀ x r, 0 ≤ g x r) :
    |wilsonInt M β (plaqProd dir g)| ^ (2 * M.val) ≤
      ∏ t : ZMod (evenSide M).val,
        wilsonInt M β (plaqProd dir (fun x => g (Function.update x μ t))) := by
  have hMpos : 0 < M.val := M.pos
  let l := evenSide M
  let Side3 := {ν : Axis // ν ≠ μ} → ZMod l.val
  let mkSite (t : ZMod l.val) (y : Side3) : Site l :=
    fun ν => if h : ν = μ then t else y ⟨ν, h⟩
  let siteEquiv : Site l ≃ ZMod l.val × Side3 :=
    { toFun := fun x => (x μ, fun ν => x ν.1)
      invFun := fun p => mkSite p.1 p.2
      left_inv := fun x => by funext ν; dsimp [mkSite]; split_ifs with h <;> simp [h]
      right_inv := fun ⟨t, y⟩ => Prod.ext (by simp [mkSite]) (funext fun ⟨ν, hν⟩ => by simp [mkSite, hν]) }
  by_cases hμ : dir.val.1 = μ ∨ dir.val.2 = μ
  · -- **CASE 1 (`μ ∈ {dir.1, dir.2}`): Site-Hyperplane Reflection Positivity!**
    let Slot := C(Side3 → ℝ, ℝ)
    let slabDefects (t : ZMod l.val) (U : Configuration su3GaugeGroup l) : Side3 → ℝ :=
      fun y => plaqDefect U (mkSite t y) dir.val.1 dir.val.2
    have hslab_cont (t : ZMod l.val) : Continuous (slabDefects t) :=
      continuous_pi fun y => plaqDefect_continuous _ _ _
    let Zμ (F : ZMod l.val → Slot) : ℝ :=
      wilsonInt M β (fun U => ∏ t : ZMod l.val, F t (slabDefects t U))
    have hshift : ∀ (F : ZMod l.val → Slot) (s : ZMod l.val),
        Zμ (fun t => F (t + s)) = Zμ F := by
      intro F s
      dsimp [Zμ, wilsonInt]
      have h1 : ∀ U, shiftConfigEquiv (l := l) μ s U = shiftConfig μ s U := fun _ => rfl
      rw [← (shiftConfig_measurePreserving (l := l) μ s).integral_comp']
      refine integral_congr_ae (.of_forall fun U => ?_)
      simp_rw [h1]
      rw [wilsonEnergy_shiftConfig]
      congr 1
      refine Fintype.prod_equiv (Equiv.addRight s) _ _ fun t => ?_
      congr 1; funext y
      dsimp only [slabDefects]
      rw [plaqDefect_shiftConfig]
      congr 1; funext ν
      by_cases hν : ν = μ
      · subst hν; simp only [Pi.add_apply, Pi.single_eq_same, mkSite, ↓reduceDIte]; rfl
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, mkSite, dif_neg hν]
    have hscale : ∀ (F : ZMod l.val → Slot) (c : ZMod l.val → ℝ),
        Zμ (fun t => c t • F t) = (∏ t : ZMod l.val, c t) * Zμ F := by
      intro F c
      dsimp [Zμ, wilsonInt]
      have hpt (U : Configuration su3GaugeGroup l) :
          (∏ t : ZMod l.val, (c t • F t) (slabDefects t U)) * Real.exp (-β * wilsonEnergy U) =
          (∏ t : ZMod l.val, c t) *
            ((∏ t : ZMod l.val, F t (slabDefects t U)) * Real.exp (-β * wilsonEnergy U)) := by
        change (∏ t : ZMod l.val, c t * F t (slabDefects t U)) * Real.exp (-β * wilsonEnergy U) = _
        rw [Finset.prod_mul_distrib]; ring
      rw [integral_congr_ae (.of_forall hpt), integral_const_mul]
    have hnonneg : ∀ a : Slot, 0 ≤ Zμ (fun _ => a) := by
      intro a
      let Φ : Configuration su3GaugeGroup l → ℝ :=
        fun U => ∏ t ∈ Finset.univ.filter (fun t : ZMod l.val => t.val < M.val), a (slabDefects t U)
      have cΦ : Continuous Φ := continuous_finsetProd _ fun t _ => a.continuous.comp (hslab_cont t)
      have hΦ_dep : ∀ U V, (∀ e, ¬ isRightEdge M μ e → U e = V e) → Φ U = Φ V := by
        intro U V hUV
        refine Finset.prod_congr rfl fun t ht => ?_
        have htlt : t.val < M.val := (Finset.mem_filter.mp ht).2
        congr 1; funext y
        dsimp [slabDefects]
        have hne_r (x : Site l) (ν : Axis) (h1 : ν = μ → (x μ).val < M.val)
            (h2 : ν ≠ μ → (x μ).val ≤ M.val) : U (x, ν) = V (x, ν) :=
          hUV (x, ν) (by unfold isRightEdge; push Not; exact ⟨h1, h2⟩)
        have hplaq_in (ν : Axis) (hν : ν ≠ μ) :
            plaqDefect U (mkSite t y) μ ν = plaqDefect V (mkSite t y) μ ν := by
          have hxm : (mkSite t y) μ = t := by simp [mkSite]
          have hx1 : ((mkSite t y + (Pi.single μ 1 : Site l)) μ).val = t.val + 1 := by
            simp only [Pi.add_apply, Pi.single_eq_same, hxm]
            exact even_add_one_val t htlt
          have hxν : ((mkSite t y + (Pi.single ν 1 : Site l)) μ).val = t.val := by
            simp only [Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero, hxm]
          unfold plaqDefect plaquette
          rw [hne_r (mkSite t y) μ (fun _ => by rw [hxm]; exact htlt) (fun h => (h rfl).elim),
            hne_r (mkSite t y + Pi.single μ 1) ν (fun h => (hν h).elim) (fun _ => by rw [hx1]; omega),
            hne_r (mkSite t y + Pi.single ν 1) μ (fun _ => by rw [hxν]; exact htlt) (fun h => (h rfl).elim),
            hne_r (mkSite t y) ν (fun h => (hν h).elim) (fun _ => by rw [hxm]; omega)]
        rcases hμ with h1 | h2
        · rw [h1]; exact hplaq_in dir.val.2 (by rw [← h1]; exact dir.prop.ne')
        · rw [h2, plaqDefect_swap, plaqDefect_swap (U := V)]
          exact hplaq_in dir.val.1 (by rw [← h2]; exact dir.prop.ne)
      have hrefl_def (t : ZMod l.val) (U : Configuration su3GaugeGroup l) :
          slabDefects t (reflectConfig μ U) = slabDefects (-t - 1) U := by
        funext y; dsimp [slabDefects]
        have heq_site : reflectSite μ (mkSite t y) - (Pi.single μ 1 : Site l) = mkSite (-t - 1) y := by
          funext ν
          by_cases hν : ν = μ
          · subst hν; simp only [Pi.sub_apply, reflectSite, Function.update_self, Pi.single_eq_same,
              mkSite, ↓reduceDIte]
          · simp only [Pi.sub_apply, reflectSite, Function.update_of_ne hν, Pi.single_eq_of_ne hν,
              sub_zero, mkSite, dif_neg hν]
        rcases hμ with h1 | h2
        · rw [h1, plaqDefect_reflectConfig_in_plane (by rw [← h1]; exact dir.prop.ne'), heq_site]
        · rw [h2, plaqDefect_swap, plaqDefect_swap (U := U),
            plaqDefect_reflectConfig_in_plane (by rw [← h2]; exact dir.prop.ne), heq_site]
      have hZ_eq : Zμ (fun _ => a) = wilsonInt M β (fun U => Φ U * Φ (reflectConfig μ U)) := by
        dsimp [Zμ, wilsonInt]
        refine integral_congr_ae (.of_forall fun U => ?_)
        dsimp only; congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : ZMod l.val => t.val < M.val)]
        congr 1
        dsimp [Φ]
        refine Finset.prod_bij (fun t _ => (-t - 1 : ZMod l.val)) (fun t ht => by
          rw [Finset.mem_filter] at ht ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [even_mirror_val]; have := t.val_lt; omega)
          (fun a _ b _ h => by have := congrArg (fun x : ZMod l.val => -x - 1) h; simpa using this)
          (fun t ht => ⟨-t - 1, by
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [even_mirror_val]; have := t.val_lt; omega, by ring⟩) ?_
        intro t _
        rw [hrefl_def, show -(-t - 1) - 1 = t by ring]
      rw [hZ_eq]
      have h1_pos : 0 < wilsonInt M β (fun _U => (1 : ℝ) * (1 : ℝ)) := by
        dsimp [wilsonInt]; simp only [one_mul]
        have hpos := su3_wilson_partition_lower_bound l hβ (ε := 1) (by norm_num)
        exact lt_of_lt_of_le (pow_pos (mul_pos (pow_pos (haarBallFloor_pos (by norm_num)) 4) (Real.exp_pos _)) _) hpos
      have hcs := site_hyperplane_rp_cs M μ β (Ψ := fun _ => (1 : ℝ)) cΦ continuous_const hΦ_dep (fun _ _ _ => rfl)
      have hsq : 0 ≤ wilsonInt M β (fun U => Φ U * (1 : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    have hrp : ∀ F : ZMod (2 * M.val) → Slot, Zμ F ^ 2 ≤ Zμ (reflectLeft F) * Zμ (reflectRight F) := by
      intro F
      let F' : ZMod l.val → Slot := F
      let Φ : Configuration su3GaugeGroup l → ℝ :=
        fun U => ∏ t ∈ Finset.univ.filter (fun t : ZMod l.val => t.val < M.val), F' t (slabDefects t U)
      let Ψ : Configuration su3GaugeGroup l → ℝ :=
        fun U => ∏ t ∈ Finset.univ.filter (fun t : ZMod l.val => t.val < M.val),
          F' (-t - 1) (slabDefects t U)
      have cΦ : Continuous Φ := continuous_finsetProd _ fun t _ => (F' t).continuous.comp (hslab_cont t)
      have cΨ : Continuous Ψ := continuous_finsetProd _ fun t _ => (F' _).continuous.comp (hslab_cont t)
      have hdep (G : ZMod l.val → Slot) :
          ∀ U V, (∀ e, ¬ isRightEdge M μ e → U e = V e) →
            (∏ t ∈ Finset.univ.filter (fun t : ZMod l.val => t.val < M.val), G t (slabDefects t U)) =
            (∏ t ∈ Finset.univ.filter (fun t : ZMod l.val => t.val < M.val), G t (slabDefects t V)) := by
        intro U V hUV
        refine Finset.prod_congr rfl fun t ht => ?_
        have htlt : t.val < M.val := (Finset.mem_filter.mp ht).2
        congr 1; funext y; dsimp [slabDefects]
        have hne_r (x : Site l) (ν : Axis) (h1 : ν = μ → (x μ).val < M.val)
            (h2 : ν ≠ μ → (x μ).val ≤ M.val) : U (x, ν) = V (x, ν) :=
          hUV (x, ν) (by unfold isRightEdge; push Not; exact ⟨h1, h2⟩)
        have hplaq_in (ν : Axis) (hν : ν ≠ μ) :
            plaqDefect U (mkSite t y) μ ν = plaqDefect V (mkSite t y) μ ν := by
          have hxm : (mkSite t y) μ = t := by simp [mkSite]
          have hx1 : ((mkSite t y + (Pi.single μ 1 : Site l)) μ).val = t.val + 1 := by
            simp only [Pi.add_apply, Pi.single_eq_same, hxm]
            exact even_add_one_val t htlt
          have hxν : ((mkSite t y + (Pi.single ν 1 : Site l)) μ).val = t.val := by
            simp only [Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero, hxm]
          unfold plaqDefect plaquette
          rw [hne_r (mkSite t y) μ (fun _ => by rw [hxm]; exact htlt) (fun h => (h rfl).elim),
            hne_r (mkSite t y + Pi.single μ 1) ν (fun h => (hν h).elim) (fun _ => by rw [hx1]; omega),
            hne_r (mkSite t y + Pi.single ν 1) μ (fun _ => by rw [hxν]; exact htlt) (fun h => (h rfl).elim),
            hne_r (mkSite t y) ν (fun h => (hν h).elim) (fun _ => by rw [hxm]; omega)]
        rcases hμ with h1 | h2
        · rw [h1]; exact hplaq_in dir.val.2 (by rw [← h1]; exact dir.prop.ne')
        · rw [h2, plaqDefect_swap, plaqDefect_swap (U := V)]
          exact hplaq_in dir.val.1 (by rw [← h2]; exact dir.prop.ne)
      have hrefl_def (t : ZMod l.val) (U : Configuration su3GaugeGroup l) :
          slabDefects t (reflectConfig μ U) = slabDefects (-t - 1) U := by
        funext y; dsimp [slabDefects]
        have heq_site : reflectSite μ (mkSite t y) - (Pi.single μ 1 : Site l) = mkSite (-t - 1) y := by
          funext ν
          by_cases hν : ν = μ
          · subst hν; simp only [Pi.sub_apply, reflectSite, Function.update_self, Pi.single_eq_same,
              mkSite, ↓reduceDIte]
          · simp only [Pi.sub_apply, reflectSite, Function.update_of_ne hν, Pi.single_eq_of_ne hν,
              sub_zero, mkSite, dif_neg hν]
        rcases hμ with h1 | h2
        · rw [h1, plaqDefect_reflectConfig_in_plane (by rw [← h1]; exact dir.prop.ne'), heq_site]
        · rw [h2, plaqDefect_swap, plaqDefect_swap (U := U),
            plaqDefect_reflectConfig_in_plane (by rw [← h2]; exact dir.prop.ne), heq_site]
      have hprod_split (G : ZMod l.val → Slot) (U : Configuration su3GaugeGroup l) :
          (∏ t : ZMod l.val, G t (slabDefects t U)) =
            (∏ t ∈ Finset.univ.filter (fun t : ZMod l.val => t.val < M.val), G t (slabDefects t U)) *
            (∏ t ∈ Finset.univ.filter (fun t : ZMod l.val => t.val < M.val),
              G (-t - 1) (slabDefects t (reflectConfig μ U))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : ZMod l.val => t.val < M.val)]
        congr 1
        refine Finset.prod_bij (fun t _ => (-t - 1 : ZMod l.val)) (fun t ht => by
          rw [Finset.mem_filter] at ht ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          rw [even_mirror_val]; have := t.val_lt; omega)
          (fun a _ b _ h => by have := congrArg (fun x : ZMod l.val => -x - 1) h; simpa using this)
          (fun t ht => ⟨-t - 1, by
            rw [Finset.mem_filter] at ht ⊢; refine ⟨Finset.mem_univ _, ?_⟩
            rw [even_mirror_val]; have := t.val_lt; omega, by ring⟩) ?_
        intro t _
        rw [hrefl_def, show -(-t - 1) - 1 = t by ring]
      have hF_eq : Zμ F = wilsonInt M β (fun U => Φ U * Ψ (reflectConfig μ U)) := by
        dsimp [Zμ, wilsonInt, Φ, Ψ, F']
        exact integral_congr_ae (.of_forall fun U => by dsimp only; rw [hprod_split F' U])
      have hFL_eq : Zμ (reflectLeft F) = wilsonInt M β (fun U => Φ U * Φ (reflectConfig μ U)) := by
        dsimp [Zμ, wilsonInt, Φ, F']
        refine integral_congr_ae (.of_forall fun U => ?_)
        dsimp only
        rw [hprod_split (reflectLeft F) U]
        congr 1; congr 1
        · refine Finset.prod_congr rfl fun t ht => ?_
          let t' : ZMod (2 * M.val) := t
          have hlt : t'.val < M.val := (Finset.mem_filter.mp ht).2
          change reflectLeft F t' _ = F t' _
          rw [reflectLeft, if_pos hlt]
        · refine Finset.prod_congr rfl fun t ht => ?_
          let t' : ZMod (2 * M.val) := t
          have hlt : t'.val < M.val := (Finset.mem_filter.mp ht).2
          have hge : ¬ (zmodMirror M t').val < M.val := by
            rw [zmodMirror_val]; omega
          change reflectLeft F (-t' - 1) _ = F t' _
          rw [show (-t' - 1 : ZMod (2 * M.val)) = zmodMirror M t' by unfold zmodMirror; ring,
            reflectLeft, if_neg hge, zmodMirror_involutive]
      have hFR_eq : Zμ (reflectRight F) = wilsonInt M β (fun U => Ψ U * Ψ (reflectConfig μ U)) := by
        dsimp [Zμ, wilsonInt, Ψ, F']
        refine integral_congr_ae (.of_forall fun U => ?_)
        dsimp only
        rw [hprod_split (reflectRight F) U]
        congr 1; congr 1
        · refine Finset.prod_congr rfl fun t ht => ?_
          let t' : ZMod (2 * M.val) := t
          have hlt : t'.val < M.val := (Finset.mem_filter.mp ht).2
          change reflectRight F t' _ = F (-t' - 1) _
          rw [reflectRight, if_pos hlt, show zmodMirror M t' = -t' - 1 by unfold zmodMirror; ring]
        · refine Finset.prod_congr rfl fun t ht => ?_
          let t' : ZMod (2 * M.val) := t
          have hlt : t'.val < M.val := (Finset.mem_filter.mp ht).2
          have hge : ¬ (zmodMirror M t').val < M.val := by
            rw [zmodMirror_val]; omega
          change reflectRight F (-t' - 1) _ = F (-t' - 1) _
          rw [show (-t' - 1 : ZMod (2 * M.val)) = zmodMirror M t' by unfold zmodMirror; ring,
            reflectRight, if_neg hge]
      rw [hF_eq, hFL_eq, hFR_eq]
      exact site_hyperplane_rp_cs M μ β cΦ cΨ (hdep F') (hdep (fun t => F' (-t - 1)))
    let Fg : ZMod l.val → Slot := fun t =>
      ⟨fun v => ∏ y : Side3, g (mkSite t y) (v y),
        continuous_finsetProd _ fun y _ => (g _).continuous.comp (continuous_apply y)⟩
    have hch := fils_chessboard_inequality Zμ hshift hscale hrp hnonneg Fg
    have hlhs : Zμ Fg = wilsonInt M β (plaqProd dir g) := by
      dsimp [Zμ, wilsonInt, plaqProd, slabDefects]
      refine integral_congr_ae (.of_forall fun U => congrArg (· * Real.exp (-β * wilsonEnergy U)) ?_)
      change (∏ t : ZMod l.val, ∏ y : Side3, g (mkSite t y) (plaqDefect U (mkSite t y) dir.val.1 dir.val.2)) = _
      rw [← Fintype.prod_prod_type', ← Fintype.prod_equiv siteEquiv _ _ fun x => ?_]
      have : mkSite (x μ) (fun ν => x ν.1) = x := siteEquiv.left_inv x
      simp [siteEquiv, this]
    have hrhs (t : ZMod l.val) :
        Zμ (fun _ => Fg t) = wilsonInt M β (plaqProd dir (fun x => g (Function.update x μ t))) := by
      dsimp [Zμ, wilsonInt, plaqProd, slabDefects]
      refine integral_congr_ae (.of_forall fun U => congrArg (· * Real.exp (-β * wilsonEnergy U)) ?_)
      change (∏ t₁ : ZMod l.val, ∏ y : Side3, g (mkSite t y) (plaqDefect U (mkSite t₁ y) dir.val.1 dir.val.2)) = _
      rw [← Fintype.prod_prod_type', ← Fintype.prod_equiv siteEquiv _ _ fun x => ?_]
      have h1 : mkSite (x μ) (fun ν => x ν.1) = x := siteEquiv.left_inv x
      have h2 : mkSite t (fun ν => x ν.1) = Function.update x μ t := by
        funext ν; by_cases hν : ν = μ <;> simp [mkSite, hν]
      dsimp only [siteEquiv, Equiv.coe_fn_mk]
      rw [h1, h2]
      rfl
    rw [hlhs] at hch
    exact hch.trans_eq (Finset.prod_congr rfl fun t _ => hrhs t)
  · -- **CASE 2 (`μ ∉ {dir.1, dir.2}`): Bond-Midpoint Reflection Positivity via `permConfig` + `bond_midpoint_rp_cs`!**
    push Not at hμ
    let σ : Equiv.Perm Axis := Equiv.swap μ (Fin.last 3)
    have hσμ : σ μ = Fin.last 3 := Equiv.swap_apply_left _ _
    have hσ_inv : σ.symm = σ := Equiv.symm_swap _ _
    have hσ1_ne : σ dir.val.1 ≠ Fin.last 3 := fun hc => hμ.1 (σ.injective (hc.trans hσμ.symm))
    have hσ2_ne : σ dir.val.2 ≠ Fin.last 3 := fun hc => hμ.2 (σ.injective (hc.trans hσμ.symm))
    let i1 : Fin 3 := ⟨(σ dir.val.1).val, by have hlt := (σ dir.val.1).isLt; have hne : (σ dir.val.1).val ≠ 3 := fun hv => hσ1_ne (Fin.ext hv); omega⟩
    let i2 : Fin 3 := ⟨(σ dir.val.2).val, by have hlt := (σ dir.val.2).isLt; have hne : (σ dir.val.2).val ≠ 3 := fun hv => hσ2_ne (Fin.ext hv); omega⟩
    have hi1 : i1.castSucc = σ dir.val.1 := by apply Fin.ext; rfl
    have hi2 : i2.castSucc = σ dir.val.2 := by apply Fin.ext; rfl
    let Zslice (F : ZMod l.val → V (Slice l)) : ℝ :=
      ∫ U : ZMod l.val → Slice l,
        (∏ t : ZMod l.val, F t (U t)) *
          (∏ t : ZMod l.val, kernel β su3Haar (U t) (U (t + 1)))
        ∂Measure.pi fun _ : ZMod l.val => sliceLaw l
    have hshift : ∀ (F : ZMod l.val → V (Slice l)) (s : ZMod l.val),
        Zslice (fun t => F (t + s)) = Zslice F := by
      intro F s
      dsimp [Zslice]
      let p := (MeasurableEquiv.piCongrLeft (fun _ : ZMod l.val => Slice l) (Equiv.addRight s)).symm
      have hmp := (measurePreserving_piCongrLeft (fun _ : ZMod l.val => sliceLaw l) (Equiv.addRight s)).symm
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun U => ?_)
      have hp (t : ZMod l.val) : p U t = U (t + s) := rfl
      change (∏ t, F (t + s) (p U t)) * (∏ t, kernel β su3Haar (p U t) (p U (t + 1))) = _
      simp_rw [hp]
      refine congrArg₂ (· * ·)
        (Fintype.prod_equiv (Equiv.addRight s) _ _ fun _ => rfl)
        (Fintype.prod_equiv (Equiv.addRight s) _ _ fun t => by simp [add_right_comm])
    have hscale : ∀ (F : ZMod l.val → V (Slice l)) (c : ZMod l.val → ℝ),
        Zslice (fun t => c t • F t) = (∏ t : ZMod l.val, c t) * Zslice F := by
      intro F c
      dsimp [Zslice]
      have hpt (U : ZMod l.val → Slice l) :
          (∏ t : ZMod l.val, c t * F t (U t)) * (∏ t, kernel β su3Haar (U t) (U (t + 1))) =
          (∏ t : ZMod l.val, c t) * ((∏ t, F t (U t)) * (∏ t, kernel β su3Haar (U t) (U (t + 1)))) := by
        simp only [Finset.prod_mul_distrib]; ring
      rw [integral_congr_ae (.of_forall hpt), integral_const_mul]
    have hrp : ∀ F : ZMod (2 * M.val) → V (Slice l),
        Zslice F ^ 2 ≤ Zslice (reflectLeft F) * Zslice (reflectRight F) :=
      bond_midpoint_rp_cs l M hβ
    have hnonneg : ∀ a : V (Slice l), 0 ≤ Zslice (fun _ => a) := by
      intro a
      have h1_pos : 0 < Zslice (fun _ => 1) := by
        dsimp [Zslice]; simp only [Finset.prod_const_one, one_mul]
        exact kernel_cycle_int_pos l M β
      let Fh : ZMod (2 * M.val) → V (Slice l) := fun t => if t.val < M.val then a else 1
      have hcs := hrp Fh
      have hL : reflectLeft Fh = fun _ => a := by
        funext t; unfold reflectLeft Fh
        by_cases ht : t.val < M.val
        · rw [if_pos ht, if_pos ht]
        · have hmir : (zmodMirror M t).val < M.val := by rw [zmodMirror_val]; have := t.val_lt; omega
          rw [if_neg ht, if_pos hmir]
      have hR : reflectRight Fh = fun _ => 1 := by
        funext t; unfold reflectRight Fh
        by_cases ht : t.val < M.val
        · have hmir : ¬ (zmodMirror M t).val < M.val := by rw [zmodMirror_val]; omega
          rw [if_pos ht, if_neg hmir]
        · rw [if_neg ht, if_neg ht]
      rw [hL, hR] at hcs
      nlinarith [sq_nonneg (Zslice Fh)]
    let sliceObs (h : Site l → C(ℝ, ℝ)) (t : ZMod l.val) : V (Slice l) :=
      ⟨fun S => ∏ x : SU3Transfer.Space l, h (permSite σ (Fin.snoc x t)) (1 - face S x i1 i2),
        continuous_finsetProd _ fun x _ => (h _).continuous.comp (continuous_const.sub (face_continuous x i1 i2))⟩
    have hbridge (h : Site l → C(ℝ, ℝ)) :
        wilsonInt M β (plaqProd dir h) = Zslice (sliceObs h) := by
      dsimp [wilsonInt]
      have hperm_eq_fn : ∀ U, permConfigEquiv (l := l) σ U = permConfig σ U := fun _ => rfl
      rw [← (permConfig_measurePreserving (l := l) σ).integral_comp']
      have hperm_eq (U : Configuration su3GaugeGroup l) :
          plaqProd dir h (permConfigEquiv (l := l) σ U) * Real.exp (-β * wilsonEnergy (permConfigEquiv (l := l) σ U)) =
          (∏ y : Site l, h (permSite σ y) (plaqDefect U y (σ dir.val.1) (σ dir.val.2))) *
            Real.exp (-β * wilsonEnergy U) := by
        rw [hperm_eq_fn, wilsonEnergy_permConfig]
        congr 1; unfold plaqProd
        let eS : Site l ≃ Site l :=
          { toFun := permSite σ
            invFun := permSite σ
            left_inv := fun x => funext fun ν => by simp [permSite, σ]
            right_inv := fun x => funext fun ν => by simp [permSite, σ] }
        refine Fintype.prod_equiv eS _ _ fun x => ?_
        rw [plaqDefect_permConfig]
        have : permSite σ (permSite σ x) = x := eS.left_inv x
        dsimp [eS]; rw [this]
      simp_rw [hperm_eq]
      rw [← (configToSlicesEquiv_measurePreserving l).symm.integral_comp']
      have hint_UH : Integrable (fun p : (ZMod l.val → Slice l) × (ZMod l.val → Vertical l) =>
          (∏ y : Site l, h (permSite σ y) (plaqDefect ((configToSlicesEquiv l).symm p) y (σ dir.val.1) (σ dir.val.2))) *
            Real.exp (-β * wilsonEnergy ((configToSlicesEquiv l).symm p)))
          ((Measure.pi fun _ : ZMod l.val => sliceLaw l).prod
            (Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : SU3Transfer.Space l => su3Haar)) := by
        have hint_U : Integrable (fun U : Configuration su3GaugeGroup l =>
            (∏ y : Site l, h (permSite σ y) (plaqDefect U y (σ dir.val.1) (σ dir.val.2))) *
              Real.exp (-β * wilsonEnergy U)) (wilsonPrior l) :=
          cont_int ((continuous_finsetProd _ fun y _ =>
            (h _).continuous.comp (plaqDefect_continuous y _ _)).mul
              (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous l))))
        exact ((configToSlicesEquiv_measurePreserving l).symm.integrable_comp_emb
          (configToSlicesEquiv l).symm.measurableEmbedding).mpr hint_U
      rw [integral_prod _ hint_UH]
      dsimp [Zslice]
      refine integral_congr_ae (.of_forall fun U => ?_)
      have hobs_indep (vh : ZMod l.val → Vertical l) :
          (∏ y : Site l, h (permSite σ y) (plaqDefect ((configToSlicesEquiv l).symm (U, vh)) y (σ dir.val.1) (σ dir.val.2))) =
            ∏ t : ZMod l.val, sliceObs h t (U t) := by
        let eSite : Site l ≃ ZMod l.val × SU3Transfer.Space l :=
          { toFun := fun s => (s (Fin.last 3), fun i => s i.castSucc)
            invFun := fun p => Fin.snoc p.2 p.1
            left_inv := fun s => by funext ν; fin_cases ν <;> rfl
            right_inv := fun ⟨t, x⟩ => by
              refine Prod.ext ?_ ?_
              · change Fin.snoc (α := fun _ => ZMod l.val) x t (Fin.last 3) = t
                exact Fin.snoc_last (α := fun _ => ZMod l.val) t x
              · funext j
                change Fin.snoc (α := fun _ => ZMod l.val) x t j.castSucc = x j
                exact Fin.snoc_castSucc (α := fun _ => ZMod l.val) t x j }
        rw [Fintype.prod_equiv eSite _ (fun p => h (permSite σ (Fin.snoc p.2 p.1))
            (plaqDefect ((configToSlicesEquiv l).symm (U, vh)) (Fin.snoc p.2 p.1) (σ dir.val.1) (σ dir.val.2)))
          (fun s => by
            have hsn : Fin.snoc (fun i : Fin 3 => s i.castSucc) (s (Fin.last 3)) = s := by funext ν; fin_cases ν <;> rfl
            change h (permSite σ s) (plaqDefect ((configToSlicesEquiv l).symm (U, vh)) s (σ dir.val.1) (σ dir.val.2)) =
              h (permSite σ (Fin.snoc (fun i : Fin 3 => s i.castSucc) (s (Fin.last 3))))
                (plaqDefect ((configToSlicesEquiv l).symm (U, vh))
                  (Fin.snoc (fun i : Fin 3 => s i.castSucc) (s (Fin.last 3))) (σ dir.val.1) (σ dir.val.2))
            rw [hsn]),
          Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun t _ => ?_
        dsimp [sliceObs]
        refine Finset.prod_congr rfl fun x _ => ?_
        congr 1
        rw [← hi1, ← hi2]
        have hsnoc_sp (i : Fin 3) :
            Fin.snoc (α := fun _ => ZMod l.val) x t + (Pi.single i.castSucc 1 : Site l) =
              Fin.snoc (α := fun _ => ZMod l.val) (SU3Transfer.shift x i) t := by
          funext ν
          refine Fin.lastCases ?_ (fun j => ?_) ν
          · simp only [Pi.add_apply, Fin.snoc_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, add_zero]
          · simp only [Pi.add_apply, Fin.snoc_castSucc, SU3Transfer.shift]
            by_cases hji : j = i
            · subst hji; simp [Pi.single_eq_same]
            · have hne : j.castSucc ≠ i.castSucc := fun hc => hji (Fin.castSucc_injective _ hc)
              simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
        have hW_sp (x' : SU3Transfer.Space l) (i : Fin 3) :
            (configToSlicesEquiv l).symm (U, vh) (Fin.snoc x' t, i.castSucc) = U t (x', i) := by
          have hne : (i.castSucc : Axis) ≠ Fin.last 3 := Fin.castSucc_ne_last i
          change (if h' : (i.castSucc : Axis) = Fin.last 3 then _ else _) = U t (x', i)
          rw [dif_neg hne]
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc, Fin.eta]
        simp only [plaqDefect, plaquette, face, hsnoc_sp, hW_sp]
        congr 2; group
      simp_rw [hobs_indep, wilsonEnergy_eq_slice_action]
      have hwt (vh : ZMod l.val → Vertical l) :
          Real.exp (-β * ∑ t : ZMod l.val, (SU3Transfer.spatial (U t) + SU3Transfer.temporal (U t) (U (t + 1)) (vh t))) =
            ∏ t : ZMod l.val, bond β (U t) (U (t + 1)) (vh t) := by
        unfold bond
        rw [← Real.exp_sum, ← Finset.mul_sum]
        congr 2
        have hs : ∑ t : ZMod l.val, SU3Transfer.spatial (U (t + 1)) = ∑ t : ZMod l.val, SU3Transfer.spatial (U t) :=
          Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hs]
        ring
      simp_rw [hwt, integral_const_mul]
      rw [integral_fintype_prod_eq_prod]
      rfl
    have hch := fils_chessboard_inequality Zslice hshift hscale hrp hnonneg (sliceObs g)
    rw [← hbridge g] at hch
    refine hch.trans_eq (Finset.prod_congr rfl fun t _ => ?_)
    rw [hbridge (fun x => g (Function.update x μ t))]
    congr 1; funext s; ext S; dsimp [sliceObs]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hupd : Function.update (permSite σ (Fin.snoc (α := fun _ => ZMod l.val) x s)) μ t =
        permSite σ (Fin.snoc (α := fun _ => ZMod l.val) x t) := by
      funext ν
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self, permSite, hσ_inv, hσμ, Fin.snoc_last]
      · have hσν : σ ν ≠ Fin.last 3 := fun hc => hν (σ.injective (hc.trans hσμ.symm))
        simp only [Function.update_of_ne hν, permSite, hσ_inv]
        have hlt : (σ ν).val < 3 := by have hlt' := (σ ν).isLt; have hne : (σ ν).val ≠ 3 := fun hv => hσν (Fin.ext hv); omega
        have hcast : (⟨(σ ν).val, hlt⟩ : Fin 3).castSucc = σ ν := Fin.ext rfl
        rw [← hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact congrArg (fun p => g p (1 - face S x i1 i2)) hupd.symm

/-- **Theorem 4A (Full 4D Hypercubic Osterwalder–Seiler Chessboard Inequality on `PublicWilson`):**
Iterating `su3_axis_plaquette_chessboard` along all 4 axes `0, 1, 2, 3`, for EVERY even lattice
size `2M` (`M ≥ 1`), EVERY `β ≥ 0`, EVERY orientation `dir : Directions`, and EVERY family of
nonnegative continuous per-site plaquette functions `g : Site (2M) → C(ℝ, ℝ)`:
  `(wilsonInt M β (plaqProd dir g)) ^ ((2M)⁴) ≤ ∏ x : Site (2M), wilsonInt M β (plaqProd dir (fun _ => g x))`. -/
theorem su3_4d_plaquette_chessboard (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (dir : Directions) (g : Site (evenSide M) → C(ℝ, ℝ)) (hg : ∀ x r, 0 ≤ g x r) :
    wilsonInt M β (plaqProd dir g) ^ Fintype.card (Site (evenSide M)) ≤
      ∏ x : Site (evenSide M), wilsonInt M β (plaqProd dir (fun _ => g x)) := by
  let l := evenSide M
  have hMpos := M.prop
  have hW_nn (h : Site l → C(ℝ, ℝ)) (hh : ∀ x r, 0 ≤ h x r) :
      0 ≤ wilsonInt M β (plaqProd dir h) :=
    integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun x _ => hh x _) (Real.exp_pos _).le
  -- Step 1: Axis 0
  have h0 := su3_axis_plaquette_chessboard M hβ dir 0 g hg
  rw [abs_of_nonneg (hW_nn g hg)] at h0
  -- Step 2: Axis 1
  have h1 (t₀ : ZMod l.val) :=
    su3_axis_plaquette_chessboard M hβ dir 1 (fun x => g (Function.update x 0 t₀)) (fun x r => hg _ r)
  -- Step 3: Axis 2
  have h2 (t₀ t₁ : ZMod l.val) :=
    su3_axis_plaquette_chessboard M hβ dir 2
      (fun x => g (Function.update (Function.update x 0 t₀) 1 t₁)) (fun x r => hg _ r)
  -- Step 4: Axis 3
  have h3 (t₀ t₁ t₂ : ZMod l.val) :=
    su3_axis_plaquette_chessboard M hβ dir 3
      (fun x => g (Function.update (Function.update (Function.update x 0 t₀) 1 t₁) 2 t₂))
      (fun x r => hg _ r)
  have hcard : Fintype.card (Site l) = (((2 * M.val) * (2 * M.val)) * (2 * M.val)) * (2 * M.val) := by
    change Fintype.card (Axis → ZMod (2 * M.val)) = _
    rw [Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 by decide]
    ring
  have hpow_eq : wilsonInt M β (plaqProd dir g) ^ Fintype.card (Site l) =
      (((wilsonInt M β (plaqProd dir g) ^ (2 * M.val)) ^ (2 * M.val)) ^ (2 * M.val)) ^ (2 * M.val) := by
    rw [hcard]; simp only [← pow_mul]
  rw [hpow_eq]
  have hnn0 : 0 ≤ wilsonInt M β (plaqProd dir g) ^ (2 * M.val) := pow_nonneg (hW_nn g hg) _
  have hnn1 : 0 ≤ ∏ t₀ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x => g (Function.update x 0 t₀))) ^ (2 * M.val) :=
    Finset.prod_nonneg fun _ _ => pow_nonneg (hW_nn _ fun _ _ => hg _ _) _
  have hnn2 : 0 ≤ ∏ t₀ : ZMod l.val, ∏ t₁ : ZMod l.val,
      wilsonInt M β (plaqProd dir (fun x => g (Function.update (Function.update x 0 t₀) 1 t₁))) ^ (2 * M.val) :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (hW_nn _ fun _ _ => hg _ _) _
  calc (((wilsonInt M β (plaqProd dir g) ^ (2 * M.val)) ^ (2 * M.val)) ^ (2 * M.val)) ^ (2 * M.val)
      ≤ (((∏ t₀ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x => g (Function.update x 0 t₀)))) ^ (2 * M.val)) ^ (2 * M.val)) ^ (2 * M.val) :=
        pow_le_pow_left₀ (pow_nonneg (pow_nonneg hnn0 _) _)
          (pow_le_pow_left₀ (pow_nonneg hnn0 _) (pow_le_pow_left₀ hnn0 h0 _) _) _
    _ = ((∏ t₀ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x => g (Function.update x 0 t₀))) ^ (2 * M.val)) ^ (2 * M.val)) ^ (2 * M.val) := by
        rw [← Finset.prod_pow]
    _ ≤ ((∏ t₀ : ZMod l.val, ∏ t₁ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x => g (Function.update (Function.update x 0 t₀) 1 t₁)))) ^ (2 * M.val)) ^ (2 * M.val) := by
        refine pow_le_pow_left₀ (pow_nonneg hnn1 _) (pow_le_pow_left₀ hnn1 (Finset.prod_le_prod
          (fun _ _ => pow_nonneg (hW_nn _ fun _ _ => hg _ _) _) fun t₀ _ => ?_) _) _
        have h1' := h1 t₀; rw [abs_of_nonneg (hW_nn _ fun _ _ => hg _ _)] at h1'
        refine h1'.trans_eq (Finset.prod_congr rfl fun t₁ _ => congrArg (wilsonInt M β) (funext fun U => ?_))
        unfold plaqProd; refine Finset.prod_congr rfl fun x _ => ?_
        dsimp only
        rw [Function.update_comm (by decide : (1 : Axis) ≠ 0)]
    _ = (∏ t₀ : ZMod l.val, ∏ t₁ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x => g (Function.update (Function.update x 0 t₀) 1 t₁))) ^ (2 * M.val)) ^ (2 * M.val) := by
        congr 1; rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun _ _ => (Finset.prod_pow _ _ _).symm
    _ ≤ (∏ t₀ : ZMod l.val, ∏ t₁ : ZMod l.val, ∏ t₂ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x => g (Function.update (Function.update (Function.update x 0 t₀) 1 t₁) 2 t₂)))) ^ (2 * M.val) := by
        refine pow_le_pow_left₀ hnn2 (Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ =>
          pow_nonneg (hW_nn _ fun _ _ => hg _ _) _) fun t₀ _ => Finset.prod_le_prod
          (fun _ _ => pow_nonneg (hW_nn _ fun _ _ => hg _ _) _) fun t₁ _ => ?_) _
        have h2' := h2 t₀ t₁; rw [abs_of_nonneg (hW_nn _ fun _ _ => hg _ _)] at h2'
        refine h2'.trans_eq (Finset.prod_congr rfl fun t₂ _ => congrArg (wilsonInt M β) (funext fun U => ?_))
        unfold plaqProd; refine Finset.prod_congr rfl fun x _ => ?_
        dsimp only
        rw [Function.update_comm (by decide : (2 : Axis) ≠ 0), Function.update_comm (by decide : (2 : Axis) ≠ 1)]
    _ = ∏ t₀ : ZMod l.val, ∏ t₁ : ZMod l.val, ∏ t₂ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x => g (Function.update (Function.update (Function.update x 0 t₀) 1 t₁) 2 t₂))) ^ (2 * M.val) := by
        rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun _ _ => ?_
        rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun _ _ => (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ t₀ : ZMod l.val, ∏ t₁ : ZMod l.val, ∏ t₂ : ZMod l.val, ∏ t₃ : ZMod l.val, wilsonInt M β (plaqProd dir (fun x =>
          g (Function.update (Function.update (Function.update (Function.update x 0 t₀) 1 t₁) 2 t₂) 3 t₃))) := by
        refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          pow_nonneg (hW_nn _ fun _ _ => hg _ _) _) fun t₀ _ =>
        Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ =>
          pow_nonneg (hW_nn _ fun _ _ => hg _ _) _) fun t₁ _ =>
        Finset.prod_le_prod (fun _ _ => pow_nonneg (hW_nn _ fun _ _ => hg _ _) _) fun t₂ _ => ?_
        have h3' := h3 t₀ t₁ t₂; rw [abs_of_nonneg (hW_nn _ fun _ _ => hg _ _)] at h3'
        refine h3'.trans_eq (Finset.prod_congr rfl fun t₃ _ => congrArg (wilsonInt M β) (funext fun U => ?_))
        unfold plaqProd; refine Finset.prod_congr rfl fun x _ => ?_
        dsimp only
        rw [Function.update_comm (by decide : (3 : Axis) ≠ 0),
          Function.update_comm (by decide : (3 : Axis) ≠ 1),
          Function.update_comm (by decide : (3 : Axis) ≠ 2)]
    _ = ∏ x : Site l, wilsonInt M β (plaqProd dir (fun _ => g x)) := by
        let e4 : (((ZMod l.val × ZMod l.val) × ZMod l.val) × ZMod l.val) ≃ Site l :=
          { toFun := fun q ν => match ν with
              | ⟨0, _⟩ => q.1.1.1
              | ⟨1, _⟩ => q.1.1.2
              | ⟨2, _⟩ => q.1.2
              | ⟨3, _⟩ => q.2
            invFun := fun x => (((x 0, x 1), x 2), x 3)
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
            right_inv := fun x => by funext ν; fin_cases ν <;> rfl }
        rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
        refine Fintype.prod_equiv e4 _ _ fun ⟨⟨⟨t₀, t₁⟩, t₂⟩, t₃⟩ => ?_
        congr 1; funext U; unfold plaqProd
        refine Finset.prod_congr rfl fun x _ => ?_
        have hx : Function.update (Function.update (Function.update (Function.update x 0 t₀) 1 t₁) 2 t₂) 3 t₃ =
            e4 (((t₀, t₁), t₂), t₃) := by
          funext ν; fin_cases ν <;> simp [e4]
        exact congrArg (fun p => g p (plaqDefect U x dir.val.1 dir.val.2)) hx

/-- Explicit Peierls per-plaquette suppression factor `C(ε, β, δ) = haarBallFloor ε ^ (-4) * exp(-β * (δ - 16 ε²))`. -/
def peierlsFactor (ε β δ : ℝ) : ℝ :=
  haarBallFloor ε ^ (-4 : ℤ) * Real.exp (-β * (δ - 16 * ε ^ 2))

theorem peierlsFactor_pos {ε : ℝ} (hε : 0 < ε) (β δ : ℝ) : 0 < peierlsFactor ε β δ := by
  unfold peierlsFactor
  have h1 : 0 < haarBallFloor ε := haarBallFloor_pos hε
  rw [zpow_neg]
  positivity

/-- **THEOREM 4B (VOLUME-UNIFORM 4D `SU(3)` LARGE-FIELD PEIERLS EXPONENTIAL SUPPRESSION — SINGLE ORIENTATION):**
Directly on `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β su3Haar` for EVERY even box `2M` (`M ≥ 1`),
EVERY coupling `β > 0`, EVERY large-field threshold `δ > 0`, EVERY Haar ball radius `ε > 0`,
EVERY plaquette plane `dir : Directions`, and EVERY subset `S : Finset (Site (evenSide M))`:
  `(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar {U | ∀ x ∈ S, plaqDefect U x dir.1 dir.2 ≥ δ}).toReal
     ≤ (peierlsFactor ε β δ) ^ S.card`
— **100% independent of the lattice size `2M`!!** -/
theorem su3_4d_large_field_peierls (M : ℕ+) {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (dir : Directions) (S : Finset (Site (evenSide M))) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ x ∈ S, δ ≤ plaqDefect U x dir.val.1 dir.val.2}).toReal ≤
      (peierlsFactor ε β δ) ^ S.card := by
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
  have hZ_lo : (haarBallFloor ε ^ 4 * Real.exp (-16 * β * ε ^ 2)) ^ Fintype.card (Site l) ≤ Z :=
    su3_wilson_partition_lower_bound l hβ.le hε
  have hZ_pos : 0 < Z :=
    lt_of_lt_of_le (pow_pos (mul_pos (pow_pos (haarBallFloor_pos hε) 4) (Real.exp_pos _)) _) hZ_lo
  -- Prove the bound for every `δ' ∈ (0, δ)` using continuous `ramp δ' δ`, then send `δ' ↑ δ`!
  have hbound_lt : ∀ δ' : ℝ, 0 < δ' → δ' < δ →
      (wilsonLaw su3GaugeGroup l β su3Haar E).toReal ≤ (peierlsFactor ε β δ') ^ S.card := by
    intro δ' hδ'0 hδ'lt
    let g : Site l → C(ℝ, ℝ) := fun x =>
      if x ∈ S then ⟨ramp δ' δ, ramp_continuous δ' δ⟩ else ContinuousMap.const ℝ 1
    have hg_nn (x : Site l) (r : ℝ) : 0 ≤ g x r := by
      dsimp [g]; split_ifs
      · exact ramp_nonneg δ' δ r
      · norm_num
    -- Step 1: `ℙ(E) ≤ wilsonInt M β (plaqProd dir g) / Z`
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
          (cont_int (plaqProd_continuous dir g)) fun U => ?_
        by_cases hU : U ∈ E
        · rw [Set.indicator_of_mem hU]
          have hprod1 : plaqProd dir g U = 1 := by
            unfold plaqProd
            refine Finset.prod_eq_one fun x _ => ?_
            dsimp [g]; split_ifs with hx
            · exact ramp_eq_one_of_ge hδ'lt (hU x hx)
            · rfl
          rw [hprod1]; rfl
        · rw [Set.indicator_of_notMem hU]
          exact Finset.prod_nonneg fun x _ => hg_nn x _
      have h3 : (∫ U, plaqProd dir g U ∂wilsonLaw su3GaugeGroup l β su3Haar) =
          wilsonInt M β (plaqProd dir g) / Z := by
        unfold wilsonLaw wilsonInt; dsimp only
        have hm : Measurable (fun U : Configuration su3GaugeGroup l =>
            ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)) :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul (su3_wilsonEnergy_continuous l).measurable)).div_const _).ennreal_ofReal
        change (∫ U, plaqProd dir g U ∂(wilsonPrior l).withDensity
            (fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z))) = _
        rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le), smul_eq_mul,
          div_mul_eq_mul_div, integral_div]
        congr 1; refine integral_congr_ae (.of_forall fun U => mul_comm _ _)
      exact h2.trans_eq h3
    -- Step 2: Upper bound on the all-defect integral `wilsonInt M β (plaqProd dir (const ramp))`
    have hall_le : wilsonInt M β (plaqProd dir (fun _ => ⟨ramp δ' δ, ramp_continuous δ' δ⟩)) ≤
        Real.exp (-β * δ') ^ Fintype.card (Site l) := by
      dsimp [wilsonInt]
      have hpt (U : Configuration su3GaugeGroup l) :
          plaqProd dir (fun _ => ⟨ramp δ' δ, ramp_continuous δ' δ⟩) U * Real.exp (-β * wilsonEnergy U) ≤
            Real.exp (-β * δ') ^ Fintype.card (Site l) := by
        by_cases hall : ∀ x : Site l, δ' ≤ plaqDefect U x dir.val.1 dir.val.2
        · have hprod_le : plaqProd dir (fun _ => ⟨ramp δ' δ, ramp_continuous δ' δ⟩) U ≤ 1 :=
            Finset.prod_le_one (fun x _ => ramp_nonneg δ' δ _) (fun x _ => ramp_le_one δ' δ _)
          have hen_ge : (Fintype.card (Site l) : ℝ) * δ' ≤ wilsonEnergy U := by
            rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type]
            calc (Fintype.card (Site l) : ℝ) * δ'
                = ∑ _x : Site l, δ' := by simp [Finset.sum_const]
              _ ≤ ∑ x : Site l, plaqDefect U x dir.val.1 dir.val.2 :=
                    Finset.sum_le_sum fun x _ => hall x
              _ ≤ ∑ x : Site l, ∑ d : Directions, plaqDefect U x d.val.1 d.val.2 :=
                    Finset.sum_le_sum fun x _ => Finset.single_le_sum (fun d _ => plaqDefect_nonneg U x d.val.1 d.val.2)
                      (Finset.mem_univ dir)
          have hexp_le : Real.exp (-β * wilsonEnergy U) ≤ Real.exp (-β * δ') ^ Fintype.card (Site l) := by
            rw [← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (by nlinarith)
          exact (mul_le_of_le_one_left (Real.exp_pos _).le hprod_le).trans hexp_le
        · push Not at hall
          obtain ⟨x₀, hx₀⟩ := hall
          have h0 : plaqProd dir (fun _ => ⟨ramp δ' δ, ramp_continuous δ' δ⟩) U = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ x₀) (ramp_eq_zero_of_le hδ'lt hx₀.le)
          rw [h0, zero_mul]
          exact pow_nonneg (Real.exp_pos _).le _
      calc ∫ U, plaqProd dir (fun _ => ⟨ramp δ' δ, ramp_continuous δ' δ⟩) U * Real.exp (-β * wilsonEnergy U)
              ∂wilsonPrior l
          ≤ ∫ _U, Real.exp (-β * δ') ^ Fintype.card (Site l) ∂wilsonPrior l :=
            integral_mono (cont_int ((plaqProd_continuous _ _).mul
              (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous l)))))
              (integrable_const _) hpt
        _ = Real.exp (-β * δ') ^ Fintype.card (Site l) := by rw [integral_const, probReal_univ, one_smul]
    -- Step 3: Apply the 4D Chessboard Inequality and cancel `|Site l|`!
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
              have hgx : g x = ⟨ramp δ' δ, ramp_continuous δ' δ⟩ := by simp [g, hx]
              rw [hgx]; exact hall_le
          _ = (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by rw [Finset.prod_const]
      have h2 : (∏ x ∈ Finset.univ \ S, wilsonInt M β (plaqProd dir (fun _ => g x))) =
          Z ^ (Fintype.card (Site l) - S.card) := by
        have hterm (x : Site l) (hx : x ∈ Finset.univ \ S) :
            wilsonInt M β (plaqProd dir (fun _ => g x)) = Z := by
          have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
          have hgx : g x = ContinuousMap.const ℝ 1 := by simp [g, hnot]
          dsimp [wilsonInt, plaqProd, Z]
          simp only [hgx, ContinuousMap.const_apply, Finset.prod_const_one, one_mul]
          rfl
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hZ_pos.le _)
    have hV_pos : 0 < Fintype.card (Site l) := Fintype.card_pos
    have hS_le : S.card ≤ Fintype.card (Site l) := Finset.card_le_univ S
    have hpow_ratio : (wilsonInt M β (plaqProd dir g) / Z) ^ Fintype.card (Site l) ≤
        ((peierlsFactor ε β δ') ^ S.card) ^ Fintype.card (Site l) := by
      rw [div_pow, div_le_iff₀ (pow_pos hZ_pos _)]
      have hZ_split : Z ^ Fintype.card (Site l) = Z ^ S.card * Z ^ (Fintype.card (Site l) - S.card) := by
        rw [← pow_add, Nat.add_sub_of_le hS_le]
      have hPF_eq : ((peierlsFactor ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card ≥
          (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by
        have hbase : Real.exp (-β * δ') ^ Fintype.card (Site l) ≤
            (peierlsFactor ε β δ') ^ Fintype.card (Site l) * Z := by
          have h1 : (peierlsFactor ε β δ') * (haarBallFloor ε ^ 4 * Real.exp (-16 * β * ε ^ 2)) =
              Real.exp (-β * δ') := by
            unfold peierlsFactor
            have hne : haarBallFloor ε ^ 4 ≠ 0 := (pow_pos (haarBallFloor_pos hε) 4).ne'
            rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, mul_assoc,
              ← mul_assoc (Real.exp _), mul_comm (Real.exp _),
              mul_assoc, inv_mul_cancel_left₀ hne, ← Real.exp_add]
            congr 1; ring
          calc Real.exp (-β * δ') ^ Fintype.card (Site l)
              = ((peierlsFactor ε β δ') * (haarBallFloor ε ^ 4 * Real.exp (-16 * β * ε ^ 2))) ^ Fintype.card (Site l) := by
                  rw [h1]
            _ = (peierlsFactor ε β δ') ^ Fintype.card (Site l) *
                  (haarBallFloor ε ^ 4 * Real.exp (-16 * β * ε ^ 2)) ^ Fintype.card (Site l) := mul_pow _ _ _
            _ ≤ (peierlsFactor ε β δ') ^ Fintype.card (Site l) * Z :=
                  mul_le_mul_of_nonneg_left hZ_lo (pow_nonneg (peierlsFactor_pos hε β δ').le _)
        calc (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card
            ≤ ((peierlsFactor ε β δ') ^ Fintype.card (Site l) * Z) ^ S.card :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = ((peierlsFactor ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card := by
              rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
      calc wilsonInt M β (plaqProd dir g) ^ Fintype.card (Site l)
          ≤ (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card * Z ^ (Fintype.card (Site l) - S.card) :=
            hch.trans hrhs_prod
        _ ≤ (((peierlsFactor ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card) *
              Z ^ (Fintype.card (Site l) - S.card) :=
            mul_le_mul_of_nonneg_right hPF_eq (pow_nonneg hZ_pos.le _)
        _ = ((peierlsFactor ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ Fintype.card (Site l) := by
            rw [mul_assoc, ← hZ_split]
    have hratio_le : wilsonInt M β (plaqProd dir g) / Z ≤ (peierlsFactor ε β δ') ^ S.card := by
      by_contra hgt; push Not at hgt
      have hpow_gt := pow_lt_pow_left₀ hgt (pow_nonneg (peierlsFactor_pos hε β δ').le _) hV_pos.ne'
      linarith
    exact hprob_le.trans hratio_le
  -- Send `δ' = δ * (n + 1) / (n + 2) ↑ δ`!
  have hlim : Tendsto (fun n : ℕ => (peierlsFactor ε β (δ * ((n : ℝ) + 1) / ((n : ℝ) + 2))) ^ S.card)
      atTop (𝓝 ((peierlsFactor ε β δ) ^ S.card)) := by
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
    have hcont_pf : Continuous (fun d : ℝ => (peierlsFactor ε β d) ^ S.card) := by
      unfold peierlsFactor; fun_prop
    exact (hcont_pf.tendsto δ).comp hδ_lim
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn2]; linarith
  exact hbound_lt _ (by positivity) (by rw [mul_div_assoc]; nlinarith)

/-- **THEOREM 4C (ARBITRARY MIXED-ORIENTATION 4D `SU(3)` LARGE-FIELD PEIERLS SUPPRESSION):**
For ANY subset `P_S : Finset (Site (evenSide M) × Directions)` spanning all 6 plaquette planes,
whenever `peierlsFactor ε β δ ≤ 1` (the exponential-decay regime):
  `(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar {U | ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.1 p.2.2}).toReal
     ≤ (peierlsFactor ε β δ) ^ ((P_S.card : ℝ) / 6)`. -/
theorem su3_4d_large_field_peierls_mixed (M : ℕ+) {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (hdecay : peierlsFactor ε β δ ≤ 1) (P_S : Finset (Site (evenSide M) × Directions)) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
      (peierlsFactor ε β δ) ^ ((P_S.card : ℝ) / 6) := by
  classical
  let sliceDir (d : Directions) : Finset (Site (evenSide M)) :=
    (P_S.filter fun p => p.2 = d).image Prod.fst
  have hsum_card : ∑ d : Directions, (sliceDir d).card = P_S.card := by
    have hcard_eq (d : Directions) : (sliceDir d).card = (P_S.filter fun p => p.2 = d).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hfst
      have hp2 := (Finset.mem_filter.mp hp).2
      have hq2 := (Finset.mem_filter.mp hq).2
      exact Prod.ext hfst (hp2.trans hq2.symm)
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
    have := hU p hpS
    rwa [hpd] at this
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hmono : (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ x ∈ sliceDir d₀, δ ≤ plaqDefect U x d₀.val.1 d₀.val.2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hpeierls := su3_4d_large_field_peierls M hβ hδ hε d₀ (sliceDir d₀)
  have hpow_le : (peierlsFactor ε β δ) ^ (sliceDir d₀).card ≤
      (peierlsFactor ε β δ) ^ ((P_S.card : ℝ) / 6) := by
    rw [← Real.rpow_natCast]
    have hexp_le : (P_S.card : ℝ) / 6 ≤ ((sliceDir d₀).card : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hcomm : P_S.card ≤ (sliceDir d₀).card * 6 := by linarith [hd₀_ge]
      exact_mod_cast hcomm
    exact Real.rpow_le_rpow_of_exponent_ge (peierlsFactor_pos hε β δ) hdecay hexp_le
  exact hmono.trans (hpeierls.trans hpow_le)

/-! ## 5. Explicit Weak-Coupling Exponential Decay Theorems (`< exp(-1) < 1`) -/

/-- **Theorem 5A (General Weak-Coupling Exponential Decay for EVERY `δ > 0`):**
For EVERY large-field threshold `δ > 0`, choosing `ε = √(δ / 32)` gives `δ - 16 ε² = δ / 2 > 0`,
and there exists an explicit `β₀ > 0` (independent of lattice volume `2M`!) such that for all `β ≥ β₀`,
`peierlsFactor ε β δ < exp (-1) < 1`. -/
theorem su3_peierls_weak_coupling_decay_exists {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε β₀ : ℝ), 0 < ε ∧ 0 < β₀ ∧ ∀ β ≥ β₀, peierlsFactor ε β δ < Real.exp (-1) := by
  let ε : ℝ := Real.sqrt (δ / 32)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε2 : 16 * ε ^ 2 = δ / 2 := by
    dsimp [ε]; rw [Real.sq_sqrt (by positivity)]; ring
  let c : ℝ := haarBallFloor ε ^ (-4 : ℤ)
  have hc : 0 < c := by
    dsimp [c]; rw [zpow_neg]; exact inv_pos.mpr (pow_pos (haarBallFloor_pos hε) 4)
  let β₀ : ℝ := (2 / δ) * (max 0 (Real.log c) + 2)
  have hβ₀ : 0 < β₀ := mul_pos (by positivity) (by linarith [le_max_left (0 : ℝ) (Real.log c)])
  refine ⟨ε, β₀, hε, hβ₀, fun β hβ => ?_⟩
  unfold peierlsFactor
  have hdiff : δ - 16 * ε ^ 2 = δ / 2 := by linarith [hε2]
  rw [hdiff]
  change c * Real.exp (-β * (δ / 2)) < Real.exp (-1)
  rw [← Real.exp_log hc, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  have h1 : Real.log c ≤ max 0 (Real.log c) := le_max_right _ _
  have h2 : β * (δ / 2) ≥ β₀ * (δ / 2) := mul_le_mul_of_nonneg_right hβ (by positivity)
  have h3 : β₀ * (δ / 2) = max 0 (Real.log c) + 2 := by
    dsimp [β₀]; field_simp [hδ.ne']
  linarith

/-- **Theorem 5B (Explicit Numeric Specialization at `δ = 1/2`, `ε = 1/8`, `β ≥ 1444`):**
For EVERY even 4D box `2M` (`M ≥ 1`), EVERY `β ≥ 1444`, EVERY orientation `dir`, and EVERY
plaquette set `S : Finset (Site (evenSide M))`:
  `peierlsFactor (1/8) β (1/2) < exp (-1) < 1`,
and therefore
  `(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar {U | ∀ x ∈ S, 1/2 ≤ plaqDefect U x dir.1 dir.2}).toReal
     ≤ Real.exp (-(S.card : ℝ))`! -/
theorem su3_peierls_explicit_decay_at_half (M : ℕ+) {β : ℝ} (hβ : 1444 ≤ β)
    (dir : Directions) (S : Finset (Site (evenSide M))) :
    peierlsFactor (1 / 8) β (1 / 2) < Real.exp (-1) ∧
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ x ∈ S, (1 / 2 : ℝ) ≤ plaqDefect U x dir.val.1 dir.val.2}).toReal ≤
      Real.exp (-(S.card : ℝ)) := by
  have hceil : Nat.ceil (9 / (1 / 8 : ℝ)) = 72 := by
    have h72 : (9 / (1 / 8 : ℝ)) = ((72 : ℕ) : ℝ) := by norm_num
    rw [h72, Nat.ceil_natCast]
  have hfloor : haarBallFloor (1 / 8) = ((72 : ℝ) ^ 18)⁻¹ := by
    unfold haarBallFloor; rw [hceil]; norm_num
  have hpf_eq : peierlsFactor (1 / 8) β (1 / 2) = (72 : ℝ) ^ 72 * Real.exp (-β / 4) := by
    unfold peierlsFactor
    rw [hfloor, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow, inv_inv, ← pow_mul]
    rw [show -β * (1 / 2 - 16 * (1 / 8 : ℝ) ^ 2) = -β / 4 by ring]
  have he5 : (72 : ℝ) < Real.exp 5 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h; linarith
  have h72 : (72 : ℝ) ^ 72 < Real.exp 360 := by
    calc (72 : ℝ) ^ 72 < (Real.exp 5) ^ 72 := pow_lt_pow_left₀ he5 (by norm_num) (by decide)
      _ = Real.exp 360 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : peierlsFactor (1 / 8) β (1 / 2) < Real.exp (-1) := by
    rw [hpf_eq]
    calc (72 : ℝ) ^ 72 * Real.exp (-β / 4)
        < Real.exp 360 * Real.exp (-β / 4) := mul_lt_mul_of_pos_right h72 (Real.exp_pos _)
      _ = Real.exp (360 - β / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hlt, ?_⟩
  have hpeierls := su3_4d_large_field_peierls M (show 0 < β by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 8 by norm_num) dir S
  have hpow : peierlsFactor (1 / 8) β (1 / 2) ^ S.card ≤ Real.exp (-(S.card : ℝ)) := by
    calc peierlsFactor (1 / 8) β (1 / 2) ^ S.card
        ≤ (Real.exp (-1)) ^ S.card :=
          pow_le_pow_left₀ (peierlsFactor_pos (by norm_num) β (1 / 2)).le hlt.le _
      _ = Real.exp (-(S.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact hpeierls.trans hpow

/-! ## 6. Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1 (`δ = 0` gives defect probability `1`, zero exponential suppression):**
When the large-field threshold is dropped to `δ = 0`, EVERY `SU(3)` configuration satisfies
`0 ≤ plaqDefect U x dir.1 dir.2` everywhere, so the event has probability `1` regardless of `β` and `|S|`. -/
theorem neg_ctrl_peierls_delta_zero_prob_one (M : ℕ+) (β : ℝ)
    (dir : Directions) (S : Finset (Site (evenSide M))) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ x ∈ S, (0 : ℝ) ≤ plaqDefect U x dir.val.1 dir.val.2}).toReal = 1 := by
  have huniv : {U : Configuration su3GaugeGroup (evenSide M) |
      ∀ x ∈ S, (0 : ℝ) ≤ plaqDefect U x dir.val.1 dir.val.2} = Set.univ := by
    ext U; simp [plaqDefect_nonneg]
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- **Negative Control 2 (Wrong-Sign Coupling `β < 0` Reverses Defect Preference):**
For `β < 0`, a configuration with nontrivial plaquette defect `1 - (1/3) Re Tr U_p > 0`
(explicitly constructed using the non-commuting `SU(3)` matrices `gA, gB` on `(2M)⁴` with
`plaqDefect = 4/3 > 0`) has STRICTLY LARGER Boltzmann weight `exp(-β * wilsonEnergy U) > 1`
than the flat vacuum `U = 1` (`exp(-β * wilsonEnergy 1) = 1`), proving `β > 0` is essential! -/
theorem neg_ctrl_peierls_negative_beta_reverses_action (M : ℕ+) {β : ℝ} (hβ : β < 0) :
    ∃ U : Configuration su3GaugeGroup (evenSide M),
      0 < wilsonEnergy U ∧
      Real.exp (-β * wilsonEnergy (fun _ : Site (evenSide M) × Axis => (1 : G3))) < Real.exp (-β * wilsonEnergy U) := by
  have hex : ∃ gA gB : G3, normalizedTrace (gA * (gB * (gA⁻¹ * gB⁻¹))) = -(1 / 3 : ℝ) := by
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
    refine ⟨⟨⟨A_mat, hA_u⟩, hA_det⟩, ⟨⟨B_mat, hB_u⟩, hB_det⟩, ?_⟩
    have hstarA : star A_mat = A_mat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A_mat, Matrix.star_apply]
    have hstarB : star B_mat = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B_mat, Matrix.star_apply]
    change ((A_mat * (B_mat * (star A_mat * star B_mat))).trace.re) / 3 = -(1 / 3 : ℝ)
    rw [hstarA, hstarB]
    simp [A_mat, B_mat, Matrix.trace, Fin.sum_univ_three]
    norm_num
  obtain ⟨gA, gB, hcomm_tr⟩ := hex
  let U : Configuration su3GaugeGroup (evenSide M) :=
    fun e => if e.2 = 0 then gA else if e.2 = 1 then gB else 1
  have hdef0 : plaqDefect U 0 0 1 = 4 / 3 := by
    unfold plaqDefect plaquette
    have h01 : ((0 : Axis) ≠ 1) := by decide
    simp only [U, ↓reduceIte, h01.symm, hcomm_tr]
    norm_num
  have hEn_pos : 0 < wilsonEnergy U := by
    rw [wilsonEnergy_eq_sum_plaqDefect]
    let p0 : Site (evenSide M) × Directions := ((0 : Site (evenSide M)), ⟨(0, 1), by decide⟩)
    have hle : plaqDefect U p0.1 p0.2.val.1 p0.2.val.2 ≤
        ∑ p : Site (evenSide M) × Directions, plaqDefect U p.1 p.2.val.1 p.2.val.2 :=
      Finset.single_le_sum (f := fun p : Site (evenSide M) × Directions => plaqDefect U p.1 p.2.val.1 p.2.val.2)
        (fun p _ => plaqDefect_nonneg U p.1 p.2.val.1 p.2.val.2) (Finset.mem_univ p0)
    have hp0 : plaqDefect U p0.1 p0.2.val.1 p0.2.val.2 = 4 / 3 := hdef0
    linarith
  have hvac : wilsonEnergy (fun _ : Site (evenSide M) × Axis => (1 : G3)) = 0 := by
    rw [wilsonEnergy_eq_sum_plaqDefect]
    refine Finset.sum_eq_zero fun p _ => ?_
    unfold plaqDefect plaquette
    simp only [inv_one, mul_one, normalizedTrace_one, sub_self]
  refine ⟨U, hEn_pos, ?_⟩
  rw [hvac, mul_zero, Real.exp_zero]
  exact Real.one_lt_exp_iff.mpr (by nlinarith)

/-- **Negative Control 3 (Zero-Radius Ball Has Zero Haar Measure):**
At `ε = 0`, `frobBall 0 = {1}` has `su3Haar (frobBall 0) = 0` because `SU(3)` contains
arbitrarily many pairwise distinct diagonal elements `diag(e^{it}, e^{-it}, 1)`, proving `ε > 0`
is strictly necessary for a positive Haar lower bound! -/
theorem neg_ctrl_peierls_zero_radius_haar_zero :
    su3Haar (frobBall 0) = 0 := by
  have hfrob0 : frobBall 0 = {(1 : G3)} := by
    ext u; simp only [frobBall, mem_setOf_eq, mem_singleton_iff]
    constructor
    · intro h
      have h0 : su3Mat u - 1 = 0 := norm_le_zero_iff.mp h
      exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h0))
    · rintro rfl
      rw [show su3Mat (1 : G3) = 1 from rfl, sub_self, norm_zero]
  rw [hfrob0]
  -- Construct `n` pairwise distinct elements `g_k = diag(e^{i * k / n}, e^{-i * k / n}, 1) ∈ SU(3)` for every `n ≥ 1`
  have hle_inv : ∀ n : ℕ, 0 < n → (su3Haar {(1 : G3)}).toReal ≤ (n : ℝ)⁻¹ := by
    intro n hn
    let phase (k : Fin n) : ℂ := Complex.exp ((((k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    have hnorm (k : Fin n) : ‖phase k‖ = 1 := by
      dsimp [phase]; exact Complex.norm_exp_ofReal_mul_I _
    let g (k : Fin n) : G3 :=
      let d : Fin 3 → ℂ := ![phase k, conj (phase k), 1]
      have hpc : phase k * conj (phase k) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm k]; norm_num
      ⟨⟨Matrix.diagonal d, by
        rw [Matrix.mem_unitaryGroup_iff]; ext i j
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          rw [Finset.sum_eq_single i (fun r _ hr => by simp [Ne.symm hr]) (fun h => (h (Finset.mem_univ i)).elim)]
          simp only [↓reduceIte]
          fin_cases i
          · exact hpc
          · change conj (phase k) * conj (conj (phase k)) = 1
            rw [starRingEnd_self_apply, mul_comm]; exact hpc
          · change (1 : ℂ) * conj 1 = 1; simp
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hri : r = i
          · subst hri; simp [Ne.symm hij]
          · simp [Ne.symm hri]⟩, by
        show (Matrix.diagonal d).det = 1
        rw [Matrix.det_diagonal, Fin.prod_univ_three]; dsimp [d]; rw [mul_one]; exact hpc⟩
    have hinj : Function.Injective g := by
      intro a b hab
      have h00 : phase a = phase b := by
        have := congrArg (fun u : G3 => su3Mat u 0 0) hab
        simpa [g, su3Mat] using this
      dsimp [phase] at h00
      have hmul : Complex.exp (((((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
        have h1 : (((((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
            ((((a.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) -
            ((((b.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [h1, Complex.exp_sub, h00, div_self (Complex.exp_ne_zero _)]
      rw [Complex.exp_eq_one_iff] at hmul
      obtain ⟨k, hk⟩ := hmul
      have him : ((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
          Complex.im_ofNat, mul_zero, zero_mul, mul_one, add_zero, sub_zero] at this
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlt : |((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ)| < 1 := by
        rw [abs_div, abs_of_pos hn_pos, div_lt_one hn_pos]
        have ha : (a.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr a.isLt
        have hb : (b.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr b.isLt
        rw [abs_lt]; constructor <;> linarith
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith
        have hge : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos h2pi_pos]; nlinarith
        rw [← him] at hge; linarith
      rw [hk0, Int.cast_zero, zero_mul, div_eq_zero_iff] at him
      have heq : (a.val : ℝ) = (b.val : ℝ) := by
        rcases him with h | h
        · linarith
        · exact absurd h hn_pos.ne'
      exact Fin.ext (Nat.cast_injective heq)
    have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun k => ({g k} : Set G3)) := by
      intro a _ b _ hne
      exact Set.disjoint_singleton.mpr fun h => hne (hinj h)
    have hsum : ∑ k : Fin n, su3Haar ({g k} : Set G3) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_singleton _)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have heq_m (k : Fin n) : su3Haar ({g k} : Set G3) = su3Haar {(1 : G3)} := by
      have hpre : ({g k} : Set G3) = (fun w => (g k)⁻¹ * w) ⁻¹' {(1 : G3)} := by
        ext x; simp only [Set.mem_singleton_iff, Set.mem_preimage]
        constructor
        · intro h; rw [h, inv_mul_cancel]
        · intro h; calc x = g k * ((g k)⁻¹ * x) := (mul_inv_cancel_left _ _).symm
            _ = g k * 1 := by rw [h]
            _ = g k := mul_one _
      rw [hpre]
      exact (measurePreserving_mul_left su3Haar (g k)⁻¹).measure_preimage (measurableSet_singleton _).nullMeasurableSet
    simp_rw [heq_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hsum
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at htr
    rw [← one_div, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact htr
  have h0 : (su3Haar {(1 : G3)}).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => by
      have := hle_inv (n + 1) (Nat.succ_pos n)
      simpa [Nat.cast_add, Nat.cast_one] using this)
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)

#print axioms su3Haar_frobBall_ge
#print axioms one_sub_normalizedTrace_eq_frob_sq
#print axioms plaquette_defect_le_of_frobBall
#print axioms su3_wilson_partition_lower_bound
#print axioms fils_chessboard_inequality
#print axioms site_hyperplane_rp_cs
#print axioms bond_midpoint_rp_cs
#print axioms wilsonEnergy_eq_slice_action
#print axioms su3_axis_plaquette_chessboard
#print axioms su3_4d_plaquette_chessboard
#print axioms su3_4d_large_field_peierls
#print axioms su3_4d_large_field_peierls_mixed
#print axioms su3_peierls_weak_coupling_decay_exists
#print axioms su3_peierls_explicit_decay_at_half
#print axioms neg_ctrl_peierls_delta_zero_prob_one
#print axioms neg_ctrl_peierls_negative_beta_reverses_action
#print axioms neg_ctrl_peierls_zero_radius_haar_zero

end
end YangMills.SU3Peierls
