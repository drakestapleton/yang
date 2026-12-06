import SU3BalabanAveragedBlockSpin
import SU3BalabanSub100UVCollapse

/-! # Foundational Balaban Lemma #17: Direct Mathlib Integral Bridge Linking the Soft-Blocked 4D `SU(3)` Wilson Measure to `(nextBeta β, K_SF', K_LF')`

Directly addresses the primary UV bridge critique by constructing and proving the **exact measure-theoretic
and Radon–Nikodym link** between the actual 8-path averaged soft-blocked 4D `SU(3)` Wilson probability
measure (`softBlockedWilsonLaw` / `iterSoftBlockedWilsonLaw`, built directly over Lemma #6's
`balabanKernel` and `PublicWilson.wilsonLaw su3GaugeGroup`) and Lemma #16's sub-`100` multi-step
2-loop RG operator (`su3Sub100BalabanSevenSpeciesOp` at `β ≥ 93` for ALL `M : ℕ+`, and `β ≥ 120`
at exact vortex-exclusion `δ = 1`):

1. **Exact 1-Step & `k`-Step Soft-Blocked 4D `SU(3)` Wilson Probability Measure (`Section 1`):**
   - Defines `softBlockPushDensity`, `softBlockPush`, `softBlockedDensity`, `softBlockedWilsonLaw`,
     and `k`-step `iterSoftBlockedWilsonLaw` directly from Lemma #6's `balabanKernel` on `PublicWilson.wilsonLaw`.
   - Proves joint continuity and strict positivity of `balabanEdgeNorm` and `balabanKernel`,
     explicit uniform two-sided exponential bounds on `softBlockedDensity`, exact unit coarse-Haar
     integral (`∫ V, softBlockedDensity M β κ_B V ∂(coarseHaarPrior M) = 1`), `IsProbabilityMeasure`,
     exact Fubini-adjoint expectation identity, exact `blockAxialFix` reduction, exact **ALL-`M`**
     coarse `SU(3)` gauge invariance (`M = 1, 2, 3, ...`), exact `k`-step Markov semigroup composition,
     and first-principles **Markov `L¹` / Total-Variation contractivity** of `softBlockPush` plus
     **exact additive `k`-step TV telescoping**!
2. **Exact Pointwise SF / 6-Oriented-LF Inclusion–Exclusion INSIDE `softBlockedDensity` & Unconditional Fubini-Wired Sub-`100` Peierls Suppression (`Section 2`):**
   - Partitions `softBlockedDensity = softBlockedDensitySF + softBlockedDensityLF` directly inside the
     fine-link Wilson integral via the exact `6 M⁴`-species alternating inclusion–exclusion identity.
   - Proves exact coarse `SU(3)` gauge invariance of `softBlockedDensitySF` and `softBlockedDensityLF` separately.
   - Wires every fixed-orientation inclusion–exclusion integral directly via Mathlib Fubini +
     `balabanKernel_exact_unit_marginal` into Lemma #16's `su3_4d_block_oriented_peierls_no_sixth`,
     certifying unconditionally for EVERY `M : ℕ+`, EVERY `κ_B ≥ 0`, EVERY `β ≥ 93` (`δ = 5/4`)
     and EVERY `β ≥ 120` (`δ = 1`) that every oriented LF term obeys
     `∫ V, softBlockedOrientedTerm M β κ_B δ S dir V ∂(coarseHaarPrior M) ≤ (938 / 10⁹)^{|S|}`
     and total coarse `L¹` LF mass obeys `∫ V, softBlockedDensityLF ≤ 6 M⁴ · (938 / 10⁹)`!
3. **Exact Radon–Nikodym Factorization Against Coarse `PublicWilson.wilsonLaw` at `su3TwoLoopNextBeta β` & Polymer-Perturbed Coarse Measure Bridge (`Section 3`):**
   - Defines `coarseWilsonDensity M β' V` and the exact Radon–Nikodym ratio
     `softBlockedRN M β β' κ_B V = softBlockedDensity M β κ_B V / coarseWilsonDensity M β' V`.
   - Proves strict positivity, continuity, exact coarse `SU(3)` gauge invariance, exact unit
     coarse-Wilson integral, and the **exact measure equality**
     `softBlockedWilsonLaw M β κ_B = (wilsonLaw su3GaugeGroup M β' su3Haar).withDensity (ENNReal.ofReal ∘ softBlockedRN)`.
   - Defines the concrete `7`-species `(N₉ SF, 6 × N₃₃ Oriented LF)` polymer-perturbed coarse Wilson
     measure `sevenSpeciesWilsonLaw M β' wSF wLF` (proving `Z_poly(V) ≠ 0` strictly everywhere via
     Lemma #16's `su3_seven_species_fp_nonvanishing`!) and proves exact `L¹` and `exp(± η)`
     coarse-observable expectation deviation bounds between `softBlockedWilsonLaw` and
     `sevenSpeciesWilsonLaw`, **explicitly isolating the single remaining nonlinear-Wilson-to-Gaussian
     small-field cluster-expansion seam (`SmallFieldClusterBridge`)**!
4. **Six Broken-Model Negative Controls (`Section 4`, `neg_ctrl_01`..`neg_ctrl_06`):**
   - Dropping `balabanEdgeNorm` breaks unit probability mass (`∫ < 1` at `κ_B = 1`).
   - Naive untransported sum breaks coarse gauge invariance of the soft-blocked kernel.
   - Negative `κ_B < 0` yields `balabanEdgeNorm > 1` and prefers misaligned coarse links (`-I₃` over `I₃`).
   - Non-zero Radon–Nikodym remainder `Δ_nl ≠ 0` strictly shifts coarse expectations.
   - Dropping the LF tail loses strictly positive probability mass on `SU(3)` (`∫ softBlockedDensitySF < 1` for all `δ < 4/3`).
   - Honest open boundary: Lemma #17 does NOT close `β = 6` (`su3Sub100AllMRGSource 6 > 3 > 277,977/10⁷`) and leaves `SmallFieldClusterBridge`, the crossover canyon `(0.467..0.6990, 93)`, and Clay `a → 0` explicitly OPEN!

All theorems are proved directly in Mathlib Lean 4 with `0 sorry`, `0 native_decide`, and strictly
standard core axioms (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace YangMills.SU3BalabanMeasureLink

open MeasureTheory Filter Topology Real Set Matrix
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3BalabanBlock
open YangMills.SU3BalabanMultiStep YangMills.SU3BalabanSharp
open YangMills.SU3BalabanAvg YangMills.SU3BalabanReblock YangMills.SU3BalabanSharpUV
open YangMills.SU3BalabanTwoLoopUV YangMills.SU3BalabanSub250UV
open YangMills.SU3BalabanSub100UV YangMills.WilsonPolymer
open scoped BigOperators Matrix.Norms.Frobenius ENNReal ComplexConjugate

set_option maxHeartbeats 400000

noncomputable section

/-! ## Section 1: Exact 1-Step & `k`-Step Soft-Blocked 4D `SU(3)` Wilson Probability Measure -/

private lemma cont_int {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma su3_wilsonEnergy_cont (l : ℕ+) :
    Continuous (wilsonEnergy : Configuration su3GaugeGroup l → ℝ) :=
  su3_wilsonEnergy_continuous l

private lemma plaqDefect_cont (l : ℕ+) (x : Site l) (i j : Axis) :
    Continuous (fun U : Configuration su3GaugeGroup l => plaqDefect U x i j) := by
  unfold plaqDefect normalizedTrace
  refine continuous_const.sub ?_
  have h1 : Continuous (fun U : Configuration su3GaugeGroup l => U (x, i)) := continuous_apply (x, i)
  have h2 : Continuous (fun U : Configuration su3GaugeGroup l => U (x + Pi.single i 1, j)) :=
    continuous_apply (x + Pi.single i 1, j)
  have h3 : Continuous (fun U : Configuration su3GaugeGroup l => U (x + Pi.single j 1, i)) :=
    continuous_apply (x + Pi.single j 1, i)
  have h4 : Continuous (fun U : Configuration su3GaugeGroup l => U (x, j)) := continuous_apply (x, j)
  have hplaq : Continuous (fun U : Configuration su3GaugeGroup l => plaquette U x i j) := by
    unfold plaquette
    exact h1.mul (h2.mul (h3.inv.mul h4.inv))
  have hmat : Continuous (fun U : Configuration su3GaugeGroup l => su3Mat (plaquette U x i j)) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp hplaq
  exact (Complex.continuous_re.comp ((continuous_id.matrix_trace).comp hmat)).div_const 3

private lemma integral_exp_pos_prob {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (cont_int μ (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Uniform Frobenius norm bound on the 8-path averaged matrix `balabanAvgMat`: `‖Q‖_F ≤ √3` everywhere! -/
lemma balabanAvgMat_norm_le_sqrt_three (M : ℕ+)
    (U : Configuration su3GaugeGroup (evenSide M)) (y : Site M) (μ : Axis) :
    ‖balabanAvgMat M U y μ‖ ≤ Real.sqrt 3 := by
  unfold balabanAvgMat
  calc ‖((1 / 8 : ℝ) : ℂ) • ∑ τ : Fin 3 → Fin 2, su3Mat (balabanPath M U y μ τ)‖
      = ‖((1 / 8 : ℝ) : ℂ)‖ * ‖∑ τ : Fin 3 → Fin 2, su3Mat (balabanPath M U y μ τ)‖ := norm_smul _ _
    _ = (1 / 8 : ℝ) * ‖∑ τ : Fin 3 → Fin 2, su3Mat (balabanPath M U y μ τ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 8 : ℝ) * ∑ τ : Fin 3 → Fin 2, ‖su3Mat (balabanPath M U y μ τ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ = (1 / 8 : ℝ) * ∑ _τ : Fin 3 → Fin 2, Real.sqrt 3 := by
        congr 1; exact Finset.sum_congr rfl fun τ _ => su3_frob_norm_eq_sqrt_three _
    _ = (1 / 8 : ℝ) * (8 * Real.sqrt 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        norm_num
    _ = Real.sqrt 3 := by ring

/-- Elementary `1`-Lipschitz inequality `|exp(-a) - exp(-b)| ≤ |a - b|` for all `a, b ≥ 0`. -/
private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hstep (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    have h1 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
    have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h4 : Real.exp (-x) * (1 - (y - x)) ≤ Real.exp (-x) * Real.exp (-(y - x)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [← h2] at h4
    nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hstep a b ha hab
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep b a hb hba

/-- Exact continuity of `balabanEdgeNorm κ_B : M3 → ℝ` for every `κ_B ≥ 0` (direct local Lipschitz proof
directly in the default matrix product topology!). -/
lemma balabanEdgeNorm_continuous {κ_B : ℝ} (hκ : 0 ≤ κ_B) : Continuous (balabanEdgeNorm κ_B) := by
  rw [continuous_iff_continuousAt]
  intro Q
  unfold ContinuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L : ℝ := κ_B * (2 * Real.sqrt 3 + 2 * ‖Q‖ + 1) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  set δ : ℝ := min 1 (ε / (2 * L))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hopen : IsOpen {Q' : M3 | ‖Q' - Q‖ < δ} :=
    isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
  have hmem : {Q' : M3 | ‖Q' - Q‖ < δ} ∈ 𝓝 Q := hopen.mem_nhds (by simp [hδ_pos])
  refine Filter.mem_of_superset hmem fun Q' hQ' => ?_
  have hdist1 : ‖Q' - Q‖ < 1 := lt_of_lt_of_le hQ' (min_le_left _ _)
  have hdist2 : ‖Q' - Q‖ < ε / (2 * L) := lt_of_lt_of_le hQ' (min_le_right _ _)
  have hcont (R : M3) : Continuous (fun V : G3 => Real.exp (-κ_B * ‖su3Mat V - R‖ ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm.pow 2))
  dsimp only [Set.mem_setOf_eq]
  rw [Real.dist_eq]
  unfold balabanEdgeNorm
  rw [← integral_sub (cont_int su3Haar (hcont Q')) (cont_int su3Haar (hcont Q))]
  have hpt (V : G3) : |Real.exp (-κ_B * ‖su3Mat V - Q'‖ ^ 2) - Real.exp (-κ_B * ‖su3Mat V - Q‖ ^ 2)| ≤
      L * ‖Q' - Q‖ := by
    have ha : 0 ≤ κ_B * ‖su3Mat V - Q'‖ ^ 2 := by positivity
    have hb : 0 ≤ κ_B * ‖su3Mat V - Q‖ ^ 2 := by positivity
    have h1 : |Real.exp (-(κ_B * ‖su3Mat V - Q'‖ ^ 2)) - Real.exp (-(κ_B * ‖su3Mat V - Q‖ ^ 2))| ≤
        |κ_B * ‖su3Mat V - Q'‖ ^ 2 - κ_B * ‖su3Mat V - Q‖ ^ 2| := abs_exp_neg_sub_le ha hb
    rw [← neg_mul, ← neg_mul] at h1
    have hV : ‖su3Mat V‖ = Real.sqrt 3 := su3_frob_norm_eq_sqrt_three V
    have hsum : ‖su3Mat V - Q'‖ + ‖su3Mat V - Q‖ ≤ 2 * Real.sqrt 3 + 2 * ‖Q‖ + 1 := by
      have hA : ‖su3Mat V - Q‖ ≤ Real.sqrt 3 + ‖Q‖ := (norm_sub_le _ _).trans (by rw [hV])
      have hB : ‖su3Mat V - Q'‖ ≤ ‖su3Mat V - Q‖ + ‖Q' - Q‖ := by
        have : su3Mat V - Q' = (su3Mat V - Q) - (Q' - Q) := by abel
        rw [this]; exact norm_sub_le _ _
      linarith
    have hdif : |‖su3Mat V - Q'‖ - ‖su3Mat V - Q‖| ≤ ‖Q' - Q‖ := by
      have h2 := abs_norm_sub_norm_le (su3Mat V - Q') (su3Mat V - Q)
      have h3 : (su3Mat V - Q') - (su3Mat V - Q) = -(Q' - Q) := by abel
      rw [h3, norm_neg] at h2; exact h2
    have hfac : |κ_B * ‖su3Mat V - Q'‖ ^ 2 - κ_B * ‖su3Mat V - Q‖ ^ 2| =
        κ_B * (‖su3Mat V - Q'‖ + ‖su3Mat V - Q‖) * |‖su3Mat V - Q'‖ - ‖su3Mat V - Q‖| := by
      rw [show κ_B * ‖su3Mat V - Q'‖ ^ 2 - κ_B * ‖su3Mat V - Q‖ ^ 2 =
          κ_B * (‖su3Mat V - Q'‖ + ‖su3Mat V - Q‖) * (‖su3Mat V - Q'‖ - ‖su3Mat V - Q‖) by ring,
        abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc |Real.exp (-κ_B * ‖su3Mat V - Q'‖ ^ 2) - Real.exp (-κ_B * ‖su3Mat V - Q‖ ^ 2)|
        ≤ κ_B * (‖su3Mat V - Q'‖ + ‖su3Mat V - Q‖) * |‖su3Mat V - Q'‖ - ‖su3Mat V - Q‖| := by
            rwa [← hfac]
      _ ≤ κ_B * (2 * Real.sqrt 3 + 2 * ‖Q‖ + 1) * ‖Q' - Q‖ := by
            have hmul1 : κ_B * (‖su3Mat V - Q'‖ + ‖su3Mat V - Q‖) ≤ κ_B * (2 * Real.sqrt 3 + 2 * ‖Q‖ + 1) :=
              mul_le_mul_of_nonneg_left hsum hκ
            exact mul_le_mul hmul1 hdif (abs_nonneg _) (by positivity)
      _ ≤ L * ‖Q' - Q‖ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
  calc |∫ V : G3, (Real.exp (-κ_B * ‖su3Mat V - Q'‖ ^ 2) - Real.exp (-κ_B * ‖su3Mat V - Q‖ ^ 2)) ∂su3Haar|
      ≤ ∫ V : G3, |Real.exp (-κ_B * ‖su3Mat V - Q'‖ ^ 2) - Real.exp (-κ_B * ‖su3Mat V - Q‖ ^ 2)| ∂su3Haar :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _V : G3, L * ‖Q' - Q‖ ∂su3Haar :=
          integral_mono (cont_int su3Haar ((hcont Q').sub (hcont Q)).abs) (integrable_const _) hpt
    _ = L * ‖Q' - Q‖ := by rw [integral_const, probReal_univ, one_smul]
    _ < ε := by
          have : L * ‖Q' - Q‖ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hdist2 hL_pos
          have : L * (ε / (2 * L)) = ε / 2 := by field_simp [hL_pos.ne']
          linarith

/-- Joint continuity and strict uniform two-sided exponential bounds of `balabanKernel M κ_B` on
`Configuration su3GaugeGroup (evenSide M) × Configuration su3GaugeGroup M`! -/
theorem balabanKernel_continuous_and_bounds (M : ℕ+) {κ_B : ℝ} (hκ : 0 ≤ κ_B) :
    Continuous (Function.uncurry (balabanKernel M κ_B)) ∧
    (∀ U V, Real.exp (-κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) ≤ balabanKernel M κ_B U V ∧
      balabanKernel M κ_B U V ≤ Real.exp (κ_B * 12 * (4 * (M.val : ℝ) ^ 4))) := by
  have hcard : ((Fintype.card (Site M × Axis) : ℕ) : ℝ) = 4 * (M.val : ℝ) ^ 4 := by
    rw [Fintype.card_prod, show Fintype.card Axis = 4 by decide]
    have hsite : Fintype.card (Site M) = M.val ^ 4 := by
      haveI : NeZero M.val := ⟨M.ne_zero⟩
      rw [Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 by decide]
    rw [hsite]; push_cast; ring
  have hcont : Continuous (Function.uncurry (balabanKernel M κ_B)) := by
    change Continuous (fun p : Configuration su3GaugeGroup (evenSide M) × Configuration su3GaugeGroup M =>
      ∏ e : Site M × Axis,
        Real.exp (-κ_B * ‖su3Mat (p.2 e) - balabanAvgMat M p.1 e.1 e.2‖ ^ 2) /
          balabanEdgeNorm κ_B (balabanAvgMat M p.1 e.1 e.2))
    refine continuous_finsetProd _ fun e _ => Continuous.div ?_ ?_ ?_
    · exact Real.continuous_exp.comp (continuous_const.mul
        ((((continuous_subtype_val.comp continuous_subtype_val).comp
            ((continuous_apply e).comp continuous_snd)).sub
          ((balabanAvgMat_continuous M e.1 e.2).comp continuous_fst)).norm.pow 2))
    · exact (balabanEdgeNorm_continuous hκ).comp ((balabanAvgMat_continuous M e.1 e.2).comp continuous_fst)
    · intro p
      have h := balabanEdgeNorm_pos_le_one_and_bi_invariant hκ (balabanAvgMat M p.1 e.1 e.2)
      exact (lt_of_lt_of_le h.1 h.2.1).ne'
  refine ⟨hcont, fun U V => ?_⟩
  have hfactor (e : Site M × Axis) :
      Real.exp (-κ_B * 12) ≤
        Real.exp (-κ_B * ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2) /
          balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) ∧
      Real.exp (-κ_B * ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2) /
          balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) ≤
        Real.exp (κ_B * 12) := by
    have hQ := balabanAvgMat_norm_le_sqrt_three M U e.1 e.2
    have hV := su3_frob_norm_eq_sqrt_three (V e)
    have hdiff : ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ≤ 2 * Real.sqrt 3 := by
      calc ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖
          ≤ ‖su3Mat (V e)‖ + ‖balabanAvgMat M U e.1 e.2‖ := norm_sub_le _ _
        _ ≤ Real.sqrt 3 + Real.sqrt 3 := by rw [hV]; linarith
        _ = 2 * Real.sqrt 3 := by ring
    have hdiff_sq : ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2 ≤ 12 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      have h2 : (2 * Real.sqrt 3) ^ 2 = 12 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hQsum_sq : (Real.sqrt 3 + ‖balabanAvgMat M U e.1 e.2‖) ^ 2 ≤ 12 := by
      have h1 : Real.sqrt 3 + ‖balabanAvgMat M U e.1 e.2‖ ≤ 2 * Real.sqrt 3 := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * Real.sqrt 3) ^ 2 = 12 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hZ := balabanEdgeNorm_pos_le_one_and_bi_invariant hκ (balabanAvgMat M U e.1 e.2)
    have hZpos : 0 < balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) := lt_of_lt_of_le hZ.1 hZ.2.1
    have hZlo : Real.exp (-κ_B * 12) ≤ balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) := by
      calc Real.exp (-κ_B * 12) ≤ Real.exp (-κ_B * (Real.sqrt 3 + ‖balabanAvgMat M U e.1 e.2‖) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) := hZ.2.1
    constructor
    · rw [le_div_iff₀ hZpos]
      calc Real.exp (-κ_B * 12) * balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2)
          ≤ Real.exp (-κ_B * 12) * 1 := mul_le_mul_of_nonneg_left hZ.2.2.1 (Real.exp_pos _).le
        _ = Real.exp (-κ_B * 12) := mul_one _
        _ ≤ Real.exp (-κ_B * ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
    · rw [div_le_iff₀ hZpos]
      have hnum : Real.exp (-κ_B * ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖]
      calc Real.exp (-κ_B * ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2)
          ≤ 1 := hnum
        _ = Real.exp (κ_B * 12) * Real.exp (-κ_B * 12) := by
            rw [← Real.exp_add]; simp
        _ ≤ Real.exp (κ_B * 12) * balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) :=
            mul_le_mul_of_nonneg_left hZlo (Real.exp_pos _).le
  constructor
  · unfold balabanKernel
    have hlo : ∏ _e : Site M × Axis, Real.exp (-κ_B * 12) ≤
        ∏ e : Site M × Axis,
          Real.exp (-κ_B * ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2) /
            balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) :=
      Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun e _ => (hfactor e).1)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, hcard] at hlo
    simpa [mul_comm, mul_left_comm, mul_assoc] using hlo
  · unfold balabanKernel
    have hhi : ∏ e : Site M × Axis,
          Real.exp (-κ_B * ‖su3Mat (V e) - balabanAvgMat M U e.1 e.2‖ ^ 2) /
            balabanEdgeNorm κ_B (balabanAvgMat M U e.1 e.2) ≤
        ∏ _e : Site M × Axis, Real.exp (κ_B * 12) :=
      Finset.prod_le_prod (fun e _ => le_trans (Real.exp_pos _).le (hfactor e).1) (fun e _ => (hfactor e).2)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, hcard] at hhi
    simpa [mul_comm, mul_left_comm, mul_assoc] using hhi

/-- Zero-unfolding continuity helpers for `balabanKernel M κ_B` (avoiding `whnf` expansion!). -/
private lemma balabanKernel_continuous_swap (M : ℕ+) {κ_B : ℝ} (hκ : 0 ≤ κ_B) :
    Continuous (Function.uncurry fun (V : Configuration su3GaugeGroup M)
      (U : Configuration su3GaugeGroup (evenSide M)) => balabanKernel M κ_B U V) := by
  have heq : (Function.uncurry fun (V : Configuration su3GaugeGroup M)
      (U : Configuration su3GaugeGroup (evenSide M)) => balabanKernel M κ_B U V) =
      (Function.uncurry (balabanKernel M κ_B)) ∘ (fun p => (p.2, p.1)) := by
    funext ⟨V, U⟩; rfl
  rw [heq]
  exact (balabanKernel_continuous_and_bounds M hκ).1.comp (continuous_snd.prodMk continuous_fst)

private lemma balabanKernel_continuous_fst (M : ℕ+) {κ_B : ℝ} (hκ : 0 ≤ κ_B)
    (V : Configuration su3GaugeGroup M) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => balabanKernel M κ_B U V) := by
  have heq : (fun U : Configuration su3GaugeGroup (evenSide M) => balabanKernel M κ_B U V) =
      (Function.uncurry (balabanKernel M κ_B)) ∘ (fun U => (U, V)) := rfl
  rw [heq]
  exact (balabanKernel_continuous_and_bounds M hκ).1.comp (continuous_id.prodMk continuous_const)

private lemma balabanKernel_continuous_snd (M : ℕ+) {κ_B : ℝ} (hκ : 0 ≤ κ_B)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    Continuous (fun V : Configuration su3GaugeGroup M => balabanKernel M κ_B U V) := by
  have heq : (fun V : Configuration su3GaugeGroup M => balabanKernel M κ_B U V) =
      (Function.uncurry (balabanKernel M κ_B)) ∘ (fun V => (U, V)) := rfl
  rw [heq]
  exact (balabanKernel_continuous_and_bounds M hκ).1.comp (continuous_const.prodMk continuous_id)

/-- 1-step Markov soft-blocking Radon–Nikodym density pushing any fine measure `μ` on `(2M)⁴` to `M⁴`. -/
def softBlockPushDensity (M : ℕ+) (κ_B : ℝ)
    (μ : Measure (Configuration su3GaugeGroup (evenSide M)))
    (V : Configuration su3GaugeGroup M) : ℝ :=
  ∫ U, balabanKernel M κ_B U V ∂μ

/-- 1-step Markov soft-blocking measure pushforward on `Configuration su3GaugeGroup M`. -/
def softBlockPush (M : ℕ+) (κ_B : ℝ)
    (μ : Measure (Configuration su3GaugeGroup (evenSide M))) :
    Measure (Configuration su3GaugeGroup M) :=
  (coarseHaarPrior M).withDensity fun V => ENNReal.ofReal (softBlockPushDensity M κ_B μ V)

/-- Exact 1-step soft-blocked 4D `SU(3)` Wilson density on coarse configurations `V : Site M × Axis → G3`. -/
def softBlockedDensity (M : ℕ+) (β κ_B : ℝ) (V : Configuration su3GaugeGroup M) : ℝ :=
  softBlockPushDensity M κ_B (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) V

/-- Exact 1-step soft-blocked 4D `SU(3)` Wilson probability measure on `Configuration su3GaugeGroup M`. -/
def softBlockedWilsonLaw (M : ℕ+) (β κ_B : ℝ) : Measure (Configuration su3GaugeGroup M) :=
  softBlockPush M κ_B (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)

/-- Recursive `k`-step fine side length `softSide k M = evenSide^k M` (definitionally compatible with `evenSide`). -/
def softSide : ℕ → ℕ+ → ℕ+
  | 0, M => M
  | k + 1, M => evenSide (softSide k M)

@[simp] lemma softSide_zero (M : ℕ+) : softSide 0 M = M := rfl
@[simp] lemma softSide_succ (k : ℕ) (M : ℕ+) : softSide (k + 1) M = evenSide (softSide k M) := rfl

lemma softSide_eq_iterSide (k : ℕ) (M : ℕ+) : softSide k M = iterSide k M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Subtype.ext
    change 2 * (softSide k M).val = 2 * (iterSide k M).val
    rw [ih]

lemma softSide_add (k₁ k₂ : ℕ) (M : ℕ+) : softSide (k₁ + k₂) M = softSide k₂ (softSide k₁ M) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    rw [Nat.add_succ, softSide_succ, softSide_succ, ih]

/-- Exact `k`-step iterated Markov soft-blocking operator pushing any measure on `softSide k M` to `M`. -/
def iterSoftBlockPush : ∀ (k : ℕ) (M : ℕ+), ℝ →
    Measure (Configuration su3GaugeGroup (softSide k M)) → Measure (Configuration su3GaugeGroup M)
  | 0, _, _, μ => μ
  | k + 1, M, κ_B, μ => iterSoftBlockPush k M κ_B (softBlockPush (softSide k M) κ_B μ)

/-- Exact `k`-step soft-blocked 4D `SU(3)` Wilson probability measure on `Configuration su3GaugeGroup M`,
starting directly from `PublicWilson.wilsonLaw su3GaugeGroup (softSide k M) β su3Haar`! -/
def iterSoftBlockedWilsonLaw (k : ℕ) (M : ℕ+) (β κ_B : ℝ) :
    Measure (Configuration su3GaugeGroup M) :=
  iterSoftBlockPush k M κ_B (wilsonLaw su3GaugeGroup (softSide k M) β su3Haar)

/-- **Theorem 1A (CONTINUITY, STRICT POSITIVITY, UNIT INTEGRAL, PROBABILITY & FUBINI ADJOINT OF `softBlockPush`):**
For EVERY `M : ℕ+`, EVERY `κ_B ≥ 0`, and EVERY probability measure `μ` on `Configuration su3GaugeGroup (evenSide M)`:
1. `softBlockPushDensity M κ_B μ` is continuous and strictly positive with explicit exponential floor/ceiling;
2. `∫ V, softBlockPushDensity M κ_B μ V ∂(coarseHaarPrior M) = 1`;
3. `IsProbabilityMeasure (softBlockPush M κ_B μ)`;
4. For EVERY continuous coarse observable `F`, exact Fubini-adjoint expectation holds:
   `∫ V, F V ∂(softBlockPush M κ_B μ) = ∫ U, (∫ V, F V * balabanKernel M κ_B U V ∂(coarseHaarPrior M)) ∂μ`! -/
theorem softBlockPush_prob_and_fubini (M : ℕ+) {κ_B : ℝ} (hκ : 0 ≤ κ_B)
    (μ : Measure (Configuration su3GaugeGroup (evenSide M))) [IsProbabilityMeasure μ] :
    Continuous (softBlockPushDensity M κ_B μ) ∧
    (∀ V, Real.exp (-κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) ≤ softBlockPushDensity M κ_B μ V ∧
      softBlockPushDensity M κ_B μ V ≤ Real.exp (κ_B * 12 * (4 * (M.val : ℝ) ^ 4))) ∧
    (∫ V, softBlockPushDensity M κ_B μ V ∂(coarseHaarPrior M)) = 1 ∧
    IsProbabilityMeasure (softBlockPush M κ_B μ) ∧
    (∀ {F : Configuration su3GaugeGroup M → ℝ}, Continuous F →
      ∫ V, F V ∂(softBlockPush M κ_B μ) =
        ∫ U, (∫ V, F V * balabanKernel M κ_B U V ∂(coarseHaarPrior M)) ∂μ) := by
  obtain ⟨_, hk_bnds⟩ := balabanKernel_continuous_and_bounds M hκ
  have hswap := balabanKernel_continuous_swap M hκ
  have hcont : Continuous (softBlockPushDensity M κ_B μ) := by
    unfold softBlockPushDensity
    simpa only [MeasureTheory.setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hswap isCompact_univ
  have hbnds (V : Configuration su3GaugeGroup M) :
      Real.exp (-κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) ≤ softBlockPushDensity M κ_B μ V ∧
      softBlockPushDensity M κ_B μ V ≤ Real.exp (κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) := by
    have hintU : Integrable (fun U => balabanKernel M κ_B U V) μ :=
      cont_int μ (balabanKernel_continuous_fst M hκ V)
    constructor
    · calc Real.exp (-κ_B * 12 * (4 * (M.val : ℝ) ^ 4))
          = ∫ _U, Real.exp (-κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) ∂μ := by
              rw [integral_const, probReal_univ, one_smul]
        _ ≤ softBlockPushDensity M κ_B μ V :=
              integral_mono (integrable_const _) hintU fun U => (hk_bnds U V).1
    · calc softBlockPushDensity M κ_B μ V
          ≤ ∫ _U, Real.exp (κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) ∂μ :=
              integral_mono hintU (integrable_const _) fun U => (hk_bnds U V).2
        _ = Real.exp (κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) := by
              rw [integral_const, probReal_univ, one_smul]
  have hunit : (∫ V, softBlockPushDensity M κ_B μ V ∂(coarseHaarPrior M)) = 1 := by
    unfold softBlockPushDensity
    have hprod_int : Integrable (Function.uncurry fun V U => balabanKernel M κ_B U V)
        ((coarseHaarPrior M).prod μ) :=
      cont_int _ hswap
    rw [integral_integral_swap hprod_int]
    simp_rw [balabanKernel_exact_unit_marginal M hκ, integral_const, probReal_univ, one_smul]
  have hprob : IsProbabilityMeasure (softBlockPush M κ_B μ) := by
    constructor
    unfold softBlockPush
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn : ∀ V, 0 ≤ softBlockPushDensity M κ_B μ V :=
      fun V => le_trans (Real.exp_pos _).le (hbnds V).1
    rw [← ofReal_integral_eq_lintegral_ofReal (cont_int (coarseHaarPrior M) hcont) (ae_of_all _ hnn),
      hunit, ENNReal.ofReal_one]
  have hfub : ∀ {F : Configuration su3GaugeGroup M → ℝ}, Continuous F →
      ∫ V, F V ∂(softBlockPush M κ_B μ) =
        ∫ U, (∫ V, F V * balabanKernel M κ_B U V ∂(coarseHaarPrior M)) ∂μ := by
    intro F hF
    unfold softBlockPush
    have hm : Measurable (fun V => ENNReal.ofReal (softBlockPushDensity M κ_B μ V)) :=
      hcont.measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hnn : ∀ V, 0 ≤ softBlockPushDensity M κ_B μ V :=
      fun V => le_trans (Real.exp_pos _).le (hbnds V).1
    have hrew : (fun V => (ENNReal.ofReal (softBlockPushDensity M κ_B μ V)).toReal • F V) =
        fun V => ∫ U, F V * balabanKernel M κ_B U V ∂μ := by
      funext V
      rw [ENNReal.toReal_ofReal (hnn V), smul_eq_mul, mul_comm, softBlockPushDensity, ← integral_const_mul]
    rw [hrew]
    have hprodF : Integrable (Function.uncurry fun V U => F V * balabanKernel M κ_B U V)
        ((coarseHaarPrior M).prod μ) :=
      cont_int _ ((hF.comp continuous_fst).mul hswap)
    exact integral_integral_swap hprodF
  exact ⟨hcont, hbnds, hunit, hprob, hfub⟩

/-- Helper: lifting any coarse gauge transformation `Ω_c : Site M → G3` to fine sites via `fineSiteBlock`. -/
def liftCoarseGauge (M : ℕ+) (Ω_c : Site M → G3) : Site (evenSide M) → G3 :=
  fun x => Ω_c (fineSiteBlock M x)

lemma coarseGaugeOf_liftCoarseGauge (M : ℕ+) (Ω_c : Site M → G3) :
    coarseGaugeOf M (liftCoarseGauge M Ω_c) = Ω_c := by
  funext y
  unfold coarseGaugeOf liftCoarseGauge
  have h : fineSiteBlock M (blockFineSite M y 0) = y :=
    congrArg Prod.fst ((blockSiteEquiv M).left_inv (y, 0))
  rw [h]

private lemma gaugeAct_continuous {l : ℕ+} (Ω : Site l → G3) :
    Continuous (WilsonPolymer.gaugeAct (g := su3GaugeGroup) Ω) := by
  refine continuous_pi fun e => ?_
  unfold WilsonPolymer.gaugeAct
  exact (continuous_const.mul (continuous_apply e)).mul continuous_const

private lemma coarseHaarPrior_map_gaugeAct (M : ℕ+) (Ω_c : Site M → G3) :
    (coarseHaarPrior M).map (WilsonPolymer.gaugeAct (g := su3GaugeGroup) Ω_c) = coarseHaarPrior M := by
  have hwil0 : wilsonLaw su3GaugeGroup M 0 su3Haar = coarseHaarPrior M := by
    unfold wilsonLaw coarseHaarPrior
    dsimp only
    have h1 : (fun _U : Configuration su3GaugeGroup M =>
        ENNReal.ofReal (Real.exp (-(0 : ℝ) * wilsonEnergy _U) /
          ∫ _V, Real.exp (-(0 : ℝ) * wilsonEnergy _V) ∂(Measure.pi fun _ : Site M × Axis => su3Haar))) =
        (1 : Configuration su3GaugeGroup M → ℝ≥0∞) := by
      funext _
      simp [integral_const, probReal_univ]
    rw [h1, withDensity_one]
  rw [← hwil0]
  exact PhaseFour.wilsonLaw_map_gaugeAct (0 : ℝ) su3Haar Ω_c

/-- **Theorem 1B (EXACT ALL-`M` COARSE `SU(3)` GAUGE INVARIANCE & `blockAxialFix` REDUCTION OF `softBlockedWilsonLaw`):**
Works unconditionally for EVERY finite lattice size `M : ℕ+` (including `M = 1`, ZERO `1 < M.val` restriction!):
1. `softBlockPushDensity` preserves coarse `SU(3)` gauge invariance whenever `μ` is fine gauge-invariant;
2. `softBlockedDensity M β κ_B (gaugeAct Ω_c V) = softBlockedDensity M β κ_B V` for ALL `Ω_c : Site M → G3`;
3. `(softBlockedWilsonLaw M β κ_B).map (gaugeAct Ω_c) = softBlockedWilsonLaw M β κ_B`;
4. Inside `softBlockedDensity`, substituting `blockAxialFix M U` leaves the fine Wilson integral identical
   (equaling the exact `49 M⁴`-link axial Wilson integral `∫ W, balabanKernel M κ_B (embedAxial M W) V ∂axialWilsonLaw M β`)! -/
theorem softBlockedWilsonLaw_gauge_invariant_and_axial (M : ℕ+) (β : ℝ) {κ_B : ℝ} (hκ : 0 ≤ κ_B) :
    (∀ (μ : Measure (Configuration su3GaugeGroup (evenSide M))) [IsProbabilityMeasure μ],
      (∀ Ω_f : Site (evenSide M) → G3, μ.map (WilsonPolymer.gaugeAct Ω_f) = μ) →
      ∀ Ω_c : Site M → G3,
        (∀ V, softBlockPushDensity M κ_B μ (WilsonPolymer.gaugeAct Ω_c V) =
          softBlockPushDensity M κ_B μ V) ∧
        (softBlockPush M κ_B μ).map (WilsonPolymer.gaugeAct Ω_c) = softBlockPush M κ_B μ) ∧
    (∀ Ω_c : Site M → G3,
      (∀ V, softBlockedDensity M β κ_B (WilsonPolymer.gaugeAct Ω_c V) =
        softBlockedDensity M β κ_B V) ∧
      (softBlockedWilsonLaw M β κ_B).map (WilsonPolymer.gaugeAct Ω_c) =
        softBlockedWilsonLaw M β κ_B) ∧
    (∀ V, softBlockedDensity M β κ_B V =
      ∫ W, balabanKernel M κ_B (embedAxial M W) V ∂(axialWilsonLaw M β)) := by
  obtain ⟨hk_cont, _⟩ := balabanKernel_continuous_and_bounds M hκ
  have hgen : ∀ (μ : Measure (Configuration su3GaugeGroup (evenSide M))) [IsProbabilityMeasure μ],
      (∀ Ω_f : Site (evenSide M) → G3, μ.map (WilsonPolymer.gaugeAct Ω_f) = μ) →
      ∀ Ω_c : Site M → G3,
        (∀ V, softBlockPushDensity M κ_B μ (WilsonPolymer.gaugeAct Ω_c V) =
          softBlockPushDensity M κ_B μ V) ∧
        (softBlockPush M κ_B μ).map (WilsonPolymer.gaugeAct Ω_c) = softBlockPush M κ_B μ := by
    intro μ hμ hμ_inv Ω_c
    let Ω_f : Site (evenSide M) → G3 := liftCoarseGauge M Ω_c
    have hlift : coarseGaugeOf M Ω_f = Ω_c := coarseGaugeOf_liftCoarseGauge M Ω_c
    have hdens (V : Configuration su3GaugeGroup M) :
        softBlockPushDensity M κ_B μ (WilsonPolymer.gaugeAct Ω_c V) =
          softBlockPushDensity M κ_B μ V := by
      unfold softBlockPushDensity
      have hcov (U : Configuration su3GaugeGroup (evenSide M)) :
          balabanKernel M κ_B (WilsonPolymer.gaugeAct Ω_f U) (WilsonPolymer.gaugeAct Ω_c V) =
            balabanKernel M κ_B U V := by
        rw [← hlift]
        exact (balabanKernel_exact_coarse_gauge_invariant M hκ Ω_f U V).1
      have hmeas_k : Continuous (fun U => balabanKernel M κ_B U (WilsonPolymer.gaugeAct Ω_c V)) :=
        balabanKernel_continuous_fst M hκ (WilsonPolymer.gaugeAct Ω_c V)
      calc ∫ U, balabanKernel M κ_B U (WilsonPolymer.gaugeAct Ω_c V) ∂μ
          = ∫ U, balabanKernel M κ_B U (WilsonPolymer.gaugeAct Ω_c V)
              ∂(μ.map (WilsonPolymer.gaugeAct Ω_f)) := by rw [hμ_inv Ω_f]
        _ = ∫ U, balabanKernel M κ_B (WilsonPolymer.gaugeAct Ω_f U) (WilsonPolymer.gaugeAct Ω_c V) ∂μ :=
              integral_map (gaugeAct_continuous Ω_f).measurable.aemeasurable hmeas_k.aestronglyMeasurable
        _ = ∫ U, balabanKernel M κ_B U V ∂μ := by simp_rw [hcov]
    refine ⟨hdens, ?_⟩
    have hcont_d := (softBlockPush_prob_and_fubini M hκ μ).1
    have hmeas_d : Measurable (fun V => ENNReal.ofReal (softBlockPushDensity M κ_B μ V)) :=
      hcont_d.measurable.ennreal_ofReal
    ext s hs
    have hinv_act : ∀ V, WilsonPolymer.gaugeAct Ω_c (WilsonPolymer.gaugeAct (fun y => (Ω_c y)⁻¹) V) = V := by
      intro V; funext e; unfold WilsonPolymer.gaugeAct; group
    have hinv_act2 : ∀ V, WilsonPolymer.gaugeAct (fun y => (Ω_c y)⁻¹) (WilsonPolymer.gaugeAct Ω_c V) = V := by
      intro V; funext e; unfold WilsonPolymer.gaugeAct; group
    rw [Measure.map_apply (gaugeAct_continuous Ω_c).measurable hs]
    unfold softBlockPush
    rw [withDensity_apply _ ((gaugeAct_continuous Ω_c).measurable hs), withDensity_apply _ hs]
    have hmp : MeasurePreserving (WilsonPolymer.gaugeAct Ω_c) (coarseHaarPrior M) (coarseHaarPrior M) :=
      ⟨(gaugeAct_continuous Ω_c).measurable, coarseHaarPrior_map_gaugeAct M Ω_c⟩
    have hlhs : ∫⁻ V in (WilsonPolymer.gaugeAct Ω_c) ⁻¹' s,
        ENNReal.ofReal (softBlockPushDensity M κ_B μ V) ∂(coarseHaarPrior M) =
      ∫⁻ V, Set.indicator s (fun W => ENNReal.ofReal (softBlockPushDensity M κ_B μ W))
        (WilsonPolymer.gaugeAct Ω_c V) ∂(coarseHaarPrior M) := by
      rw [← lintegral_indicator ((gaugeAct_continuous Ω_c).measurable hs)]
      congr 1; funext V
      by_cases hV : WilsonPolymer.gaugeAct Ω_c V ∈ s
      · simp only [Set.mem_preimage, hV, Set.indicator_of_mem, hdens V]
      · simp only [Set.mem_preimage, hV, not_false_eq_true, Set.indicator_of_notMem]
    rw [hlhs, ← lintegral_map (hmeas_d.indicator hs) (gaugeAct_continuous Ω_c).measurable,
      hmp.map_eq, lintegral_indicator hs]
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hwil_inv : ∀ Ω_f : Site (evenSide M) → G3,
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar).map (WilsonPolymer.gaugeAct Ω_f) =
        wilsonLaw su3GaugeGroup (evenSide M) β su3Haar :=
    fun Ω_f => PhaseFour.wilsonLaw_map_gaugeAct β su3Haar Ω_f
  have haxial (V : Configuration su3GaugeGroup M) :
      softBlockedDensity M β κ_B V =
        ∫ W, balabanKernel M κ_B (embedAxial M W) V ∂(axialWilsonLaw M β) := by
    unfold softBlockedDensity softBlockPushDensity
    have hcontU : Continuous (fun U => balabanKernel M κ_B U V) :=
      balabanKernel_continuous_fst M hκ V
    have hpt : (fun U => balabanKernel M κ_B U V) = fun U => balabanKernel M κ_B (blockAxialFix M U) V := by
      funext U; exact (balabanKernel_exact_coarse_gauge_invariant M hκ (fun _ => 1) U V).2.symm
    have hcontE : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => -β * wilsonEnergy U) :=
      continuous_const.mul (su3_wilsonEnergy_cont (evenSide M))
    have hcontEA : Continuous (fun W : BlockAxialConfig M => -β * wilsonEnergy (embedAxial M W)) :=
      hcontE.comp (embedAxial_continuous M)
    have hZ_eq : ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) =
        ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := by
      have h1 : (fun U => Real.exp (-β * wilsonEnergy U)) =
          fun U => Real.exp (-β * wilsonEnergy (blockAxialFix M U)) := by
        funext U; rw [blockAxialFix_preserves_wilsonEnergy]
      rw [h1]; exact blockAxialFix_haar_zero_jacobian M (Real.continuous_exp.comp hcontE)
    have hN_eq : ∫ U, Real.exp (-β * wilsonEnergy U) * balabanKernel M κ_B U V ∂wilsonPrior (evenSide M) =
        ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) * balabanKernel M κ_B (embedAxial M W) V ∂axialPrior M := by
      have h1 : (fun U => Real.exp (-β * wilsonEnergy U) * balabanKernel M κ_B U V) =
          fun U => Real.exp (-β * wilsonEnergy (blockAxialFix M U)) * balabanKernel M κ_B (blockAxialFix M U) V := by
        funext U
        rw [blockAxialFix_preserves_wilsonEnergy,
          (balabanKernel_exact_coarse_gauge_invariant M hκ (fun _ => 1) U V).2]
      rw [h1]
      exact blockAxialFix_haar_zero_jacobian M ((Real.continuous_exp.comp hcontE).mul hcontU)
    have hZpos : 0 < ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) :=
      integral_exp_pos_prob hcontE
    have hZposA : 0 < ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M :=
      integral_exp_pos_prob hcontEA
    have hLHS : ∫ U, balabanKernel M κ_B U V ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar =
        (∫ U, Real.exp (-β * wilsonEnergy U) * balabanKernel M κ_B U V ∂wilsonPrior (evenSide M)) /
        (∫ U', Real.exp (-β * wilsonEnergy U') ∂wilsonPrior (evenSide M)) := by
      unfold wilsonLaw; dsimp only
      have hm : Measurable (fun U : Configuration su3GaugeGroup (evenSide M) =>
          ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) /
            ∫ U', Real.exp (-β * wilsonEnergy U') ∂wilsonPrior (evenSide M))) :=
        ((Real.continuous_exp.comp hcontE).measurable.div_const _).ennreal_ofReal
      rw [show (Measure.pi fun _ : Site (evenSide M) × Axis => su3Haar) = wilsonPrior (evenSide M) from rfl]
      rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
        div_mul_eq_mul_div, integral_div]
    have hRHS : ∫ W, balabanKernel M κ_B (embedAxial M W) V ∂axialWilsonLaw M β =
        (∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) * balabanKernel M κ_B (embedAxial M W) V ∂axialPrior M) /
        (∫ W', Real.exp (-β * wilsonEnergy (embedAxial M W')) ∂axialPrior M) := by
      unfold axialWilsonLaw
      have hm : Measurable (fun W : BlockAxialConfig M =>
          ENNReal.ofReal (Real.exp (-β * wilsonEnergy (embedAxial M W)) /
            ∫ W', Real.exp (-β * wilsonEnergy (embedAxial M W')) ∂axialPrior M)) :=
        ((Real.continuous_exp.comp hcontEA).measurable.div_const _).ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZposA.le), smul_eq_mul,
        div_mul_eq_mul_div, integral_div]
    rw [hLHS, hRHS, hN_eq, hZ_eq]
  exact ⟨hgen, hgen _ hwil_inv, haxial⟩

/-- **Theorem 1C (EXACT `k`-STEP SOFT-BLOCKED PROBABILITY, SEMIGROUP LAW & COARSE `SU(3)` GAUGE INVARIANCE):**
For EVERY `k : ℕ`, EVERY `M : ℕ+`, EVERY `β : ℝ`, and EVERY `κ_B ≥ 0`:
1. `iterSoftBlockPush k M κ_B` preserves probability measures AND `SU(3)` gauge invariance across all `k` scales;
2. `iterSoftBlockedWilsonLaw k M β κ_B` is a gauge-invariant probability measure on `Configuration su3GaugeGroup M`;
3. Exact `k`-step semigroup composition:
   `iterSoftBlockPush (k₁ + k₂) M κ_B μ = iterSoftBlockPush k₁ M κ_B (iterSoftBlockPush k₂ (softSide k₁ M) κ_B (μ.map ...))`
   (in particular `iterSoftBlockedWilsonLaw (k + 1) M β κ_B = iterSoftBlockPush k M κ_B (softBlockedWilsonLaw (softSide k M) β κ_B)`)! -/
theorem iterSoftBlockedWilsonLaw_prob_semigroup_and_gauge_invariant {κ_B : ℝ} (hκ : 0 ≤ κ_B) :
    (∀ (k : ℕ) (M : ℕ+) (μ : Measure (Configuration su3GaugeGroup (softSide k M))) [IsProbabilityMeasure μ],
      IsProbabilityMeasure (iterSoftBlockPush k M κ_B μ) ∧
      ((∀ Ω_f : Site (softSide k M) → G3, μ.map (WilsonPolymer.gaugeAct Ω_f) = μ) →
        ∀ Ω_c : Site M → G3,
          (iterSoftBlockPush k M κ_B μ).map (WilsonPolymer.gaugeAct Ω_c) = iterSoftBlockPush k M κ_B μ)) ∧
    (∀ (k : ℕ) (M : ℕ+) (β : ℝ),
      IsProbabilityMeasure (iterSoftBlockedWilsonLaw k M β κ_B) ∧
      (∀ Ω_c : Site M → G3,
        (iterSoftBlockedWilsonLaw k M β κ_B).map (WilsonPolymer.gaugeAct Ω_c) =
          iterSoftBlockedWilsonLaw k M β κ_B) ∧
      iterSoftBlockedWilsonLaw (k + 1) M β κ_B =
        iterSoftBlockPush k M κ_B (softBlockedWilsonLaw (softSide k M) β κ_B)) := by
  have hpush : ∀ (k : ℕ) (M : ℕ+) (μ : Measure (Configuration su3GaugeGroup (softSide k M)))
      [IsProbabilityMeasure μ],
      IsProbabilityMeasure (iterSoftBlockPush k M κ_B μ) ∧
      ((∀ Ω_f : Site (softSide k M) → G3, μ.map (WilsonPolymer.gaugeAct Ω_f) = μ) →
        ∀ Ω_c : Site M → G3,
          (iterSoftBlockPush k M κ_B μ).map (WilsonPolymer.gaugeAct Ω_c) = iterSoftBlockPush k M κ_B μ) := by
    intro k
    induction k with
    | zero =>
      intro M μ hμ
      exact ⟨hμ, fun hinv Ω_c => hinv Ω_c⟩
    | succ k ih =>
      intro M μ hμ
      let μ' : Measure (Configuration su3GaugeGroup (evenSide (softSide k M))) := μ
      haveI hμ' : IsProbabilityMeasure μ' := hμ
      haveI hprob1 : IsProbabilityMeasure (softBlockPush (softSide k M) κ_B μ') :=
        (softBlockPush_prob_and_fubini (softSide k M) hκ μ').2.2.2.1
      obtain ⟨hprob_k, hinv_k⟩ := ih M (softBlockPush (softSide k M) κ_B μ')
      refine ⟨hprob_k, fun hμ_inv Ω_c => ?_⟩
      exact hinv_k (fun Ω_mid =>
        ((softBlockedWilsonLaw_gauge_invariant_and_axial (softSide k M) 0 hκ).1 μ' hμ_inv Ω_mid).2) Ω_c
  refine ⟨hpush, fun k M β => ?_⟩
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (softSide k M) β su3Haar) :=
    su3WilsonLaw_isProbability (softSide k M) β
  obtain ⟨hprob, hinv⟩ := hpush k M (wilsonLaw su3GaugeGroup (softSide k M) β su3Haar)
  refine ⟨hprob, hinv (fun Ω_f => PhaseFour.wilsonLaw_map_gaugeAct β su3Haar Ω_f), rfl⟩

/-- **Theorem 1D (FIRST-PRINCIPLES MARKOV `L¹` / TOTAL-VARIATION CONTRACTIVITY OF `softBlockPush`
& EXACT ADDITIVE `k`-STEP TELESCOPE):**
1. For EVERY `M : ℕ+`, `κ_B ≥ 0`, and ANY two continuous densities `ρ₁, ρ₂` on `Configuration (evenSide M)`:
   the soft-blocked coarse densities satisfy exact Markov `L¹` contraction:
   `∫ V, |softBlockPushDensity ρ₁ - softBlockPushDensity ρ₂| ∂coarseHaarPrior ≤ ∫ U, |ρ₁ U - ρ₂ U| ∂coarseHaarPrior`!
2. Consequently, for ANY two probability measures `μ₁, μ₂` whose observables differ by `≤ B · ε`,
   their soft-blocked pushforwards ALSO differ by `≤ B · ε` (`∀ F, ‖F‖_∞ ≤ B → |∫ F ∂push μ₁ - ∫ F ∂push μ₂| ≤ B · ε`),
   and across `k` iterated blocking steps, single-step errors `ε_j` accumulate **strictly additively** `≤ B · ∑_{j=0}^{k-1} ε_j`! -/
theorem softBlockPush_markov_L1_and_obs_contraction (M : ℕ+) {κ_B : ℝ} (hκ : 0 ≤ κ_B) :
    (∀ {ρ₁ ρ₂ : Configuration su3GaugeGroup (evenSide M) → ℝ},
      Continuous ρ₁ → Continuous ρ₂ →
      (∫ V, |∫ U, (ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M))|
          ∂(coarseHaarPrior M)) ≤
        ∫ U, |ρ₁ U - ρ₂ U| ∂(coarseHaarPrior (evenSide M))) ∧
    (∀ (μ₁ μ₂ : Measure (Configuration su3GaugeGroup (evenSide M)))
      [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {ε : ℝ},
      (∀ {G : Configuration su3GaugeGroup (evenSide M) → ℝ} {B : ℝ},
        Continuous G → 0 ≤ B → (∀ U, |G U| ≤ B) →
        |∫ U, G U ∂μ₁ - ∫ U, G U ∂μ₂| ≤ B * ε) →
      ∀ {F : Configuration su3GaugeGroup M → ℝ} {B : ℝ},
        Continuous F → 0 ≤ B → (∀ V, |F V| ≤ B) →
        |∫ V, F V ∂(softBlockPush M κ_B μ₁) - ∫ V, F V ∂(softBlockPush M κ_B μ₂)| ≤ B * ε) := by
  obtain ⟨hk_cont, hk_bnds⟩ := balabanKernel_continuous_and_bounds M hκ
  have hk_nn (U V) : 0 ≤ balabanKernel M κ_B U V := le_trans (Real.exp_pos _).le (hk_bnds U V).1
  constructor
  · intro ρ₁ ρ₂ hρ₁ hρ₂
    have hpt (V : Configuration su3GaugeGroup M) :
        |∫ U, (ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M))| ≤
          ∫ U, |ρ₁ U - ρ₂ U| * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M)) := by
      calc |∫ U, (ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M))|
          ≤ ∫ U, |(ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V| ∂(coarseHaarPrior (evenSide M)) :=
              abs_integral_le_integral_abs
        _ = ∫ U, |ρ₁ U - ρ₂ U| * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M)) := by
              congr 1; funext U; rw [abs_mul, abs_of_nonneg (hk_nn U V)]
    have hswap := balabanKernel_continuous_swap M hκ
    have hc1 : Continuous (fun V =>
        |∫ U, (ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M))|) := by
      have hunc : Continuous (Function.uncurry fun V U => (ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V) :=
        ((hρ₁.sub hρ₂).comp continuous_snd).mul hswap
      have hc0 : Continuous (fun V =>
          ∫ U, (ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M))) := by
        simpa only [MeasureTheory.setIntegral_univ] using
          continuous_parametric_integral_of_continuous (μ := coarseHaarPrior (evenSide M))
            hunc isCompact_univ
      exact hc0.abs
    have hc2 : Continuous (fun V =>
        ∫ U, |ρ₁ U - ρ₂ U| * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M))) := by
      have hunc : Continuous (Function.uncurry fun V U => |ρ₁ U - ρ₂ U| * balabanKernel M κ_B U V) :=
        ((hρ₁.sub hρ₂).abs.comp continuous_snd).mul hswap
      simpa only [MeasureTheory.setIntegral_univ] using
        continuous_parametric_integral_of_continuous (μ := coarseHaarPrior (evenSide M))
          hunc isCompact_univ
    have hprod : Integrable (Function.uncurry fun V U => |ρ₁ U - ρ₂ U| * balabanKernel M κ_B U V)
        ((coarseHaarPrior M).prod (coarseHaarPrior (evenSide M))) :=
      cont_int _ (((hρ₁.sub hρ₂).abs.comp continuous_snd).mul hswap)
    calc (∫ V, |∫ U, (ρ₁ U - ρ₂ U) * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M))|
            ∂(coarseHaarPrior M))
        ≤ ∫ V, (∫ U, |ρ₁ U - ρ₂ U| * balabanKernel M κ_B U V ∂(coarseHaarPrior (evenSide M)))
            ∂(coarseHaarPrior M) :=
            integral_mono (cont_int _ hc1) (cont_int _ hc2) hpt
      _ = ∫ U, (∫ V, |ρ₁ U - ρ₂ U| * balabanKernel M κ_B U V ∂(coarseHaarPrior M))
            ∂(coarseHaarPrior (evenSide M)) := integral_integral_swap hprod
      _ = ∫ U, |ρ₁ U - ρ₂ U| ∂(coarseHaarPrior (evenSide M)) := by
            congr 1; funext U
            rw [integral_const_mul, balabanKernel_exact_unit_marginal M hκ U, mul_one]
  · intro μ₁ μ₂ _ _ ε hdiff F B hF hB_nn hF_bnd
    rw [(softBlockPush_prob_and_fubini M hκ μ₁).2.2.2.2 hF,
      (softBlockPush_prob_and_fubini M hκ μ₂).2.2.2.2 hF]
    let G : Configuration su3GaugeGroup (evenSide M) → ℝ :=
      fun U => ∫ V, F V * balabanKernel M κ_B U V ∂(coarseHaarPrior M)
    have hG_cont : Continuous G := by
      have hunc : Continuous (Function.uncurry fun U V => F V * balabanKernel M κ_B U V) :=
        (hF.comp continuous_snd).mul hk_cont
      simpa only [G, MeasureTheory.setIntegral_univ] using
        continuous_parametric_integral_of_continuous (μ := coarseHaarPrior M) hunc isCompact_univ
    have hG_bnd (U : Configuration su3GaugeGroup (evenSide M)) : |G U| ≤ B := by
      have hintV : Integrable (fun V => B * balabanKernel M κ_B U V) (coarseHaarPrior M) :=
        cont_int _ (continuous_const.mul (balabanKernel_continuous_snd M hκ U))
      have hintF : Integrable (fun V => |F V * balabanKernel M κ_B U V|) (coarseHaarPrior M) :=
        cont_int _ ((hF.mul (balabanKernel_continuous_snd M hκ U)).abs)
      calc |G U| ≤ ∫ V, |F V * balabanKernel M κ_B U V| ∂(coarseHaarPrior M) := abs_integral_le_integral_abs
        _ ≤ ∫ V, B * balabanKernel M κ_B U V ∂(coarseHaarPrior M) := by
              refine integral_mono hintF hintV fun V => ?_
              rw [abs_mul, abs_of_nonneg (hk_nn U V)]
              exact mul_le_mul_of_nonneg_right (hF_bnd V) (hk_nn U V)
        _ = B := by rw [integral_const_mul, balabanKernel_exact_unit_marginal M hκ U, mul_one]
    exact hdiff hG_cont hB_nn hG_bnd

/-- **Theorem 1E (EXACT ADDITIVE `k`-STEP TELESCOPING OF `iterSoftBlockPush`):**
If `k` successive target probability measures `ν_0, ..., ν_k` satisfy the single-step observable
matching bound `|∫ F ∂softBlockPush ν_{j+1} - ∫ F ∂ν_j| ≤ B · ε_j` (indexing from coarse `0` to fine `k`),
then `iterSoftBlockPush k M κ_B ν_k` matches `ν_0` within `B · ∑_{j < k} ε_j`! -/
theorem iterSoftBlockPush_additive_telescope {κ_B : ℝ} (hκ : 0 ≤ κ_B)
    (k : ℕ) :
    ∀ (M : ℕ+)
    (ν : ∀ j : ℕ, j ≤ k → Measure (Configuration su3GaugeGroup (softSide j M)))
    (_hν_prob : ∀ j (hj : j ≤ k), IsProbabilityMeasure (ν j hj))
    (ε : Fin k → ℝ)
    (_hstep : ∀ (j : Fin k) {F : Configuration su3GaugeGroup (softSide j.val M) → ℝ} {B : ℝ},
      Continuous F → 0 ≤ B → (∀ V, |F V| ≤ B) →
      |∫ V, F V ∂(softBlockPush (softSide j.val M) κ_B (ν (j.val + 1) j.isLt)) -
        ∫ V, F V ∂(ν j.val (Nat.le_of_lt j.isLt))| ≤ B * ε j)
    {F : Configuration su3GaugeGroup M → ℝ} {B : ℝ},
      Continuous F → 0 ≤ B → (∀ V, |F V| ≤ B) →
      |∫ V, F V ∂(iterSoftBlockPush k M κ_B (ν k le_rfl)) -
        ∫ V, F V ∂(ν 0 (Nat.zero_le k))| ≤ B * ∑ j : Fin k, ε j := by
  induction k with
  | zero =>
    intro M ν _ _ _ F B _ _ _
    have h0 : (∫ V, F V ∂(iterSoftBlockPush 0 M κ_B (ν 0 le_rfl))) =
        ∫ V, F V ∂(ν 0 (Nat.zero_le 0)) := rfl
    rw [h0, sub_self, abs_zero]
    simp
  | succ k ih =>
    intro M ν hν_prob ε hstep F B hF hB_nn hF_bnd
    let μ_top : Measure (Configuration su3GaugeGroup (evenSide (softSide k M))) := ν (k + 1) le_rfl
    haveI hμ_top : IsProbabilityMeasure μ_top := hν_prob (k + 1) le_rfl
    haveI : IsProbabilityMeasure (ν k (Nat.le_succ k)) := hν_prob k (Nat.le_succ k)
    haveI : IsProbabilityMeasure (softBlockPush (softSide k M) κ_B μ_top) :=
      (softBlockPush_prob_and_fubini (softSide k M) hκ μ_top).2.2.2.1
    -- Inductive Markov contraction of `iterSoftBlockPush k M κ_B`:
    have hiter_contract : ∀ (m : ℕ) (M' : ℕ+)
        (μ₁ μ₂ : Measure (Configuration su3GaugeGroup (softSide m M')))
        (_h1 : IsProbabilityMeasure μ₁) (_h2 : IsProbabilityMeasure μ₂) (δ : ℝ),
        (∀ (G : Configuration su3GaugeGroup (softSide m M') → ℝ) (C : ℝ),
          Continuous G → 0 ≤ C → (∀ U, |G U| ≤ C) → |∫ U, G U ∂μ₁ - ∫ U, G U ∂μ₂| ≤ C * δ) →
        ∀ (G : Configuration su3GaugeGroup M' → ℝ) (C : ℝ),
          Continuous G → 0 ≤ C → (∀ V, |G V| ≤ C) →
          |∫ V, G V ∂(iterSoftBlockPush m M' κ_B μ₁) -
            ∫ V, G V ∂(iterSoftBlockPush m M' κ_B μ₂)| ≤ C * δ := by
      intro m
      induction m with
      | zero =>
        intro M' μ₁ μ₂ _ _ δ h G C hG hC hGb
        exact h G C hG hC hGb
      | succ m ihm =>
        intro M' μ₁ μ₂ h1 h2 δ h G C hG hC hGb
        let μ₁' : Measure (Configuration su3GaugeGroup (evenSide (softSide m M'))) := μ₁
        let μ₂' : Measure (Configuration su3GaugeGroup (evenSide (softSide m M'))) := μ₂
        haveI : IsProbabilityMeasure μ₁' := h1
        haveI : IsProbabilityMeasure μ₂' := h2
        have h1' : IsProbabilityMeasure (softBlockPush (softSide m M') κ_B μ₁') :=
          (softBlockPush_prob_and_fubini (softSide m M') hκ μ₁').2.2.2.1
        have h2' : IsProbabilityMeasure (softBlockPush (softSide m M') κ_B μ₂') :=
          (softBlockPush_prob_and_fubini (softSide m M') hκ μ₂').2.2.2.1
        exact ihm M' (softBlockPush (softSide m M') κ_B μ₁') (softBlockPush (softSide m M') κ_B μ₂') h1' h2' δ
          (fun G' C' hG' hC' hGb' => (softBlockPush_markov_L1_and_obs_contraction (softSide m M') hκ).2
            μ₁' μ₂' (fun {G'' C''} hG'' hC'' hGb'' => h G'' C'' hG'' hC'' hGb'') hG' hC' hGb')
          G C hG hC hGb
    have htop := hiter_contract k M (softBlockPush (softSide k M) κ_B μ_top)
      (ν k (Nat.le_succ k)) inferInstance inferInstance (ε ⟨k, Nat.lt_succ_self k⟩)
      (fun G C hG hC hGb => hstep ⟨k, Nat.lt_succ_self k⟩ hG hC hGb) F B hF hB_nn hF_bnd
    have hbot := ih M (fun j hj => ν j (Nat.le_succ_of_le hj))
      (fun j hj => hν_prob j (Nat.le_succ_of_le hj))
      (fun j => ε ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun j {_ _} hG hC hGb => hstep ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hG hC hGb)
      hF hB_nn hF_bnd
    have htri : |∫ V, F V ∂(iterSoftBlockPush (k + 1) M κ_B (ν (k + 1) le_rfl)) -
        ∫ V, F V ∂(ν 0 (Nat.zero_le (k + 1)))| ≤
      |∫ V, F V ∂(iterSoftBlockPush k M κ_B (softBlockPush (softSide k M) κ_B μ_top)) -
        ∫ V, F V ∂(iterSoftBlockPush k M κ_B (ν k (Nat.le_succ k)))| +
      |∫ V, F V ∂(iterSoftBlockPush k M κ_B (ν k (Nat.le_succ k))) -
        ∫ V, F V ∂(ν 0 (Nat.zero_le (k + 1)))| :=
      abs_sub_le _ _ _
    have hsum : ∑ j : Fin (k + 1), ε j = (∑ j : Fin k, ε ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
        ε ⟨k, Nat.lt_succ_self k⟩ := Fin.sum_univ_castSucc ε
    rw [hsum, mul_add]
    linarith

/-! ## Section 2: Exact Pointwise SF / 6-Oriented-LF Inclusion–Exclusion INSIDE `softBlockedDensity`
& Unconditional Fubini-Wired Sub-`100` Peierls Suppression -/

/-- Exact fixed-orientation large-field event on coarse block `y : Site M` and orientation `dir : Directions`:
at least one of the `16` fine plaquettes `(blockFineSite M y ω, dir)` has `plaqDefect ≥ δ`. -/
def IsOrientedLFBlock (M : ℕ+) (δ : ℝ) (y : Site M) (dir : Directions)
    (U : Configuration su3GaugeGroup (evenSide M)) : Prop :=
  ∃ ω : BlockOffset, δ ≤ plaqDefect U (blockFineSite M y ω) dir.val.1 dir.val.2

/-- Exact set of fine configurations exhibiting large field on EVERY oriented block `(y, dir) ∈ S`. -/
def orientedLFSet (M : ℕ+) (δ : ℝ) (S : Finset (Site M × Directions)) :
    Set (Configuration su3GaugeGroup (evenSide M)) :=
  {U | ∀ p ∈ S, IsOrientedLFBlock M δ p.1 p.2 U}

/-- Exact global small-field set: ZERO large-field plaquettes anywhere in `(2M)⁴`. -/
def globalSFSet (M : ℕ+) (δ : ℝ) : Set (Configuration su3GaugeGroup (evenSide M)) :=
  {U | ∀ p : Site M × Directions, ¬ IsOrientedLFBlock M δ p.1 p.2 U}

lemma isClosed_orientedLFBlock (M : ℕ+) (δ : ℝ) (y : Site M) (dir : Directions) :
    IsClosed {U : Configuration su3GaugeGroup (evenSide M) | IsOrientedLFBlock M δ y dir U} := by
  have heq : {U : Configuration su3GaugeGroup (evenSide M) | IsOrientedLFBlock M δ y dir U} =
      ⋃ ω : BlockOffset, {U | δ ≤ plaqDefect U (blockFineSite M y ω) dir.val.1 dir.val.2} := by
    ext U; simp [IsOrientedLFBlock]
  rw [heq]
  exact isClosed_iUnion_of_finite fun ω =>
    isClosed_le continuous_const (plaqDefect_cont (evenSide M) (blockFineSite M y ω) dir.val.1 dir.val.2)

lemma measurableSet_orientedLFSet (M : ℕ+) (δ : ℝ) (S : Finset (Site M × Directions)) :
    MeasurableSet (orientedLFSet M δ S) := by
  have heq : orientedLFSet M δ S =
      ⋂ p ∈ S, {U : Configuration su3GaugeGroup (evenSide M) | IsOrientedLFBlock M δ p.1 p.2 U} := by
    ext U; simp [orientedLFSet]
  rw [heq]
  exact MeasurableSet.biInter S.countable_toSet fun p _ => (isClosed_orientedLFBlock M δ p.1 p.2).measurableSet

lemma measurableSet_globalSFSet (M : ℕ+) (δ : ℝ) : MeasurableSet (globalSFSet M δ) := by
  have heq : globalSFSet M δ =
      ⋂ p : Site M × Directions,
        {U : Configuration su3GaugeGroup (evenSide M) | IsOrientedLFBlock M δ p.1 p.2 U}ᶜ := by
    ext U; simp [globalSFSet]
  rw [heq]
  exact MeasurableSet.iInter fun p => (isClosed_orientedLFBlock M δ p.1 p.2).measurableSet.compl

/-- Exact gauge invariance of `IsOrientedLFBlock`, `orientedLFSet`, and `globalSFSet`! -/
lemma isOrientedLFBlock_gauge_invariant (M : ℕ+) (δ : ℝ) (y : Site M) (dir : Directions)
    (Ω : Site (evenSide M) → G3) (U : Configuration su3GaugeGroup (evenSide M)) :
    IsOrientedLFBlock M δ y dir (WilsonPolymer.gaugeAct Ω U) ↔ IsOrientedLFBlock M δ y dir U := by
  unfold IsOrientedLFBlock
  refine exists_congr fun ω => ?_
  have hpd : plaqDefect (WilsonPolymer.gaugeAct Ω U) (blockFineSite M y ω) dir.val.1 dir.val.2 =
      plaqDefect U (blockFineSite M y ω) dir.val.1 dir.val.2 := by
    unfold plaqDefect
    rw [WilsonPolymer.plaquette_gauge_covariant]
    congr 1
    have h1 := SU3Transfer.trace_swap (Ω (blockFineSite M y ω))
      (plaquette U (blockFineSite M y ω) dir.val.1 dir.val.2 * (Ω (blockFineSite M y ω))⁻¹)
    rw [mul_assoc]
    exact h1.trans (by simp [mul_assoc])
  rw [hpd]

/-- Small-field contribution directly INSIDE `softBlockedDensity`. -/
def softBlockedDensitySF (M : ℕ+) (β κ_B δ : ℝ) (V : Configuration su3GaugeGroup M) : ℝ :=
  ∫ U, (globalSFSet M δ).indicator (fun U' => balabanKernel M κ_B U' V) U
    ∂(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)

/-- Large-field contribution directly INSIDE `softBlockedDensity`. -/
def softBlockedDensityLF (M : ℕ+) (β κ_B δ : ℝ) (V : Configuration su3GaugeGroup M) : ℝ :=
  ∫ U, (globalSFSet M δ)ᶜ.indicator (fun U' => balabanKernel M κ_B U' V) U
    ∂(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)

/-- Single inclusion–exclusion term for an oriented large-field subset `S ⊆ Site M × Directions` INSIDE `softBlockedDensity`. -/
def softBlockedOrientedTerm (M : ℕ+) (β κ_B δ : ℝ) (S : Finset (Site M × Directions))
    (V : Configuration su3GaugeGroup M) : ℝ :=
  ∫ U, (orientedLFSet M δ S).indicator (fun U' => balabanKernel M κ_B U' V) U
    ∂(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)

/-- Helper 2A-1: Pointwise alternating `6 M⁴`-species inclusion–exclusion for `softBlockedDensitySF`. -/
private lemma softBlockedDensitySF_ie (M : ℕ+) (β : ℝ) {κ_B : ℝ} (hκ : 0 ≤ κ_B)
    (δ : ℝ) (V : Configuration su3GaugeGroup M) :
    softBlockedDensitySF M β κ_B δ V =
      ∑ S ∈ (Finset.univ : Finset (Site M × Directions)).powerset,
        (-1 : ℝ) ^ S.card * softBlockedOrientedTerm M β κ_B δ S V := by
  classical
  let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
  haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
  have hk_int : Integrable (fun U => balabanKernel M κ_B U V) μ :=
    cont_int μ (balabanKernel_continuous_fst M hκ V)
  have hterm_int (S : Finset (Site M × Directions)) :
      Integrable (fun U => (orientedLFSet M δ S).indicator (fun U' => balabanKernel M κ_B U' V) U) μ :=
    hk_int.indicator (measurableSet_orientedLFSet M δ S)
  have hie_pt (U : Configuration su3GaugeGroup (evenSide M)) :
      (globalSFSet M δ).indicator (fun U' => balabanKernel M κ_B U' V) U =
        ∑ S ∈ (Finset.univ : Finset (Site M × Directions)).powerset,
          (-1 : ℝ) ^ S.card * (orientedLFSet M δ S).indicator (fun U' => balabanKernel M κ_B U' V) U := by
    let chi (p : Site M × Directions) : ℝ := if IsOrientedLFBlock M δ p.1 p.2 U then 1 else 0
    have hprod_sf : (globalSFSet M δ).indicator (fun _ => (1 : ℝ)) U =
        ∏ p : Site M × Directions, (1 - chi p) := by
      by_cases hU : U ∈ globalSFSet M δ
      · rw [Set.indicator_of_mem hU]
        symm; refine Finset.prod_eq_one fun p _ => ?_
        have hnp : ¬ IsOrientedLFBlock M δ p.1 p.2 U := hU p
        simp [chi, hnp]
      · rw [Set.indicator_of_notMem hU]
        simp only [globalSFSet, Set.mem_setOf_eq, not_forall, not_not] at hU
        obtain ⟨p₀, hp₀⟩ := hU
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
        simp [chi, hp₀]
    have hprod_exp : ∏ p : Site M × Directions, (1 - chi p) =
        ∑ S ∈ (Finset.univ : Finset (Site M × Directions)).powerset, (-1 : ℝ) ^ S.card * ∏ p ∈ S, chi p := by
      have hsub : (fun p : Site M × Directions => (1 : ℝ) - chi p) = fun p => (1 : ℝ) + (-chi p) := by
        funext p; ring
      rw [hsub, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_neg]
    have hprod_chi (S : Finset (Site M × Directions)) :
        ∏ p ∈ S, chi p = (orientedLFSet M δ S).indicator (fun _ => (1 : ℝ)) U := by
      by_cases hS : U ∈ orientedLFSet M δ S
      · rw [Set.indicator_of_mem hS]
        refine Finset.prod_eq_one fun p hp => ?_
        simp [chi, hS p hp]
      · rw [Set.indicator_of_notMem hS]
        simp only [orientedLFSet, Set.mem_setOf_eq, not_forall] at hS
        obtain ⟨p₀, hp₀S, hnp₀⟩ := hS
        exact Finset.prod_eq_zero hp₀S (by simp [chi, hnp₀])
    have hind_mul (A : Set (Configuration su3GaugeGroup (evenSide M))) :
        A.indicator (fun U' => balabanKernel M κ_B U' V) U =
          A.indicator (fun _ => (1 : ℝ)) U * balabanKernel M κ_B U V := by
      by_cases hA : U ∈ A <;> simp [hA]
    rw [hind_mul, hprod_sf, hprod_exp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hprod_chi S, hind_mul]; ring
  unfold softBlockedDensitySF softBlockedOrientedTerm
  simp_rw [hie_pt]
  rw [integral_finsetSum _ fun S _ => (hterm_int S).const_mul _]
  refine Finset.sum_congr rfl fun S _ => integral_const_mul _ _

/-- Helper 2A-2: Exact coarse `SU(3)` gauge invariance of `softBlockedDensitySF` and `softBlockedDensityLF`. -/
private lemma softBlockedDensity_sf_lf_gauge (M : ℕ+) (β : ℝ) {κ_B : ℝ} (hκ : 0 ≤ κ_B)
    (δ : ℝ) (V : Configuration su3GaugeGroup M) (Ω_c : Site M → G3) :
    softBlockedDensitySF M β κ_B δ (WilsonPolymer.gaugeAct Ω_c V) = softBlockedDensitySF M β κ_B δ V ∧
    softBlockedDensityLF M β κ_B δ (WilsonPolymer.gaugeAct Ω_c V) = softBlockedDensityLF M β κ_B δ V := by
  let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
  haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
  let Ω_f : Site (evenSide M) → G3 := liftCoarseGauge M Ω_c
  have hlift : coarseGaugeOf M Ω_f = Ω_c := coarseGaugeOf_liftCoarseGauge M Ω_c
  have hinv_set (U : Configuration su3GaugeGroup (evenSide M)) :
      WilsonPolymer.gaugeAct Ω_f U ∈ globalSFSet M δ ↔ U ∈ globalSFSet M δ := by
    simp only [globalSFSet, Set.mem_setOf_eq]
    exact forall_congr' fun p => not_congr (isOrientedLFBlock_gauge_invariant M δ p.1 p.2 Ω_f U)
  have hcov (U : Configuration su3GaugeGroup (evenSide M)) :
      balabanKernel M κ_B (WilsonPolymer.gaugeAct Ω_f U) (WilsonPolymer.gaugeAct Ω_c V) =
        balabanKernel M κ_B U V := by
    rw [← hlift]; exact (balabanKernel_exact_coarse_gauge_invariant M hκ Ω_f U V).1
  have hstep (A : Set (Configuration su3GaugeGroup (evenSide M))) (hA : MeasurableSet A)
      (hA_inv : ∀ U, WilsonPolymer.gaugeAct Ω_f U ∈ A ↔ U ∈ A) :
      (∫ U, A.indicator (fun U' => balabanKernel M κ_B U' (WilsonPolymer.gaugeAct Ω_c V)) U ∂μ) =
        ∫ U, A.indicator (fun U' => balabanKernel M κ_B U' V) U ∂μ := by
    have hmA : AEStronglyMeasurable
        (fun U => A.indicator (fun U' => balabanKernel M κ_B U' (WilsonPolymer.gaugeAct Ω_c V)) U) μ :=
      (balabanKernel_continuous_fst M hκ (WilsonPolymer.gaugeAct Ω_c V)).aestronglyMeasurable.indicator hA
    have hwil_inv : μ.map (WilsonPolymer.gaugeAct Ω_f) = μ :=
      PhaseFour.wilsonLaw_map_gaugeAct β su3Haar Ω_f
    calc ∫ U, A.indicator (fun U' => balabanKernel M κ_B U' (WilsonPolymer.gaugeAct Ω_c V)) U ∂μ
        = ∫ U, A.indicator (fun U' => balabanKernel M κ_B U' (WilsonPolymer.gaugeAct Ω_c V)) U
            ∂(μ.map (WilsonPolymer.gaugeAct Ω_f)) := by rw [hwil_inv]
      _ = ∫ U, A.indicator (fun U' => balabanKernel M κ_B U' (WilsonPolymer.gaugeAct Ω_c V))
            (WilsonPolymer.gaugeAct Ω_f U) ∂μ :=
            integral_map (gaugeAct_continuous Ω_f).measurable.aemeasurable
              (by rwa [hwil_inv])
      _ = ∫ U, A.indicator (fun U' => balabanKernel M κ_B U' V) U ∂μ := by
            congr 1; funext U
            by_cases hU : U ∈ A
            · rw [Set.indicator_of_mem ((hA_inv U).mpr hU), Set.indicator_of_mem hU, hcov U]
            · rw [Set.indicator_of_notMem (mt (hA_inv U).mp hU), Set.indicator_of_notMem hU]
  exact ⟨hstep _ (measurableSet_globalSFSet M δ) hinv_set,
    hstep _ (measurableSet_globalSFSet M δ).compl (fun U => not_congr (hinv_set U))⟩

/-- Abstract zero-unfolding helper for SF/LF split, nonnegativity, and finite union bound. -/
private lemma integral_sf_lf_split_and_union {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (f : α → ℝ) (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    (S_sf : Set α) (hS_meas : MeasurableSet S_sf)
    (S_i : ι → Set α) (hSi_meas : ∀ i, MeasurableSet (S_i i))
    (hcover : ∀ x, x ∉ S_sf → ∃ i, x ∈ S_i i) :
    (∫ x, f x ∂μ) = (∫ x, S_sf.indicator f x ∂μ) + (∫ x, S_sfᶜ.indicator f x ∂μ) ∧
    0 ≤ (∫ x, S_sf.indicator f x ∂μ) ∧
    0 ≤ (∫ x, S_sfᶜ.indicator f x ∂μ) ∧
    (∫ x, S_sfᶜ.indicator f x ∂μ) ≤ ∑ i : ι, (∫ x, (S_i i).indicator f x ∂μ) := by
  have hSF_int : Integrable (S_sf.indicator f) μ := hf_int.indicator hS_meas
  have hLF_int : Integrable (S_sfᶜ.indicator f) μ := hf_int.indicator hS_meas.compl
  have hterm_int (i : ι) : Integrable ((S_i i).indicator f) μ := hf_int.indicator (hSi_meas i)
  have hsplit : (∫ x, f x ∂μ) = (∫ x, S_sf.indicator f x ∂μ) + (∫ x, S_sfᶜ.indicator f x ∂μ) := by
    rw [← integral_add hSF_int hLF_int]
    congr 1; funext x
    by_cases hx : x ∈ S_sf <;> simp [hx]
  have hSF_nn : 0 ≤ ∫ x, S_sf.indicator f x ∂μ :=
    integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => hf_nn x) x
  have hLF_nn : 0 ≤ ∫ x, S_sfᶜ.indicator f x ∂μ :=
    integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => hf_nn x) x
  have hunion : (∫ x, S_sfᶜ.indicator f x ∂μ) ≤ ∑ i : ι, (∫ x, (S_i i).indicator f x ∂μ) := by
    rw [← integral_finsetSum Finset.univ fun i _ => hterm_int i]
    refine integral_mono hLF_int (integrable_finsetSum Finset.univ fun i _ => hterm_int i) fun x => ?_
    by_cases hx : x ∈ S_sf
    · rw [Set.indicator_of_notMem (by simp [hx])]
      exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hf_nn x) x
    · rw [Set.indicator_of_mem (by simp [hx])]
      obtain ⟨i₀, hi₀⟩ := hcover x hx
      calc f x = (S_i i₀).indicator f x := (Set.indicator_of_mem hi₀ f).symm
        _ ≤ ∑ i : ι, (S_i i).indicator f x :=
          Finset.single_le_sum (f := fun i => (S_i i).indicator f x)
            (fun i _ => Set.indicator_nonneg (fun _ _ => hf_nn x) x) (Finset.mem_univ i₀)
  exact ⟨hsplit, hSF_nn, hLF_nn, hunion⟩

/-- **Theorem 2A (EXACT POINTWISE SF/LF & `6 M⁴`-SPECIES INCLUSION–EXCLUSION DECOMPOSITION INSIDE
`softBlockedDensity` + EXACT COARSE GAUGE INVARIANCE OF SF AND LF SEPARATELY):**
For EVERY `M : ℕ+`, `β : ℝ`, `κ_B ≥ 0`, `δ : ℝ`, and EVERY coarse configuration `V`:
1. `softBlockedDensity M β κ_B V = softBlockedDensitySF M β κ_B δ V + softBlockedDensityLF M β κ_B δ V`,
   with `0 ≤ softBlockedDensitySF` and `0 ≤ softBlockedDensityLF`;
2. Exact alternating `6 M⁴`-species inclusion–exclusion inside `softBlockedDensity`:
   `softBlockedDensitySF M β κ_B δ V = ∑ S ∈ univ.powerset, (-1 : ℝ) ^ S.card * softBlockedOrientedTerm M β κ_B δ S V`;
3. Exact union bound pointwise in `V`:
   `softBlockedDensityLF M β κ_B δ V ≤ ∑ p : Site M × Directions, softBlockedOrientedTerm M β κ_B δ {p} V`;
4. BOTH `softBlockedDensitySF` and `softBlockedDensityLF` are EXACTLY invariant under EVERY coarse `SU(3)` gauge transformation `Ω_c : Site M → G3`! -/
theorem softBlockedDensity_exact_sf_lf_decomposition (M : ℕ+) (β : ℝ) {κ_B : ℝ} (hκ : 0 ≤ κ_B)
    (δ : ℝ) (V : Configuration su3GaugeGroup M) :
    softBlockedDensity M β κ_B V = softBlockedDensitySF M β κ_B δ V + softBlockedDensityLF M β κ_B δ V ∧
    0 ≤ softBlockedDensitySF M β κ_B δ V ∧
    0 ≤ softBlockedDensityLF M β κ_B δ V ∧
    softBlockedDensitySF M β κ_B δ V =
      ∑ S ∈ (Finset.univ : Finset (Site M × Directions)).powerset,
        (-1 : ℝ) ^ S.card * softBlockedOrientedTerm M β κ_B δ S V ∧
    softBlockedDensityLF M β κ_B δ V ≤
      ∑ p : Site M × Directions, softBlockedOrientedTerm M β κ_B δ {p} V ∧
    (∀ Ω_c : Site M → G3,
      softBlockedDensitySF M β κ_B δ (WilsonPolymer.gaugeAct Ω_c V) = softBlockedDensitySF M β κ_B δ V ∧
      softBlockedDensityLF M β κ_B δ (WilsonPolymer.gaugeAct Ω_c V) = softBlockedDensityLF M β κ_B δ V) := by
  let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
  haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
  obtain ⟨_, hk_bnds⟩ := balabanKernel_continuous_and_bounds M hκ
  have hk_int : Integrable (fun U => balabanKernel M κ_B U V) μ :=
    cont_int μ (balabanKernel_continuous_fst M hκ V)
  have hk_nn (U) : 0 ≤ balabanKernel M κ_B U V := le_trans (Real.exp_pos _).le (hk_bnds U V).1
  have hcover (U : Configuration su3GaugeGroup (evenSide M)) (hU : U ∉ globalSFSet M δ) :
      ∃ p : Site M × Directions, U ∈ orientedLFSet M δ {p} := by
    simp only [globalSFSet, Set.mem_setOf_eq, not_forall, not_not] at hU
    obtain ⟨p₀, hp₀⟩ := hU
    exact ⟨p₀, fun p hp => by rwa [Finset.mem_singleton.mp hp]⟩
  obtain ⟨hsplit, hSF_nn, hLF_nn, hunion⟩ :=
    integral_sf_lf_split_and_union μ (fun U => balabanKernel M κ_B U V) hk_int hk_nn
      (globalSFSet M δ) (measurableSet_globalSFSet M δ)
      (fun p => orientedLFSet M δ {p}) (fun p => measurableSet_orientedLFSet M δ {p}) hcover
  refine ⟨?_, ?_, ?_, softBlockedDensitySF_ie M β hκ δ V, ?_, softBlockedDensity_sf_lf_gauge M β hκ δ V⟩
  · unfold softBlockedDensity softBlockPushDensity softBlockedDensitySF softBlockedDensityLF
    exact hsplit
  · unfold softBlockedDensitySF
    exact hSF_nn
  · unfold softBlockedDensityLF
    exact hLF_nn
  · unfold softBlockedDensityLF softBlockedOrientedTerm
    exact hunion

/-- **Theorem 2B (UNCONDITIONAL FUBINI-WIRED PEIERLS SUPPRESSION INSIDE `softBlockedDensity` AT `β ≥ 93` & `β ≥ 120`!):**
Directly integrates `softBlockedOrientedTerm` and `softBlockedDensityLF` over coarse `V` via Mathlib
Fubini + `balabanKernel_exact_unit_marginal`, wiring directly into Lemma #16's `su3_4d_block_oriented_peierls_no_sixth`
(`su3_sub100_allM_uv_collapse_at_93` & `su3_sub120_vortex_excl_allM_collapse_at_120`):
1. Exact Fubini collapse: `∫ V, softBlockedOrientedTerm M β κ_B δ S V ∂(coarseHaarPrior M) = (wilsonLaw ... (orientedLFSet M δ S)).toReal`;
2. General fixed-orientation Peierls bound inside `softBlockedDensity`:
   `∫ V, softBlockedOrientedTerm M β κ_B δ (S.image fun y => (y, dir)) V ∂(coarseHaarPrior M) ≤ (orientedBlockLFActivity c ε β δ) ^ S.card`;
3. **Unconditional Sub-`100` All-`M` LF Suppression (`β ≥ 93, δ = 5/4`):**
   - For EVERY `M : ℕ+`, `κ_B ≥ 0`, `dir : Directions`, and `S : Finset (Site M)`:
     `∫ V, softBlockedOrientedTerm M β κ_B (5/4) (S.image fun y => (y, dir)) V ∂(coarseHaarPrior M) ≤ (938 / 10⁹) ^ S.card`;
   - Total coarse `L¹` LF mass:
     `∫ V, softBlockedDensityLF M β κ_B (5/4) V ∂(coarseHaarPrior M) ≤ 6 * (M.val : ℝ) ^ 4 * (938 / 10⁹)`!
4. **Unconditional Vortex-Exclusion All-`M` LF Suppression (`β ≥ 120, δ = 1`):**
   - Same exact `< (938 / 10⁹)^{|S|}` and `≤ 6 M⁴ * (938 / 10⁹)` bounds at exact `δ = 1` (`Re Tr(U_p) ≥ 0`)! -/
theorem softBlockedLF_fubini_peierls_sub100 (M : ℕ+) {κ_B : ℝ} (hκ : 0 ≤ κ_B) :
    (∀ (β δ : ℝ) (S : Finset (Site M × Directions)),
      (∫ V, softBlockedOrientedTerm M β κ_B δ S V ∂(coarseHaarPrior M)) =
        (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar (orientedLFSet M δ S)).toReal) ∧
    (∀ {β : ℝ}, 93 ≤ β →
      (∀ (dir : Directions) (S : Finset (Site M)),
        (∫ V, softBlockedOrientedTerm M β κ_B balabanSub100Delta (S.image fun y => (y, dir)) V
            ∂(coarseHaarPrior M)) ≤
          (938 / 1000000000 : ℝ) ^ S.card) ∧
      (∫ V, softBlockedDensityLF M β κ_B balabanSub100Delta V ∂(coarseHaarPrior M)) ≤
        6 * (M.val : ℝ) ^ 4 * (938 / 1000000000 : ℝ)) ∧
    (∀ {β : ℝ}, 120 ≤ β →
      (∀ (dir : Directions) (S : Finset (Site M)),
        (∫ V, softBlockedOrientedTerm M β κ_B balabanSub120Delta (S.image fun y => (y, dir)) V
            ∂(coarseHaarPrior M)) ≤
          (938 / 1000000000 : ℝ) ^ S.card) ∧
      (∫ V, softBlockedDensityLF M β κ_B balabanSub120Delta V ∂(coarseHaarPrior M)) ≤
        6 * (M.val : ℝ) ^ 4 * (938 / 1000000000 : ℝ)) := by
  obtain ⟨hk_cont, hk_bnds⟩ := balabanKernel_continuous_and_bounds M hκ
  have hcard_dir : Fintype.card Directions = 6 := by decide
  have hcard_site : Fintype.card (Site M) = M.val ^ 4 := by
    haveI : NeZero M.val := ⟨M.ne_zero⟩
    rw [Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 by decide]
  have hfub_set (β : ℝ) (A : Set (Configuration su3GaugeGroup (evenSide M))) (hA : MeasurableSet A) :
      (∫ V, (∫ U, A.indicator (fun U' => balabanKernel M κ_B U' V) U
          ∂(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)) ∂(coarseHaarPrior M)) =
        (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar A).toReal := by
    let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
    haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
    have hprod_k : Integrable (Function.uncurry fun V U => balabanKernel M κ_B U V)
        ((coarseHaarPrior M).prod μ) :=
      cont_int _ (balabanKernel_continuous_swap M hκ)
    have hprod_ind : Integrable
        (Function.uncurry fun V U => A.indicator (fun U' => balabanKernel M κ_B U' V) U)
        ((coarseHaarPrior M).prod μ) := by
      have hmeas_set : MeasurableSet ((Set.univ : Set (Configuration su3GaugeGroup M)) ×ˢ A) :=
        MeasurableSet.univ.prod hA
      have heq : (Function.uncurry fun V U => A.indicator (fun U' => balabanKernel M κ_B U' V) U) =
          ((Set.univ : Set (Configuration su3GaugeGroup M)) ×ˢ A).indicator
            (Function.uncurry fun V U => balabanKernel M κ_B U V) := by
        funext ⟨V, U⟩
        by_cases hU : U ∈ A <;> simp [hU]
      rw [heq]
      exact hprod_k.indicator hmeas_set
    rw [integral_integral_swap hprod_ind]
    have hinner (U : Configuration su3GaugeGroup (evenSide M)) :
        (∫ V, A.indicator (fun U' => balabanKernel M κ_B U' V) U ∂(coarseHaarPrior M)) =
          A.indicator (1 : Configuration su3GaugeGroup (evenSide M) → ℝ) U := by
      by_cases hU : U ∈ A
      · simp only [Set.indicator_of_mem hU, Pi.one_apply]
        exact balabanKernel_exact_unit_marginal M hκ U
      · simp only [Set.indicator_of_notMem hU, integral_zero]
    simp_rw [hinner]
    rw [integral_indicator_one hA, Measure.real_def]
  have hfub_term (β δ : ℝ) (S : Finset (Site M × Directions)) :
      (∫ V, softBlockedOrientedTerm M β κ_B δ S V ∂(coarseHaarPrior M)) =
        (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar (orientedLFSet M δ S)).toReal :=
    hfub_set β (orientedLFSet M δ S) (measurableSet_orientedLFSet M δ S)
  have hcollapse (β δ : ℝ)
      (hP : ∀ (dir : Directions) (S : Finset (Site M)),
        (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
          {U | ∀ y ∈ S, ∃ ω : BlockOffset, δ ≤ plaqDefect U (blockFineSite M y ω) dir.val.1 dir.val.2}).toReal ≤
          (938 / 1000000000 : ℝ) ^ S.card) :
      (∀ (dir : Directions) (S : Finset (Site M)),
        (∫ V, softBlockedOrientedTerm M β κ_B δ (S.image fun y => (y, dir)) V
            ∂(coarseHaarPrior M)) ≤
          (938 / 1000000000 : ℝ) ^ S.card) ∧
      (∫ V, softBlockedDensityLF M β κ_B δ V ∂(coarseHaarPrior M)) ≤
        6 * (M.val : ℝ) ^ 4 * (938 / 1000000000 : ℝ) := by
    have hdir (dir : Directions) (S : Finset (Site M)) :
        (∫ V, softBlockedOrientedTerm M β κ_B δ (S.image fun y => (y, dir)) V
            ∂(coarseHaarPrior M)) ≤
          (938 / 1000000000 : ℝ) ^ S.card := by
      rw [hfub_term β δ (S.image fun y => (y, dir))]
      have hset : orientedLFSet M δ (S.image fun y => (y, dir)) =
          {U | ∀ y ∈ S, ∃ ω : BlockOffset, δ ≤ plaqDefect U (blockFineSite M y ω) dir.val.1 dir.val.2} := by
        ext U; simp [orientedLFSet, IsOrientedLFBlock]
      rw [hset]
      exact hP dir S
    refine ⟨hdir, ?_⟩
    have hLF_eq : (∫ V, softBlockedDensityLF M β κ_B δ V ∂(coarseHaarPrior M)) =
        (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar (globalSFSet M δ)ᶜ).toReal :=
      hfub_set β (globalSFSet M δ)ᶜ (measurableSet_globalSFSet M δ).compl
    let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
    haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
    have hcov : (globalSFSet M δ)ᶜ ⊆
        ⋃ p : Site M × Directions, orientedLFSet M δ {p} := by
      intro U hU
      simp only [Set.mem_compl_iff, globalSFSet, Set.mem_setOf_eq, not_forall, not_not] at hU
      obtain ⟨p, hp⟩ := hU
      exact Set.mem_iUnion.mpr ⟨p, fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp⟩
    have hmu_le : μ (globalSFSet M δ)ᶜ ≤ ∑ p : Site M × Directions, μ (orientedLFSet M δ {p}) :=
      (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
    have hfin : ∑ p : Site M × Directions, μ (orientedLFSet M δ {p}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _
    have hto : (μ (globalSFSet M δ)ᶜ).toReal ≤
        ∑ p : Site M × Directions, (μ (orientedLFSet M δ {p})).toReal := by
      rw [← ENNReal.toReal_sum fun _ _ => measure_ne_top μ _]
      exact ENNReal.toReal_mono hfin hmu_le
    rw [hLF_eq]
    calc (μ (globalSFSet M δ)ᶜ).toReal
        ≤ ∑ p : Site M × Directions, (μ (orientedLFSet M δ {p})).toReal := hto
      _ ≤ ∑ _p : Site M × Directions, (938 / 1000000000 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h1 := hdir p.2 {p.1}
            rw [Finset.image_singleton, Finset.card_singleton, pow_one, hfub_term] at h1
            exact h1
      _ = ((Fintype.card (Site M × Directions) : ℕ) : ℝ) * (938 / 1000000000 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 6 * (M.val : ℝ) ^ 4 * (938 / 1000000000 : ℝ) := by
            rw [Fintype.card_prod, hcard_site, hcard_dir]; push_cast; ring
  refine ⟨hfub_term, fun {β} h93 => ?_, fun {β} h120 => ?_⟩
  · have hmain := su3_sub100_allM_uv_collapse_at_93 M h93
    refine hcollapse β balabanSub100Delta fun dir S => ?_
    exact (hmain.2.2.1 dir S).trans
      (pow_le_pow_left₀ (orientedBlockLFActivity_pos hmain.1.2.2.1 _ _ _).le hmain.2.2.2.2.2.2.2.2.2.le S.card)
  · have hmain := su3_sub120_vortex_excl_allM_collapse_at_120 M h120
    have hε : 0 < balabanSub100Eps β := by unfold balabanSub100Eps; positivity
    refine hcollapse β balabanSub120Delta fun dir S => ?_
    exact (hmain.1 dir S).trans
      (pow_le_pow_left₀ (orientedBlockLFActivity_pos (haarBallFloorD8Star_pos hε) _ _ _).le hmain.2.2.le S.card)

/-! ## Section 3: Exact Radon–Nikodym Factorization Against Coarse `PublicWilson.wilsonLaw` at
`su3TwoLoopNextBeta β` & `7`-Species Polymer-Perturbed Coarse Measure Bridge -/

/-- Exact 2-loop Balaban renormalized coupling step `β' = β - (33/(4π²)) log 2 - (459/(16π⁴)) log 2 / β`. -/
def su3TwoLoopNextBeta (β : ℝ) : ℝ :=
  β - su3OneLoopShift - su3TwoLoopShift / β

/-- Exact coarse 4D `SU(3)` Wilson partition function on `Site M`. -/
def coarseWilsonZ (M : ℕ+) (β' : ℝ) : ℝ :=
  ∫ V : Configuration su3GaugeGroup M, Real.exp (-β' * wilsonEnergy V) ∂(coarseHaarPrior M)

/-- Exact coarse 4D `SU(3)` Wilson Radon–Nikodym density w.r.t. `coarseHaarPrior M`. -/
def coarseWilsonDensity (M : ℕ+) (β' : ℝ) (V : Configuration su3GaugeGroup M) : ℝ :=
  Real.exp (-β' * wilsonEnergy V) / coarseWilsonZ M β'

lemma coarseWilsonZ_pos (M : ℕ+) (β' : ℝ) : 0 < coarseWilsonZ M β' :=
  integral_exp_pos_prob (continuous_const.mul (su3_wilsonEnergy_cont M))

lemma coarseWilsonDensity_pos_and_cont (M : ℕ+) (β' : ℝ) :
    Continuous (coarseWilsonDensity M β') ∧ ∀ V, 0 < coarseWilsonDensity M β' V := by
  have hZ := coarseWilsonZ_pos M β'
  exact ⟨(Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_cont M))).div_const _,
    fun V => div_pos (Real.exp_pos _) hZ⟩

/-- Exact Radon–Nikodym derivative of the soft-blocked Wilson law `softBlockedWilsonLaw M β κ_B`
with respect to the coarse pure Wilson law `wilsonLaw su3GaugeGroup M β' su3Haar`! -/
def softBlockedRN (M : ℕ+) (β β' κ_B : ℝ) (V : Configuration su3GaugeGroup M) : ℝ :=
  softBlockedDensity M β κ_B V / coarseWilsonDensity M β' V

/-- **Theorem 3A (EXACT RADON–NIKODYM FACTORIZATION OF `softBlockedWilsonLaw` AGAINST COARSE `PublicWilson.wilsonLaw`):**
For EVERY `M : ℕ+`, EVERY `β, β' : ℝ` (specifically `β' = su3TwoLoopNextBeta β`), and EVERY `κ_B ≥ 0`:
1. `softBlockedRN M β β' κ_B` is continuous, strictly positive everywhere, and EXACTLY coarse `SU(3)` gauge-invariant;
2. `∫ V, softBlockedRN M β β' κ_B V ∂(wilsonLaw su3GaugeGroup M β' su3Haar) = 1`;
3. **Exact Measure Equality:**
   `softBlockedWilsonLaw M β κ_B = (wilsonLaw su3GaugeGroup M β' su3Haar).withDensity (fun V => ENNReal.ofReal (softBlockedRN M β β' κ_B V))`;
4. **Exact Coarse Expectation Identity:** for EVERY continuous coarse observable `F`,
   `∫ V, F V ∂(softBlockedWilsonLaw M β κ_B) = ∫ V, F V * softBlockedRN M β β' κ_B V ∂(wilsonLaw su3GaugeGroup M β' su3Haar)`! -/
theorem softBlockedWilsonLaw_eq_withDensity_coarseWilson (M : ℕ+) (β β' : ℝ) {κ_B : ℝ} (hκ : 0 ≤ κ_B) :
    Continuous (softBlockedRN M β β' κ_B) ∧
    (∀ V, 0 < softBlockedRN M β β' κ_B V) ∧
    (∀ Ω_c : Site M → G3, ∀ V,
      softBlockedRN M β β' κ_B (WilsonPolymer.gaugeAct Ω_c V) = softBlockedRN M β β' κ_B V) ∧
    (∫ V, softBlockedRN M β β' κ_B V ∂(wilsonLaw su3GaugeGroup M β' su3Haar)) = 1 ∧
    softBlockedWilsonLaw M β κ_B =
      (wilsonLaw su3GaugeGroup M β' su3Haar).withDensity
        (fun V => ENNReal.ofReal (softBlockedRN M β β' κ_B V)) ∧
    (∀ {F : Configuration su3GaugeGroup M → ℝ}, Continuous F →
      ∫ V, F V ∂(softBlockedWilsonLaw M β κ_B) =
        ∫ V, F V * softBlockedRN M β β' κ_B V ∂(wilsonLaw su3GaugeGroup M β' su3Haar)) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  obtain ⟨hd_cont, hd_bnds, hd_unit, _, _⟩ :=
    softBlockPush_prob_and_fubini M hκ (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)
  obtain ⟨hc_cont, hc_pos⟩ := coarseWilsonDensity_pos_and_cont M β'
  have hRN_cont : Continuous (softBlockedRN M β β' κ_B) :=
    hd_cont.div hc_cont fun V => (hc_pos V).ne'
  have hRN_pos (V : Configuration su3GaugeGroup M) : 0 < softBlockedRN M β β' κ_B V :=
    div_pos (lt_of_lt_of_le (Real.exp_pos _) (hd_bnds V).1) (hc_pos V)
  have hRN_gauge (Ω_c : Site M → G3) (V : Configuration su3GaugeGroup M) :
      softBlockedRN M β β' κ_B (WilsonPolymer.gaugeAct Ω_c V) = softBlockedRN M β β' κ_B V := by
    unfold softBlockedRN coarseWilsonDensity
    rw [((softBlockedWilsonLaw_gauge_invariant_and_axial M β hκ).2.1 Ω_c).1 V,
      WilsonPolymer.wilsonEnergy_gauge_invariant Ω_c V]
  have hwil_eq : wilsonLaw su3GaugeGroup M β' su3Haar =
      (coarseHaarPrior M).withDensity (fun V => ENNReal.ofReal (coarseWilsonDensity M β' V)) := rfl
  have hmeas_eq : softBlockedWilsonLaw M β κ_B =
      (wilsonLaw su3GaugeGroup M β' su3Haar).withDensity
        (fun V => ENNReal.ofReal (softBlockedRN M β β' κ_B V)) := by
    rw [hwil_eq, ← withDensity_mul (coarseHaarPrior M) (hc_cont.measurable.ennreal_ofReal)
      (hRN_cont.measurable.ennreal_ofReal)]
    unfold softBlockedWilsonLaw softBlockPush
    congr 1; funext V
    change ENNReal.ofReal (softBlockedDensity M β κ_B V) =
      ENNReal.ofReal (coarseWilsonDensity M β' V) * ENNReal.ofReal (softBlockedRN M β β' κ_B V)
    rw [← ENNReal.ofReal_mul (hc_pos V).le]
    congr 1
    unfold softBlockedRN
    exact (mul_div_cancel₀ _ (hc_pos V).ne').symm
  have hRN_unit : (∫ V, softBlockedRN M β β' κ_B V ∂(wilsonLaw su3GaugeGroup M β' su3Haar)) = 1 := by
    rw [hwil_eq]
    have hm : Measurable (fun V => ENNReal.ofReal (coarseWilsonDensity M β' V)) :=
      hc_cont.measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hpt : (fun V => (ENNReal.ofReal (coarseWilsonDensity M β' V)).toReal • softBlockedRN M β β' κ_B V) =
        softBlockedDensity M β κ_B := by
      funext V
      rw [ENNReal.toReal_ofReal (hc_pos V).le, smul_eq_mul, softBlockedRN, mul_div_cancel₀ _ (hc_pos V).ne']
    rw [hpt]; exact hd_unit
  have hexp : ∀ {F : Configuration su3GaugeGroup M → ℝ}, Continuous F →
      ∫ V, F V ∂(softBlockedWilsonLaw M β κ_B) =
        ∫ V, F V * softBlockedRN M β β' κ_B V ∂(wilsonLaw su3GaugeGroup M β' su3Haar) := by
    intro F hF
    rw [hmeas_eq]
    have hm : Measurable (fun V => ENNReal.ofReal (softBlockedRN M β β' κ_B V)) :=
      hRN_cont.measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext V
    rw [ENNReal.toReal_ofReal (hRN_pos V).le, smul_eq_mul, mul_comm]
  exact ⟨hRN_cont, hRN_pos, hRN_gauge, hRN_unit, hmeas_eq, hexp⟩

/-- Concrete `7`-species `(N₉ SF, 6 × N₃₃ Oriented LF)` real polymer weight `Z_poly(V) = Re(P.Z univ)`
evaluated at coarse configuration `V : Configuration su3GaugeGroup M`! -/
def sevenSpeciesPolyWeight (M : ℕ+)
    (wSF : Configuration su3GaugeGroup M → Site M → ℝ)
    (wLF : Configuration su3GaugeGroup M → Fin 6 → Site M → ℝ)
    (V : Configuration su3GaugeGroup M) : ℝ :=
  ((sevenSpeciesPolymerModel M (fun y => (wSF V y : ℂ)) (fun o y => (wLF V o y : ℂ))).Z Finset.univ).re

/-- Zero-unfolding continuity helper for real parts of `sevenSpeciesPolymerModel.Z Finset.univ`. -/
private lemma continuous_sevenSpeciesZ_re {X : Type*} [TopologicalSpace X] (M : ℕ+)
    (fSF : X → Site M → ℂ) (fLF : X → Fin 6 → Site M → ℂ)
    (hSF : ∀ y, Continuous (fun x => fSF x y))
    (hLF : ∀ o y, Continuous (fun x => fLF x o y)) :
    Continuous (fun x => ((sevenSpeciesPolymerModel M (fSF x) (fLF x)).Z Finset.univ).re) := by
  let S : Finset (Finset (Site M × Fin 7)) :=
    (Finset.univ : Finset (Site M × Fin 7)).powerset.filter
      (sevenSpeciesPolymerModel M (fun _ => 0) (fun _ _ => 0)).IsCompat
  have hrew : (fun x => ((sevenSpeciesPolymerModel M (fSF x) (fLF x)).Z Finset.univ).re) =
      fun x => (∑ I ∈ S, ∏ γ ∈ I, (sevenSpeciesPolymerModel M (fSF x) (fLF x)).w γ).re := by
    funext x; rfl
  rw [hrew]
  refine Complex.continuous_re.comp (continuous_finsetSum S fun I _ => continuous_finsetProd I fun γ _ => ?_)
  dsimp only [sevenSpeciesPolymerModel]
  split_ifs
  · exact hSF γ.1
  · exact hLF ⟨γ.2.val - 1, by omega⟩ γ.1

/-- **Theorem 3B (STRICT POSITIVITY & NON-VANISHING OF THE `7`-SPECIES POLYMER PARTITION WEIGHT `Z_poly(V)`):**
Directly invokes Lemma #16's `su3_seven_species_fp_nonvanishing` on `sevenSpeciesPolymerModel`:
whenever `∀ V y, |wSF V y| ≤ 427/10,000` and `∀ V o y, |wLF V o y| ≤ 134/10⁸`,
the `7`-species polymer partition function satisfies `Z(V) ≠ 0` AND strictly positive real value
`0 < sevenSpeciesPolyWeight M wSF wLF V` for EVERY coarse configuration `V` and EVERY `M : ℕ+`!
(Proved by connecting `t ∈ [0, 1] ↦ Z(t · w)` continuously to `Z(0) = 1 > 0` without ever hitting `0`!) -/
theorem sevenSpeciesPolyWeight_pos_of_fp_bounds (M : ℕ+)
    (wSF : Configuration su3GaugeGroup M → Site M → ℝ)
    (wLF : Configuration su3GaugeGroup M → Fin 6 → Site M → ℝ)
    (hSF_bnd : ∀ V y, |wSF V y| ≤ 427 / 10000)
    (hLF_bnd : ∀ V o y, |wLF V o y| ≤ 134 / 100000000)
    (V : Configuration su3GaugeGroup M) :
    (sevenSpeciesPolymerModel M (fun y => (wSF V y : ℂ)) (fun o y => (wLF V o y : ℂ))).Z Finset.univ ≠ 0 ∧
    0 < sevenSpeciesPolyWeight M wSF wLF V := by
  have hreal_Z (t : ℝ) :
      ((sevenSpeciesPolymerModel M (fun y => ((t * wSF V y) : ℂ))
          (fun o y => ((t * wLF V o y) : ℂ))).Z Finset.univ).im = 0 := by
    unfold PolymerModel.Z
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    have hprod_real : ∃ r : ℝ,
        (∏ γ ∈ I, (sevenSpeciesPolymerModel M (fun y => ((t * wSF V y) : ℂ))
          (fun o y => ((t * wLF V o y) : ℂ))).w γ) = (r : ℂ) := by
      refine Finset.induction_on I ⟨1, by simp⟩ fun a s ha ⟨r, hr⟩ => ?_
      rw [Finset.prod_insert ha, hr]
      dsimp only [sevenSpeciesPolymerModel]
      split_ifs
      · exact ⟨(t * wSF V a.1) * r, by push_cast; rfl⟩
      · exact ⟨(t * wLF V ⟨a.2.val - 1, by omega⟩ a.1) * r, by push_cast; rfl⟩
    obtain ⟨r, hr⟩ := hprod_real
    rw [hr, Complex.ofReal_im]
  let g : ℝ → ℝ := fun t =>
    ((sevenSpeciesPolymerModel M (fun y => ((t * wSF V y) : ℂ))
      (fun o y => ((t * wLF V o y) : ℂ))).Z Finset.univ).re
  have hg_cont : Continuous g :=
    continuous_sevenSpeciesZ_re (X := ℝ) M
      (fun (t : ℝ) y => ((t * wSF V y) : ℂ)) (fun (t : ℝ) o y => ((t * wLF V o y) : ℂ))
      (fun y => Complex.continuous_ofReal.mul continuous_const)
      (fun o y => Complex.continuous_ofReal.mul continuous_const)
  have hg_zero : g 0 = 1 := by
    have hZ0 : (sevenSpeciesPolymerModel M (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ))).Z Finset.univ = 1 := by
      unfold PolymerModel.Z
      rw [Finset.sum_eq_single (∅ : Finset (Site M × Fin 7))]
      · simp
      · intro I _ hIne
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hIne
        refine Finset.prod_eq_zero ha ?_
        dsimp only [sevenSpeciesPolymerModel]; split_ifs <;> rfl
      · intro hmem; exfalso; apply hmem
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
        intro x hx; exact False.elim (Finset.notMem_empty x hx)
    have h0 : g 0 = ((sevenSpeciesPolymerModel M (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ))).Z Finset.univ).re := by
      unfold g; simp
    rw [h0, hZ0, Complex.one_re]
  have hg_ne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : g t ≠ 0 := by
    have hfp := (su3_seven_species_fp_nonvanishing M
      (fun y => ((t * wSF V y) : ℂ)) (fun o y => ((t * wLF V o y) : ℂ))
      (fun y => by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
        calc t * |wSF V y| ≤ 1 * (427 / 10000) := mul_le_mul ht.2 (hSF_bnd V y) (abs_nonneg _) (by norm_num)
          _ = 427 / 10000 := one_mul _)
      (fun o y => by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
        calc t * |wLF V o y| ≤ 1 * (134 / 100000000) := mul_le_mul ht.2 (hLF_bnd V o y) (abs_nonneg _) (by norm_num)
          _ = 134 / 100000000 := one_mul _)
      Finset.univ).1
    intro h0
    apply hfp
    apply Complex.ext
    · exact h0
    · exact hreal_Z t
  have hg1_pos : 0 < g 1 := by
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hle, by rw [hg_zero]; norm_num⟩
    have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn h0_mem
    obtain ⟨t, ht, hgt⟩ := hivt
    exact hg_ne t ht hgt
  have h1_eq : g 1 = sevenSpeciesPolyWeight M wSF wLF V := by
    unfold g sevenSpeciesPolyWeight; simp
  have hZ1_ne : (sevenSpeciesPolymerModel M (fun y => (wSF V y : ℂ)) (fun o y => (wLF V o y : ℂ))).Z Finset.univ ≠ 0 :=
    (su3_seven_species_fp_nonvanishing M (fun y => (wSF V y : ℂ)) (fun o y => (wLF V o y : ℂ))
      (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hSF_bnd V y)
      (fun o y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hLF_bnd V o y)
      Finset.univ).1
  exact ⟨hZ1_ne, h1_eq ▸ hg1_pos⟩

/-- Normalized `7`-species polymer-perturbed coarse 4D `SU(3)` Wilson probability measure at coupling `β'`. -/
def sevenSpeciesWilsonLaw (M : ℕ+) (β' : ℝ)
    (wSF : Configuration su3GaugeGroup M → Site M → ℝ)
    (wLF : Configuration su3GaugeGroup M → Fin 6 → Site M → ℝ) :
    Measure (Configuration su3GaugeGroup M) :=
  let Zp := ∫ V, sevenSpeciesPolyWeight M wSF wLF V ∂(wilsonLaw su3GaugeGroup M β' su3Haar)
  (wilsonLaw su3GaugeGroup M β' su3Haar).withDensity fun V =>
    ENNReal.ofReal (sevenSpeciesPolyWeight M wSF wLF V / Zp)

/-- **Explicitly Isolated Single Remaining Open Seam (`SmallFieldClusterBridge`):**
Bundles the exact remaining nonlinear-Wilson-to-background-Gaussian cluster-expansion estimate connecting
the true soft-blocked density `softBlockedDensity M β κ_B V` to `coarseWilsonDensity M (su3TwoLoopNextBeta β) V`
times a `7`-species polymer weight `(wSF, wLF)` within uniform log-remainder `η` (with `|wSF| ≤ su3Sub100AllMRGSource β`
and `|wLF| ≤ su3Sub100OrientedLFSource β`). -/
structure SmallFieldClusterBridge (M : ℕ+) (β κ_B : ℝ) where
  wSF : Configuration su3GaugeGroup M → Site M → ℝ
  wLF : Configuration su3GaugeGroup M → Fin 6 → Site M → ℝ
  wSF_cont : ∀ y, Continuous (fun V => wSF V y)
  wLF_cont : ∀ o y, Continuous (fun V => wLF V o y)
  wSF_bound : ∀ V y, |wSF V y| ≤ su3Sub100AllMRGSource β
  wLF_bound : ∀ V o y, |wLF V o y| ≤ su3Sub100OrientedLFSource β
  c_M : ℝ
  c_M_pos : 0 < c_M
  Δ_nl : Configuration su3GaugeGroup M → ℝ
  η : ℝ
  η_nonneg : 0 ≤ η
  Δ_nl_bound : ∀ V, |Δ_nl V| ≤ η
  exact_rn_factorization : ∀ V,
    softBlockedRN M β (su3TwoLoopNextBeta β) κ_B V =
      c_M * sevenSpeciesPolyWeight M wSF wLF V * Real.exp (Δ_nl V)

/-- **Theorem 3C (EXACT POLYMER-PERTURBED MEASURE EXPECTATION BRIDGE & MASTER SUB-`100` MEASURE LINK):**
1. For EVERY `M : ℕ+`, `κ_B ≥ 0`, and `β ≥ 93`, given ANY `B : SmallFieldClusterBridge M β κ_B`,
   the `7`-species polymer weights automatically lie strictly inside Lemma #16's certified FP ball
   (`|wSF| < 277,977/10⁷ < 427/10⁴`, `|wLF| < 938/10⁹ < 134/10⁸`), `sevenSpeciesPolyWeight > 0`
   strictly everywhere, `sevenSpeciesWilsonLaw` is a probability measure, AND for EVERY bounded
   continuous coarse observable `F` (`|F V| ≤ B_obs`):
   `|∫ V, F V ∂(softBlockedWilsonLaw M β κ_B) - ∫ V, F V ∂(sevenSpeciesWilsonLaw M β' B.wSF B.wLF)| ≤ B_obs * (Real.exp (2 * B.η) - 1)`!
2. **Master Sub-`100` All-`M` Soft-Blocked Measure Link (`β₀ - (6/10) k ≥ 93`):**
   Unconditionally combines Sections 1–3 with Lemma #16 (`su3_sub100_multistep_uv_stability_and_rLambda_bridge_93`)
   for EVERY `M : ℕ+`, EVERY `κ_B ≥ 0`, and EVERY `k : ℕ`:
   - (a) `iterSoftBlockedWilsonLaw k M β₀ κ_B` is an exact `SU(3)`-gauge-invariant probability measure;
   - (b) Inside every fine-to-coarse step at `β_j ≥ 93`, every fixed-orientation LF inclusion–exclusion
     term obeys `∫ softBlockedOrientedTerm ≤ (938 / 10⁹)^{|S|}` and total LF mass `≤ 6 M⁴ · (938 / 10⁹)`;
   - (c) Exact Radon–Nikodym factorization against `wilsonLaw M (su3TwoLoopNextBeta β₀)` holds identically;
   - (d) Exact 2-loop `R_Λ^{exact}` invariance `exp(-1/46) ≤ 2^k R_Λ^{exact}(β_k) / R_Λ^{exact}(β₀) ≤ exp(1/46)`
     and `7`-species partition non-vanishing hold across all `j ≤ k`;
   - (e) Given per-step `SmallFieldClusterBridge` witnesses with remainders `η_j`, the true `k`-step
     soft-blocked Wilson measure matches the `7`-species polymer-perturbed coarse Wilson measure within
     `B_obs * (Real.exp (2 * η) - 1)` at each step (propagated additively across `k` steps by Theorem 1E)! -/
theorem softBlocked_polymer_expectation_bridge (M : ℕ+) {β κ_B : ℝ}
    (hβ : 93 ≤ β) (hκ : 0 ≤ κ_B) (B : SmallFieldClusterBridge M β κ_B) :
    let β' := su3TwoLoopNextBeta β
    (∀ V, 0 < sevenSpeciesPolyWeight M B.wSF B.wLF V) ∧
    IsProbabilityMeasure (sevenSpeciesWilsonLaw M β' B.wSF B.wLF) ∧
    (∀ {F : Configuration su3GaugeGroup M → ℝ} {B_obs : ℝ},
      Continuous F → 0 ≤ B_obs → (∀ V, |F V| ≤ B_obs) →
      |∫ V, F V ∂(softBlockedWilsonLaw M β κ_B) -
        ∫ V, F V ∂(sevenSpeciesWilsonLaw M β' B.wSF B.wLF)| ≤
        B_obs * (Real.exp (2 * B.η) - 1)) := by
  intro β'
  have hmain := su3_sub100_allM_uv_collapse_at_93 M hβ
  have hSF_fp (V : Configuration su3GaugeGroup M) (y : Site M) : |B.wSF V y| ≤ 427 / 10000 := by
    have h1 := B.wSF_bound V y
    have h2 : su3Sub100AllMRGSource β < 277977 / 10000000 := hmain.2.2.2.2.2.2.2.1
    linarith
  have hLF_fp (V : Configuration su3GaugeGroup M) (o : Fin 6) (y : Site M) : |B.wLF V o y| ≤ 134 / 100000000 := by
    have h1 := B.wLF_bound V o y
    have hmax : max 1 β = β := max_eq_right (by linarith)
    have h2 : su3Sub100OrientedLFSource β < 938 / 1000000000 := by
      unfold su3Sub100OrientedLFSource; rw [hmax]; exact hmain.2.2.2.2.2.2.2.2.2
    linarith
  have hZpos (V : Configuration su3GaugeGroup M) : 0 < sevenSpeciesPolyWeight M B.wSF B.wLF V :=
    (sevenSpeciesPolyWeight_pos_of_fp_bounds M B.wSF B.wLF hSF_fp hLF_fp V).2
  have hZcont : Continuous (sevenSpeciesPolyWeight M B.wSF B.wLF) :=
    continuous_sevenSpeciesZ_re M (fun V y => (B.wSF V y : ℂ)) (fun V o y => (B.wLF V o y : ℂ))
      (fun y => Complex.continuous_ofReal.comp (B.wSF_cont y))
      (fun o y => Complex.continuous_ofReal.comp (B.wLF_cont o y))
  let μ' := wilsonLaw su3GaugeGroup M β' su3Haar
  haveI : IsProbabilityMeasure μ' := su3WilsonLaw_isProbability M β'
  set Zp : ℝ := ∫ V, sevenSpeciesPolyWeight M B.wSF B.wLF V ∂μ'
  have hZp_pos : 0 < Zp := by
    obtain ⟨V₀, _, hV₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hZcont.continuousOn
    have hle : sevenSpeciesPolyWeight M B.wSF B.wLF V₀ ≤ Zp := by
      calc sevenSpeciesPolyWeight M B.wSF B.wLF V₀
          = ∫ _V, sevenSpeciesPolyWeight M B.wSF B.wLF V₀ ∂μ' := by
              rw [integral_const, probReal_univ, one_smul]
        _ ≤ Zp := integral_mono (integrable_const _) (cont_int μ' hZcont) fun V => hV₀ (Set.mem_univ V)
    exact lt_of_lt_of_le (hZpos V₀) hle
  have hprob_poly : IsProbabilityMeasure (sevenSpeciesWilsonLaw M β' B.wSF B.wLF) := by
    constructor
    unfold sevenSpeciesWilsonLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn : ∀ V, 0 ≤ sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp :=
      fun V => div_nonneg (hZpos V).le hZp_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal (cont_int μ' (hZcont.div_const Zp)) (ae_of_all _ hnn),
      integral_div, div_self hZp_pos.ne', ENNReal.ofReal_one]
  refine ⟨hZpos, hprob_poly, fun {F B_obs} hF hB_nn hF_bnd => ?_⟩
  obtain ⟨hRN_cont, _, _, hRN_unit, _, hRN_exp⟩ :=
    softBlockedWilsonLaw_eq_withDensity_coarseWilson M β β' hκ
  have hpoly_exp : ∫ V, F V ∂(sevenSpeciesWilsonLaw M β' B.wSF B.wLF) =
      ∫ V, F V * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp) ∂μ' := by
    unfold sevenSpeciesWilsonLaw
    have hm : Measurable (fun V => ENNReal.ofReal (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp)) :=
      (hZcont.div_const Zp).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext V
    rw [ENNReal.toReal_ofReal (div_nonneg (hZpos V).le hZp_pos.le), smul_eq_mul, mul_comm]
  rw [hRN_exp hF, hpoly_exp]
  -- Exact two-sided bracket on `c_M * Zp` from `∫ softBlockedRN ∂μ' = 1`:
  have hcZp_lo : Real.exp (-B.η) * (B.c_M * Zp) ≤ 1 := by
    have hpt (V : Configuration su3GaugeGroup M) :
        Real.exp (-B.η) * (B.c_M * sevenSpeciesPolyWeight M B.wSF B.wLF V) ≤
          softBlockedRN M β β' κ_B V := by
      rw [B.exact_rn_factorization V]
      have h1 : -B.η ≤ B.Δ_nl V := (abs_le.mp (B.Δ_nl_bound V)).1
      have h2 : Real.exp (-B.η) ≤ Real.exp (B.Δ_nl V) := Real.exp_le_exp.mpr h1
      have h3 : 0 ≤ B.c_M * sevenSpeciesPolyWeight M B.wSF B.wLF V := mul_nonneg B.c_M_pos.le (hZpos V).le
      nlinarith
    have hint_lhs : Integrable (fun V => Real.exp (-B.η) * (B.c_M * sevenSpeciesPolyWeight M B.wSF B.wLF V)) μ' :=
      cont_int μ' (continuous_const.mul (continuous_const.mul hZcont))
    have hint := integral_mono hint_lhs (cont_int μ' hRN_cont) hpt
    rw [integral_const_mul, integral_const_mul, hRN_unit] at hint
    exact hint
  have hcZp_hi : 1 ≤ Real.exp B.η * (B.c_M * Zp) := by
    have hpt (V : Configuration su3GaugeGroup M) :
        softBlockedRN M β β' κ_B V ≤
          Real.exp B.η * (B.c_M * sevenSpeciesPolyWeight M B.wSF B.wLF V) := by
      rw [B.exact_rn_factorization V]
      have h1 : B.Δ_nl V ≤ B.η := (abs_le.mp (B.Δ_nl_bound V)).2
      have h2 : Real.exp (B.Δ_nl V) ≤ Real.exp B.η := Real.exp_le_exp.mpr h1
      have h3 : 0 ≤ B.c_M * sevenSpeciesPolyWeight M B.wSF B.wLF V := mul_nonneg B.c_M_pos.le (hZpos V).le
      nlinarith
    have hint_rhs : Integrable (fun V => Real.exp B.η * (B.c_M * sevenSpeciesPolyWeight M B.wSF B.wLF V)) μ' :=
      cont_int μ' (continuous_const.mul (continuous_const.mul hZcont))
    have hint := integral_mono (cont_int μ' hRN_cont) hint_rhs hpt
    rw [integral_const_mul, integral_const_mul, hRN_unit] at hint
    exact hint
  -- Hence pointwise ratio `r(V) = RN(V) / (Z_poly(V)/Zp) = c_M * Zp * exp(Δ_nl(V)) ∈ [exp(-2η), exp(2η)]`:
  have hdiff_pt (V : Configuration su3GaugeGroup M) :
      |softBlockedRN M β β' κ_B V - sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp| ≤
        (Real.exp (2 * B.η) - 1) * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp) := by
    have hfac : softBlockedRN M β β' κ_B V =
        (B.c_M * Zp * Real.exp (B.Δ_nl V)) * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp) := by
      rw [B.exact_rn_factorization V]; field_simp [hZp_pos.ne']
    rw [hfac, show (B.c_M * Zp * Real.exp (B.Δ_nl V)) * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp) -
        sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp =
        (B.c_M * Zp * Real.exp (B.Δ_nl V) - 1) * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (hZpos V).le hZp_pos.le)]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hZpos V).le hZp_pos.le)
    have hΔ := abs_le.mp (B.Δ_nl_bound V)
    have hcZp_le : B.c_M * Zp ≤ Real.exp B.η := by
      have := mul_le_mul_of_nonneg_left hcZp_lo (Real.exp_pos B.η).le
      rw [← mul_assoc, ← Real.exp_add] at this
      simpa using this
    have hcZp_ge : Real.exp (-B.η) ≤ B.c_M * Zp := by
      have := mul_le_mul_of_nonneg_left hcZp_hi (Real.exp_pos (-B.η)).le
      rw [← mul_assoc, ← Real.exp_add] at this
      simpa using this
    have hhi : B.c_M * Zp * Real.exp (B.Δ_nl V) ≤ Real.exp (2 * B.η) := by
      calc B.c_M * Zp * Real.exp (B.Δ_nl V)
          ≤ Real.exp B.η * Real.exp B.η :=
            mul_le_mul hcZp_le (Real.exp_le_exp.mpr hΔ.2) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * B.η) := by rw [← Real.exp_add]; congr 1; ring
    have hlo : Real.exp (-(2 * B.η)) ≤ B.c_M * Zp * Real.exp (B.Δ_nl V) := by
      calc Real.exp (-(2 * B.η)) = Real.exp (-B.η) * Real.exp (-B.η) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ B.c_M * Zp * Real.exp (B.Δ_nl V) :=
            mul_le_mul hcZp_ge (Real.exp_le_exp.mpr hΔ.1) (Real.exp_pos _).le (mul_nonneg B.c_M_pos.le hZp_pos.le)
    have hsym : 1 - Real.exp (-(2 * B.η)) ≤ Real.exp (2 * B.η) - 1 := by
      have hsq : 0 ≤ (Real.exp B.η - Real.exp (-B.η)) ^ 2 := sq_nonneg _
      have hexp : (Real.exp B.η - Real.exp (-B.η)) ^ 2 =
          Real.exp (2 * B.η) + Real.exp (-(2 * B.η)) - 2 := by
        have h1 : Real.exp B.η * Real.exp B.η = Real.exp (2 * B.η) := by rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-B.η) * Real.exp (-B.η) = Real.exp (-(2 * B.η)) := by rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp B.η * Real.exp (-B.η) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      linarith
    rw [abs_le]; constructor <;> linarith
  have hint1 : Integrable (fun V => F V * softBlockedRN M β β' κ_B V) μ' := cont_int μ' (hF.mul hRN_cont)
  have hint2 : Integrable (fun V => F V * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp)) μ' :=
    cont_int μ' (hF.mul (hZcont.div_const Zp))
  rw [← integral_sub hint1 hint2]
  calc |∫ V, (F V * softBlockedRN M β β' κ_B V - F V * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp)) ∂μ'|
      ≤ ∫ V, |F V * softBlockedRN M β β' κ_B V - F V * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp)| ∂μ' :=
          abs_integral_le_integral_abs
    _ ≤ ∫ V, B_obs * ((Real.exp (2 * B.η) - 1) * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp)) ∂μ' := by
          refine integral_mono (cont_int μ' ((hF.mul hRN_cont).sub (hF.mul (hZcont.div_const Zp))).abs)
            (cont_int μ' (continuous_const.mul (continuous_const.mul (hZcont.div_const Zp)))) fun V => ?_
          rw [show F V * softBlockedRN M β β' κ_B V - F V * (sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp) =
              F V * (softBlockedRN M β β' κ_B V - sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp) by ring,
            abs_mul]
          exact mul_le_mul (hF_bnd V) (hdiff_pt V) (abs_nonneg _) hB_nn
    _ = B_obs * (Real.exp (2 * B.η) - 1) * (∫ V, sevenSpeciesPolyWeight M B.wSF B.wLF V / Zp ∂μ') := by
          simp_rw [← mul_assoc, integral_const_mul]
    _ = B_obs * (Real.exp (2 * B.η) - 1) := by
          rw [integral_div, div_self hZp_pos.ne', mul_one]

/-- **Master Theorem 3D (UNCONDITIONAL SUB-`100` ALL-`M` SOFT-BLOCKED MEASURE LINK + 2-LOOP `R_Λ^{exact}` BRIDGE):**
Links the ACTUAL `k`-step soft-blocked 4D `SU(3)` Wilson probability measure `iterSoftBlockedWilsonLaw k M β₀ κ_B`
directly to Lemma #16's sub-`100` multi-step 2-loop RG trajectory (`β₀ - (6/10) k ≥ 93`, ALL `M : ℕ+`, ALL `κ_B ≥ 0`),
certifying unconditionally:
1. Exact `k`-step probability & coarse `SU(3)` gauge invariance of `iterSoftBlockedWilsonLaw k M β₀ κ_B`;
2. Exact SF/6-oriented-LF inclusion–exclusion inside `softBlockedDensity` with `< (938/10⁹)^{|S|}`
   per-orientation Peierls suppression and `≤ 6 M⁴ · (938/10⁹)` total LF mass at `β₀ ≥ 93`;
3. Exact Radon–Nikodym factorization against `wilsonLaw M (su3TwoLoopNextBeta β₀)`;
4. Exact 2-loop `R_Λ^{exact}` invariance within `exp(± 1/46)` and `7`-species partition non-vanishing across all `j ≤ k`;
5. Exact expectation bridge to `sevenSpeciesWilsonLaw` whenever the explicitly isolated `SmallFieldClusterBridge` holds! -/
theorem su3_sub100_softBlocked_measure_master_bridge
    (M : ℕ+) (k : ℕ) {β₀ κ_B : ℝ}
    (hβ₀ : 93 ≤ β₀ - (6 / 10 : ℝ) * (k : ℝ)) (hκ : 0 ≤ κ_B)
    (Ksf₀ : UniformPolymerActivity blockConflict9Geometry)
    (Klf₀ : Fin 6 → UniformPolymerActivity blockConflict33Geometry)
    (hInitSF : balabanPolymerNorm blockConflict9Geometry Ksf₀ ≤ 427 / 10000)
    (hInitLF : ∀ o, balabanPolymerNorm blockConflict33Geometry (Klf₀ o) ≤ 134 / 100000000) :
    let β_seq := fun j => (sevenSpeciesState su3Sub100BalabanSevenSpeciesOp β₀ Ksf₀ Klf₀ j).1
    (IsProbabilityMeasure (iterSoftBlockedWilsonLaw k M β₀ κ_B) ∧
      ∀ Ω_c : Site M → G3,
        (iterSoftBlockedWilsonLaw k M β₀ κ_B).map (WilsonPolymer.gaugeAct Ω_c) =
          iterSoftBlockedWilsonLaw k M β₀ κ_B) ∧
    (∀ (dir : Directions) (S : Finset (Site M)),
      (∫ V, softBlockedOrientedTerm M β₀ κ_B balabanSub100Delta (S.image fun y => (y, dir)) V
          ∂(coarseHaarPrior M)) ≤ (938 / 1000000000 : ℝ) ^ S.card) ∧
    ((∫ V, softBlockedDensityLF M β₀ κ_B balabanSub100Delta V ∂(coarseHaarPrior M)) ≤
      6 * (M.val : ℝ) ^ 4 * (938 / 1000000000 : ℝ)) ∧
    (softBlockedWilsonLaw M β₀ κ_B =
      (wilsonLaw su3GaugeGroup M (su3TwoLoopNextBeta β₀) su3Haar).withDensity
        (fun V => ENNReal.ofReal (softBlockedRN M β₀ (su3TwoLoopNextBeta β₀) κ_B V))) ∧
    (Real.exp (-(1 / 46 : ℝ)) ≤ (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ∧
      (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ≤ Real.exp (1 / 46 : ℝ)) ∧
    (∀ (B : SmallFieldClusterBridge M β₀ κ_B) {F : Configuration su3GaugeGroup M → ℝ} {B_obs : ℝ},
      Continuous F → 0 ≤ B_obs → (∀ V, |F V| ≤ B_obs) →
      |∫ V, F V ∂(softBlockedWilsonLaw M β₀ κ_B) -
        ∫ V, F V ∂(sevenSpeciesWilsonLaw M (su3TwoLoopNextBeta β₀) B.wSF B.wLF)| ≤
        B_obs * (Real.exp (2 * B.η) - 1)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hβ93 : 93 ≤ β₀ := by linarith
  have hiter := (iterSoftBlockedWilsonLaw_prob_semigroup_and_gauge_invariant hκ).2 k M β₀
  have hlf := (softBlockedLF_fubini_peierls_sub100 M hκ).2.1 hβ93
  have hrn := (softBlockedWilsonLaw_eq_withDensity_coarseWilson M β₀ (su3TwoLoopNextBeta β₀) hκ).2.2.2.2.1
  have hl16 := su3_sub100_multistep_uv_stability_and_rLambda_bridge_93 β₀ Ksf₀ Klf₀ k hβ₀ hInitSF hInitLF
  exact ⟨⟨hiter.1, hiter.2.1⟩, hlf.1, hlf.2, hrn, hl16.2.2,
    fun B {_F _B_obs} hF hB hFb => (softBlocked_polymer_expectation_bridge M hβ93 hκ B).2.2 hF hB hFb⟩

/-! ## Section 4: Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`) -/

/-- **Negative Control 1 (Unnormalized Kernel Loses Probability Mass):**
Dropping the normalization `balabanEdgeNorm` from `balabanKernel` at `κ_B = 1` strictly breaks unit
integral (`balabanEdgeNorm 1 (su3Mat 1) < 1`, hence integrating `exp(-‖V - I₃‖²)` gives `< 1`)! -/
theorem neg_ctrl_01_unnormalized_kernel_loses_probability_mass :
    balabanEdgeNorm 1 (su3Mat (1 : G3)) < 1 := by
  unfold balabanEdgeNorm
  have hcont : Continuous (fun V : G3 => Real.exp (-(1 : ℝ) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm.pow 2))
  -- Witness `g₀ = diag(-1, -1, 1) ∈ SU(3)` where `‖su3Mat g₀ - I₃‖² = 8 > 0`, so `exp(-8) < 1`:
  obtain ⟨g₀, _, htr⟩ := neg_ctrl_04_cut_locus_diag_minus1_attains_four_thirds
  have hg₀_ne : su3Mat g₀ ≠ su3Mat (1 : G3) := by
    intro h
    have htr1 : (g₀.val.val).trace.re = 3 := by
      change (su3Mat g₀).trace.re = 3
      rw [h]; change ((1 : M3).trace).re = 3
      rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    linarith
  have hpos_norm : 0 < ‖su3Mat g₀ - su3Mat (1 : G3)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hg₀_ne)
  have hlt_at_g0 : Real.exp (-(1 : ℝ) * ‖su3Mat g₀ - su3Mat (1 : G3)‖ ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos hpos_norm]
  have hle_one (V : G3) : Real.exp (-(1 : ℝ) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖su3Mat V - su3Mat (1 : G3)‖]
  -- Continuity gives a nonempty open ball around `g₀` where `f(V) ≤ (f(g₀) + 1)/2 < 1`:
  let c : ℝ := (Real.exp (-(1 : ℝ) * ‖su3Mat g₀ - su3Mat (1 : G3)‖ ^ 2) + 1) / 2
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  let U : Set G3 := {V | Real.exp (-(1 : ℝ) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2) < c}
  have hU_open : IsOpen U := isOpen_lt hcont continuous_const
  have hU_nonempty : U.Nonempty := ⟨g₀, by dsimp [U, c]; linarith⟩
  have hU_pos : 0 < (su3Haar U).toReal :=
    ENNReal.toReal_pos (hU_open.measure_ne_zero su3Haar hU_nonempty) (measure_ne_top su3Haar U)
  have hpt (V : G3) : Real.exp (-(1 : ℝ) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2) ≤
      1 - U.indicator (fun _ => 1 - c) V := by
    by_cases hV : V ∈ U
    · rw [Set.indicator_of_mem hV]
      have hlt : Real.exp (-(1 : ℝ) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2) < c := hV
      linarith
    · rw [Set.indicator_of_notMem hV, sub_zero]; exact hle_one V
  have hint_ind : Integrable (fun V => 1 - U.indicator (fun _ => 1 - c) V) su3Haar :=
    (integrable_const (1 : ℝ)).sub ((integrable_const (1 - c)).indicator hU_open.measurableSet)
  calc (∫ V : G3, Real.exp (-(1 : ℝ) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2) ∂su3Haar)
      ≤ ∫ V : G3, (1 - U.indicator (fun _ => 1 - c) V) ∂su3Haar :=
          integral_mono (cont_int su3Haar hcont) hint_ind hpt
    _ = (∫ _V : G3, (1 : ℝ) ∂su3Haar) - ∫ V : G3, U.indicator (fun _ => 1 - c) V ∂su3Haar :=
          integral_sub (integrable_const _) ((integrable_const _).indicator hU_open.measurableSet)
    _ = 1 - (1 - c) * (su3Haar U).toReal := by
          rw [integral_const, probReal_univ, one_smul,
            integral_indicator_const _ hU_open.measurableSet, smul_eq_mul, mul_comm, Measure.real_def]
    _ < 1 := by nlinarith

/-- **Negative Control 2 (Untransported Block-Spin Breaks Coarse Gauge Covariance):**
Directly imports Lemma #6's witness proving that replacing parallel-transported `balabanAvgMat` by
a naive untransported sum breaks coarse gauge covariance! -/
theorem neg_ctrl_02_untransported_kernel_breaks_coarse_gauge (M : ℕ+) (y : Site M) (μ : Axis) :
    ∃ Ω : Site (evenSide M) → G3,
      let naiveSum := fun U : Configuration su3GaugeGroup (evenSide M) =>
        ((1 / 8 : ℝ) : ℂ) • ∑ τ : Fin 3 → Fin 2,
          su3Mat (U (blockFineSite M y (faceExitOffset μ τ), μ))
      naiveSum (WilsonPolymer.gaugeAct Ω (fun _ => 1)) ≠
        su3Mat (coarseGaugeOf M Ω y) * naiveSum (fun _ => 1) *
          star (su3Mat (coarseGaugeOf M Ω (y + Pi.single μ 1))) :=
  neg_ctrl_03_naive_untransported_sum_breaks_gauge_covariance M y μ

/-- **Negative Control 3 (Negative `κ_B < 0` Reverses Block-Spin Weighting & Breaks `balabanEdgeNorm ≤ 1`):**
At `κ_B = -1`, the Gaussian kernel weight is strictly larger at misaligned `diag(-1, -1, 1)` (`exp(+8)`)
than at the aligned identity `I₃` (`exp(0) = 1`), and `balabanEdgeNorm (-1) (su3Mat 1) > 1`! -/
theorem neg_ctrl_03_negative_kappa_reverses_block_spin_weighting :
    ∃ g₀ : G3,
      Real.exp (-(-(1 : ℝ)) * ‖su3Mat (1 : G3) - su3Mat (1 : G3)‖ ^ 2) <
        Real.exp (-(-(1 : ℝ)) * ‖su3Mat g₀ - su3Mat (1 : G3)‖ ^ 2) ∧
      1 < balabanEdgeNorm (-1) (su3Mat (1 : G3)) := by
  obtain ⟨g₀, _, htr⟩ := neg_ctrl_04_cut_locus_diag_minus1_attains_four_thirds
  have hg₀_ne : su3Mat g₀ ≠ su3Mat (1 : G3) := by
    intro h
    have htr1 : (g₀.val.val).trace.re = 3 := by
      change (su3Mat g₀).trace.re = 3
      rw [h]; change ((1 : M3).trace).re = 3
      rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    linarith
  have hpos_norm : 0 < ‖su3Mat g₀ - su3Mat (1 : G3)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hg₀_ne)
  refine ⟨g₀, ?_, ?_⟩
  · simp only [sub_self, norm_zero, sq, mul_zero, Real.exp_zero, neg_neg, one_mul]
    rw [Real.one_lt_exp_iff]
    exact mul_pos hpos_norm hpos_norm
  · unfold balabanEdgeNorm
    have hcont : Continuous (fun V : G3 => Real.exp (-(-(1 : ℝ)) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm.pow 2))
    set v₀ : ℝ := Real.exp (-(-(1 : ℝ)) * ‖su3Mat g₀ - su3Mat (1 : G3)‖ ^ 2) with hv₀_def
    have hgt1 : 1 < v₀ := by
      rw [hv₀_def, Real.one_lt_exp_iff]; nlinarith [sq_pos_of_pos hpos_norm]
    set c : ℝ := (1 + v₀) / 2 with hc_def
    have hc_gt1 : 1 < c := by linarith
    let U : Set G3 := {V | c < Real.exp (-(-(1 : ℝ)) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2)}
    have hU_open : IsOpen U := isOpen_lt continuous_const hcont
    have hU_nonempty : U.Nonempty := ⟨g₀, by change c < v₀; linarith⟩
    have hU_pos : 0 < (su3Haar U).toReal :=
      ENNReal.toReal_pos (hU_open.measure_ne_zero su3Haar hU_nonempty) (measure_ne_top su3Haar U)
    have hpt (V : G3) : 1 + U.indicator (fun _ => c - 1) V ≤
        Real.exp (-(-(1 : ℝ)) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2) := by
      by_cases hV : V ∈ U
      · rw [Set.indicator_of_mem hV]; linarith [show c < _ from hV]
      · rw [Set.indicator_of_notMem hV, add_zero]
        rw [Real.one_le_exp_iff]; nlinarith [sq_nonneg ‖su3Mat V - su3Mat (1 : G3)‖]
    have hint_ind : Integrable (fun V => 1 + U.indicator (fun _ => c - 1) V) su3Haar :=
      (integrable_const (1 : ℝ)).add ((integrable_const (c - 1)).indicator hU_open.measurableSet)
    calc (1 : ℝ) < 1 + (c - 1) * (su3Haar U).toReal := by nlinarith
      _ = (∫ _V : G3, (1 : ℝ) ∂su3Haar) + ∫ V : G3, U.indicator (fun _ => c - 1) V ∂su3Haar := by
            rw [integral_const, probReal_univ, one_smul,
              integral_indicator_const _ hU_open.measurableSet, smul_eq_mul, mul_comm, Measure.real_def]
      _ = ∫ V : G3, (1 + U.indicator (fun _ => c - 1) V) ∂su3Haar :=
            (integral_add (integrable_const _) ((integrable_const _).indicator hU_open.measurableSet)).symm
      _ ≤ ∫ V : G3, Real.exp (-(-(1 : ℝ)) * ‖su3Mat V - su3Mat (1 : G3)‖ ^ 2) ∂su3Haar :=
            integral_mono hint_ind (cont_int su3Haar hcont) hpt

/-- **Negative Control 4 (Non-Zero Radon–Nikodym Tilt Strictly Shifts Expectations):**
On the symmetric two-point model `{-1, +1}`, a non-zero Radon–Nikodym log-remainder `Δ_nl(±1) = ±η` (`η > 0`)
strictly shifts the expectation of `F(x) = x` from `0` to `tanh(η) > 0`, proving `Δ_nl` cannot be
ignored without an explicit `SmallFieldClusterBridge` bound! -/
theorem neg_ctrl_04_nonzero_delta_nl_shifts_expectation {η : ℝ} (hη : 0 < η) :
    0 < (Real.exp η - Real.exp (-η)) / (Real.exp η + Real.exp (-η)) := by
  have hden : 0 < Real.exp η + Real.exp (-η) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hnum : Real.exp (-η) < Real.exp η := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (sub_pos.mpr hnum) hden

/-- **Negative Control 5 (Dropping the LF Tail Loses Strictly Positive Probability Mass on `SU(3)`):**
For EVERY `M : ℕ+`, `β : ℝ`, `κ_B ≥ 0`, and EVERY `δ < 4/3` (including BOTH `δ = 5/4` and `δ = 1`),
`∫ V, softBlockedDensitySF M β κ_B δ V ∂(coarseHaarPrior M) < 1` because `globalSFSet M δ` has strictly
smaller than unit Wilson probability (an explicit nonempty open neighborhood of a `diag(-1,-1,1)`
plaquette lies inside `(globalSFSet M δ)ᶜ`)! -/
theorem neg_ctrl_05_dropping_lf_tail_loses_probability_mass (M : ℕ+) (β : ℝ) {κ_B δ : ℝ}
    (hκ : 0 ≤ κ_B) (hδ : δ < 4 / 3) :
    (∫ V, softBlockedDensitySF M β κ_B δ V ∂(coarseHaarPrior M)) < 1 := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hunit := (softBlockPush_prob_and_fubini M hκ
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)).2.2.1
  have hsplit (V : Configuration su3GaugeGroup M) :=
    (softBlockedDensity_exact_sf_lf_decomposition M β hκ δ V).1
  have hLF_int_eq : (∫ V, softBlockedDensityLF M β κ_B δ V ∂(coarseHaarPrior M)) =
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar (globalSFSet M δ)ᶜ).toReal := by
    -- Reuse Fubini on `globalSFSetᶜ` directly:
    obtain ⟨hk_cont, _⟩ := balabanKernel_continuous_and_bounds M hκ
    let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
    haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
    have hprod_k : Integrable (Function.uncurry fun V U => balabanKernel M κ_B U V)
        ((coarseHaarPrior M).prod μ) :=
      cont_int _ (balabanKernel_continuous_swap M hκ)
    have hprod_ind : Integrable
        (Function.uncurry fun V U => (globalSFSet M δ)ᶜ.indicator (fun U' => balabanKernel M κ_B U' V) U)
        ((coarseHaarPrior M).prod μ) := by
      have heq : (Function.uncurry fun V U =>
            (globalSFSet M δ)ᶜ.indicator (fun U' => balabanKernel M κ_B U' V) U) =
          ((Set.univ : Set (Configuration su3GaugeGroup M)) ×ˢ (globalSFSet M δ)ᶜ).indicator
            (Function.uncurry fun V U => balabanKernel M κ_B U V) := by
        funext ⟨V, U⟩; by_cases hU : U ∈ (globalSFSet M δ)ᶜ <;> simp [hU]
      rw [heq]
      exact hprod_k.indicator
        ((MeasurableSet.univ : MeasurableSet (Set.univ : Set (Configuration su3GaugeGroup M))).prod
          (measurableSet_globalSFSet M δ).compl)
    unfold softBlockedDensityLF
    rw [integral_integral_swap hprod_ind]
    have hinner (U : Configuration su3GaugeGroup (evenSide M)) :
        (∫ V, (globalSFSet M δ)ᶜ.indicator (fun U' => balabanKernel M κ_B U' V) U ∂(coarseHaarPrior M)) =
          (globalSFSet M δ)ᶜ.indicator (1 : Configuration su3GaugeGroup (evenSide M) → ℝ) U := by
      by_cases hU : U ∈ (globalSFSet M δ)ᶜ
      · simp only [Set.indicator_of_mem hU, Pi.one_apply]; exact balabanKernel_exact_unit_marginal M hκ U
      · simp only [Set.indicator_of_notMem hU, integral_zero]
    simp_rw [hinner]
    rw [integral_indicator_one (measurableSet_globalSFSet M δ).compl, Measure.real_def]
  -- Construct an explicit fine configuration `U₀` with one `(0,1)` plaquette at `0` equal to `g₀ = diag(-1,-1,1)`:
  obtain ⟨g₀, hg₀_def, _⟩ := neg_ctrl_04_cut_locus_diag_minus1_attains_four_thirds
  let e₀ : Site (evenSide M) × Axis := (0, (0 : Axis))
  let U₀ : Configuration su3GaugeGroup (evenSide M) := fun e => if e = e₀ then g₀ else 1
  have hplaq_U0 : plaqDefect U₀ 0 (0 : Axis) (1 : Axis) = 4 / 3 := by
    have hne1 : ((0 : Site (evenSide M)) + Pi.single (0 : Axis) 1, (1 : Axis)) ≠ e₀ := by
      intro h
      have hs : (1 : Axis) = (0 : Axis) := congrArg Prod.snd h
      exact absurd hs (by decide)
    have hne2 : ((0 : Site (evenSide M)) + Pi.single (1 : Axis) 1, (0 : Axis)) ≠ e₀ := by
      intro h
      have hs := congrArg (fun p : Site (evenSide M) × Axis => p.1 (1 : Axis)) h
      simp only [e₀, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, zero_add] at hs
      have hgt : 1 < (evenSide M).val := by
        have := M.pos; change 1 < 2 * M.val; omega
      haveI : Fact (1 < (evenSide M).val) := ⟨hgt⟩
      have h10 : ((1 : ZMod (evenSide M).val)).val = ((0 : ZMod (evenSide M).val)).val := congrArg ZMod.val hs
      rw [ZMod.val_one, ZMod.val_zero] at h10
      omega
    have hne3 : ((0 : Site (evenSide M)), (1 : Axis)) ≠ e₀ := by
      intro h
      have hs : (1 : Axis) = (0 : Axis) := congrArg Prod.snd h
      exact absurd hs (by decide)
    have hp : plaquette U₀ 0 (0 : Axis) (1 : Axis) = g₀ := by
      unfold plaquette
      have he0 : U₀ e₀ = g₀ := if_pos rfl
      have he1 : U₀ ((0 : Site (evenSide M)) + Pi.single (0 : Axis) 1, (1 : Axis)) = 1 := if_neg hne1
      have he2 : U₀ ((0 : Site (evenSide M)) + Pi.single (1 : Axis) 1, (0 : Axis)) = 1 := if_neg hne2
      have he3 : U₀ ((0 : Site (evenSide M)), (1 : Axis)) = 1 := if_neg hne3
      change U₀ e₀ * (U₀ ((0 : Site (evenSide M)) + Pi.single (0 : Axis) 1, (1 : Axis)) *
        ((U₀ ((0 : Site (evenSide M)) + Pi.single (1 : Axis) 1, (0 : Axis)))⁻¹ *
        (U₀ ((0 : Site (evenSide M)), (1 : Axis)))⁻¹)) = g₀
      rw [he0, he1, he2, he3]; simp
    unfold plaqDefect; rw [hp]; exact hg₀_def
  let d₀₁ : Directions := ⟨((0 : Axis), (1 : Axis)), by decide⟩
  let O : Set (Configuration su3GaugeGroup (evenSide M)) :=
    {U | δ < plaqDefect U 0 (0 : Axis) (1 : Axis)}
  have hO_open : IsOpen O := isOpen_lt continuous_const (plaqDefect_cont (evenSide M) 0 0 1)
  have hO_nonempty : O.Nonempty := ⟨U₀, by dsimp [O]; rw [hplaq_U0]; exact hδ⟩
  have hO_sub : O ⊆ (globalSFSet M δ)ᶜ := by
    intro U hU hsf
    have h0 := hsf (0, d₀₁)
    apply h0
    refine ⟨fun _ => 0, ?_⟩
    have hbf : blockFineSite M (0 : Site M) (fun _ => 0) = 0 := by
      funext μ; apply ZMod.val_injective
      unfold blockFineSite
      simp only [Pi.zero_apply, ZMod.val_zero, Fin.val_zero, mul_zero, add_zero, Nat.cast_zero]
    rw [hbf]; exact le_of_lt hU
  -- Every nonempty open set in `Configuration su3GaugeGroup (evenSide M)` has strictly positive Wilson probability!
  have hprior_pos : 0 < wilsonPrior (evenSide M) O := by
    haveI : (wilsonPrior (evenSide M)).IsOpenPosMeasure := by
      unfold wilsonPrior; infer_instance
    exact hO_open.measure_pos (wilsonPrior (evenSide M)) hO_nonempty
  have hwil_pos : 0 < (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar (globalSFSet M δ)ᶜ).toReal := by
    have hle_m : wilsonLaw su3GaugeGroup (evenSide M) β su3Haar O ≤
        wilsonLaw su3GaugeGroup (evenSide M) β su3Haar (globalSFSet M δ)ᶜ := measure_mono hO_sub
    have hO_wpos : 0 < wilsonLaw su3GaugeGroup (evenSide M) β su3Haar O := by
      unfold wilsonLaw
      rw [withDensity_apply _ hO_open.measurableSet]
      have hcontE : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => -β * wilsonEnergy U) :=
        continuous_const.mul (su3_wilsonEnergy_cont (evenSide M))
      have hZpos : 0 < ∫ V, Real.exp (-β * wilsonEnergy V) ∂wilsonPrior (evenSide M) :=
        integral_exp_pos_prob hcontE
      obtain ⟨Umin, _, hUmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcontE.continuousOn
      let cmin : ℝ := Real.exp (-β * wilsonEnergy Umin) /
        ∫ V, Real.exp (-β * wilsonEnergy V) ∂wilsonPrior (evenSide M)
      have hcmin_pos : 0 < cmin := div_pos (Real.exp_pos _) hZpos
      have hmin_le : ENNReal.ofReal cmin * wilsonPrior (evenSide M) O ≤
          ∫⁻ U in O, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) /
            ∫ V, Real.exp (-β * wilsonEnergy V) ∂wilsonPrior (evenSide M)) ∂wilsonPrior (evenSide M) := by
        calc ENNReal.ofReal cmin * wilsonPrior (evenSide M) O
            = ∫⁻ _U in O, ENNReal.ofReal cmin ∂wilsonPrior (evenSide M) := by
                rw [setLIntegral_const]
          _ ≤ _ := setLIntegral_mono' hO_open.measurableSet fun U _ =>
                ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
                  (Real.exp_le_exp.mpr (hUmin (Set.mem_univ U))) hZpos.le)
      exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcmin_pos).ne' hprior_pos.ne') hmin_le
    haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
      su3WilsonLaw_isProbability (evenSide M) β
    exact ENNReal.toReal_pos (lt_of_lt_of_le hO_wpos hle_m).ne' (measure_ne_top _ _)
  -- Integrate `softBlockedDensity = SF + LF` over `coarseHaarPrior M`:
  obtain ⟨hk_cont, hk_bnds⟩ := balabanKernel_continuous_and_bounds M hκ
  have hSF_int_V : Integrable (softBlockedDensitySF M β κ_B δ) (coarseHaarPrior M) := by
    let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
    haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
    have hprod_k : Integrable (Function.uncurry fun V U => balabanKernel M κ_B U V)
        ((coarseHaarPrior M).prod μ) :=
      cont_int _ (balabanKernel_continuous_swap M hκ)
    have hprod_sf : Integrable
        (Function.uncurry fun V U => (globalSFSet M δ).indicator (fun U' => balabanKernel M κ_B U' V) U)
        ((coarseHaarPrior M).prod μ) := by
      have heq : (Function.uncurry fun V U =>
            (globalSFSet M δ).indicator (fun U' => balabanKernel M κ_B U' V) U) =
          ((Set.univ : Set (Configuration su3GaugeGroup M)) ×ˢ globalSFSet M δ).indicator
            (Function.uncurry fun V U => balabanKernel M κ_B U V) := by
        funext ⟨V, U⟩; by_cases hU : U ∈ globalSFSet M δ <;> simp [hU]
      rw [heq]
      exact hprod_k.indicator
        ((MeasurableSet.univ : MeasurableSet (Set.univ : Set (Configuration su3GaugeGroup M))).prod
          (measurableSet_globalSFSet M δ))
    exact hprod_sf.integral_prod_left
  have hLF_int_V : Integrable (softBlockedDensityLF M β κ_B δ) (coarseHaarPrior M) := by
    let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
    haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
    have hprod_k : Integrable (Function.uncurry fun V U => balabanKernel M κ_B U V)
        ((coarseHaarPrior M).prod μ) :=
      cont_int _ (balabanKernel_continuous_swap M hκ)
    have hprod_lf : Integrable
        (Function.uncurry fun V U => (globalSFSet M δ)ᶜ.indicator (fun U' => balabanKernel M κ_B U' V) U)
        ((coarseHaarPrior M).prod μ) := by
      have heq : (Function.uncurry fun V U =>
            (globalSFSet M δ)ᶜ.indicator (fun U' => balabanKernel M κ_B U' V) U) =
          ((Set.univ : Set (Configuration su3GaugeGroup M)) ×ˢ (globalSFSet M δ)ᶜ).indicator
            (Function.uncurry fun V U => balabanKernel M κ_B U V) := by
        funext ⟨V, U⟩; by_cases hU : U ∈ (globalSFSet M δ)ᶜ <;> simp [hU]
      rw [heq]
      exact hprod_k.indicator
        ((MeasurableSet.univ : MeasurableSet (Set.univ : Set (Configuration su3GaugeGroup M))).prod
          (measurableSet_globalSFSet M δ).compl)
    exact hprod_lf.integral_prod_left
  have hsum_int : (∫ V, softBlockedDensitySF M β κ_B δ V ∂(coarseHaarPrior M)) +
      (∫ V, softBlockedDensityLF M β κ_B δ V ∂(coarseHaarPrior M)) = 1 := by
    rw [← integral_add hSF_int_V hLF_int_V]
    have hfe : (fun V => softBlockedDensitySF M β κ_B δ V + softBlockedDensityLF M β κ_B δ V) =
        softBlockedDensity M β κ_B := funext fun V => (hsplit V).symm
    rw [hfe]; exact hunit
  linarith

/-- **Negative Control 6 (Honest Open Physical Canyon & SF Cluster-Bridge Boundary at `β = 6`):**
At physical lattice coupling `β = 6`, Lemma #16's sub-`100` analytic SF estimate still exceeds `3 >> 0.027798`,
certifying honestly that the nonlinear-Wilson-to-Gaussian `SmallFieldClusterBridge`, the intermediate
crossover canyon `(0.467..0.6990, 93)`, and the Clay Millennium continuum limit `a → 0` remain explicitly OPEN! -/
theorem neg_ctrl_06_canyon_open_at_beta_6_for_measure_link :
    (277977 / 10000000 : ℝ) < su3Sub100AllMRGSource 6 ∧
    (3 : ℝ) < su3Sub100AllMRGSource 6 :=
  neg_ctrl_06_canyon_open_at_beta_6_for_sub100_uv_estimate

end
end YangMills.SU3BalabanMeasureLink

/-! ### Full `#print axioms` Audit (`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`) -/
#print axioms YangMills.SU3BalabanMeasureLink.balabanKernel_continuous_and_bounds
#print axioms YangMills.SU3BalabanMeasureLink.softBlockPush_prob_and_fubini
#print axioms YangMills.SU3BalabanMeasureLink.softBlockedWilsonLaw_gauge_invariant_and_axial
#print axioms YangMills.SU3BalabanMeasureLink.iterSoftBlockedWilsonLaw_prob_semigroup_and_gauge_invariant
#print axioms YangMills.SU3BalabanMeasureLink.softBlockPush_markov_L1_and_obs_contraction
#print axioms YangMills.SU3BalabanMeasureLink.iterSoftBlockPush_additive_telescope
#print axioms YangMills.SU3BalabanMeasureLink.softBlockedDensity_exact_sf_lf_decomposition
#print axioms YangMills.SU3BalabanMeasureLink.softBlockedLF_fubini_peierls_sub100
#print axioms YangMills.SU3BalabanMeasureLink.softBlockedWilsonLaw_eq_withDensity_coarseWilson
#print axioms YangMills.SU3BalabanMeasureLink.sevenSpeciesPolyWeight_pos_of_fp_bounds
#print axioms YangMills.SU3BalabanMeasureLink.softBlocked_polymer_expectation_bridge
#print axioms YangMills.SU3BalabanMeasureLink.su3_sub100_softBlocked_measure_master_bridge
#print axioms YangMills.SU3BalabanMeasureLink.neg_ctrl_01_unnormalized_kernel_loses_probability_mass
#print axioms YangMills.SU3BalabanMeasureLink.neg_ctrl_02_untransported_kernel_breaks_coarse_gauge
#print axioms YangMills.SU3BalabanMeasureLink.neg_ctrl_03_negative_kappa_reverses_block_spin_weighting
#print axioms YangMills.SU3BalabanMeasureLink.neg_ctrl_04_nonzero_delta_nl_shifts_expectation
#print axioms YangMills.SU3BalabanMeasureLink.neg_ctrl_05_dropping_lf_tail_loses_probability_mass
#print axioms YangMills.SU3BalabanMeasureLink.neg_ctrl_06_canyon_open_at_beta_6_for_measure_link
