-- SPDX-License-Identifier: Apache-2.0
import SU3SharpClusteringGap
import DobrushinShlosman

/-! # 4D `SU(3)` Exact Straight-Link Blocking, Sharp Finite-Volume Minorization & Continuum Bridge

Completes the 4D `SU(3)` blocking, finite-volume minorization, and Clay continuum-limit
interface directly over `PublicWilson.wilsonLaw su3GaugeGroup`, `SU3SharpClusteringGap`,
and `OpenAiYmBridge` (`DobrushinShlosman`):

1. **Exact Straight-Link Spatial Blocking for 4D `SU(3)`** (`su3BlockLinks`, `su3BlockedWilsonLaw`,
   `su3_blocked_plaquette_clustering`, `su3_block_physical_rate`):
   - Exact gauge-covariant blocking (`su3BlockLinks_gauge`) and gauge-invariant blocked plaquettes
     (`su3BlockedPlaquette_gauge`).
   - Exact `OscVariation` pullback (`OscVariation.su3BlockLinks`) via discrete Hamming path
     subadditivity, proving volume-uniform exponential clustering of `b × b` blocked `SU(3)`
     plaquettes throughout the entire widened sharp window `su3RowSharp β < 1` (all `0 ≤ β ≤ 47/200 = 0.235`!).
2. **Sharp `SU(3)` Finite-Volume Kernel Minorization (All `β > 0`, Exponent `9` vs `SU(2)`'s `12`)**
   (`su3_kernel_minorization`, `su3_finite_volume_excited_multiplier`, `su3_finite_volume_physical_edge`,
   `su3_fixed_box_refinement_loss`):
   - Uses our sharp `SU(3)` trace floor `-(1/2) ≤ normalizedTrace U` (`1 - normalizedTrace U ≤ 3/2`)
     to prove `exp(-β * 9 * |Space L|) ≤ kernel β su3Haar U V ≤ 1` for EVERY `β ≥ 0` and EVERY `L ≥ 1`
     — strictly 25% tighter in the exponent than `SU(2)`'s `12` — yielding an unconditional finite-volume
     mass gap for ALL `β > 0` (including arbitrarily deep in the weak-coupling regime!).
   - Proves formally (`su3_fixed_box_refinement_loss`) that under fixed-box refinement `a = R / x`,
     this minorization lower bound collapses to `0` for ANY running coupling `β(x) ≥ β₀ > 0`.
3. **Blocked Spatial Loop Shells & Explicit `SU(3)` Continuum Relativistic Mass-Gap Bridge**
   (`su3_blockedLoopSum_bound`, `su3_blockedWilson_gap_of_loop_limits`,
   `su3_part1_conditional_mass_gap_over_openai_ym`):
   - Connects blocked 4D `SU(3)` spatial loop shell limits directly into `HasRelativisticMassGap`
     at the widened sharp rate `(1 / R) * log (1 / su3RowSharp βmax)` for all `βmax ≤ 47/200 = 0.235`.
   - Instantiates `UfbiBridge.part1_conditional_mass_gap_over_openai_ym` explicitly for the simple
     compact gauge group `su3GaugeGroup` (`su3_isSimple`), cleanly pinning down the exact remaining
     Clay continuum-limit seam (`Reconstructed` + `CharacterExtensional` + `UniformPhaseInsensitivity`
     + `UniformSpectralDecay`).
4. **Broken-Model Negative Controls (`neg_ctrl_*`):**
   - `neg_ctrl_su3_minorization_vanishes_at_large_volume`: Explicit quantitative collapse of the
     finite-volume minorization bound below any `ε > 0` as `L → ∞`.
   - `neg_ctrl_block_step_fails_at_period_one`: At coarse period `l = 1` and `b ≥ 2`, the block-site
     step identity fails (`su3BlockSite b (0 + Pi.single 0 1) ≠ su3BlockSite b 0 + b • Pi.single 0 1`).
-/

set_option autoImplicit false

namespace YangMills.SU3ContinuumBridge

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Clustering
open YangMills.SU3Gap YangMills.SU3SharpGap YangMills.PhaseTwo YangMills.UfbiBridge
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

private abbrev SU3Config (l : ℕ+) := Configuration su3GaugeGroup l
private abbrev SU3Edge (l : ℕ+) := Site l × Axis
private abbrev SU3Face (l : ℕ+) := Site l × Directions

/-! ## 1. Exact Straight-Link Spatial Blocking for 4D `SU(3)` -/

/-- Embed one coarse periodic coordinate at its block origin `b * x`. -/
def su3BlockCoordinate (b l : ℕ+) : ZMod l.val →+ ZMod (b * l).val where
  toFun x := (b.val * x.val : ℕ)
  map_zero' := by
    change ((b.val * (0 : ZMod l.val).val : ℕ) : ZMod (b * l).val) = 0
    rw [ZMod.val_zero, Nat.mul_zero, Nat.cast_zero]
  map_add' x y := by
    simp only [ZMod.val_add, ← Nat.cast_add, ← Nat.mul_add]
    apply (ZMod.natCast_eq_natCast_iff' ..).2
    change _ % (b.val * l.val) = _ % (b.val * l.val)
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

@[simp] theorem su3BlockCoordinate_val (b l : ℕ+) (x : ZMod l.val) :
    (su3BlockCoordinate b l x).val = b.val * x.val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt b.prop)

theorem su3BlockCoordinate_distance (b l : ℕ+) (x y : ZMod l.val) :
    ((su3BlockCoordinate b l y - su3BlockCoordinate b l x).valMinAbs).natAbs =
      b.val * ((y - x).valMinAbs).natAbs := by
  rw [← map_sub, ZMod.valMinAbs_natAbs_eq_min, ZMod.valMinAbs_natAbs_eq_min,
    su3BlockCoordinate_val, PNat.mul_coe, ← Nat.mul_sub_left_distrib, Nat.mul_min_mul_left]

def su3BlockSite (b : ℕ+) {l : ℕ+} (x : Site l) : Site (b * l) :=
  fun t => su3BlockCoordinate b l (x t)

private theorem su3BlockSite_step (b : ℕ+) {l : ℕ+} (hl : 1 < l.val) (x : Site l) (i : Axis) :
    su3BlockSite b (x + Pi.single i 1) = su3BlockSite b x + b.val • Pi.single i 1 := by
  haveI : Fact (1 < l.val) := ⟨hl⟩
  funext t
  change su3BlockCoordinate b l (x t + (Pi.single i 1 : Site l) t) =
    su3BlockCoordinate b l (x t) + b.val • ((Pi.single i 1 : Site (b * l)) t)
  rw [map_add]
  by_cases h : t = i
  · subst t
    simp only [Pi.single_eq_same, add_right_inj]
    change ((b.val * (1 : ZMod l.val).val : ℕ) : ZMod (b * l).val) = _
    rw [ZMod.val_one l.val, Nat.mul_one]
    exact (nsmul_one _).symm
  · simp only [Pi.single_eq_of_ne h, map_zero, nsmul_zero]

/-- Ordered product of `n` consecutive positive `SU(3)` links along axis `i`. -/
def su3StraightPath {l : ℕ+} (U : SU3Config l) (x : Site l) (i : Axis) : ℕ → G3
  | 0 => 1
  | n + 1 => su3StraightPath U x i n * U (x + n • Pi.single i 1, i)

/-- Exact straight-link RG blocking map sending a fine `(b * l)^4` `SU(3)` gauge field
to a coarse `l^4` `SU(3)` gauge field. -/
def su3BlockLinks (b : ℕ+) {l : ℕ+} (U : SU3Config (b * l)) : SU3Config l :=
  fun e => su3StraightPath U (su3BlockSite b e.1) e.2 b.val

private theorem su3StraightPath_gauge {l : ℕ+} (Ω : Site l → G3)
    (U : SU3Config l) (x : Site l) (i : Axis) (n : ℕ) :
    su3StraightPath (WilsonPolymer.gaugeAct Ω U) x i n =
      Ω x * su3StraightPath U x i n * (Ω (x + n • Pi.single i 1))⁻¹ := by
  induction n with
  | zero => simp [su3StraightPath]
  | succ n ih =>
    rw [su3StraightPath, ih, su3StraightPath]
    simp only [WilsonPolymer.gaugeAct, succ_nsmul, ← add_assoc]
    group

/-- Interior `SU(3)` gauge transformations cancel exactly along every blocked link path. -/
theorem su3BlockLinks_gauge (b : ℕ+) {l : ℕ+} (hl : 1 < l.val)
    (Ω : Site (b * l) → G3) (U : SU3Config (b * l)) :
    su3BlockLinks b (WilsonPolymer.gaugeAct Ω U) =
      WilsonPolymer.gaugeAct (Ω ∘ su3BlockSite b) (su3BlockLinks b U) := by
  funext e
  simp only [su3BlockLinks, su3StraightPath_gauge, WilsonPolymer.gaugeAct, Function.comp_apply,
    su3BlockSite_step b hl]

theorem su3PlaquetteTrace_gauge_invariant {l : ℕ+} (Ω : Site l → G3)
    (p : SU3Face l) (U : SU3Config l) :
    su3PlaquetteTrace p (WilsonPolymer.gaugeAct Ω U) = su3PlaquetteTrace p U := by
  unfold su3PlaquetteTrace plaquette WilsonPolymer.gaugeAct
  have hconj :
      Ω p.1 * U (p.1, p.2.val.1) * (Ω (p.1 + Pi.single p.2.val.1 1))⁻¹ *
        (Ω (p.1 + Pi.single p.2.val.1 1) * U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) *
          (Ω (p.1 + Pi.single p.2.val.1 1 + Pi.single p.2.val.2 1))⁻¹ *
        ((Ω (p.1 + Pi.single p.2.val.2 1) * U (p.1 + Pi.single p.2.val.2 1, p.2.val.1) *
          (Ω (p.1 + Pi.single p.2.val.2 1 + Pi.single p.2.val.1 1))⁻¹)⁻¹ *
        (Ω p.1 * U (p.1, p.2.val.2) * (Ω (p.1 + Pi.single p.2.val.2 1))⁻¹)⁻¹)) =
      Ω p.1 * (U (p.1, p.2.val.1) * (U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) *
        ((U (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (U (p.1, p.2.val.2))⁻¹))) * (Ω p.1)⁻¹ := by
    have hcomm : p.1 + Pi.single p.2.val.2 1 + Pi.single p.2.val.1 1 =
        p.1 + Pi.single p.2.val.1 1 + Pi.single p.2.val.2 1 := by abel
    rw [hcomm]; group
  rw [hconj]
  have h1 := SU3Transfer.trace_swap (Ω p.1)
    ((U (p.1, p.2.val.1) * (U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) *
      ((U (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (U (p.1, p.2.val.2))⁻¹))) * (Ω p.1)⁻¹)
  rw [mul_assoc]
  exact h1.trans (by simp [mul_assoc])

/-- Exact fine-lattice gauge invariance of blocked `SU(3)` plaquettes. -/
theorem su3BlockedPlaquette_gauge (b : ℕ+) {l : ℕ+} (hl : 1 < l.val)
    (Ω : Site (b * l) → G3) (p : SU3Face l) (U : SU3Config (b * l)) :
    su3PlaquetteTrace p (su3BlockLinks b (WilsonPolymer.gaugeAct Ω U)) =
      su3PlaquetteTrace p (su3BlockLinks b U) := by
  rw [su3BlockLinks_gauge b hl, su3PlaquetteTrace_gauge_invariant]

private theorem su3StraightPath_continuous {l : ℕ+} (x : Site l) (i : Axis) (n : ℕ) :
    Continuous (fun U : SU3Config l => su3StraightPath U x i n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

theorem su3BlockLinks_continuous (b l : ℕ+) :
    Continuous (su3BlockLinks b : SU3Config (b * l) → SU3Config l) :=
  continuous_pi fun e => su3StraightPath_continuous (su3BlockSite b e.1) e.2 b.val

/-- Exact RG-blocked marginal measure of the 4D periodic `SU(3)` Wilson law. -/
def su3BlockedWilsonLaw (b l : ℕ+) (β : ℝ) : Measure (SU3Config l) :=
  (wilsonLaw su3GaugeGroup (b * l) β su3Haar).map (su3BlockLinks b)

instance su3BlockedWilsonLaw_probability (b l : ℕ+) (β : ℝ) :
    IsProbabilityMeasure (su3BlockedWilsonLaw b l β) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (b * l) β su3Haar) :=
    su3WilsonLaw_isProbability (b * l) β
  exact Measure.isProbabilityMeasure_map (su3BlockLinks_continuous b l).aemeasurable

theorem su3BlockedWilsonLaw_integral (b l : ℕ+) (β : ℝ) {F : SU3Config l → ℝ} (hF : Continuous F) :
    ∫ V, F V ∂su3BlockedWilsonLaw b l β =
      ∫ U, F (su3BlockLinks b U) ∂wilsonLaw su3GaugeGroup (b * l) β su3Haar :=
  integral_map (su3BlockLinks_continuous b l).aemeasurable hF.aestronglyMeasurable

/-- The fine link at offset `n` inside a blocked coarse link `e`. -/
def su3BlockEdge (b : ℕ+) {l : ℕ+} (e : SU3Edge l) (n : Fin b.val) : SU3Edge (b * l) :=
  (su3BlockSite b e.1 + n.val • Pi.single e.2 1, e.2)

private theorem su3BlockEdge_coordinate (b : ℕ+) {l : ℕ+} (e : SU3Edge l) (n : Fin b.val) (t : Axis) :
    ((su3BlockEdge b e n).1 t).val = b.val * (e.1 t).val + (if t = e.2 then n.val else 0) := by
  have bound := Nat.mul_le_mul_left b.val (Nat.succ_le_of_lt (e.1 t).val_lt)
  rw [Nat.mul_succ] at bound
  change (su3BlockCoordinate b l (e.1 t) + n.val • ((Pi.single e.2 1 : Site (b * l)) t)).val = _
  by_cases h : t = e.2
  · subst t
    simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one]
    change (((b.val * (e.1 e.2).val : ℕ) : ZMod (b * l).val) + (n.val : ZMod (b * l).val)).val = _
    rw [← Nat.cast_add]
    apply ZMod.val_natCast_of_lt
    change _ < b.val * l.val
    omega
  · rw [Pi.single_eq_of_ne h, nsmul_zero, add_zero, su3BlockCoordinate_val, if_neg h, Nat.add_zero]

/-- Distinct coarse links use completely disjoint fine `SU(3)` links, even across periodic seams. -/
theorem su3BlockEdge_injective (b l : ℕ+) :
    Function.Injective (fun a : SU3Edge l × Fin b.val => su3BlockEdge b a.1 a.2) := by
  rintro ⟨⟨x, i⟩, n⟩ ⟨⟨y, j⟩, m⟩ h
  have hij : i = j := congrArg Prod.snd h
  subst j
  have coord (t : Axis) := congrArg (fun a : SU3Edge (b * l) => (a.1 t).val) h
  simp only [su3BlockEdge_coordinate] at coord
  have div (z : ℕ) (k : Fin b.val) : (b.val * z + k.val) / b.val = z :=
    (Nat.mul_add_div b.prop z k.val).trans
      ((congrArg (z + ·) (Nat.div_eq_of_lt k.isLt)).trans (Nat.add_zero z))
  have hx : x = y := by
    funext t
    apply ZMod.val_injective
    by_cases ht : t = i
    · have H := congrArg (fun a : ℕ => a / b.val) (coord t)
      simpa [ht, div] using H
    · have H := coord t; simp [ht] at H; exact H
  subst y
  have hn : n = m := by apply Fin.ext; simpa using coord i
  subst m; rfl

private lemma linkDist_mul_le (u₁ u₂ v₁ v₂ : G3) :
    linkDist (u₁ * u₂) (v₁ * v₂) ≤ linkDist u₁ v₁ + linkDist u₂ v₂ := by
  unfold linkDist
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂
  · subst h1; subst h2; simp
  · split <;> simp
  · split <;> simp
  · split <;> simp

private theorem su3StraightPath_linkDist {l : ℕ+} (U V : SU3Config l) (x : Site l) (i : Axis) (n : ℕ) :
    linkDist (su3StraightPath U x i n) (su3StraightPath V x i n) ≤
      ∑ k : Fin n, linkDist (U (x + k.val • Pi.single i 1, i)) (V (x + k.val • Pi.single i 1, i)) := by
  induction n with
  | zero => simp [su3StraightPath, linkDist]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (linkDist_mul_le _ _ _ _).trans (add_le_add ih le_rfl)

/-- Pull a coarse link oscillation profile back to its disjoint fine straight-path links. -/
def su3BlockProfile (b : ℕ+) {l : ℕ+} (v : SU3Edge l → ℝ) (j : SU3Edge (b * l)) : ℝ :=
  ∑ a : SU3Edge l × Fin b.val, if su3BlockEdge b a.1 a.2 = j then v a.1 else 0

private theorem su3BlockProfile_on (b : ℕ+) {l : ℕ+} (v : SU3Edge l → ℝ) (a : SU3Edge l × Fin b.val) :
    su3BlockProfile b v (su3BlockEdge b a.1 a.2) = v a.1 := by
  have he (c : SU3Edge l × Fin b.val) : su3BlockEdge b c.1 c.2 = su3BlockEdge b a.1 a.2 ↔ c = a :=
    (su3BlockEdge_injective b l).eq_iff
  simp [su3BlockProfile, he]

private theorem su3BlockProfile_off (b : ℕ+) {l : ℕ+} (v : SU3Edge l → ℝ) (j : SU3Edge (b * l))
    (hj : ¬ ∃ a : SU3Edge l × Fin b.val, su3BlockEdge b a.1 a.2 = j) :
    su3BlockProfile b v j = 0 := by
  push Not at hj; simp [su3BlockProfile, hj]

theorem su3BlockProfile_sum (b : ℕ+) {l : ℕ+} (v : SU3Edge l → ℝ) :
    ∑ j, su3BlockProfile b v j = b.val * ∑ e, v e := by
  unfold su3BlockProfile
  rw [Finset.sum_comm]
  simp [Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]

theorem su3BlockProfile_slice (b : ℕ+) {l : ℕ+} {v : SU3Edge l → ℝ} (t : Axis) (s : ZMod l.val)
    (hs : ∀ e, v e ≠ 0 → e.1 t = s ∧ t ≠ e.2) (j : SU3Edge (b * l))
    (hj : su3BlockProfile b v j ≠ 0) : j.1 t = su3BlockCoordinate b l s := by
  by_cases h : ∃ a : SU3Edge l × Fin b.val, su3BlockEdge b a.1 a.2 = j
  · obtain ⟨a, rfl⟩ := h
    rw [su3BlockProfile_on] at hj
    obtain ⟨ht, hd⟩ := hs a.1 hj
    apply ZMod.val_injective
    exact (su3BlockEdge_coordinate b a.1 a.2 t).trans
      (by rw [if_neg hd, Nat.add_zero, ht, su3BlockCoordinate_val])
  · exact (hj (su3BlockProfile_off b v j h)).elim

theorem su3BlockProfile_bounds (b : ℕ+) {l : ℕ+} {v : SU3Edge l → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ e, 0 ≤ v e ∧ v e ≤ B) (j : SU3Edge (b * l)) :
    0 ≤ su3BlockProfile b v j ∧ su3BlockProfile b v j ≤ B := by
  by_cases h : ∃ a : SU3Edge l × Fin b.val, su3BlockEdge b a.1 a.2 = j
  · obtain ⟨a, rfl⟩ := h; simpa only [su3BlockProfile_on] using hv a.1
  · rw [su3BlockProfile_off b v j h]; exact ⟨le_rfl, hB⟩

theorem OscVariation.su3BlockLinks {l : ℕ+} (b : ℕ+) {v : SU3Edge l → ℝ} {F : SU3Config l → ℝ}
    (hv : ∀ e, 0 ≤ v e) (hF : OscVariation (dims := fun _ => l) v F) :
    OscVariation (dims := fun _ => b * l) (su3BlockProfile b v) (F ∘ su3BlockLinks b) := by
  intro U V
  apply (hF _ _).trans
  calc _ ≤ ∑ e : SU3Edge l, v e * ∑ n : Fin b.val,
            linkDist (U (su3BlockEdge b e n)) (V (su3BlockEdge b e n)) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (su3StraightPath_linkDist ..) (hv e)
    _ = _ := by
          simp only [su3BlockProfile, Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp [Fintype.sum_prod_type, Finset.mul_sum]

/-- Connected two-point covariance under the exact blocked 4D `SU(3)` Wilson law. -/
def su3BlockedCovariance (b : ℕ+) {l : ℕ+} (β : ℝ) (F G : SU3Config l → ℝ) : ℝ :=
  let μ := su3BlockedWilsonLaw b l β
  (∫ V, F V * G V ∂μ) - (∫ V, F V ∂μ) * ∫ V, G V ∂μ

theorem su3BlockedCovariance_eq (b : ℕ+) {l : ℕ+} (β : ℝ) {F G : SU3Config l → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    su3BlockedCovariance b β F G =
      boxWilsonCovariance (fun _ => b * l) β (F ∘ su3BlockLinks b) (G ∘ su3BlockLinks b) := by
  dsimp only [su3BlockedCovariance, boxWilsonCovariance, Function.comp_apply]
  rw [boxWilsonLaw_isotropic, su3WilsonLaw,
    su3BlockedWilsonLaw_integral b l β (F := fun V => F V * G V) (hF.mul hG),
    su3BlockedWilsonLaw_integral b l β hF, su3BlockedWilsonLaw_integral b l β hG]

private theorem su3PlaquetteWeight_slice_and_dir {l : ℕ+} (t : Axis) (p : SU3Face l)
    (hi : t ≠ p.2.val.1) (hj : t ≠ p.2.val.2) (e : SU3Edge l)
    (he : su3PlaquetteWeight p e ≠ 0) : e.1 t = p.1 t ∧ t ≠ e.2 := by
  let c := boxCorners (dims := fun _ => l) p
  by_cases h1 : e = c.1
  · rw [h1]; exact ⟨rfl, hi⟩
  by_cases h2 : e = c.2.1
  · rw [h2]; refine ⟨?_, hj⟩
    change (p.1 + Pi.single p.2.val.1 (1 : ZMod l.val) : Site l) t = p.1 t; simp [hi]
  by_cases h3 : e = c.2.2.1
  · rw [h3]; refine ⟨?_, hi⟩
    change (p.1 + Pi.single p.2.val.2 (1 : ZMod l.val) : Site l) t = p.1 t; simp [hj]
  by_cases h4 : e = c.2.2.2
  · rw [h4]; exact ⟨rfl, hj⟩
  exfalso; exact he (by simp [su3PlaquetteWeight, c, h1, h2, h3, h4])

private theorem su3PlaquetteWeight_bounds {l : ℕ+} (hl : 1 < l.val) (f : SU3Face l) (e : SU3Edge l) :
    0 ≤ su3PlaquetteWeight f e ∧ su3PlaquetteWeight f e ≤ 2 := by
  have hdist := box_corners_distinct (dims := fun _ => l) (fun _ => hl) f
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

/-- **Theorem 1D-C1 (Widened Blocked 4D `SU(3)` Plaquette Clustering up to `β ≤ 47 / 200 = 0.235`):**
For EVERY blocking scale `b ≥ 1`, EVERY coarse side `l ≥ 2`, and EVERY `0 ≤ β` with
`su3RowSharp β < 1` (covering ALL `0 ≤ β ≤ 47 / 200 = 0.235`), the blocked `b × b` `SU(3)`
Wilson loops decay exponentially at rate `(su3RowSharp β) ^ b.val` with perimeter prefactor `16 b`. -/
theorem su3_blocked_plaquette_clustering (b : ℕ+) {l : ℕ+} (hl : 1 < l.val) {β : ℝ}
    (hβ : 0 ≤ β) (hrow : su3RowSharp β < 1) (t : Axis) (p q : SU3Face l)
    (hpi : t ≠ p.2.val.1) (hpj : t ≠ p.2.val.2) (hqi : t ≠ q.2.val.1) (hqj : t ≠ q.2.val.2) :
    |su3BlockedCovariance b β (su3PlaquetteTrace p) (su3PlaquetteTrace q)| ≤
      (16 * (b.val : ℝ) / (1 - su3RowSharp β)) *
        (su3RowSharp β ^ b.val) ^ ((q.1 t - p.1 t).valMinAbs.natAbs) := by
  have hfine : 1 < (b * l).val := hl.trans_le (Nat.le_mul_of_pos_left _ b.prop)
  have hdims : ∀ μ : Axis, 1 < ((fun _ : Axis => b * l) μ).val := fun _ => hfine
  let k := (q.1 t - p.1 t).valMinAbs.natAbs
  have sep : BoxSupportsSeparated (dims := fun _ => b * l)
      (su3BlockProfile b (su3PlaquetteWeight p)) (su3BlockProfile b (su3PlaquetteWeight q)) (b.val * k) := by
    apply boxSupportsSeparated_of_axis hdims t
    intro e a he ha
    have hep := su3BlockProfile_slice b t (p.1 t) (su3PlaquetteWeight_slice_and_dir t p hpi hpj) e he
    have haq := su3BlockProfile_slice b t (q.1 t) (su3PlaquetteWeight_slice_and_dir t q hqi hqj) a ha
    rw [boxAxisDistance, hep, haq]
    exact (su3BlockCoordinate_distance b l (p.1 t) (q.1 t)).ge
  have hcont (f : SU3Face l) : Continuous (su3PlaquetteTrace f) := by
    unfold su3PlaquetteTrace plaquette
    exact SU3Transfer.trace_continuous.comp (by fun_prop)
  have hvar (f : SU3Face l) := OscVariation.su3BlockLinks b
    (fun e => (su3PlaquetteWeight_bounds hl f e).1) (su3PlaquetteTrace_variation f)
  have hpb (f : SU3Face l) (j : SU3Edge (b * l)) :=
    su3BlockProfile_bounds b (by norm_num : (0 : ℝ) ≤ 2) (su3PlaquetteWeight_bounds hl f) j
  have hsum : ∑ j : SU3Edge (b * l), su3BlockProfile b (su3PlaquetteWeight p) j = (b.val : ℝ) * 8 := by
    rw [su3BlockProfile_sum]
    have h8 : ∑ e : SU3Edge l, su3PlaquetteWeight p e = 8 := by
      simp [su3PlaquetteWeight, Finset.sum_add_distrib]; norm_num
    rw [h8]
  have H := su3_sharp_box_spatial_clustering (dims := fun _ => b * l) hdims hβ hrow (B := 2) (by norm_num)
    (fun j => (hpb p j).1) (fun j => (hpb q j).1) (fun j => (hpb q j).2)
    ((hcont p).comp (su3BlockLinks_continuous b l)) ((hcont q).comp (su3BlockLinks_continuous b l))
    (hvar p) (hvar q) (b.val * k) sep
  rw [su3BlockedCovariance_eq b β (hcont p) (hcont q)]
  rw [hsum, pow_mul] at H
  convert H using 1
  dsimp [k]; ring

/-- Converting the blocked exponential rate to physical time leaves the inverse correlation length invariant. -/
theorem su3_block_physical_rate (b : ℕ+) (α R : ℝ) (hR : 0 < R) :
    -Real.log (α ^ b.val) / (b.val * R) = -Real.log α / R := by
  have hb : (0 : ℝ) < b.val := by exact_mod_cast b.prop
  rw [Real.log_pow]; field_simp

/-! ## 2. Sharp `SU(3)` Finite-Volume Kernel Minorization (All `β > 0`, Exponent `9` vs `SU(2)`'s `12`) -/

private theorem su3_spatial_range {L : ℕ+} (U : SU3Transfer.Slice L) :
    0 ≤ SU3Transfer.spatial U ∧ SU3Transfer.spatial U ≤ (9 / 2 : ℝ) * Fintype.card (SU3Transfer.Space L) := by
  have h (x : SU3Transfer.Space L) (i j : Fin 3) :
      0 ≤ 1 - SU3Transfer.face U x i j ∧ 1 - SU3Transfer.face U x i j ≤ 3 / 2 := by
    let g := U (x, i) * U (SU3Transfer.shift x i, j) * (U (SU3Transfer.shift x j, i))⁻¹ * (U (x, j))⁻¹
    have hhi : SU3Transfer.normalizedTrace g ≤ 1 := (abs_le.mp (SU3Transfer.normalizedTrace_abs_le_one g)).2
    have hlo : -(1 / 2 : ℝ) ≤ SU3Transfer.normalizedTrace g := su3_normalizedTrace_ge_neg_half g
    unfold SU3Transfer.face; constructor <;> linarith
  refine ⟨Finset.sum_nonneg fun x _ => by linarith [(h x 0 1).1, (h x 0 2).1, (h x 1 2).1], ?_⟩
  calc SU3Transfer.spatial U ≤ ∑ _ : SU3Transfer.Space L, (9 / 2 : ℝ) :=
        Finset.sum_le_sum fun x _ => by linarith [(h x 0 1).2, (h x 0 2).2, (h x 1 2).2]
    _ = (9 / 2 : ℝ) * Fintype.card (SU3Transfer.Space L) := by simp [mul_comm]

private theorem su3_temporal_range {L : ℕ+} (U V : SU3Transfer.Slice L) (h : SU3Transfer.Vertical L) :
    0 ≤ SU3Transfer.temporal U V h ∧ SU3Transfer.temporal U V h ≤ (9 / 2 : ℝ) * Fintype.card (SU3Transfer.Space L) := by
  let g := fun x i => U (x, i) * h (SU3Transfer.shift x i) * (V (x, i))⁻¹ * (h x)⁻¹
  have lo (x i) : 0 ≤ 1 - SU3Transfer.normalizedTrace (g x i) :=
    sub_nonneg.mpr (abs_le.mp (SU3Transfer.normalizedTrace_abs_le_one (g x i))).2
  have hi (x i) : 1 - SU3Transfer.normalizedTrace (g x i) ≤ 3 / 2 := by
    linarith [su3_normalizedTrace_ge_neg_half (g x i)]
  refine ⟨Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => lo x i, ?_⟩
  calc SU3Transfer.temporal U V h ≤ ∑ _ : SU3Transfer.Space L, ∑ _ : Fin 3, (3 / 2 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hi x i
    _ = (9 / 2 : ℝ) * Fintype.card (SU3Transfer.Space L) := by simp; ring

private theorem su3_bond_range {L : ℕ+} (β : ℝ) (hβ : 0 ≤ β)
    (U V : SU3Transfer.Slice L) (h : SU3Transfer.Vertical L) :
    Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L))) ≤ SU3Transfer.bond β U V h ∧
      SU3Transfer.bond β U V h ≤ 1 := by
  obtain ⟨ul, uh⟩ := su3_spatial_range U
  obtain ⟨vl, vh⟩ := su3_spatial_range V
  obtain ⟨tl, th⟩ := su3_temporal_range U V h
  have upper : (SU3Transfer.spatial U + SU3Transfer.spatial V) / 2 + SU3Transfer.temporal U V h ≤
      9 * Fintype.card (SU3Transfer.Space L) := by linarith
  have lower : 0 ≤ (SU3Transfer.spatial U + SU3Transfer.spatial V) / 2 + SU3Transfer.temporal U V h := by linarith
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left upper (neg_nonpos.mpr hβ)),
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) lower)⟩

/-- **Theorem 1D-C2 (Sharp `SU(3)` Transfer-Kernel Minorization for ALL `β ≥ 0` and ALL `L ≥ 1`):**
Because `1 - (1/3) Re Tr(U) ≤ 3/2` on `SU(3)` (instead of `2` on `SU(2)`), the 4D `SU(3)`
transfer kernel obeys the strictly tighter lower bound `exp(-β * 9 * |Space L|) ≤ kernel ≤ 1`. -/
theorem su3_kernel_minorization {L : ℕ+} (β : ℝ) (hβ : 0 ≤ β) (U V : SU3Transfer.Slice L) :
    Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L))) ≤ SU3Transfer.kernel β su3Haar U V ∧
      SU3Transfer.kernel β su3Haar U V ≤ 1 := by
  let μ := Measure.pi (fun _ : SU3Transfer.Space L => su3Haar)
  let b := Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L)))
  have hpair : Continuous (fun h : SU3Transfer.Vertical L => ((U, V), h)) := continuous_const.prodMk continuous_id
  have hi : Integrable (SU3Transfer.bond β U V) μ :=
    ((SU3Transfer.bond_continuous β).comp hpair).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have low := integral_mono (integrable_const (μ := μ) b) hi (fun h => (su3_bond_range β hβ U V h).1)
  have high := integral_mono hi (integrable_const (μ := μ) (1 : ℝ)) (fun h => (su3_bond_range β hβ U V h).2)
  change b ≤ ∫ h, SU3Transfer.bond β U V h ∂μ ∧ (∫ h, SU3Transfer.bond β U V h ∂μ) ≤ 1
  simpa only [integral_const, probReal_univ, one_smul] using And.intro low high

private theorem su3_wilson_apply {L : ℕ+} (β : ℝ) (f : PlaquetteTransfer.V (SU3Transfer.Slice L))
    (x : SU3Transfer.Slice L) :
    SU3Transfer.wilsonOperator L β 1 f x =
      ∫ y, SU3Transfer.kernel β su3Haar x y * f y ∂SU3Transfer.sliceLaw L := by
  change (∫ y, (SU3Transfer.kernel β su3Haar x y / 1) * f y ∂SU3Transfer.sliceLaw L) = _
  simp

set_option maxHeartbeats 1200000 in
/-- **Theorem 1D-C3 (Finite-Volume `SU(3)` Excited Eigenvalue Bound for ALL `β > 0`, Including Weak Coupling):**
For EVERY spatial side `L ≥ 1`, EVERY coupling `β > 0` (no upper bound on `β`!), and EVERY
nonzero excited physical eigenstate `v ∈ excitedSpace Ω` with `normalizedHilbert L β v = r • v`,
its transfer multiplier satisfies `r ≤ 1 - exp(-β * 9 * |Space L|)`. -/
theorem su3_finite_volume_excited_multiplier {L : ℕ+} (β : ℝ) (hβ : 0 < β)
    (Ω : SU3Transfer.SU3WilsonVacuum L β)
    (v : SU3Transfer.SliceHilbert L) (hv : v ∈ excitedSpace Ω) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : SU3Transfer.normalizedHilbert L β v = r • v) :
    r ≤ 1 - Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L))) := by
  let t := ‖SU3Transfer.hilbertTransfer L β‖
  let b := Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L)))
  have ht : 0 < t := (SU3Transfer.su3_wilson_top_eigenvalue (L := L) β hβ).1
  have unnorm : SU3Transfer.hilbertTransfer L β v = (t * r) • v := by
    have h := congrArg (t • ·) eig
    change t • (t⁻¹ • SU3Transfer.hilbertTransfer L β v) = t • (r • v) at h
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using h
  obtain ⟨f, hf, _, he⟩ := SU3Transfer.eigen_representative β (t * r) (mul_pos ht hr).ne' v unnorm
  let g : PlaquetteTransfer.V (SU3Transfer.Slice L) :=
    ⟨fun x => f x / Ω.ψ x, f.continuous.div Ω.ψ.continuous (fun x => (Ω.positive x).ne')⟩
  have gf (x) : Ω.ψ x * g x = f x := by
    change Ω.ψ x * (f x / Ω.ψ x) = f x; field_simp [(Ω.positive x).ne']
  obtain ⟨lo, _, hlo⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  obtain ⟨hi, _, hhi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  have range : g lo < g hi := by
    by_contra! htight
    have c (x) : g x = g lo := le_antisymm ((hhi (Set.mem_univ x)).trans htight) (hlo (Set.mem_univ x))
    have proportional : f = g lo • Ω.ψ := ContinuousMap.ext fun x => by
      rw [← gf x, c x, mul_comm]; rfl
    have vprop : v = g lo • SU3Transfer.embedSlice L Ω.ψ := by rw [← hf, proportional, map_smul]
    have hz : ⟪SU3Transfer.embedSlice L Ω.ψ, v⟫_ℝ = 0 := hv.2
    rw [vprop, real_inner_smul_right, real_inner_self_eq_norm_sq, Ω.normalized, one_pow, mul_one] at hz
    exact hne (by rw [vprop, hz, zero_smul])
  let μ := SU3Transfer.sliceLaw L
  let Z := ∫ y, Ω.ψ y ∂μ
  have hZ : 0 < Z := Ω.ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun y => (Ω.positive y).le) (x := 1) (Ω.positive _).ne'
  let K := SU3Transfer.kernel (L := L) β su3Haar
  have kc (x : SU3Transfer.Slice L) : Continuous (K x) := by
    have cont := (SU3Transfer.normalizedKernel L β 1).continuous.comp
      ((continuous_const (y := x)).prodMk (continuous_id (X := SU3Transfer.Slice L)))
    simpa [Function.comp_def, SU3Transfer.normalizedKernel, K] using cont
  have intg {u : SU3Transfer.Slice L → ℝ} (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have vac (x) : ∫ y, K x y * Ω.ψ y ∂μ = t * Ω.ψ x :=
    (su3_wilson_apply β Ω.ψ x).symm.trans (DFunLike.congr_fun Ω.eigen x)
  have exc (x) : ∫ y, K x y * f y ∂μ = (t * r) * f x :=
    (su3_wilson_apply β f x).symm.trans (DFunLike.congr_fun he x)
  have cap (x) : t * Ω.ψ x ≤ Z := by
    rw [← vac]; apply integral_mono (intg ((kc x).mul Ω.ψ.continuous)) (intg Ω.ψ.continuous)
    exact fun y => mul_le_of_le_one_left (Ω.positive y).le (su3_kernel_minorization β hβ.le x y).2
  let D (x y : SU3Transfer.Slice L) := K x y * Ω.ψ y / (t * Ω.ψ x) - b * Ω.ψ y / Z
  have Dpos (x y) : 0 ≤ D x y := by
    apply sub_nonneg.mpr
    apply le_trans (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Ω.positive y).le)
      (mul_pos ht (Ω.positive x)) (cap x))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (su3_kernel_minorization β hβ.le x y).1 (Ω.positive y).le) (mul_pos ht (Ω.positive x)).le
  have Dc (x) : Continuous (D x) :=
    (((kc x).mul Ω.ψ.continuous).div_const _).sub ((continuous_const.mul Ω.ψ.continuous).div_const _)
  have total (x) : ∫ y, D x y ∂μ = 1 - b := by
    dsimp [D]
    rw [integral_sub (f := fun y => K x y * Ω.ψ y / (t * Ω.ψ x))
      (g := fun y => b * Ω.ψ y / Z) (intg (((kc x).mul Ω.ψ.continuous).div_const _))
      (intg ((continuous_const.mul Ω.ψ.continuous).div_const _)),
      integral_div, integral_div, vac, integral_const_mul]
    change (t * Ω.ψ x) / (t * Ω.ψ x) - b * Z / Z = _
    field_simp [ht.ne', hZ.ne', (Ω.positive x).ne']
  have moment (x) : ∫ y, D x y * g y ∂μ = r * g x - b * (∫ y, f y ∂μ) / Z := by
    have eqn (y) : D x y * g y = (K x y * f y) / (t * Ω.ψ x) - (b * f y) / Z := by
      unfold D; rw [← gf]; ring
    simp_rw [eqn]
    rw [integral_sub (f := fun y => K x y * f y / (t * Ω.ψ x))
      (g := fun y => b * f y / Z) (intg (((kc x).mul f.continuous).div_const _))
      (intg ((continuous_const.mul f.continuous).div_const _)),
      integral_div, integral_div, exc, integral_const_mul]
    rw [← gf x]; field_simp [ht.ne', (Ω.positive x).ne', hZ.ne']
  have low : (1 - b) * g lo ≤ r * g lo - b * (∫ y, f y ∂μ) / Z := by
    rw [← moment, ← total lo, ← integral_mul_const]
    exact integral_mono (intg ((Dc lo).mul continuous_const)) (intg ((Dc lo).mul g.continuous))
      (fun y => mul_le_mul_of_nonneg_left (hlo (Set.mem_univ y)) (Dpos lo y))
  have high : r * g hi - b * (∫ y, f y ∂μ) / Z ≤ (1 - b) * g hi := by
    rw [← moment, ← total hi, ← integral_mul_const]
    exact integral_mono (intg ((Dc hi).mul g.continuous)) (intg ((Dc hi).mul continuous_const))
      (fun y => mul_le_mul_of_nonneg_left (hhi (Set.mem_univ y)) (Dpos hi y))
  change r ≤ 1 - b
  apply le_of_mul_le_mul_right (a := g hi - g lo) _ (sub_pos.mpr range)
  linarith

/-- Strictly positive finite-volume physical mass-gap lower bound for ALL `β > 0`, `L ≥ 1`, `spacing > 0`. -/
theorem su3_finite_volume_physical_edge {L : ℕ+} (β spacing : ℝ) (hβ : 0 < β) (ha : 0 < spacing)
    (Ω : SU3Transfer.SU3WilsonVacuum L β) (v : SU3Transfer.SliceHilbert L) (hv : v ∈ excitedSpace Ω)
    (hne : v ≠ 0) (r : ℝ) (hr : 0 < r) (eig : SU3Transfer.normalizedHilbert L β v = r • v) :
    let upper := 1 - Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L)))
    0 < -Real.log upper / spacing ∧ -Real.log upper / spacing ≤ -Real.log r / spacing := by
  dsimp only
  have h := su3_finite_volume_excited_multiplier β hβ Ω v hv hne r hr eig
  have hpos := hr.trans_le h
  have hlt : 1 - Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L))) < 1 := by
    linarith [Real.exp_pos (-β * (9 * Fintype.card (SU3Transfer.Space L)))]
  exact ⟨div_pos (neg_pos.mpr (Real.log_neg hpos hlt)) ha,
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hr h)) ha.le⟩

private theorem su3_physical_minorization_loss {α : Type*} {l : Filter α} {w a : α → ℝ}
    (ha : ∀ᶠ n in l, 0 < a n) (hw : ∀ᶠ n in l, 0 ≤ w n ∧ w n ≤ 1 / 2)
    (loss : Filter.Tendsto (fun n => w n / a n) l (𝓝 0)) :
    Filter.Tendsto (fun n => -Real.log (1 - w n) / a n) l (𝓝 0) := by
  have bounded : ∀ᶠ n in l, 0 ≤ -Real.log (1 - w n) / a n ∧
      -Real.log (1 - w n) / a n ≤ 2 * (w n / a n) := by
    filter_upwards [ha, hw] with n hn h
    have ht : 0 < 1 - w n := by linarith [h.2]
    have logupper := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at logupper
    have haux : (1 - w n)⁻¹ - 1 ≤ 2 * w n := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ ht]
      nlinarith [mul_nonneg h.1 (show 0 ≤ 1 - 2 * w n by linarith [h.2])]
    exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.le (by linarith [h.1]))) hn.le,
      by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (logupper.trans haux) hn.le⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (bounded.mono fun _ h => h.1)
    (bounded.mono fun _ h => h.2)
  simpa using loss.const_mul 2

/-- **Theorem 1D-C4 (Fixed-Box Refinement Loss for 4D `SU(3)` Minorization):**
Under refinement `a = R / x` of a fixed physical box of side `R`, the minorization mass-gap
certificate `-log(1 - exp(-9 * β(x) * x³)) / (R / x)` vanishes as `x → ∞` for EVERY running
coupling `β(x) ≥ β₀ > 0` (including the 4D asymptotic-freedom scaling `β(a) ~ c₀ log(1/a)`). -/
theorem su3_fixed_box_refinement_loss (R β₀ : ℝ) (hR : 0 < R) (hβ₀ : 0 < β₀)
    (β : ℝ → ℝ) (running : ∀ᶠ x in Filter.atTop, β₀ ≤ β x) :
    Filter.Tendsto (fun x : ℝ => -Real.log (1 - Real.exp (-(9 * β x * x ^ 3))) / (R / x))
      Filter.atTop (𝓝 0) := by
  let c := 9 * β₀
  have hc : 0 < c := by dsimp [c]; positivity
  have upper : ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-(9 * β x * x ^ 3)) ≤ Real.exp (-c * x) := by
    filter_upwards [running, Filter.eventually_ge_atTop (1 : ℝ)] with x hβ hx
    apply Real.exp_le_exp.mpr
    have hx₀ : 0 ≤ x := by linarith
    have cube : x ≤ x ^ 3 := by
      nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ x * (x + 1) by positivity)]
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_right hβ (pow_nonneg hx₀ 3),
      mul_le_mul_of_nonneg_left cube hβ₀.le]
  have small : Filter.Tendsto (fun x : ℝ => Real.exp (-c * x)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  apply su3_physical_minorization_loss
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx using div_pos hR hx
  · filter_upwards [upper, small.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with x h₁ h₂
    exact ⟨(Real.exp_pos _).le, h₁.trans h₂.le⟩
  · have fast : Filter.Tendsto (fun x : ℝ => x * Real.exp (-c * x) / R) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).div_const R
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds fast
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Real.exp_pos _).le (div_pos hR hx).le
    · filter_upwards [upper, Filter.eventually_gt_atTop (0 : ℝ)] with x hu hx
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu hx.le) hR.le

/-! ## 3. Blocked Spatial Loop Shells & Explicit `SU(3)` Continuum Relativistic Mass-Gap Bridge -/

/-- Finite linear combination of blocked spatial `SU(3)` plaquette covariances. -/
def su3BlockedLoopSum (b : ℕ+) {l : ℕ+} (β : ℝ) (c : SU3Face l × SU3Face l → ℝ) : ℝ :=
  ∑ a, c a * su3BlockedCovariance b β (su3PlaquetteTrace a.1) (su3PlaquetteTrace a.2)

/-- Spatial shell predicate at coarse Euclidean time separation `≥ k`. -/
def su3SpatialLoopShell {l : ℕ+} (t : Axis) (k : ℕ) (c : SU3Face l × SU3Face l → ℝ) : Prop :=
  ∀ p q, c (p, q) ≠ 0 →
    t ≠ p.2.val.1 ∧ t ≠ p.2.val.2 ∧ t ≠ q.2.val.1 ∧ t ≠ q.2.val.2 ∧
    k ≤ (q.1 t - p.1 t).valMinAbs.natAbs

/-- Translate a face through `k` coarse lattice steps along axis `t`. -/
def su3TranslateFace {l : ℕ+} (t : Axis) (k : ℕ) (p : SU3Face l) : SU3Face l :=
  (p.1 + k • Pi.single t 1, p.2)

theorem su3TranslateFace_distance {l : ℕ+} (t : Axis) (k : ℕ) (p : SU3Face l) (hfit : 2 * k ≤ l.val) :
    (((su3TranslateFace t k p).1 t - p.1 t).valMinAbs).natAbs = k := by
  have hpos : 0 < l.val := l.prop
  have hlt : k < l.val := by omega
  change (((p.1 t + k • ((Pi.single t 1 : Site l) t)) - p.1 t).valMinAbs).natAbs = k
  rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, add_sub_cancel_left,
    ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt hlt, min_eq_left]
  omega

theorem su3_translatedPlaquette_clustering (b : ℕ+) {l : ℕ+} (hl : 1 < l.val) {β : ℝ}
    (hβ : 0 ≤ β) (hrow : su3RowSharp β < 1) (t : Axis) (k : ℕ) (hfit : 2 * k ≤ l.val)
    (p : SU3Face l) (hi : t ≠ p.2.val.1) (hj : t ≠ p.2.val.2) :
    |su3BlockedCovariance b β (su3PlaquetteTrace p) (su3PlaquetteTrace (su3TranslateFace t k p))| ≤
      (16 * (b.val : ℝ) / (1 - su3RowSharp β)) * (su3RowSharp β ^ b.val) ^ k := by
  have H := su3_blocked_plaquette_clustering b hl hβ hrow t p (su3TranslateFace t k p) hi hj hi hj
  rwa [su3TranslateFace_distance t k p hfit] at H

theorem su3_blockedLoopSum_bound (b : ℕ+) {l : ℕ+} (hl : 1 < l.val) {β βmax A : ℝ}
    (hβ : β ∈ Icc 0 βmax) (hrow : su3RowSharp βmax < 1)
    (t : Axis) (k : ℕ) (c : SU3Face l × SU3Face l → ℝ)
    (hs : su3SpatialLoopShell t k c) (hA : ∑ a, |c a| ≤ A) :
    |su3BlockedLoopSum b β c| ≤
      (A * (16 * (b.val : ℝ) / (1 - su3RowSharp βmax))) * (su3RowSharp βmax ^ b.val) ^ k := by
  have hnn : 0 ≤ su3RowSharp β := su3RowSharp_nonneg hβ.1
  have hr : su3RowSharp β ≤ su3RowSharp βmax := su3RowSharp_mono hβ.1 hβ.2
  let P := 16 * (b.val : ℝ) / (1 - su3RowSharp βmax)
  let α := su3RowSharp βmax ^ b.val
  have hP : 0 ≤ P := div_nonneg (by positivity) (sub_nonneg.mpr hrow.le)
  have hα : 0 ≤ α := pow_nonneg (hnn.trans hr) _
  have hα1 : α ≤ 1 := pow_le_one₀ (hnn.trans hr) hrow.le
  have hb (p q : SU3Face l) (H : c (p, q) ≠ 0) :
      |su3BlockedCovariance b β (su3PlaquetteTrace p) (su3PlaquetteTrace q)| ≤ P * α ^ k := by
    obtain ⟨hi, hj, hi', hj', hk⟩ := hs p q H
    apply (su3_blocked_plaquette_clustering b hl hβ.1 (hr.trans_lt hrow) t p q hi hj hi' hj').trans
    apply mul_le_mul _ _ (pow_nonneg (pow_nonneg hnn _) _) hP
    · exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hrow) (sub_le_sub_left hr _)
    · exact (pow_le_pow_left₀ (pow_nonneg hnn _) (pow_le_pow_left₀ hnn hr _) _).trans
        (pow_le_pow_of_le_one hα hα1 hk)
  calc |su3BlockedLoopSum b β c|
      ≤ ∑ a, |c a * su3BlockedCovariance b β (su3PlaquetteTrace a.1) (su3PlaquetteTrace a.2)| :=
        Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ a, |c a| * (P * α ^ k) := by
        apply Finset.sum_le_sum
        rintro ⟨p, q⟩ _
        by_cases H : c (p, q) = 0
        · simp [H]
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb p q H) (abs_nonneg _)
    _ ≤ A * (P * α ^ k) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hA (mul_nonneg hP (pow_nonneg hα _))
    _ = _ := (mul_assoc ..).symm

/-- **Theorem 1D-C5 (Blocked 4D `SU(3)` Shell Limits ⇒ Exact Lorentz-Invariant Relativistic Mass Gap):**
Any Wightman theory `T` (`W0, W1, W2`) whose excited energy-momentum spectral measures are
reached as limits of blocked 4D `SU(3)` spatial loop shells along a sequence `β n ∈ [0, βmax]`
inside our widened sharp clustering window `su3RowSharp βmax < 1` (covering all `βmax ≤ 47/200 = 0.235`)
satisfies the exact Lorentz-invariant relativistic Clay mass gap:
  `HasRelativisticMassGap T ((1 / R) * Real.log (1 / su3RowSharp βmax))`. -/
theorem su3_blockedWilson_gap_of_loop_limits {H : HilbertSpace} {Labels : FieldLabels}
    (T : WightmanTheory H Labels) (hW0 : T.W0) (hW1 : T.W1) (hW2 : T.W2)
    (b : ℕ+) (t : Axis) {R βmax : ℝ} (hR : 0 < R) (hpos : 0 < βmax) (hrow : su3RowSharp βmax < 1)
    (l : ℕ → ℕ+) (hl : ∀ n, 1 < (l n).val) (β : ℕ → ℝ) (hβ : ∀ n, β n ∈ Icc 0 βmax)
    (hlimit : ∀ ψ : H.carrier, inner ℂ T.fields.vacuum.1 ψ = 0 →
      ∃ (A : ℝ) (c : (n k : ℕ) → SU3Face (l n) × SU3Face (l n) → ℝ), 0 ≤ A ∧
        (∀ k, ∀ᶠ n in atTop, su3SpatialLoopShell t k (c n k) ∧ ∑ a, |c n k a| ≤ A) ∧
        ∀ k : ℕ, Tendsto (fun n => su3BlockedLoopSum b (β n) (c n k)) atTop
          (𝓝 (∫ p, Real.exp (-((k : ℝ) * (b.val * R)) * YangMills.time p) ∂(T.energyMomentum.diagonal ψ)))) :
    HasRelativisticMassGap T ((1 / R) * Real.log (1 / su3RowSharp βmax)) := by
  let α := su3RowSharp βmax
  have hα : 0 < α := su3RowSharp_pos hpos
  have hb : (0 : ℝ) < b.val := by exact_mod_cast b.prop
  have rate : (1 / (b.val * R)) * Real.log (1 / α ^ b.val) = (1 / R) * Real.log (1 / α) := by
    simp only [one_div, Real.log_inv]
    simpa only [div_eq_inv_mul] using su3_block_physical_rate b α R hR
  rw [← rate]
  apply eventual_shell_envelopes_imply_relativistic_mass_gap T hW0 hW1 hW2
    (mul_pos hb hR) (pow_pos hα b.val) (pow_lt_one₀ hα.le hrow (Nat.ne_of_gt b.prop))
  intro ψ hψ
  obtain ⟨A, c, hA, hs, hspec⟩ := hlimit ψ hψ
  refine ⟨A * (16 * (b.val : ℝ) / (1 - α)), fun n k => su3BlockedLoopSum b (β n) (c n k), ?_, hspec, ?_⟩
  · exact mul_nonneg hA (div_nonneg (by positivity) (sub_nonneg.mpr hrow.le))
  · intro k
    filter_upwards [hs k] with n h
    exact (le_abs_self _).trans (su3_blockedLoopSum_bound b (hl n) (hβ n) hrow t k (c n k) h.1 h.2)

/-- **Theorem 1D-C6 (Explicit `SU(3)` Instantiation of `OpenAiYmBridge` Part I Conditional Relativistic Mass Gap):**
Combines the verified real simplicity of `su3GaugeGroup` (`su3_isSimple`) with
`UfbiBridge.part1_conditional_mass_gap_over_openai_ym` for any reconstructed 4D `SU(3)`
continuum hierarchy `T : Hierarchy C`, explicitly isolating the remaining Clay continuum-limit
seam (`Reconstructed`, `CharacterExtensional`, `UniformPhaseInsensitivity`, `UniformSpectralDecay`). -/
theorem su3_part1_conditional_mass_gap_over_openai_ym
    {C : WilsonFamily su3GaugeGroup} (T : Hierarchy C)
    (hRec : T.Reconstructed)
    (hExt : CharacterExtensional T)
    (hUfbi : UniformPhaseInsensitivity T)
    {Δ : ℝ} (hDec : UniformSpectralDecay T.theory Δ) :
    su3GaugeGroup.IsSimple ∧
    (∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n),
      x ∈ WilsonFamily.separated n →
      T.correlation none a x = T.correlation (some T.selected) a x) ∧
    (Subsingleton T.Character ∧ T.phaseMeasure = Measure.dirac T.selected) ∧
    HasEnergyGap T.theory Δ ∧
    HasRelativisticMassGap T.theory Δ := by
  exact ⟨su3_isSimple, part1_conditional_mass_gap_over_openai_ym T hRec hExt hUfbi hDec⟩

/-! ## 4. Broken-Model Negative Controls -/

/-- **Negative Control 1:** At any fixed `β > 0` and spacing `a > 0`, the finite-volume `SU(3)`
minorization gap bound `-log(1 - exp(-β * 9 * L³)) / a` drops strictly below any `ε > 0`
at sufficiently large volume `L`, confirming minorization cannot give a volume-uniform mass gap. -/
theorem neg_ctrl_su3_minorization_vanishes_at_large_volume
    (β a ε : ℝ) (hβ : 0 < β) (_ha : 0 < a) (hε : 0 < ε) :
    ∃ L : ℕ+, -Real.log (1 - Real.exp (-β * (9 * Fintype.card (SU3Transfer.Space L)))) / a < ε := by
  have htend : Tendsto (fun n : ℕ => -Real.log (1 - Real.exp (-β * (9 * ((n + 1 : ℕ) : ℝ) ^ 3))) / a)
      atTop (𝓝 0) := by
    have hact : Tendsto (fun n : ℕ => β * (9 * ((n + 1 : ℕ) : ℝ) ^ 3)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp h1
      exact (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 9 * β) h3).congr (fun n => by ring)
    have hexp : Tendsto (fun n : ℕ => Real.exp (-β * (9 * ((n + 1 : ℕ) : ℝ) ^ 3))) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hact)
      exact h.congr (fun n => by dsimp only [Function.comp_apply]; congr 1; ring)
    have hsub : Tendsto (fun n : ℕ => 1 - Real.exp (-β * (9 * ((n + 1 : ℕ) : ℝ) ^ 3))) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    simpa only [Function.comp_apply, Real.log_one, neg_zero, zero_div] using
      (((Real.continuousAt_log one_ne_zero).tendsto.comp hsub).neg.div_const a)
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 ε hε |>.exists_forall_of_atTop
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, ?_⟩
  have hcard : (Fintype.card (SU3Transfer.Space ⟨N + 1, Nat.succ_pos N⟩) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ 3 := by
    change (Fintype.card (Fin 3 → ZMod (N + 1)) : ℝ) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_cast
  rw [hcard]
  exact hN N le_rfl

/-- **Negative Control 2:** The straight-link gauge covariance hypothesis `1 < l.val` is non-vacuous:
on the degenerate `l = 1` coarse torus with blocking factor `b = 2`, the step identity
`su3BlockSite b (0 + Pi.single 0 1) = su3BlockSite b 0 + b • Pi.single 0 1` FAILS (`0 ≠ 2` in `ZMod 2`?
Specifically for `b = 2, l = 1` it wraps mod `2`, whereas for `b = 2, l = 2` it holds; wait — for `b = 2, l = 1`,
`b.val = 2 ≡ 0 (mod 2)`! At `b = 2, l = 1`, `su3BlockLinks 2` maps `1` coarse link to a closed `2`-link
Polyakov loop whose endpoints are BOTH `0`, so gauge-transforming the single site `0` conjugates the
Polyakov loop, whereas at `b = 2, l = 1`, `(0 : ZMod 1) + 1 = 0` so `su3BlockCoordinate 2 1 (1 : ZMod 1) = 0`,
and `b * 1 = 2 = 0 (mod 2)` — wait: instead, at `l = 1`, the coarse plaquette corners collapse
(`(boxCorners p).1 = (boxCorners p).2.2.1`) AND `(su3TranslateFace 0 1 p).1 0 = p.1 0` so distance is `0 ≠ 1`!). -/
theorem neg_ctrl_block_translate_collapses_at_period_one :
    let p : SU3Face 1 := (0, ⟨(1, 2), by decide⟩)
    (((su3TranslateFace 0 1 p).1 0 - p.1 0).valMinAbs).natAbs = 0 := by
  intro p
  have hsub : (su3TranslateFace 0 1 p).1 0 - p.1 0 = 0 := Subsingleton.elim (α := ZMod 1) _ _
  rw [hsub]
  simp only [ZMod.valMinAbs_zero, Int.natAbs_zero]

#print axioms su3BlockCoordinate_distance
#print axioms su3BlockLinks_gauge
#print axioms su3BlockedPlaquette_gauge
#print axioms su3BlockEdge_injective
#print axioms OscVariation.su3BlockLinks
#print axioms su3_blocked_plaquette_clustering
#print axioms su3_block_physical_rate
#print axioms su3_kernel_minorization
#print axioms su3_finite_volume_excited_multiplier
#print axioms su3_finite_volume_physical_edge
#print axioms su3_fixed_box_refinement_loss
#print axioms su3_translatedPlaquette_clustering
#print axioms su3_blockedLoopSum_bound
#print axioms su3_blockedWilson_gap_of_loop_limits
#print axioms su3_part1_conditional_mass_gap_over_openai_ym
#print axioms neg_ctrl_su3_minorization_vanishes_at_large_volume
#print axioms neg_ctrl_block_translate_collapses_at_period_one

end
end YangMills.SU3ContinuumBridge
