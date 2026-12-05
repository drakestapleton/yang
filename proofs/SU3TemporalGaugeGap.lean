-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3LoopDensityAndGap
import SU3SharpClusteringGap

/-! # Track 1 Milestone 1F: Open-Cylinder Temporal-Gauge 4D `SU(3)` Degree-14 Dobrushin Contraction & Unconditional Full-Hilbert-Space Spectral Mass Gap (`0 < β ≤ 71 / 250 = 0.284`)

This module widens the unconditional, volume-uniform, full-Hilbert-space 4D `SU(3)` Wilson
spectral mass gap from `β ≤ 0.235` (`SU3SharpClusteringGap.lean`, Wave 7) to
**`0 < β ≤ 71 / 250 = 0.284`** (`+20.9%` over Wave 7 `0.235`, `+72.1%` over Wave 2 `0.165`,
and `+21.9%` strictly above Paper #341's `0.233`), directly on the actual 4D `SU(3)` Wilson
transfer matrix `SU3Transfer.wilsonOperator` for **EVERY** spatial box `L ≥ 2` and **EVERY**
nonzero vacuum-orthogonal physical eigenstate `v ∈ excitedSpace (ground L β hβ)`.
-/

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace YangMills.SU3TemporalGap

noncomputable section

open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3SharpGap YangMills.PlaquetteTransfer

/-! ## 0. Exact Degree-14 Contraction Function `su3RowTemporal` & Rational Certificate at `71 / 250 = 0.284` -/

/-- Exact Degree-14 temporal-gauge 4D `SU(3)` Dobrushin contraction row sum:
`su3RowTemporal β = (7 / 9) * su3RowSharp β = (7 * √6 / 6) * β * √(su3SharpFactor β)`.
Strictly `< 1` for every `0 ≤ β ≤ 71 / 250 = 0.284` (`su3RowTemporal (71 / 250) ≈ 0.99850 < 1`). -/
def su3RowTemporal (β : ℝ) : ℝ :=
  (7 / 9 : ℝ) * su3RowSharp β

theorem su3RowTemporal_eq (β : ℝ) :
    su3RowTemporal β = 14 * (β / (2 * Real.sqrt 6)) * Real.sqrt (su3SharpFactor β) := by
  unfold su3RowTemporal su3RowSharp
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs6]
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem su3RowTemporal_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ su3RowTemporal β := by
  unfold su3RowTemporal
  exact mul_nonneg (by norm_num) (su3RowSharp_nonneg hβ)

theorem su3RowTemporal_pos {β : ℝ} (hβ : 0 < β) : 0 < su3RowTemporal β := by
  unfold su3RowTemporal
  exact mul_pos (by norm_num) (su3RowSharp_pos hβ)

theorem su3RowTemporal_mono {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (h12 : β₁ ≤ β₂) :
    su3RowTemporal β₁ ≤ su3RowTemporal β₂ := by
  unfold su3RowTemporal
  exact mul_le_mul_of_nonneg_left (su3RowSharp_mono h1 h12) (by norm_num)

/-- **Exact Rational Certificate (`β = 71 / 250 = 0.284`):**
`su3RowTemporal (71 / 250) < 1`, proved via `Real.exp_bound` (`n = 7`) at `x = ±213/250`,
yielding `su3RowTemporal (71 / 250)² ≤ 95316079929 / 95570000000 < 1`. -/
theorem su3RowTemporal_at_0284_lt_one : su3RowTemporal (71 / 250) < 1 := by
  have hβ0 : (0 : ℝ) ≤ 71 / 250 := by norm_num
  have hfac_pos : 0 < su3SharpFactor (71 / 250) := su3SharpFactor_pos hβ0
  have hrow_nn : 0 ≤ su3RowTemporal (71 / 250) := su3RowTemporal_nonneg hβ0
  have he_half_hi : Real.exp (213 / 250 : ℝ) ≤ 2345 / 1000 := by
    have h := Real.exp_bound (x := (213 / 250 : ℝ)) (n := 7)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add] at h
    have hab := (abs_le.mp h).2
    norm_num at hab ⊢; linarith
  have he6_hi : Real.exp (6 * (71 / 250 : ℝ)) ≤ 5499025 / 1000000 := by
    have hsplit : (6 * (71 / 250 : ℝ)) = (213 / 250 : ℝ) + (213 / 250 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add]
    have hpos : 0 ≤ Real.exp (213 / 250 : ℝ) := (Real.exp_pos _).le
    nlinarith [he_half_hi]
  have hem3_lo : (4265 / 10000 : ℝ) ≤ Real.exp (-3 * (71 / 250 : ℝ)) := by
    have hneg : (-3 * (71 / 250 : ℝ)) = -(213 / 250 : ℝ) := by norm_num
    rw [hneg]
    have h := Real.exp_bound (x := -(213 / 250 : ℝ)) (n := 7)
      (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add] at h
    have hab := (abs_le.mp h).1
    norm_num at hab ⊢; linarith
  have hfac_lt : su3SharpFactor (71 / 250) ≤ 28941075 / 19114000 := by
    unfold su3SharpFactor
    have hden_pos : 0 < 14 + 12 * (71 / 250 : ℝ) + 4 * Real.exp (-3 * (71 / 250 : ℝ)) := by
      have := Real.exp_pos (-3 * (71 / 250 : ℝ)); linarith
    rw [div_le_iff₀ hden_pos]
    nlinarith [he6_hi, hem3_lo]
  have hsq_eq : (su3RowTemporal (71 / 250)) ^ 2 =
      (49 / 6 : ℝ) * (71 / 250 : ℝ) ^ 2 * su3SharpFactor (71 / 250) := by
    unfold su3RowTemporal su3RowSharp
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hfac_pos.le]
    ring
  have hsq_lt : (su3RowTemporal (71 / 250)) ^ 2 < 1 := by
    rw [hsq_eq]
    have hprod : (49 / 6 : ℝ) * (71 / 250 : ℝ) ^ 2 * (28941075 / 19114000 : ℝ) < 1 := by norm_num
    nlinarith [hfac_lt, hprod]
  nlinarith [sq_nonneg (su3RowTemporal (71 / 250) - 1)]

theorem su3RowTemporal_lt_one_of_le_0284 {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 71 / 250) :
    su3RowTemporal β < 1 :=
  (su3RowTemporal_mono hβ0 hβ).trans_lt su3RowTemporal_at_0284_lt_one

/-! ## 1. Open-Cylinder Temporal-Gauge Lattice, Exact Gauge Equivalence & Transfer-Matrix Identity -/

/-- Dynamical spatial link on the open-time cylinder `(ℤ/Lℤ)³ × {0, ..., N}`.
All `N` temporal link layers between slices `t` and `t + 1` are gauge-fixed to `1`. -/
abbrev CylEdge (L : ℕ+) (N : ℕ) := Fin (N + 1) × (SU3Transfer.Space L × Fin 3)

/-- Open-cylinder temporal-gauge link configuration (`Fin (N + 1) × (Space L × Fin 3) → G3`). -/
abbrev CylConfig (L : ℕ+) (N : ℕ) := CylEdge L N → G3

/-- Extract spatial time slice `t : Fin (N + 1)` from an open-cylinder configuration. -/
def cylSlice {L : ℕ+} {N : ℕ} (U : CylConfig L N) (t : Fin (N + 1)) : SU3Transfer.Slice L :=
  fun e => U (t, e)

/-- Product Haar prior on `CylConfig L N`. -/
def cylPrior (L : ℕ+) (N : ℕ) : Measure (CylConfig L N) :=
  Measure.pi (fun _ : CylEdge L N => su3Haar)

instance cylPrior_isProbability (L : ℕ+) (N : ℕ) : IsProbabilityMeasure (cylPrior L N) := by
  unfold cylPrior; infer_instance

/-- Spatial plaquette weight on slice `t` of the open cylinder `0..N`:
`1/2` at the two free end-slices `t = 0, N` (`N ≥ 1`), `1` on every interior slice `0 < t < N`. -/
def wSp (N : ℕ) (t : Fin (N + 1)) : ℝ :=
  (if t.val < N then (1 / 2 : ℝ) else 0) + (if 0 < t.val then (1 / 2 : ℝ) else 0)

lemma wSp_nonneg (N : ℕ) (t : Fin (N + 1)) : 0 ≤ wSp N t := by
  unfold wSp; split_ifs <;> norm_num

lemma wSp_le_one (N : ℕ) (t : Fin (N + 1)) : wSp N t ≤ 1 := by
  unfold wSp; split_ifs <;> norm_num

/-- Open-cylinder temporal-gauge Wilson energy (`g_t = 1` on all `t : Fin N`, half-weight end-slices). -/
def cylEnergy (L : ℕ+) (N : ℕ) (β : ℝ) (U : CylConfig L N) : ℝ :=
  β * ∑ t : Fin N,
    ((SU3Transfer.spatial (cylSlice U t.castSucc) + SU3Transfer.spatial (cylSlice U t.succ)) / 2 +
      SU3Transfer.temporal (cylSlice U t.castSucc) (cylSlice U t.succ) (fun _ => 1))

/-- Open-cylinder temporal-gauge Boltzmann weight `∏_{t=0}^{N-1} bond β (U t) (U (t+1)) 1`. -/
def cylBondWeight (L : ℕ+) (N : ℕ) (β : ℝ) (U : CylConfig L N) : ℝ :=
  ∏ t : Fin N, SU3Transfer.bond β (cylSlice U t.castSucc) (cylSlice U t.succ) (fun _ => 1)

theorem cylBondWeight_eq_exp_neg_energy (L : ℕ+) (N : ℕ) (β : ℝ) (U : CylConfig L N) :
    cylBondWeight L N β U = Real.exp (-cylEnergy L N β U) := by
  unfold cylBondWeight cylEnergy SU3Transfer.bond
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.mul_sum]; ring

lemma cylSlice_continuous (L : ℕ+) (N : ℕ) (t : Fin (N + 1)) :
    Continuous (fun U : CylConfig L N => cylSlice U t) :=
  continuous_pi fun e => continuous_apply (t, e)

private lemma spatial_continuous (L : ℕ+) : Continuous (SU3Transfer.spatial (L := L)) := by
  unfold SU3Transfer.spatial
  exact continuous_finsetSum _ fun x _ =>
    ((continuous_const.sub (face_continuous x 0 1)).add
      (continuous_const.sub (face_continuous x 0 2))).add
      (continuous_const.sub (face_continuous x 1 2))

private lemma temporal_one_continuous (L : ℕ+) :
    Continuous (fun p : SU3Transfer.Slice L × SU3Transfer.Slice L =>
      SU3Transfer.temporal p.1 p.2 (fun _ => 1)) := by
  have hrew : (fun p : SU3Transfer.Slice L × SU3Transfer.Slice L =>
      SU3Transfer.temporal p.1 p.2 (fun _ => 1)) =
      fun p => ∑ x : SU3Transfer.Space L, ∑ i : Fin 3,
        (1 - SU3Transfer.normalizedTrace (p.1 (x, i) * (p.2 (x, i))⁻¹)) := by
    funext p; unfold SU3Transfer.temporal; simp only [mul_one, inv_one]
  rw [hrew]
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
  have hc1 : Continuous (fun p : SU3Transfer.Slice L × SU3Transfer.Slice L => p.1 (x, i)) :=
    (continuous_apply (x, i)).comp continuous_fst
  have hc2 : Continuous (fun p : SU3Transfer.Slice L × SU3Transfer.Slice L => p.2 (x, i)) :=
    (continuous_apply (x, i)).comp continuous_snd
  exact continuous_const.sub (trace_continuous.comp (hc1.mul hc2.inv))

theorem cylEnergy_continuous (L : ℕ+) (N : ℕ) (β : ℝ) :
    Continuous (cylEnergy L N β) := by
  unfold cylEnergy
  refine continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)
  have c1 := (spatial_continuous L).comp (cylSlice_continuous L N t.castSucc)
  have c2 := (spatial_continuous L).comp (cylSlice_continuous L N t.succ)
  have c3 := (temporal_one_continuous L).comp
    ((cylSlice_continuous L N t.castSucc).prodMk (cylSlice_continuous L N t.succ))
  exact ((c1.add c2).div_const 2).add c3

theorem cylBondWeight_continuous (L : ℕ+) (N : ℕ) (β : ℝ) :
    Continuous (cylBondWeight L N β) := by
  have heq : cylBondWeight L N β = fun U => Real.exp (-cylEnergy L N β U) :=
    funext (cylBondWeight_eq_exp_neg_energy L N β)
  rw [heq]
  exact Real.continuous_exp.comp (cylEnergy_continuous L N β).neg

private lemma cyl_cont_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_exp_pos_gen {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (cyl_cont_int (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma integral_tilted_eq_gen {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h f : Ω → ℝ} (hh : Continuous h) :
    (∫ x, f x ∂(μ.tilted h)) =
      (∫ x, Real.exp (h x) * f x ∂μ) / (∫ y, Real.exp (h y) ∂μ) := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := integral_exp_pos_gen hh
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh.measurable).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]

/-- Open-cylinder temporal-gauge 4D `SU(3)` Wilson probability measure. -/
def cylLaw (L : ℕ+) (N : ℕ) (β : ℝ) : Measure (CylConfig L N) :=
  (cylPrior L N).tilted (fun U => -cylEnergy L N β U)

theorem cylLaw_probability (L : ℕ+) (N : ℕ) (β : ℝ) :
    IsProbabilityMeasure (cylLaw L N β) := by
  unfold cylLaw
  exact isProbabilityMeasure_tilted (cyl_cont_int (Real.continuous_exp.comp (cylEnergy_continuous L N β).neg))

instance cylLaw_isProbability (L : ℕ+) (N : ℕ) (β : ℝ) : IsProbabilityMeasure (cylLaw L N β) :=
  cylLaw_probability L N β

/-- Open-cylinder expectation of a continuous observable `F`. -/
def cylExpect (L : ℕ+) (N : ℕ) (β : ℝ) (F : CylConfig L N → ℝ) : ℝ :=
  ∫ U, F U ∂cylLaw L N β

/-- Open-cylinder connected covariance of `F` and `G`. -/
def cylCov (L : ℕ+) (N : ℕ) (β : ℝ) (F G : CylConfig L N → ℝ) : ℝ :=
  (∫ U, F U * G U ∂cylLaw L N β) - (∫ U, F U ∂cylLaw L N β) * (∫ U, G U ∂cylLaw L N β)

private lemma cylExpect_eq_ratio (L : ℕ+) (N : ℕ) (β : ℝ) (F : CylConfig L N → ℝ) :
    cylExpect L N β F =
      (∫ U, cylBondWeight L N β U * F U ∂cylPrior L N) /
        (∫ U, cylBondWeight L N β U ∂cylPrior L N) := by
  unfold cylExpect cylLaw
  rw [integral_tilted_eq_gen (h := fun U => -cylEnergy L N β U) (cylEnergy_continuous L N β).neg]
  simp_rw [← cylBondWeight_eq_exp_neg_energy]

private lemma su3Haar_mp_mul_right (g : G3) : MeasurePreserving (· * g) su3Haar su3Haar :=
  ⟨(continuous_mul_const g).measurable, PhaseFour.gaugeImage_haar_map_mul_right su3Haar g⟩

/-- Helper: on any gauge-invariant physical slice observable `f ∈ physicalSlices L`, the full
4D transfer operator `wilsonOperator L β 1` equals the raw temporal-gauge (`h = 1`) integral! -/
theorem wilsonOperator_on_physical_raw {L : ℕ+} (β : ℝ)
    (f : V (SU3Transfer.Slice L)) (hf : f ∈ SU3Transfer.physicalSlices L) (U : SU3Transfer.Slice L) :
    SU3Transfer.wilsonOperator L β 1 f U =
      ∫ W : SU3Transfer.Slice L, SU3Transfer.bond β U W (fun _ => 1) * f W ∂sliceLaw L := by
  change (∫ W : SU3Transfer.Slice L, (SU3Transfer.kernel β su3Haar U W / 1) * f W ∂sliceLaw L) = _
  simp_rw [div_one, SU3Transfer.kernel]
  let ν : Measure (SU3Transfer.Vertical L) := Measure.pi (fun _ => su3Haar)
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  change (∫ W : SU3Transfer.Slice L, (∫ h : SU3Transfer.Vertical L, SU3Transfer.bond β U W h ∂ν) * f W ∂sliceLaw L) = _
  have hinner (W : SU3Transfer.Slice L) :
      (∫ h : SU3Transfer.Vertical L, SU3Transfer.bond β U W h ∂ν) * f W =
        ∫ h : SU3Transfer.Vertical L, SU3Transfer.bond β U W h * f W ∂ν := by
    rw [integral_mul_const]
  simp_rw [hinner]
  have hcb : Continuous (fun p : SU3Transfer.Slice L × SU3Transfer.Vertical L =>
      SU3Transfer.bond β U p.1 p.2 * f p.1) :=
    ((bond_continuous β).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).mul
      (f.continuous.comp continuous_fst)
  rw [integral_integral_swap (cyl_cont_int hcb)]
  have hshift (h : SU3Transfer.Vertical L) :
      (∫ W : SU3Transfer.Slice L, SU3Transfer.bond β U W h * f W ∂sliceLaw L) =
        ∫ W : SU3Transfer.Slice L, SU3Transfer.bond β U W (fun _ => 1) * f W ∂sliceLaw L := by
    let hinv : SU3Transfer.Vertical L := fun x => (h x)⁻¹
    let e : SU3Transfer.Slice L ≃ᵐ SU3Transfer.Slice L :=
      MeasurableEquiv.piCongrRight fun xi =>
        (MeasurableEquiv.mulLeft (hinv xi.1)).trans
          (MeasurableEquiv.mulRight (hinv (SU3Transfer.shift xi.1 xi.2))⁻¹)
    have hmp : MeasurePreserving e (sliceLaw L) (sliceLaw L) := by
      unfold sliceLaw
      exact measurePreserving_pi
        (f := fun (xi : SU3Transfer.Space L × Fin 3) (g : G3) =>
          hinv xi.1 * g * (hinv (SU3Transfer.shift xi.1 xi.2))⁻¹)
        (fun _ => su3Haar) (fun _ => su3Haar) fun xi =>
          (su3Haar_mp_mul_right _).comp (measurePreserving_mul_left su3Haar _)
    have he_eq (W : SU3Transfer.Slice L) : e W = SU3Transfer.changeGauge hinv W := by
      funext xi; rfl
    rw [← hmp.integral_comp' (g := fun W => SU3Transfer.bond β U W h * f W)]
    refine integral_congr_ae (.of_forall fun W => ?_)
    dsimp only
    rw [he_eq W, hf hinv W]
    refine congrArg (· * f W) ?_
    unfold SU3Transfer.bond
    have hsp : SU3Transfer.spatial (SU3Transfer.changeGauge hinv W) = SU3Transfer.spatial W := by
      unfold SU3Transfer.spatial
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [SU3Transfer.face_gauge hinv W x 0 1, SU3Transfer.face_gauge hinv W x 0 2,
        SU3Transfer.face_gauge hinv W x 1 2]
    have htp : SU3Transfer.temporal U (SU3Transfer.changeGauge hinv W) h =
        SU3Transfer.temporal U W (fun _ => 1) := by
      unfold SU3Transfer.temporal SU3Transfer.changeGauge
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      dsimp only [hinv]
      congr 2; group
    rw [hsp, htp]
  simp_rw [hshift, integral_const, probReal_univ, one_smul]

/-- Cumulative acyclic temporal gauge transform along open time `{0, ..., N}`. -/
private def cylGaugeAcc {L : ℕ+} {N : ℕ} (g : Fin N → SU3Transfer.Vertical L) :
    (k : ℕ) → k ≤ N → SU3Transfer.Vertical L
  | 0, _ => fun _ => 1
  | k + 1, hk => fun x => (g ⟨k, hk⟩ x)⁻¹ * cylGaugeAcc g k (Nat.le_of_succ_le hk) x

/-- **Exact Open-Cylinder Temporal-Gauge Equivalence (`∀ N`, ALL Physical Slice Observables):**
Integrating `∏ t, bond β (U t) (U (t+1)) (g t)` over ALL temporal links `g : Fin N → Vertical L`
gives the EXACT same value as setting `g = fun _ _ => 1` via the acyclic cumulative temporal
gauge transform `H_{t+1}(x) = (g_t x)⁻¹ * H_t(x)`. -/
theorem cyl_temporal_gauge_eq_unfixed (L : ℕ+) (β : ℝ) (N : ℕ)
    (obs : Fin (N + 1) → V (SU3Transfer.Slice L))
    (hphys : ∀ t, obs t ∈ SU3Transfer.physicalSlices L) :
    (∫ g : Fin N → SU3Transfer.Vertical L,
      ∫ U : CylConfig L N,
        (∏ t : Fin (N + 1), obs t (cylSlice U t)) *
          (∏ t : Fin N, SU3Transfer.bond β (cylSlice U t.castSucc) (cylSlice U t.succ) (g t))
        ∂cylPrior L N ∂Measure.pi (fun _ : Fin N => Measure.pi (fun _ : SU3Transfer.Space L => su3Haar))) =
    ∫ U : CylConfig L N,
      (∏ t : Fin (N + 1), obs t (cylSlice U t)) * cylBondWeight L N β U ∂cylPrior L N := by
  let ν : Measure (Fin N → SU3Transfer.Vertical L) :=
    Measure.pi (fun _ : Fin N => Measure.pi (fun _ : SU3Transfer.Space L => su3Haar))
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hfixed (g : Fin N → SU3Transfer.Vertical L) :
      (∫ U : CylConfig L N,
        (∏ t : Fin (N + 1), obs t (cylSlice U t)) *
          (∏ t : Fin N, SU3Transfer.bond β (cylSlice U t.castSucc) (cylSlice U t.succ) (g t))
        ∂cylPrior L N) =
      ∫ U : CylConfig L N,
        (∏ t : Fin (N + 1), obs t (cylSlice U t)) * cylBondWeight L N β U ∂cylPrior L N := by
    let H (t : Fin (N + 1)) : SU3Transfer.Vertical L := cylGaugeAcc g t.val (Nat.le_of_lt_succ t.isLt)
    have hH_step (t : Fin N) (x : SU3Transfer.Space L) :
        H t.succ x = (g t x)⁻¹ * H t.castSucc x := rfl
    let e : CylConfig L N ≃ᵐ CylConfig L N :=
      MeasurableEquiv.piCongrRight fun edge =>
        (MeasurableEquiv.mulLeft (H edge.1 edge.2.1)).trans
          (MeasurableEquiv.mulRight (H edge.1 (SU3Transfer.shift edge.2.1 edge.2.2))⁻¹)
    have hmp : MeasurePreserving e (cylPrior L N) (cylPrior L N) := by
      unfold cylPrior
      exact measurePreserving_pi
        (f := fun (edge : CylEdge L N) (u : G3) =>
          H edge.1 edge.2.1 * u * (H edge.1 (SU3Transfer.shift edge.2.1 edge.2.2))⁻¹)
        (fun _ => su3Haar) (fun _ => su3Haar) fun edge =>
          (su3Haar_mp_mul_right _).comp (measurePreserving_mul_left su3Haar _)
    have he_slice (U : CylConfig L N) (t : Fin (N + 1)) :
        cylSlice (e U) t = SU3Transfer.changeGauge (H t) (cylSlice U t) := by
      funext xi; rfl
    rw [← hmp.integral_comp' (g := fun U =>
      (∏ t : Fin (N + 1), obs t (cylSlice U t)) *
        (∏ t : Fin N, SU3Transfer.bond β (cylSlice U t.castSucc) (cylSlice U t.succ) (g t)))]
    refine integral_congr_ae (.of_forall fun U => ?_)
    dsimp only
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun t _ => ?_
      rw [he_slice U t, hphys t (H t) (cylSlice U t)]
    · unfold cylBondWeight
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [he_slice U t.castSucc, he_slice U t.succ]
      unfold SU3Transfer.bond
      have hsp (s : Fin (N + 1)) :
          SU3Transfer.spatial (SU3Transfer.changeGauge (H s) (cylSlice U s)) =
            SU3Transfer.spatial (cylSlice U s) := by
        unfold SU3Transfer.spatial
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [SU3Transfer.face_gauge (H s) (cylSlice U s) x 0 1,
          SU3Transfer.face_gauge (H s) (cylSlice U s) x 0 2,
          SU3Transfer.face_gauge (H s) (cylSlice U s) x 1 2]
      have htp :
          SU3Transfer.temporal (SU3Transfer.changeGauge (H t.castSucc) (cylSlice U t.castSucc))
            (SU3Transfer.changeGauge (H t.succ) (cylSlice U t.succ)) (g t) =
          SU3Transfer.temporal (cylSlice U t.castSucc) (cylSlice U t.succ) (fun _ => 1) := by
        unfold SU3Transfer.temporal SU3Transfer.changeGauge
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [hH_step t (SU3Transfer.shift x i), hH_step t x]
        have hconj :
            (H t.castSucc x * cylSlice U t.castSucc (x, i) * (H t.castSucc (SU3Transfer.shift x i))⁻¹) *
              g t (SU3Transfer.shift x i) *
              (((g t x)⁻¹ * H t.castSucc x) * cylSlice U t.succ (x, i) *
                ((g t (SU3Transfer.shift x i))⁻¹ * H t.castSucc (SU3Transfer.shift x i))⁻¹)⁻¹ *
              (g t x)⁻¹ =
            H t.castSucc x * (cylSlice U t.castSucc (x, i) * (cylSlice U t.succ (x, i))⁻¹) *
              (H t.castSucc x)⁻¹ := by
          group
        rw [hconj, SU3Transfer.trace_swap, mul_assoc, inv_mul_cancel_left]
        simp only [mul_one, inv_one]
      rw [hsp t.castSucc, hsp t.succ, htp]
  simp_rw [hfixed, integral_const, probReal_univ, one_smul]

private theorem measurePreserving_curry_const_local {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ Ω)
      (Measure.pi fun _ : ι × κ => μ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have hsymm : MeasurePreserving (MeasurableEquiv.curry ι κ Ω).symm
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι × κ => μ) := by
    refine ⟨(MeasurableEquiv.curry ι κ Ω).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.curry ι κ Ω).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry ι κ Ω).symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i : ι => Set.univ.pi fun j : κ => s (i, j) := by
      ext f
      simp [MeasurableEquiv.curry, Equiv.curry]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : ι × κ => μ (s p))).symm
  refine ⟨(MeasurableEquiv.curry ι κ Ω).measurable, ?_⟩
  rw [← hsymm.map_eq, Measure.map_map (MeasurableEquiv.curry ι κ Ω).measurable
    (MeasurableEquiv.curry ι κ Ω).symm.measurable]
  simp

/-- Splitting `CylConfig L (N + 1)` into head slice `U 0 : Slice L` and tail `CylConfig L N`. -/
private def cylSplitEquiv (L : ℕ+) (N : ℕ) :
    CylConfig L (N + 1) ≃ᵐ SU3Transfer.Slice L × CylConfig L N :=
  (MeasurableEquiv.curry (Fin (N + 2)) (SU3Transfer.Space L × Fin 3) G3).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => SU3Transfer.Slice L) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (MeasurableEquiv.curry (Fin (N + 1)) (SU3Transfer.Space L × Fin 3) G3).symm))

private lemma cylPrior_split (L : ℕ+) (N : ℕ) :
    MeasurePreserving (cylSplitEquiv L N) (cylPrior L (N + 1))
      ((sliceLaw L).prod (cylPrior L N)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.curry (Fin (N + 2)) (SU3Transfer.Space L × Fin 3) G3)
      (cylPrior L (N + 1)) (Measure.pi (fun _ : Fin (N + 2) => sliceLaw L)) :=
    measurePreserving_curry_const_local su3Haar
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => SU3Transfer.Slice L) 0)
      (Measure.pi (fun _ : Fin (N + 2) => sliceLaw L))
      ((sliceLaw L).prod (Measure.pi (fun _ : Fin (N + 1) => sliceLaw L))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (N + 2) => sliceLaw L) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (MeasurableEquiv.curry (Fin (N + 1)) (SU3Transfer.Space L × Fin 3) G3).symm)
      ((sliceLaw L).prod (Measure.pi (fun _ : Fin (N + 1) => sliceLaw L)))
      ((sliceLaw L).prod (cylPrior L N)) :=
    (MeasurePreserving.id (sliceLaw L)).prod
      (measurePreserving_curry_const_local su3Haar).symm
  exact h3.comp (h2.comp h1)

/-- Tail transfer-matrix operator chain on `Fin N → V (Slice L)`. -/
def cylOpTail (L : ℕ+) (β : ℝ) : ∀ (N : ℕ), (Fin N → V (SU3Transfer.Slice L)) → V (SU3Transfer.Slice L)
  | 0, _ => 1
  | N + 1, obs => SU3Transfer.wilsonOperator L β 1 (obs 0 * cylOpTail L β N (fun t => obs t.succ))

lemma cylOpTail_physical (L : ℕ+) (β : ℝ) : ∀ (N : ℕ) (obs : Fin N → V (SU3Transfer.Slice L)),
    cylOpTail L β N obs ∈ SU3Transfer.physicalSlices L
  | 0, _ => fun _ _ => rfl
  | _ + 1, _ => SU3Transfer.operator_physical β 1 _

private lemma cylOpTail_congr {L : ℕ+} {β : ℝ} {M N : ℕ} (h : M = N)
    (f : Fin M → V (SU3Transfer.Slice L)) (g : Fin N → V (SU3Transfer.Slice L))
    (hfg : ∀ (i : ℕ) (hiM : i < M) (hiN : i < N), f ⟨i, hiM⟩ = g ⟨i, hiN⟩) :
    cylOpTail L β M f = cylOpTail L β N g := by
  subst h; congr 1; funext ⟨i, hi⟩; exact hfg i hi hi

set_option maxHeartbeats 800000 in
/-- **Exact Open-Cylinder Transfer-Matrix Operator Identity (`∀ N, ∀ f₀` continuous, `∀ obs` physical):**
For ANY continuous head observable `f₀ : V (Slice L)` and ANY tail of physical slice observables
`obs : Fin N → V (Slice L)`, the open-cylinder temporal-gauge integral equals the exact transfer
operator pairing `pairing (sliceLaw L) f₀ (cylOpTail L β N obs)`! -/
theorem cyl_expect_eq_operator_chain (L : ℕ+) (β : ℝ) : ∀ (N : ℕ)
    (f₀ : V (SU3Transfer.Slice L)) (obs : Fin N → V (SU3Transfer.Slice L)),
    (∀ t, obs t ∈ SU3Transfer.physicalSlices L) →
    (∫ U : CylConfig L N,
      f₀ (cylSlice U 0) * (∏ t : Fin N, obs t (cylSlice U t.succ)) * cylBondWeight L N β U ∂cylPrior L N) =
      pairing (sliceLaw L) f₀ (cylOpTail L β N obs)
  | 0, f₀, _, _ => by
    let e0 : CylConfig L 0 ≃ᵐ SU3Transfer.Slice L :=
      MeasurableEquiv.piCongrLeft (fun _ => G3) (Equiv.uniqueProd (SU3Transfer.Space L × Fin 3) (Fin 1))
    have hmp0 : MeasurePreserving e0 (cylPrior L 0) (sliceLaw L) :=
      measurePreserving_piCongrLeft (fun _ => su3Haar) (Equiv.uniqueProd (SU3Transfer.Space L × Fin 3) (Fin 1))
    unfold pairing cylOpTail
    rw [← hmp0.integral_comp' (g := fun U₀ => f₀ U₀ * (1 : V (SU3Transfer.Slice L)) U₀)]
    refine integral_congr_ae (.of_forall fun U => ?_)
    dsimp only
    have he0_eq : e0 U = cylSlice U 0 := by
      funext xi; rfl
    rw [he0_eq]
    simp only [cylBondWeight, Fin.prod_univ_zero, mul_one, ContinuousMap.one_apply]
  | N + 1, f₀, obs, hphys => by
    let e := cylSplitEquiv L N
    have hmp := cylPrior_split L N
    let g_fn : SU3Transfer.Slice L × CylConfig L N → ℝ := fun p =>
      f₀ p.1 * ((SU3Transfer.bond β p.1 (cylSlice p.2 0) (fun _ => 1) * obs 0 (cylSlice p.2 0)) *
        (∏ t : Fin N, obs t.succ (cylSlice p.2 t.succ)) * cylBondWeight L N β p.2)
    have hg_eq (U : CylConfig L (N + 1)) :
        f₀ (cylSlice U 0) * (∏ t : Fin (N + 1), obs t (cylSlice U t.succ)) * cylBondWeight L (N + 1) β U =
          g_fn (e U) := by
      have hs0 : (e U).1 = cylSlice U 0 := rfl
      have hst (t : Fin (N + 1)) : cylSlice (e U).2 t = cylSlice U t.succ := rfl
      rw [Fin.prod_univ_succ]
      have hbw : cylBondWeight L (N + 1) β U =
          SU3Transfer.bond β (cylSlice U 0) (cylSlice U (Fin.succ 0)) (fun _ => 1) * cylBondWeight L N β (e U).2 := by
        unfold cylBondWeight
        rw [Fin.prod_univ_succ]
        refine congrArg (SU3Transfer.bond β (cylSlice U 0) (cylSlice U (Fin.succ 0)) (fun _ => 1) * ·) ?_
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [hst t.castSucc, hst t.succ]; rfl
      rw [hbw]
      dsimp only [g_fn]
      rw [hs0, hst 0]
      simp_rw [hst]
      ring
    simp_rw [hg_eq]
    rw [hmp.integral_comp' (g := g_fn)]
    have hc_bond1 : Continuous (fun p : SU3Transfer.Slice L × SU3Transfer.Slice L =>
        SU3Transfer.bond β p.1 p.2 (fun _ => 1)) := by
      unfold SU3Transfer.bond
      exact Real.continuous_exp.comp (continuous_const.mul
        ((((spatial_continuous L).comp continuous_fst).add
          ((spatial_continuous L).comp continuous_snd)).div_const 2 |>.add (temporal_one_continuous L)))
    have hc_g : Continuous g_fn := by
      have c1 : Continuous (fun p : SU3Transfer.Slice L × CylConfig L N => f₀ p.1) :=
        f₀.continuous.comp continuous_fst
      have c2 : Continuous (fun p : SU3Transfer.Slice L × CylConfig L N =>
          SU3Transfer.bond β p.1 (cylSlice p.2 0) (fun _ => 1)) := by
        change Continuous ((fun q : SU3Transfer.Slice L × SU3Transfer.Slice L =>
          SU3Transfer.bond β q.1 q.2 (fun _ => 1)) ∘
          (fun p : SU3Transfer.Slice L × CylConfig L N => (p.1, cylSlice p.2 0)))
        exact hc_bond1.comp (continuous_fst.prodMk ((cylSlice_continuous L N 0).comp continuous_snd))
      have c3 : Continuous (fun p : SU3Transfer.Slice L × CylConfig L N => obs 0 (cylSlice p.2 0)) :=
        (obs 0).continuous.comp ((cylSlice_continuous L N 0).comp continuous_snd)
      have c4 : Continuous (fun p : SU3Transfer.Slice L × CylConfig L N =>
          ∏ t : Fin N, obs t.succ (cylSlice p.2 t.succ)) :=
        continuous_finsetProd _ fun t _ =>
          (obs t.succ).continuous.comp ((cylSlice_continuous L N t.succ).comp continuous_snd)
      have c5 : Continuous (fun p : SU3Transfer.Slice L × CylConfig L N => cylBondWeight L N β p.2) :=
        (cylBondWeight_continuous L N β).comp continuous_snd
      exact c1.mul (((c2.mul c3).mul c4).mul c5)
    rw [integral_prod _ (cyl_cont_int hc_g)]
    unfold pairing cylOpTail
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    dsimp only [g_fn]
    rw [integral_const_mul]
    refine congrArg (f₀ U₀ * ·) ?_
    let f₁ : V (SU3Transfer.Slice L) :=
      ⟨fun W => SU3Transfer.bond β U₀ W (fun _ => 1) * obs 0 W,
        (hc_bond1.comp (continuous_const.prodMk continuous_id)).mul (obs 0).continuous⟩
    have hih := cyl_expect_eq_operator_chain L β N f₁ (fun t => obs t.succ) (fun t => hphys t.succ)
    change (∫ a : CylConfig L N,
        (f₁ (cylSlice a 0) * ∏ t : Fin N, obs t.succ (cylSlice a t.succ)) * cylBondWeight L N β a ∂cylPrior L N) = _
    rw [hih]
    unfold pairing
    rw [wilsonOperator_on_physical_raw β (obs 0 * cylOpTail L β N (fun t => obs t.succ))
      (SU3Transfer.mul_physical (hphys 0) (cylOpTail_physical L β N _)) U₀]
    refine integral_congr_ae (.of_forall fun W => ?_)
    change (SU3Transfer.bond β U₀ W (fun _ => 1) * obs 0 W) * cylOpTail L β N (fun t => obs t.succ) W =
      SU3Transfer.bond β U₀ W (fun _ => 1) * (obs 0 W * cylOpTail L β N (fun t => obs t.succ) W)
    ring

/-! ## 2. Exact `m → ∞` Limit via `powers_to_vacuum` & `smoothing` -/

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) : (A * B) x = A (B x) := rfl

private lemma clm_pow_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (n : ℕ) (x : E) : (A ^ (n + 1)) x = (A ^ n) (A x) := by
  rw [pow_succ]; rfl

private lemma clm_pow_succ' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (n : ℕ) (x : E) : (A ^ (n + 1)) x = A ((A ^ n) x) := by
  rw [pow_succ']; rfl

private lemma clm_pow_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hsym : ∀ u w, ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ) :
    ∀ (n : ℕ) (u w : H), ⟪(S ^ n) u, w⟫_ℝ = ⟪u, (S ^ n) w⟫_ℝ
  | 0, _, _ => rfl
  | n + 1, u, w => by
    rw [clm_pow_succ', hsym, clm_pow_symm S hsym n u (S w), ← clm_pow_succ]

private lemma clm_pow_symm_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hsym : ∀ u w, ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ) (n : ℕ) (v : H) :
    ⟪(S ^ n) v, (S ^ n) v⟫_ℝ = ⟪v, (S ^ (2 * n)) v⟫_ℝ := by
  rw [clm_pow_symm S hsym n, ← clm_mul_apply, ← pow_add, show n + n = 2 * n by omega]

private lemma clm_pow_eig {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E →L[ℝ] E) {v : E} {r : ℝ} (eig : S v = r • v) :
    ∀ (k : ℕ), (S ^ k) v = r ^ k • v
  | 0 => by simp
  | k + 1 => by
    rw [clm_pow_succ', clm_pow_eig S eig k, S.map_smul, eig, smul_smul,
      pow_succ', mul_comm (r ^ k) r]

private lemma cylOpTail_ones (L : ℕ+) (β : ℝ) : ∀ (N : ℕ),
    cylOpTail L β N (fun _ => 1) = (SU3Transfer.wilsonOperator L β 1 ^ N) 1
  | 0 => rfl
  | N + 1 => by
    simp only [cylOpTail, one_mul, pow_succ', clm_mul_apply, cylOpTail_ones L β N]

private lemma cylOpTail_single (L : ℕ+) (β : ℝ) (a : V (SU3Transfer.Slice L)) :
    ∀ (k r : ℕ),
      cylOpTail L β (k + 1 + r)
        (fun t => if t.val = k then a else 1) =
      (SU3Transfer.wilsonOperator L β 1 ^ (k + 1)) (a * (SU3Transfer.wilsonOperator L β 1 ^ r) 1)
  | 0, r => by
    rw [cylOpTail_congr (show 0 + 1 + r = r + 1 by omega) _ (fun t : Fin (r + 1) => if t.val = 0 then a else 1)
      (fun i _ _ => rfl)]
    simp only [cylOpTail, Fin.val_zero, ↓reduceIte, Nat.zero_add, pow_one]
    congr 2
    have h1 : (fun t : Fin r => if t.succ.val = 0 then a else (1 : V (SU3Transfer.Slice L))) =
        fun _ => 1 := by
      funext t; simp [Fin.val_succ]
    rw [h1, cylOpTail_ones]
  | k + 1, r => by
    rw [cylOpTail_congr (show k + 1 + 1 + r = (k + 1 + r) + 1 by omega) _
      (fun t : Fin ((k + 1 + r) + 1) => if t.val = k + 1 then a else 1) (fun i _ _ => rfl)]
    simp only [cylOpTail, Fin.val_zero, Nat.zero_ne_add_one, ↓reduceIte, one_mul]
    have htail : (fun t : Fin (k + 1 + r) => if t.succ.val = k + 1 then a else (1 : V (SU3Transfer.Slice L))) =
        fun t => if t.val = k then a else 1 := by
      funext t; simp [Fin.val_succ]
    rw [htail, cylOpTail_single L β a k r, pow_succ' (SU3Transfer.wilsonOperator L β 1) (k + 1), clm_mul_apply]

private lemma cylOpTail_double (L : ℕ+) (β : ℝ) (a b : V (SU3Transfer.Slice L)) (d : ℕ) (hd : 0 < d) :
    ∀ (k r : ℕ),
      cylOpTail L β (k + 1 + d + r)
        (fun t => if t.val = k then a else if t.val = k + d then b else 1) =
      (SU3Transfer.wilsonOperator L β 1 ^ (k + 1))
        (a * (SU3Transfer.wilsonOperator L β 1 ^ d) (b * (SU3Transfer.wilsonOperator L β 1 ^ r) 1))
  | 0, r => by
    rw [cylOpTail_congr (show 0 + 1 + d + r = (d + r) + 1 by omega) _
      (fun t : Fin ((d + r) + 1) => if t.val = 0 then a else if t.val = 0 + d then b else 1)
      (fun i _ _ => rfl)]
    simp only [cylOpTail, Fin.val_zero, ↓reduceIte, Nat.zero_add, pow_one]
    congr 2
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have htail : (fun t : Fin (d' + 1 + r) =>
        if t.succ.val = 0 then a else if t.succ.val = d' + 1 then b else (1 : V (SU3Transfer.Slice L))) =
        fun t => if t.val = d' then b else 1 := by
      funext t
      have hne : t.succ.val ≠ 0 := by simp [Fin.val_succ]
      rw [if_neg hne]
      simp [Fin.val_succ]
    rw [htail, cylOpTail_single L β b d' r]
  | k + 1, r => by
    rw [cylOpTail_congr (show k + 1 + 1 + d + r = (k + 1 + d + r) + 1 by omega) _
      (fun t : Fin ((k + 1 + d + r) + 1) => if t.val = k + 1 then a else if t.val = k + 1 + d then b else 1)
      (fun i _ _ => rfl)]
    have h0 : (0 : Fin ((k + 1 + d + r) + 1)).val ≠ k + 1 := by simp
    have h0d : (0 : Fin ((k + 1 + d + r) + 1)).val ≠ k + 1 + d := by simp; omega
    simp only [cylOpTail]
    rw [if_neg h0, if_neg h0d, one_mul]
    have htail : (fun t : Fin (k + 1 + d + r) =>
        if t.succ.val = k + 1 then a else if t.succ.val = k + 1 + d then b else (1 : V (SU3Transfer.Slice L))) =
        fun t => if t.val = k then a else if t.val = k + d then b else 1 := by
      funext t; simp [Fin.val_succ, Nat.succ_add]
    rw [htail, cylOpTail_double L β a b d hd k r,
      pow_succ' (SU3Transfer.wilsonOperator L β 1) (k + 1), clm_mul_apply]

private lemma operator_pow_symmetric (L : ℕ+) (β scale : ℝ) (n : ℕ)
    (f g : V (SU3Transfer.Slice L)) :
    pairing (sliceLaw L) f ((SU3Transfer.wilsonOperator L β scale ^ n) g) =
      pairing (sliceLaw L) ((SU3Transfer.wilsonOperator L β scale ^ n) f) g := by
  induction n generalizing f g with
  | zero => simp [pairing]
  | succ n ih =>
    calc pairing (sliceLaw L) f ((SU3Transfer.wilsonOperator L β scale ^ (n + 1)) g)
        = pairing (sliceLaw L) f ((SU3Transfer.wilsonOperator L β scale) ((SU3Transfer.wilsonOperator L β scale ^ n) g)) := by
            rw [pow_succ', clm_mul_apply]
      _ = pairing (sliceLaw L) ((SU3Transfer.wilsonOperator L β scale) f) ((SU3Transfer.wilsonOperator L β scale ^ n) g) :=
            SU3Transfer.operator_symmetric β scale f _
      _ = pairing (sliceLaw L) ((SU3Transfer.wilsonOperator L β scale ^ n) ((SU3Transfer.wilsonOperator L β scale) f)) g :=
            ih _ g
      _ = pairing (sliceLaw L) ((SU3Transfer.wilsonOperator L β scale ^ (n + 1)) f) g := by
            rw [pow_succ, clm_mul_apply]

private lemma operator_pow_scale (L : ℕ+) (β scale : ℝ) (_hs : scale ≠ 0) (n : ℕ)
    (f : V (SU3Transfer.Slice L)) :
    (SU3Transfer.wilsonOperator L β scale ^ n) f =
      (scale ^ n)⁻¹ • (SU3Transfer.wilsonOperator L β 1 ^ n) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply,
      ih, map_smul, normalized_apply β scale, smul_smul,
      pow_succ' (SU3Transfer.wilsonOperator L β 1) n, clm_mul_apply,
      pow_succ', mul_inv, mul_comm (scale ^ n)⁻¹ scale⁻¹]

private lemma normalized_embed_local {L : ℕ+} (β : ℝ) (f : V (SU3Transfer.Slice L)) (n : ℕ) :
    ((normalizedHilbert L β) ^ n) (embedSlice L f) =
      embedSlice L (((SU3Transfer.wilsonOperator L β ‖hilbertTransfer L β‖) ^ n) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, ih, pow_succ', clm_mul_apply]
    change ‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β (embedSlice L _) = _
    rw [hilbertTransfer_embed, normalized_apply β ‖hilbertTransfer L β‖, (embedSlice L).map_smul]

private lemma smooth_embed_local {L : ℕ+} (β : ℝ) (f : V (SU3Transfer.Slice L)) :
    smoothing L β (embedSlice L f) = SU3Transfer.wilsonOperator L β ‖hilbertTransfer L β‖ f := by
  rw [normalized_apply]
  exact congrArg (‖hilbertTransfer L β‖⁻¹ • ·) (rowTransform_embed β f)

private lemma hilbert_powers_norm_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hsym : ∀ u w, ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ) (p v : H) (hp_norm : ‖p‖ = 1)
    (hlim1 : Tendsto (fun m : ℕ => ⟪v, (S ^ (2 * m)) v⟫_ℝ) atTop (𝓝 (⟪p, v⟫_ℝ ^ 2)))
    (hlim2 : Tendsto (fun m : ℕ => ⟪p, (S ^ m) v⟫_ℝ) atTop (𝓝 ⟪p, v⟫_ℝ)) :
    Tendsto (fun m : ℕ => (S ^ m) v) atTop (𝓝 (⟪p, v⟫_ℝ • p)) := by
  let c := ⟪p, v⟫_ℝ
  have hnorm_sq (m : ℕ) :
      ‖(S ^ m) v - c • p‖ ^ 2 = ⟪v, (S ^ (2 * m)) v⟫_ℝ - 2 * c * ⟪p, (S ^ m) v⟫_ℝ + c ^ 2 := by
    have h2m := clm_pow_symm_self S hsym m v
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, h2m,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, hp_norm,
      mul_one, sq_abs, real_inner_comm ((S ^ m) v) p]
    ring
  have hsq_zero : Tendsto (fun m : ℕ => ‖(S ^ m) v - c • p‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    have h := (hlim1.sub (hlim2.const_mul (2 * c))).add (tendsto_const_nhds (x := c ^ 2))
    have hz : c ^ 2 - 2 * c * c + c ^ 2 = 0 := by ring
    rwa [hz] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

set_option maxHeartbeats 1200000 in
private lemma powers_tendsto_vacuum_norm {L : ℕ+} (β : ℝ) (hβ : 0 < β)
    (Ω : SU3WilsonVacuum L β) (v : SliceHilbert L) :
    Tendsto (fun m : ℕ => ((normalizedHilbert L β) ^ m) v) atTop
      (𝓝 (⟪embedSlice L Ω.ψ, v⟫_ℝ • embedSlice L Ω.ψ)) := by
  let S := normalizedHilbert L β
  let p := embedSlice L Ω.ψ
  let c := ⟪p, v⟫_ℝ
  have hp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖p‖ = 1 from Ω.normalized, one_pow]
  have hsym (u w : SliceHilbert L) : ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ := by
    change ⟪‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β u, w⟫_ℝ =
      ⟪u, ‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β w⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
    exact congrArg (‖hilbertTransfer L β‖⁻¹ * ·) (hilbertTransfer_symmetric β u w)
  have hlim1 : Tendsto (fun m : ℕ => ⟪v, (S ^ (2 * m)) v⟫_ℝ) atTop (𝓝 (c ^ 2)) := by
    have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have hpv := (powers_to_vacuum β hβ Ω v (innerSL ℝ v)).comp h2
    have hval : ⟪embedSlice L Ω.ψ, v⟫_ℝ * ⟪v, embedSlice L Ω.ψ⟫_ℝ = c ^ 2 := by
      rw [real_inner_comm (embedSlice L Ω.ψ) v]; dsimp only [c, p]; ring
    simpa only [Function.comp_def, innerSL_apply_apply, hval] using hpv
  have hlim2 : Tendsto (fun m : ℕ => ⟪p, (S ^ m) v⟫_ℝ) atTop (𝓝 c) := by
    have hpv := powers_to_vacuum β hβ Ω v (innerSL ℝ p)
    have hval : ⟪embedSlice L Ω.ψ, v⟫_ℝ * ⟪p, embedSlice L Ω.ψ⟫_ℝ = c := by
      rw [show ⟪p, embedSlice L Ω.ψ⟫_ℝ = 1 from hp, mul_one]
    simpa only [innerSL_apply_apply, hval] using hpv
  exact hilbert_powers_norm_tendsto S hsym p v Ω.normalized hlim1 hlim2

set_option maxHeartbeats 1200000 in
private lemma cyl_Z_eq_hilbert {L : ℕ+} (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    (∫ U, cylBondWeight L N β U ∂cylPrior L N) =
      ‖hilbertTransfer L β‖ ^ N *
        ⟪embedSlice L (1 : V (SU3Transfer.Slice L)),
          ((normalizedHilbert L β) ^ N) (embedSlice L (1 : V (SU3Transfer.Slice L)))⟫_ℝ := by
  have ht : 0 < ‖hilbertTransfer L β‖ := (su3_wilson_top_eigenvalue β hβ).1
  have htN_pos : 0 < ‖hilbertTransfer L β‖ ^ N := pow_pos ht N
  have h1 := cyl_expect_eq_operator_chain L β N 1 (fun _ => 1) (fun _ _ _ => rfl)
  simp only [ContinuousMap.one_apply, Finset.prod_const_one, mul_one, one_mul] at h1
  rw [h1, cylOpTail_ones, ← embed_inner, normalized_embed_local β 1 N,
    operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' N 1, (embedSlice L).map_smul,
    real_inner_smul_right, mul_inv_cancel_left₀ htN_pos.ne']

set_option maxHeartbeats 1200000 in
private lemma cyl_E1_eq_hilbert {L : ℕ+} (β : ℝ) (hβ : 0 < β)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) (m d : ℕ) :
    let N := 2 * (m + 1) + d
    let A := SU3Transfer.wilsonOperator L β ‖hilbertTransfer L β‖
    (∫ U, cylBondWeight L N β U * a (cylSlice U ⟨m + 1, by omega⟩) ∂cylPrior L N) =
      ‖hilbertTransfer L β‖ ^ N *
        ⟪embedSlice L ((A ^ (m + 1)) 1), embedSlice L (a * (A ^ (m + 1 + d)) 1)⟫_ℝ := by
  intro N A
  have ht : 0 < ‖hilbertTransfer L β‖ := (su3_wilson_top_eigenvalue β hβ).1
  have hN_eq1 : N = m + 1 + (m + 1 + d) := by omega
  have hobs : ∀ U : CylConfig L N,
      cylBondWeight L N β U * a (cylSlice U ⟨m + 1, by omega⟩) =
      (1 : V (SU3Transfer.Slice L)) (cylSlice U 0) *
        (∏ s : Fin N, (if s.val = m then a else (1 : V (SU3Transfer.Slice L))) (cylSlice U s.succ)) *
        cylBondWeight L N β U := by
    intro U
    have hprod : (∏ s : Fin N, (if s.val = m then a else (1 : V (SU3Transfer.Slice L))) (cylSlice U s.succ)) =
        a (cylSlice U ⟨m + 1, by omega⟩) := by
      rw [Finset.prod_eq_single (⟨m, by omega⟩ : Fin N)]
      · simp
      · intro s _ hs
        have hne : s.val ≠ m := fun h => hs (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hprod, ContinuousMap.one_apply, one_mul, mul_comm]
  simp_rw [hobs]
  have hch := cyl_expect_eq_operator_chain L β N 1
    (fun s => if s.val = m then a else 1)
    (fun s => by split_ifs; exact ha; exact fun _ _ => rfl)
  rw [hch]
  have htail : cylOpTail L β N (fun s => if s.val = m then a else 1) =
      (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1 + d)) 1) :=
    (cylOpTail_congr hN_eq1 _ (fun s => if s.val = m then a else 1) (fun _ _ _ => rfl)).trans
      (cylOpTail_single L β a m (m + 1 + d))
  rw [htail, operator_pow_symmetric L β 1 (m + 1), ← embed_inner]
  have hpow_l : (A ^ (m + 1)) 1 =
      (‖hilbertTransfer L β‖ ^ (m + 1))⁻¹ • (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1 :=
    operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' (m + 1) 1
  have hpow_r : (A ^ (m + 1 + d)) 1 =
      (‖hilbertTransfer L β‖ ^ (m + 1 + d))⁻¹ • (SU3Transfer.wilsonOperator L β 1 ^ (m + 1 + d)) 1 :=
    operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' (m + 1 + d) 1
  rw [hpow_l, hpow_r, mul_smul_comm, (embedSlice L).map_smul, (embedSlice L).map_smul,
    real_inner_smul_left, real_inner_smul_right]
  have hexp : ‖hilbertTransfer L β‖ ^ N =
      ‖hilbertTransfer L β‖ ^ (m + 1) * ‖hilbertTransfer L β‖ ^ (m + 1 + d) := by
    rw [← pow_add, ← hN_eq1]
  rw [hexp]; field_simp [ht.ne']

set_option maxHeartbeats 1200000 in
private lemma cyl_E2_eq_hilbert {L : ℕ+} (β : ℝ) (hβ : 0 < β)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) (m d : ℕ) :
    let N := 2 * (m + 1) + d
    let A := SU3Transfer.wilsonOperator L β ‖hilbertTransfer L β‖
    (∫ U, cylBondWeight L N β U * a (cylSlice U ⟨m + 1 + d, by omega⟩) ∂cylPrior L N) =
      ‖hilbertTransfer L β‖ ^ N *
        ⟪embedSlice L ((A ^ (m + 1 + d)) 1), embedSlice L (a * (A ^ (m + 1)) 1)⟫_ℝ := by
  intro N A
  have ht : 0 < ‖hilbertTransfer L β‖ := (su3_wilson_top_eigenvalue β hβ).1
  have hN_eq2 : N = (m + d) + 1 + (m + 1) := by omega
  have hN_eq3 : N = (m + 1 + d) + (m + 1) := by omega
  have hobs : ∀ U : CylConfig L N,
      cylBondWeight L N β U * a (cylSlice U ⟨m + 1 + d, by omega⟩) =
      (1 : V (SU3Transfer.Slice L)) (cylSlice U 0) *
        (∏ s : Fin N, (if s.val = m + d then a else (1 : V (SU3Transfer.Slice L))) (cylSlice U s.succ)) *
        cylBondWeight L N β U := by
    intro U
    have hprod : (∏ s : Fin N, (if s.val = m + d then a else (1 : V (SU3Transfer.Slice L))) (cylSlice U s.succ)) =
        a (cylSlice U ⟨m + 1 + d, by omega⟩) := by
      rw [Finset.prod_eq_single (⟨m + d, by omega⟩ : Fin N)]
      · simp only [↓reduceIte]
        exact congrArg (fun k => a (cylSlice U k)) (Fin.ext (by dsimp; omega))
      · intro s _ hs
        have hne : s.val ≠ m + d := fun h => hs (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hprod, ContinuousMap.one_apply, one_mul, mul_comm]
  simp_rw [hobs]
  have hch := cyl_expect_eq_operator_chain L β N 1
    (fun s => if s.val = m + d then a else 1)
    (fun s => by split_ifs; exact ha; exact fun _ _ => rfl)
  rw [hch]
  have htail : cylOpTail L β N (fun s => if s.val = m + d then a else 1) =
      (SU3Transfer.wilsonOperator L β 1 ^ (m + 1 + d)) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1) :=
    ((cylOpTail_congr hN_eq2 _ (fun s => if s.val = m + d then a else 1) (fun _ _ _ => rfl)).trans
      (cylOpTail_single L β a (m + d) (m + 1))).trans
      (congrArg (fun k : ℕ =>
        (SU3Transfer.wilsonOperator L β 1 ^ k) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1))
        (show (m + d) + 1 = m + 1 + d by omega))
  rw [htail, operator_pow_symmetric L β 1 (m + 1 + d), ← embed_inner]
  have hpow_l : (A ^ (m + 1 + d)) 1 =
      (‖hilbertTransfer L β‖ ^ (m + 1 + d))⁻¹ • (SU3Transfer.wilsonOperator L β 1 ^ (m + 1 + d)) 1 :=
    operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' (m + 1 + d) 1
  have hpow_r : (A ^ (m + 1)) 1 =
      (‖hilbertTransfer L β‖ ^ (m + 1))⁻¹ • (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1 :=
    operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' (m + 1) 1
  rw [hpow_l, hpow_r, mul_smul_comm, (embedSlice L).map_smul, (embedSlice L).map_smul,
    real_inner_smul_left, real_inner_smul_right]
  have hexp : ‖hilbertTransfer L β‖ ^ N =
      ‖hilbertTransfer L β‖ ^ (m + 1 + d) * ‖hilbertTransfer L β‖ ^ (m + 1) := by
    rw [← pow_add, ← hN_eq3]
  rw [hexp]; field_simp [ht.ne']

set_option maxHeartbeats 1800000 in
private lemma cyl_E12_eq_hilbert {L : ℕ+} (β : ℝ) (hβ : 0 < β)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) (m d : ℕ) :
    let N := 2 * (m + 1) + d
    let A := SU3Transfer.wilsonOperator L β ‖hilbertTransfer L β‖
    (∫ U, cylBondWeight L N β U *
        (a (cylSlice U ⟨m + 1, by omega⟩) * a (cylSlice U ⟨m + 1 + d, by omega⟩)) ∂cylPrior L N) =
      ‖hilbertTransfer L β‖ ^ N *
        ⟪embedSlice L (a * (A ^ (m + 1)) 1),
          ((normalizedHilbert L β) ^ d) (embedSlice L (a * (A ^ (m + 1)) 1))⟫_ℝ := by
  intro N A
  have ht : 0 < ‖hilbertTransfer L β‖ := (su3_wilson_top_eigenvalue β hβ).1
  have hN_eq3 : N = m + 1 + d + (m + 1) := by omega
  by_cases hd0 : d = 0
  · subst hd0
    have hobs : ∀ U : CylConfig L N,
        cylBondWeight L N β U * (a (cylSlice U ⟨m + 1, by omega⟩) * a (cylSlice U ⟨m + 1 + 0, by omega⟩)) =
        (1 : V (SU3Transfer.Slice L)) (cylSlice U 0) *
          (∏ s : Fin N, (if s.val = m then a * a else (1 : V (SU3Transfer.Slice L))) (cylSlice U s.succ)) *
          cylBondWeight L N β U := by
      intro U
      have hprod : (∏ s : Fin N, (if s.val = m then a * a else (1 : V (SU3Transfer.Slice L))) (cylSlice U s.succ)) =
          (a * a) (cylSlice U ⟨m + 1, by omega⟩) := by
        rw [Finset.prod_eq_single (⟨m, by omega⟩ : Fin N)]
        · simp
        · intro s _ hs
          have hne : s.val ≠ m := fun h => hs (Fin.ext h)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hprod, ContinuousMap.one_apply, one_mul, mul_comm]; rfl
    simp_rw [hobs]
    have hch := cyl_expect_eq_operator_chain L β N 1
      (fun s => if s.val = m then a * a else 1)
      (fun s => by split_ifs; exact SU3Transfer.mul_physical ha ha; exact fun _ _ => rfl)
    rw [hch]
    have htail : cylOpTail L β N (fun s => if s.val = m then a * a else 1) =
        (SU3Transfer.wilsonOperator L β 1 ^ (m + 1))
          ((a * a) * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1) := by
      have hN0 : N = m + 1 + (m + 1) := by omega
      exact (cylOpTail_congr hN0 _ (fun s => if s.val = m then a * a else 1) (fun _ _ _ => rfl)).trans
        (cylOpTail_single L β (a * a) m (m + 1))
    rw [htail, operator_pow_symmetric L β 1 (m + 1)]
    have hpair_eq : pairing (sliceLaw L) ((SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1)
        ((a * a) * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1) =
        pairing (sliceLaw L) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1)
          (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1) := by
      unfold pairing
      refine integral_congr_ae (.of_forall fun U => ?_)
      change _ * ((a U * a U) * _) = (a U * _) * (a U * _); ring
    rw [hpair_eq, ← embed_inner]
    have hpow_m : (A ^ (m + 1)) 1 =
        (‖hilbertTransfer L β‖ ^ (m + 1))⁻¹ • (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1 :=
      operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' (m + 1) 1
    have hS0 : ((normalizedHilbert L β) ^ 0) (embedSlice L (a * (A ^ (m + 1)) 1)) =
        embedSlice L (a * (A ^ (m + 1)) 1) := rfl
    rw [hS0, hpow_m, mul_smul_comm, (embedSlice L).map_smul,
      real_inner_smul_left, real_inner_smul_right]
    have hexp : ‖hilbertTransfer L β‖ ^ N =
        ‖hilbertTransfer L β‖ ^ (m + 1) * ‖hilbertTransfer L β‖ ^ (m + 1) := by
      rw [← pow_add]; exact congrArg (‖hilbertTransfer L β‖ ^ ·) (by omega)
    rw [hexp]; field_simp [ht.ne']
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hobs : ∀ U : CylConfig L N,
        cylBondWeight L N β U * (a (cylSlice U ⟨m + 1, by omega⟩) * a (cylSlice U ⟨m + 1 + d, by omega⟩)) =
        (1 : V (SU3Transfer.Slice L)) (cylSlice U 0) *
          (∏ s : Fin N,
            (if s.val = m then a else if s.val = m + d then a else (1 : V (SU3Transfer.Slice L)))
              (cylSlice U s.succ)) *
          cylBondWeight L N β U := by
      intro U
      let s1 : Fin N := ⟨m, by omega⟩
      let s2 : Fin N := ⟨m + d, by omega⟩
      have hs12 : s1 ≠ s2 := by intro h; have := congrArg Fin.val h; dsimp [s1, s2] at this; omega
      have hprod : (∏ s : Fin N,
          (if s.val = m then a else if s.val = m + d then a else (1 : V (SU3Transfer.Slice L)))
            (cylSlice U s.succ)) =
          a (cylSlice U ⟨m + 1, by omega⟩) * a (cylSlice U ⟨m + 1 + d, by omega⟩) := by
        rw [← Finset.prod_subset (Finset.subset_univ ({s1, s2} : Finset (Fin N)))]
        · rw [Finset.prod_pair hs12]
          have hv1 : s1.val = m := rfl
          have hv2 : s2.val = m + d := rfl
          have hmd : m + d ≠ m := by omega
          simp only [hv1, hv2, hmd, ↓reduceIte]
          exact congrArg (a (cylSlice U ⟨m + 1, by omega⟩) * ·)
            (congrArg (fun k => a (cylSlice U k)) (Fin.ext (by dsimp [s2]; omega)))
        · intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have h1 : s.val ≠ m := fun h => hs.1 (Fin.ext h)
          have h2 : s.val ≠ m + d := fun h => hs.2 (Fin.ext h)
          simp [h1, h2]
      rw [hprod, ContinuousMap.one_apply, one_mul, mul_comm]
    simp_rw [hobs]
    have hch := cyl_expect_eq_operator_chain L β N 1
      (fun s => if s.val = m then a else if s.val = m + d then a else 1)
      (fun s => by split_ifs; exact ha; exact ha; exact fun _ _ => rfl)
    rw [hch]
    have htail : cylOpTail L β N (fun s => if s.val = m then a else if s.val = m + d then a else 1) =
        (SU3Transfer.wilsonOperator L β 1 ^ (m + 1))
          (a * (SU3Transfer.wilsonOperator L β 1 ^ d) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1)) :=
      (cylOpTail_congr hN_eq3 _ (fun s => if s.val = m then a else if s.val = m + d then a else 1)
        (fun _ _ _ => rfl)).trans (cylOpTail_double L β a a d hdpos m (m + 1))
    rw [htail, operator_pow_symmetric L β 1 (m + 1)]
    have hpair_eq : pairing (sliceLaw L) ((SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1)
        (a * (SU3Transfer.wilsonOperator L β 1 ^ d) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1)) =
        pairing (sliceLaw L) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1)
          ((SU3Transfer.wilsonOperator L β 1 ^ d) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1)) := by
      unfold pairing
      refine integral_congr_ae (.of_forall fun U => ?_)
      change _ * (a U * _) = (a U * _) * _; ring
    have hpair_scale (c₁ c₂ : ℝ) (f g : V (SU3Transfer.Slice L)) :
        pairing (sliceLaw L) (c₁ • f) (c₂ • g) = c₁ * c₂ * pairing (sliceLaw L) f g := by
      unfold pairing
      have hfn : (fun x => (c₁ • f) x * (c₂ • g) x) = fun x => (c₁ * c₂) * (f x * g x) := by
        funext x; change (c₁ * f x) * (c₂ * g x) = _; ring
      rw [hfn, integral_const_mul]
    have h1 : a * (A ^ (m + 1)) 1 =
        (‖hilbertTransfer L β‖ ^ (m + 1))⁻¹ • (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1) := by
      rw [operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' (m + 1) 1, mul_smul_comm]
    have h2 : (A ^ d) (a * (A ^ (m + 1)) 1) =
        ((‖hilbertTransfer L β‖ ^ d)⁻¹ * (‖hilbertTransfer L β‖ ^ (m + 1))⁻¹) •
          (SU3Transfer.wilsonOperator L β 1 ^ d) (a * (SU3Transfer.wilsonOperator L β 1 ^ (m + 1)) 1) := by
      rw [operator_pow_scale L β ‖hilbertTransfer L β‖ ht.ne' d _, h1,
        (SU3Transfer.wilsonOperator L β 1 ^ d).map_smul, smul_smul]
    rw [hpair_eq, normalized_embed_local β (a * (A ^ (m + 1)) 1) d, embed_inner]
    change _ = ‖hilbertTransfer L β‖ ^ N *
      pairing (sliceLaw L) (a * (A ^ (m + 1)) 1) ((A ^ d) (a * (A ^ (m + 1)) 1))
    rw [h2, h1, hpair_scale]
    have hexp : ‖hilbertTransfer L β‖ ^ N =
        ‖hilbertTransfer L β‖ ^ (m + 1) * ‖hilbertTransfer L β‖ ^ d * ‖hilbertTransfer L β‖ ^ (m + 1) := by
      rw [← pow_add, ← pow_add]; exact congrArg (‖hilbertTransfer L β‖ ^ ·) (by omega)
    rw [hexp]; field_simp [ht.ne']

private lemma ratio_cancel_cov {Z E1 E2 E12 tN xZ x1 x2 x12 : ℝ} (htN : tN ≠ 0)
    (hZ : Z = tN * xZ) (h1 : E1 = tN * x1) (h2 : E2 = tN * x2) (h12 : E12 = tN * x12) :
    E12 / Z - (E1 / Z) * (E2 / Z) = x12 / xZ - (x1 / xZ) * (x2 / xZ) := by
  rw [hZ, h1, h2, h12, mul_div_mul_left _ _ htN, mul_div_mul_left _ _ htN, mul_div_mul_left _ _ htN]

set_option maxHeartbeats 1200000 in
private lemma cyl_cov_eq_hilbert_ratio {L : ℕ+} (β : ℝ) (hβ : 0 < β)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) (m d : ℕ) :
    let A := SU3Transfer.wilsonOperator L β ‖hilbertTransfer L β‖
    let S := normalizedHilbert L β
    let v1 := embedSlice L (1 : V (SU3Transfer.Slice L))
    cylCov L (2 * (m + 1) + d) β
      (fun U => a (cylSlice U ⟨m + 1, by omega⟩))
      (fun U => a (cylSlice U ⟨m + 1 + d, by omega⟩)) =
    ⟪embedSlice L (a * (A ^ (m + 1)) 1), (S ^ d) (embedSlice L (a * (A ^ (m + 1)) 1))⟫_ℝ /
      ⟪v1, (S ^ (2 * (m + 1) + d)) v1⟫_ℝ -
    (⟪embedSlice L ((A ^ (m + 1)) 1), embedSlice L (a * (A ^ (m + 1 + d)) 1)⟫_ℝ /
      ⟪v1, (S ^ (2 * (m + 1) + d)) v1⟫_ℝ) *
    (⟪embedSlice L ((A ^ (m + 1 + d)) 1), embedSlice L (a * (A ^ (m + 1)) 1)⟫_ℝ /
      ⟪v1, (S ^ (2 * (m + 1) + d)) v1⟫_ℝ) := by
  intro A S v1
  let N := 2 * (m + 1) + d
  have ht : 0 < ‖hilbertTransfer L β‖ := (su3_wilson_top_eigenvalue β hβ).1
  have htN_pos : 0 < ‖hilbertTransfer L β‖ ^ N := pow_pos ht N
  unfold cylCov
  change cylExpect L N β (fun U => a (cylSlice U ⟨m + 1, by omega⟩) * a (cylSlice U ⟨m + 1 + d, by omega⟩)) -
      cylExpect L N β (fun U => a (cylSlice U ⟨m + 1, by omega⟩)) *
        cylExpect L N β (fun U => a (cylSlice U ⟨m + 1 + d, by omega⟩)) = _
  rw [cylExpect_eq_ratio, cylExpect_eq_ratio, cylExpect_eq_ratio]
  exact ratio_cancel_cov htN_pos.ne'
    (cyl_Z_eq_hilbert (L := L) β hβ N)
    (cyl_E1_eq_hilbert β hβ a ha m d)
    (cyl_E2_eq_hilbert β hβ a ha m d)
    (cyl_E12_eq_hilbert β hβ a ha m d)

set_option maxHeartbeats 1800000 in
/-- **Exact `m → ∞` Convergence of Open-Cylinder Temporal-Gauge Covariance to the Periodic
Transfer-Matrix Spectral Autocorrelation (`∀ L ≥ 1, ∀ β > 0, ∀ a ∈ physicalSlices L, ∀ d : ℕ`):** -/
theorem cyl_cov_tendsto_spectral {L : ℕ+} (β : ℝ) (hβ : 0 < β)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) (d : ℕ) :
    let Ω := ground L β hβ
    Tendsto
      (fun m : ℕ =>
        cylCov L (2 * (m + 1) + d) β
          (fun U => a (cylSlice U ⟨m + 1, by omega⟩))
          (fun U => a (cylSlice U ⟨m + 1 + d, by omega⟩)))
      atTop
      (𝓝 ⟪centeredSliceVector a Ω, ((normalizedHilbert L β) ^ d) (centeredSliceVector a Ω)⟫_ℝ) := by
  intro Ω
  let t := ‖hilbertTransfer L β‖
  have ht : 0 < t := (su3_wilson_top_eigenvalue β hβ).1
  let A := SU3Transfer.wilsonOperator L β t
  let S := normalizedHilbert L β
  let p := embedSlice L Ω.ψ
  let v1 := embedSlice L (1 : V (SU3Transfer.Slice L))
  let c0 := ⟪p, v1⟫_ℝ
  have hc0_pos : 0 < c0 := by
    change 0 < ⟪embedSlice L Ω.ψ, embedSlice L 1⟫_ℝ
    rw [embed_inner]
    unfold pairing
    simp only [ContinuousMap.one_apply, mul_one]
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty Ω.ψ.continuous.continuousOn
    have hle : Ω.ψ x₀ ≤ ∫ x, Ω.ψ x ∂sliceLaw L := by
      calc Ω.ψ x₀ = ∫ _x, Ω.ψ x₀ ∂sliceLaw L := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ x, Ω.ψ x ∂sliceLaw L := integral_mono (integrable_const _) (cyl_cont_int Ω.ψ.continuous)
              fun x => hx₀ (Set.mem_univ x)
    exact lt_of_lt_of_le (Ω.positive x₀) hle
  have hc0_sq_pos : 0 < c0 ^ 2 := sq_pos_of_pos hc0_pos
  have hA_ground : A Ω.ψ = Ω.ψ := by
    dsimp [A, t]
    rw [normalized_apply, Ω.eigen, inv_smul_smul₀ ht.ne']
  have hpow_unif : Tendsto (fun m : ℕ => (A ^ (m + 1)) 1) atTop (𝓝 (c0 • Ω.ψ)) := by
    have hstep (m : ℕ) : (A ^ (m + 1)) 1 = smoothing L β ((S ^ m) v1) := by
      rw [pow_succ', clm_mul_apply, ← smooth_embed_local β, normalized_embed_local β]
    simp_rw [hstep]
    have hlim := ((smoothing L β).continuous.tendsto (c0 • p)).comp (powers_tendsto_vacuum_norm β hβ Ω v1)
    have hval : smoothing L β (c0 • p) = c0 • Ω.ψ := by
      rw [(smoothing L β).map_smul, smooth_embed_local β, hA_ground]
    simpa only [Function.comp_def, hval] using hlim
  have hpow_shift : Tendsto (fun m : ℕ => (A ^ (m + 1 + d)) 1) atTop (𝓝 (c0 • Ω.ψ)) := by
    have h := hpow_unif.comp (tendsto_add_atTop_nat d)
    refine h.congr fun m => ?_
    dsimp only [Function.comp_def]
    exact congrArg (fun k => (A ^ k) 1) (by omega)
  have hden_lim : Tendsto (fun m : ℕ => ⟪v1, (S ^ (2 * (m + 1) + d)) v1⟫_ℝ) atTop (𝓝 (c0 ^ 2)) := by
    have hidx : Tendsto (fun m : ℕ => 2 * (m + 1) + d) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have h := (powers_to_vacuum β hβ Ω v1 (innerSL ℝ v1)).comp hidx
    have hval : ⟪embedSlice L Ω.ψ, v1⟫_ℝ * ⟪v1, embedSlice L Ω.ψ⟫_ℝ = c0 ^ 2 := by
      rw [real_inner_comm (embedSlice L Ω.ψ) v1]; dsimp only [c0, p]; ring
    simpa only [Function.comp_def, innerSL_apply_apply, hval] using h
  have h1pt_lim : Tendsto
      (fun m : ℕ => ⟪embedSlice L ((A ^ (m + 1)) 1), embedSlice L (a * (A ^ (m + 1 + d)) 1)⟫_ℝ)
      atTop (𝓝 (c0 ^ 2 * ⟪p, embedSlice L (a * Ω.ψ)⟫_ℝ)) := by
    have hL : Tendsto (fun m : ℕ => embedSlice L ((A ^ (m + 1)) 1)) atTop (𝓝 (c0 • p)) := by
      have h := ((embedSlice L).continuous.tendsto (c0 • Ω.ψ)).comp hpow_unif
      simpa only [Function.comp_def, (embedSlice L).map_smul] using h
    have hR : Tendsto (fun m : ℕ => embedSlice L (a * (A ^ (m + 1 + d)) 1)) atTop
        (𝓝 (c0 • embedSlice L (a * Ω.ψ))) := by
      have hm : Tendsto (fun m : ℕ => a * (A ^ (m + 1 + d)) 1) atTop (𝓝 (c0 • (a * Ω.ψ))) := by
        have h := tendsto_const_nhds (x := a) |>.mul hpow_shift
        simpa only [mul_smul_comm] using h
      have h := ((embedSlice L).continuous.tendsto (c0 • (a * Ω.ψ))).comp hm
      simpa only [Function.comp_def, (embedSlice L).map_smul] using h
    have h := Filter.Tendsto.inner (𝕜 := ℝ) hL hR
    simpa only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq] using h
  have h1pt_lim2 : Tendsto
      (fun m : ℕ => ⟪embedSlice L ((A ^ (m + 1 + d)) 1), embedSlice L (a * (A ^ (m + 1)) 1)⟫_ℝ)
      atTop (𝓝 (c0 ^ 2 * ⟪p, embedSlice L (a * Ω.ψ)⟫_ℝ)) := by
    have hL : Tendsto (fun m : ℕ => embedSlice L ((A ^ (m + 1 + d)) 1)) atTop (𝓝 (c0 • p)) := by
      have h := ((embedSlice L).continuous.tendsto (c0 • Ω.ψ)).comp hpow_shift
      simpa only [Function.comp_def, (embedSlice L).map_smul] using h
    have hR : Tendsto (fun m : ℕ => embedSlice L (a * (A ^ (m + 1)) 1)) atTop
        (𝓝 (c0 • embedSlice L (a * Ω.ψ))) := by
      have hm : Tendsto (fun m : ℕ => a * (A ^ (m + 1)) 1) atTop (𝓝 (c0 • (a * Ω.ψ))) := by
        have h := tendsto_const_nhds (x := a) |>.mul hpow_unif
        simpa only [mul_smul_comm] using h
      have h := ((embedSlice L).continuous.tendsto (c0 • (a * Ω.ψ))).comp hm
      simpa only [Function.comp_def, (embedSlice L).map_smul] using h
    have h := Filter.Tendsto.inner (𝕜 := ℝ) hL hR
    simpa only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq] using h
  have h2pt_lim : Tendsto
      (fun m : ℕ => ⟪embedSlice L (a * (A ^ (m + 1)) 1), (S ^ d) (embedSlice L (a * (A ^ (m + 1)) 1))⟫_ℝ)
      atTop (𝓝 (c0 ^ 2 * ⟪embedSlice L (a * Ω.ψ), (S ^ d) (embedSlice L (a * Ω.ψ))⟫_ℝ)) := by
    have hV : Tendsto (fun m : ℕ => embedSlice L (a * (A ^ (m + 1)) 1)) atTop
        (𝓝 (c0 • embedSlice L (a * Ω.ψ))) := by
      have hm : Tendsto (fun m : ℕ => a * (A ^ (m + 1)) 1) atTop (𝓝 (c0 • (a * Ω.ψ))) := by
        have h := tendsto_const_nhds (x := a) |>.mul hpow_unif
        simpa only [mul_smul_comm] using h
      have h := ((embedSlice L).continuous.tendsto (c0 • (a * Ω.ψ))).comp hm
      simpa only [Function.comp_def, (embedSlice L).map_smul] using h
    have hSV : Tendsto (fun m : ℕ => (S ^ d) (embedSlice L (a * (A ^ (m + 1)) 1))) atTop
        (𝓝 (c0 • (S ^ d) (embedSlice L (a * Ω.ψ)))) := by
      have h := ((S ^ d).continuous.tendsto (c0 • embedSlice L (a * Ω.ψ))).comp hV
      simpa only [Function.comp_def, (S ^ d).map_smul] using h
    have h := Filter.Tendsto.inner (𝕜 := ℝ) hV hSV
    simpa only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq] using h
  have hcov_eq (m : ℕ) := cyl_cov_eq_hilbert_ratio β hβ a ha m d
  simp_rw [hcov_eq]
  rw [centeredSliceVector_eq_autocorr a β hβ Ω d]
  have h1 := h2pt_lim.div hden_lim hc0_sq_pos.ne'
  have h2 := h1pt_lim.div hden_lim hc0_sq_pos.ne'
  have h3 := h1pt_lim2.div hden_lim hc0_sq_pos.ne'
  have hlim := h1.sub (h2.mul h3)
  have hcancel (x : ℝ) : (c0 ^ 2 * x) / c0 ^ 2 = x := mul_div_cancel_left₀ x hc0_sq_pos.ne'
  simp only [hcancel, ← sq] at hlim
  exact hlim

/-! ## 3. Exact Degree-14 Temporal-Gauge Single-Link Heat-Bath Bound (`cylHeatBath`) -/

/-- Backward spatial shift `x - e_i` on `(ℤ/Lℤ)³`. -/
def spShiftBack {L : ℕ+} (x : SU3Transfer.Space L) (i : Fin 3) : SU3Transfer.Space L :=
  x - Pi.single i 1

lemma shift_spShiftBack {L : ℕ+} (x : SU3Transfer.Space L) (i : Fin 3) :
    SU3Transfer.shift (spShiftBack x i) i = x := by
  unfold SU3Transfer.shift spShiftBack; abel

lemma spShiftBack_shift {L : ℕ+} (x : SU3Transfer.Space L) (i : Fin 3) :
    spShiftBack (SU3Transfer.shift x i) i = x := by
  unfold SU3Transfer.shift spShiftBack; abel

lemma shift_comm {L : ℕ+} (x : SU3Transfer.Space L) (i j : Fin 3) :
    SU3Transfer.shift (SU3Transfer.shift x i) j = SU3Transfer.shift (SU3Transfer.shift x j) i := by
  unfold SU3Transfer.shift; abel

lemma shift_ne_self {L : ℕ+} (hL : 1 < L.val) (x : SU3Transfer.Space L) (i : Fin 3) :
    SU3Transfer.shift x i ≠ x := by
  intro h
  have hi := congrFun h i
  simp only [SU3Transfer.shift, Pi.add_apply, Pi.single_eq_same, add_eq_left] at hi
  have hdvd := (ZMod.natCast_eq_zero_iff 1 L.val).mp (by simpa using hi)
  exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.zero_lt_one hdvd) hL

lemma spShiftBack_ne_self {L : ℕ+} (hL : 1 < L.val) (x : SU3Transfer.Space L) (i : Fin 3) :
    spShiftBack x i ≠ x := by
  intro h
  have := congrArg (fun y => SU3Transfer.shift y i) h
  rw [shift_spShiftBack] at this
  exact shift_ne_self hL x i this.symm

lemma shift_ne_shift_of_ne {L : ℕ+} (hL : 1 < L.val) (x : SU3Transfer.Space L)
    {i j : Fin 3} (hij : i ≠ j) :
    SU3Transfer.shift x i ≠ SU3Transfer.shift x j := by
  intro h
  have hi := congrFun h i
  simp only [SU3Transfer.shift, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    add_zero, add_eq_left] at hi
  have hdvd := (ZMod.natCast_eq_zero_iff 1 L.val).mp (by simpa using hi)
  exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.zero_lt_one hdvd) hL

/-- The two spatial axes perpendicular to `i : Fin 3`. -/
def perpAxis : Fin 3 → Fin 2 → Fin 3
  | 0, 0 => 1
  | 0, 1 => 2
  | 1, 0 => 0
  | 1, 1 => 2
  | 2, 0 => 0
  | 2, 1 => 1

lemma perpAxis_ne (i : Fin 3) (k : Fin 2) : perpAxis i k ≠ i := by
  fin_cases i <;> fin_cases k <;> decide

lemma face_swap {L : ℕ+} (U : SU3Transfer.Slice L) (x : SU3Transfer.Space L) (i j : Fin 3) :
    SU3Transfer.face U x i j = SU3Transfer.face U x j i := by
  unfold SU3Transfer.face
  rw [← SU3Transfer.trace_inv]
  congr 1; group

/-- The 3 other spatial links on the `q : Fin 2 × Bool` spatial face incident to `xi = (x, i)`. -/
def spFaceNeighbor {L : ℕ+} (xi : SU3Transfer.Space L × Fin 3) (q : Fin 2 × Bool) (m : Fin 3) :
    SU3Transfer.Space L × Fin 3 :=
  let (x, i) := xi
  let j := perpAxis i q.1
  if !q.2 then
    match m with
    | 0 => (SU3Transfer.shift x i, j)
    | 1 => (SU3Transfer.shift x j, i)
    | 2 => (x, j)
  else
    let y := spShiftBack x j
    match m with
    | 0 => (SU3Transfer.shift y i, j)
    | 1 => (y, i)
    | 2 => (y, j)

lemma spFaceNeighbor_ne_self {L : ℕ+} (hL : 1 < L.val)
    (xi : SU3Transfer.Space L × Fin 3) (q : Fin 2 × Bool) (m : Fin 3) :
    spFaceNeighbor xi q m ≠ xi := by
  rcases xi with ⟨x, i⟩
  rcases q with ⟨k, b⟩
  have hji : perpAxis i k ≠ i := perpAxis_ne i k
  cases b <;> fin_cases m <;> simp only [spFaceNeighbor, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ne_eq, Prod.mk.injEq, not_and]
  · intro _; exact hji
  · intro h _; exact shift_ne_self hL x (perpAxis i k) h
  · intro _; exact hji
  · intro _; exact hji
  · intro h _; exact spShiftBack_ne_self hL x (perpAxis i k) h
  · intro _; exact hji

/-- Exact `SU(3)` staple for the `q : Fin 2 × Bool` spatial face incident to `xi = (x, i)`
(depends ONLY on the 3 neighbor links `spFaceNeighbor xi q 0..2`, never on `U xi`!). -/
def spStaple {L : ℕ+} (U : SU3Transfer.Slice L) (xi : SU3Transfer.Space L × Fin 3) (q : Fin 2 × Bool) : G3 :=
  if !q.2 then
    U (spFaceNeighbor xi q 0) * (U (spFaceNeighbor xi q 1))⁻¹ * (U (spFaceNeighbor xi q 2))⁻¹
  else
    (U (spFaceNeighbor xi q 0))⁻¹ * (U (spFaceNeighbor xi q 1))⁻¹ * U (spFaceNeighbor xi q 2)

lemma spStaple_update_self {L : ℕ+} (hL : 1 < L.val) (U : SU3Transfer.Slice L)
    (xi : SU3Transfer.Space L × Fin 3) (v : G3) (q : Fin 2 × Bool) :
    spStaple (Function.update U xi v) xi q = spStaple U xi q := by
  unfold spStaple
  have h0 := spFaceNeighbor_ne_self hL xi q 0
  have h1 := spFaceNeighbor_ne_self hL xi q 1
  have h2 := spFaceNeighbor_ne_self hL xi q 2
  split_ifs <;> simp [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]

lemma spStaple_update_other_eq {L : ℕ+} (U : SU3Transfer.Slice L)
    (xi a : SU3Transfer.Space L × Fin 3) (g' : G3) (q : Fin 2 × Bool)
    (hne : ∀ m : Fin 3, spFaceNeighbor xi q m ≠ a) :
    spStaple (Function.update U a g') xi q = spStaple U xi q := by
  unfold spStaple
  split_ifs <;> simp [Function.update_of_ne (hne 0), Function.update_of_ne (hne 1),
    Function.update_of_ne (hne 2)]

lemma spStaple_face_eq {L : ℕ+} (U : SU3Transfer.Slice L) (x : SU3Transfer.Space L)
    (i : Fin 3) (k : Fin 2) :
    SU3Transfer.face U x i (perpAxis i k) =
      SU3Transfer.normalizedTrace (U (x, i) * spStaple U (x, i) (k, false)) ∧
    SU3Transfer.face U (spShiftBack x (perpAxis i k)) i (perpAxis i k) =
      SU3Transfer.normalizedTrace (U (x, i) * spStaple U (x, i) (k, true)) := by
  constructor
  · unfold SU3Transfer.face spStaple spFaceNeighbor
    simp [mul_assoc]
  · unfold SU3Transfer.face spStaple spFaceNeighbor
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, shift_spShiftBack]
    rw [← SU3Transfer.trace_inv]
    have h1 : (U (spShiftBack x (perpAxis i k), i) *
        U (SU3Transfer.shift (spShiftBack x (perpAxis i k)) i, perpAxis i k) *
        (U (x, i))⁻¹ * (U (spShiftBack x (perpAxis i k), perpAxis i k))⁻¹)⁻¹ =
      U (spShiftBack x (perpAxis i k), perpAxis i k) *
        (U (x, i) * ((U (SU3Transfer.shift (spShiftBack x (perpAxis i k)) i, perpAxis i k))⁻¹ *
          (U (spShiftBack x (perpAxis i k), i))⁻¹)) := by group
    rw [h1, SU3Transfer.trace_swap]
    congr 1; group

private lemma spatial_plane_miss {L : ℕ+} (U : SU3Transfer.Slice L) (x : SU3Transfer.Space L)
    (i a b : Fin 3) (v : G3) (hia : i ≠ a) (hib : i ≠ b) (y : SU3Transfer.Space L) :
    SU3Transfer.face (Function.update U (x, i) v) y a b =
      SU3Transfer.face (Function.update U (x, i) 1) y a b := by
  unfold SU3Transfer.face
  have h1 : (y, a) ≠ (x, i) := fun h => hia (Prod.mk.inj h).2.symm
  have h2 : (SU3Transfer.shift y a, b) ≠ (x, i) := fun h => hib (Prod.mk.inj h).2.symm
  have h3 : (SU3Transfer.shift y b, a) ≠ (x, i) := fun h => hia (Prod.mk.inj h).2.symm
  have h4 : (y, b) ≠ (x, i) := fun h => hib (Prod.mk.inj h).2.symm
  simp [Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h4]

private lemma spatial_plane_hit {L : ℕ+} (hL : 1 < L.val) (U : SU3Transfer.Slice L)
    (x : SU3Transfer.Space L) (i : Fin 3) (v : G3) (k : Fin 2) :
    (∑ y : SU3Transfer.Space L,
      ((1 - SU3Transfer.face (Function.update U (x, i) v) y i (perpAxis i k)) -
       (1 - SU3Transfer.face (Function.update U (x, i) 1) y i (perpAxis i k)))) =
    (SU3Transfer.normalizedTrace (spStaple U (x, i) (k, false)) +
      SU3Transfer.normalizedTrace (spStaple U (x, i) (k, true))) -
    (SU3Transfer.normalizedTrace (v * spStaple U (x, i) (k, false)) +
      SU3Transfer.normalizedTrace (v * spStaple U (x, i) (k, true))) := by
  let j := perpAxis i k
  have hji : j ≠ i := perpAxis_ne i k
  let y1 : SU3Transfer.Space L := x
  let y2 : SU3Transfer.Space L := spShiftBack x j
  have hy12 : y1 ≠ y2 := (spShiftBack_ne_self hL x j).symm
  rw [← Finset.sum_subset (Finset.subset_univ ({y1, y2} : Finset (SU3Transfer.Space L)))]
  · rw [Finset.sum_pair hy12]
    have hf1v := (spStaple_face_eq (Function.update U (x, i) v) x i k).1
    have hf2v := (spStaple_face_eq (Function.update U (x, i) v) x i k).2
    have hf11 := (spStaple_face_eq (Function.update U (x, i) 1) x i k).1
    have hf21 := (spStaple_face_eq (Function.update U (x, i) 1) x i k).2
    simp only [Function.update_self, spStaple_update_self hL, one_mul] at hf1v hf2v hf11 hf21
    dsimp only [y1, y2, j]
    rw [hf1v, hf2v, hf11, hf21]; ring
  · intro y _ hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have h1 : (y, i) ≠ (x, i) := fun h => hy.1 (Prod.mk.inj h).1
    have h2 : (SU3Transfer.shift y i, j) ≠ (x, i) := fun h => hji (Prod.mk.inj h).2
    have h3 : (SU3Transfer.shift y j, i) ≠ (x, i) := by
      intro h
      have hEq := (Prod.mk.inj h).1
      apply hy.2
      have := congrArg (fun z => spShiftBack z j) hEq
      rwa [spShiftBack_shift] at this
    have h4 : (y, j) ≠ (x, i) := fun h => hji (Prod.mk.inj h).2
    have hfeq : SU3Transfer.face (Function.update U (x, i) v) y i j =
        SU3Transfer.face (Function.update U (x, i) 1) y i j := by
      unfold SU3Transfer.face
      simp [Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, Function.update_of_ne h4]
    rw [hfeq, sub_self]

/-- Exact single-link decomposition of `SU3Transfer.spatial` upon updating `xi = (x, i)` to `v`! -/
lemma spatial_update_eq {L : ℕ+} (hL : 1 < L.val) (U : SU3Transfer.Slice L)
    (xi : SU3Transfer.Space L × Fin 3) (v : G3) :
    SU3Transfer.spatial (Function.update U xi v) - SU3Transfer.spatial (Function.update U xi 1) =
      (∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (spStaple U xi q)) -
        ∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple U xi q) := by
  rcases xi with ⟨x, i⟩
  unfold SU3Transfer.spatial
  rw [← Finset.sum_sub_distrib]
  have hsum_split :
      (∑ y : SU3Transfer.Space L,
        (((1 - SU3Transfer.face (Function.update U (x, i) v) y 0 1) +
          (1 - SU3Transfer.face (Function.update U (x, i) v) y 0 2) +
          (1 - SU3Transfer.face (Function.update U (x, i) v) y 1 2)) -
         ((1 - SU3Transfer.face (Function.update U (x, i) 1) y 0 1) +
          (1 - SU3Transfer.face (Function.update U (x, i) 1) y 0 2) +
          (1 - SU3Transfer.face (Function.update U (x, i) 1) y 1 2)))) =
      (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, i) v) y 0 1) -
         (1 - SU3Transfer.face (Function.update U (x, i) 1) y 0 1))) +
      (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, i) v) y 0 2) -
         (1 - SU3Transfer.face (Function.update U (x, i) 1) y 0 2))) +
      (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, i) v) y 1 2) -
         (1 - SU3Transfer.face (Function.update U (x, i) 1) y 1 2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsum_split]
  clear hsum_split
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi3 with rfl | rfl | rfl
  · have h0 := spatial_plane_hit hL U x 0 v 0
    have h1 := spatial_plane_hit hL U x 0 v 1
    simp only [perpAxis] at h0 h1
    have hzero : (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, 0) v) y 1 2) -
         (1 - SU3Transfer.face (Function.update U (x, 0) 1) y 1 2))) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [spatial_plane_miss U x 0 1 2 v (by decide) (by decide) y, sub_self]
    rw [hzero, add_zero, h0, h1]; ring
  · have h0 := spatial_plane_hit hL U x 1 v 0
    have h1 := spatial_plane_hit hL U x 1 v 1
    simp only [perpAxis] at h0 h1
    have hzero : (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, 1) v) y 0 2) -
         (1 - SU3Transfer.face (Function.update U (x, 1) 1) y 0 2))) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [spatial_plane_miss U x 1 0 2 v (by decide) (by decide) y, sub_self]
    have hsw : (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, 1) v) y 0 1) -
         (1 - SU3Transfer.face (Function.update U (x, 1) 1) y 0 1))) =
        ∑ y : SU3Transfer.Space L,
          ((1 - SU3Transfer.face (Function.update U (x, 1) v) y 1 0) -
           (1 - SU3Transfer.face (Function.update U (x, 1) 1) y 1 0)) :=
      Finset.sum_congr rfl fun y _ => by rw [face_swap _ y 0 1, face_swap _ y 0 1]
    rw [hsw, hzero, add_zero, h0, h1]; ring
  · have h0 := spatial_plane_hit hL U x 2 v 0
    have h1 := spatial_plane_hit hL U x 2 v 1
    simp only [perpAxis] at h0 h1
    have hzero : (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, 2) v) y 0 1) -
         (1 - SU3Transfer.face (Function.update U (x, 2) 1) y 0 1))) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [spatial_plane_miss U x 2 0 1 v (by decide) (by decide) y, sub_self]
    have hsw1 : (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, 2) v) y 0 2) -
         (1 - SU3Transfer.face (Function.update U (x, 2) 1) y 0 2))) =
        ∑ y : SU3Transfer.Space L,
          ((1 - SU3Transfer.face (Function.update U (x, 2) v) y 2 0) -
           (1 - SU3Transfer.face (Function.update U (x, 2) 1) y 2 0)) :=
      Finset.sum_congr rfl fun y _ => by rw [face_swap _ y 0 2, face_swap _ y 0 2]
    have hsw2 : (∑ y : SU3Transfer.Space L,
        ((1 - SU3Transfer.face (Function.update U (x, 2) v) y 1 2) -
         (1 - SU3Transfer.face (Function.update U (x, 2) 1) y 1 2))) =
        ∑ y : SU3Transfer.Space L,
          ((1 - SU3Transfer.face (Function.update U (x, 2) v) y 2 1) -
           (1 - SU3Transfer.face (Function.update U (x, 2) 1) y 2 1)) :=
      Finset.sum_congr rfl fun y _ => by rw [face_swap _ y 1 2, face_swap _ y 1 2]
    rw [hzero, zero_add, hsw1, hsw2, h0, h1]; ring

/-- Total weighted `SU(3)` staple matrix at `e = (t, xi)` on the open temporal-gauge cylinder! -/
def cylStapleMatrix {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) : M3 :=
  let (t, xi) := e
  ((wSp N t : ℂ) • ∑ q : Fin 2 × Bool, su3Mat (spStaple (cylSlice U t) xi q)) +
  (if ht : t.val < N then su3Mat (U (⟨t.val + 1, by omega⟩, xi))⁻¹ else 0) +
  (if ht : 0 < t.val then su3Mat (U (⟨t.val - 1, by omega⟩, xi))⁻¹ else 0)

/-- Single-link linear field projection `cylFieldProjection U e v = (1/3) Re Tr(v * cylStapleMatrix U e)`. -/
def cylFieldProjection {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) (v : G3) : ℝ :=
  (su3Mat v * cylStapleMatrix U e).trace.re / 3

lemma cylFieldProjection_eq_sum {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) (v : G3) :
    cylFieldProjection U e v =
      wSp N e.1 * (∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q)) +
      (if ht : e.1.val < N then SU3Transfer.normalizedTrace (v * (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹) else 0) +
      (if ht : 0 < e.1.val then SU3Transfer.normalizedTrace (v * (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹) else 0) := by
  rcases e with ⟨t, xi⟩
  unfold cylFieldProjection cylStapleMatrix
  simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hite1 : (if ht : t.val < N then
      (su3Mat v * su3Mat (U (⟨t.val + 1, by omega⟩, xi))⁻¹).trace.re / 3 else 0) =
      (su3Mat v * if ht : t.val < N then su3Mat (U (⟨t.val + 1, by omega⟩, xi))⁻¹ else 0).trace.re / 3 := by
    split_ifs <;> simp
  have hite2 : (if ht : 0 < t.val then
      (su3Mat v * su3Mat (U (⟨t.val - 1, by omega⟩, xi))⁻¹).trace.re / 3 else 0) =
      (su3Mat v * if ht : 0 < t.val then su3Mat (U (⟨t.val - 1, by omega⟩, xi))⁻¹ else 0).trace.re / 3 := by
    split_ifs <;> simp
  rw [add_div, add_div, ← hite1, ← hite2, Finset.sum_div]
  simp_rw [mul_div_assoc]
  rfl

/-- Exact single-link energy difference on the open temporal-gauge cylinder! -/
lemma cylEnergy_update_diff {L : ℕ+} (hL : 1 < L.val) {N : ℕ} (β : ℝ)
    (U : CylConfig L N) (e : CylEdge L N) (v : G3) :
    cylEnergy L N β (Function.update U e v) - cylEnergy L N β (Function.update U e 1) =
      β * cylFieldProjection U e 1 - β * cylFieldProjection U e v := by
  rcases e with ⟨t, xi⟩
  unfold cylEnergy
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsp_sum :
      (∑ s : Fin N,
        ((SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.castSucc) +
          SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.succ)) / 2 -
         (SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.castSucc) +
          SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.succ)) / 2)) =
      wSp N t *
        (SU3Transfer.spatial (Function.update (cylSlice U t) xi v) -
         SU3Transfer.spatial (Function.update (cylSlice U t) xi 1)) := by
    have hslice_eq (s : Fin (N + 1)) (w : G3) :
        cylSlice (Function.update U (t, xi) w) s =
          if s = t then Function.update (cylSlice U t) xi w else cylSlice U s := by
      split_ifs with hs
      · subst hs; ext yi
        by_cases hy : yi = xi
        · subst hy; simp [cylSlice]
        · simp [cylSlice, hy]
      · ext yi; simp [cylSlice, hs]
    have hterm (s : Fin N) :
        (SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.castSucc) +
          SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.succ)) / 2 -
        (SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.castSucc) +
          SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.succ)) / 2 =
        ((if s.castSucc = t then (1 / 2 : ℝ) else 0) + (if s.succ = t then (1 / 2 : ℝ) else 0)) *
          (SU3Transfer.spatial (Function.update (cylSlice U t) xi v) -
           SU3Transfer.spatial (Function.update (cylSlice U t) xi 1)) := by
      rw [hslice_eq s.castSucc v, hslice_eq s.succ v, hslice_eq s.castSucc 1, hslice_eq s.succ 1]
      by_cases h1 : s.castSucc = t <;> by_cases h2 : s.succ = t <;> simp [h1, h2] <;> ring
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    unfold wSp
    congr 1
    · by_cases ht : t.val < N
      · rw [if_pos ht, Finset.sum_eq_single (⟨t.val, ht⟩ : Fin N)]
        · simp
        · intro s _ hs; rw [if_neg]; intro heq; apply hs
          have hval := congrArg Fin.val heq; exact Fin.ext (by simpa using hval)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg ht, Finset.sum_eq_zero]
        intro s _; rw [if_neg]; intro heq; exact ht (by rw [← congrArg Fin.val heq]; exact s.isLt)
    · by_cases ht : 0 < t.val
      · rw [if_pos ht, Finset.sum_eq_single (⟨t.val - 1, by omega⟩ : Fin N)]
        · rw [if_pos]; ext; simp; omega
        · intro s _ hs; rw [if_neg]; intro heq; apply hs
          have hval := congrArg Fin.val heq; simp at hval; exact Fin.ext (by simp; omega)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg ht, Finset.sum_eq_zero]
        intro s _; rw [if_neg]; intro heq
        have := congrArg Fin.val heq; simp at this; omega
  have htp_sum :
      (∑ s : Fin N,
        (SU3Transfer.temporal (cylSlice (Function.update U (t, xi) v) s.castSucc)
          (cylSlice (Function.update U (t, xi) v) s.succ) (fun _ => 1) -
         SU3Transfer.temporal (cylSlice (Function.update U (t, xi) 1) s.castSucc)
          (cylSlice (Function.update U (t, xi) 1) s.succ) (fun _ => 1))) =
      ((if ht : t.val < N then SU3Transfer.normalizedTrace ((U (⟨t.val + 1, by omega⟩, xi))⁻¹) else 0) +
       (if ht : 0 < t.val then SU3Transfer.normalizedTrace ((U (⟨t.val - 1, by omega⟩, xi))⁻¹) else 0)) -
      ((if ht : t.val < N then SU3Transfer.normalizedTrace (v * (U (⟨t.val + 1, by omega⟩, xi))⁻¹) else 0) +
       (if ht : 0 < t.val then SU3Transfer.normalizedTrace (v * (U (⟨t.val - 1, by omega⟩, xi))⁻¹) else 0)) := by
    have htp_step (s : Fin N) :
        SU3Transfer.temporal (cylSlice (Function.update U (t, xi) v) s.castSucc)
          (cylSlice (Function.update U (t, xi) v) s.succ) (fun _ => 1) -
        SU3Transfer.temporal (cylSlice (Function.update U (t, xi) 1) s.castSucc)
          (cylSlice (Function.update U (t, xi) 1) s.succ) (fun _ => 1) =
        (if s.castSucc = t then
          SU3Transfer.normalizedTrace ((U (s.succ, xi))⁻¹) -
            SU3Transfer.normalizedTrace (v * (U (s.succ, xi))⁻¹)
         else 0) +
        (if s.succ = t then
          SU3Transfer.normalizedTrace ((U (s.castSucc, xi))⁻¹) -
            SU3Transfer.normalizedTrace (v * (U (s.castSucc, xi))⁻¹)
         else 0) := by
      unfold SU3Transfer.temporal
      simp only [mul_one, inv_one, ← Finset.sum_sub_distrib]
      have hne_pair : s.castSucc ≠ s.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsingle (x : SU3Transfer.Space L) (i : Fin 3) :
          (1 - SU3Transfer.normalizedTrace
              (cylSlice (Function.update U (t, xi) v) s.castSucc (x, i) *
                (cylSlice (Function.update U (t, xi) v) s.succ (x, i))⁻¹)) -
          (1 - SU3Transfer.normalizedTrace
              (cylSlice (Function.update U (t, xi) 1) s.castSucc (x, i) *
                (cylSlice (Function.update U (t, xi) 1) s.succ (x, i))⁻¹)) =
          if (x, i) = xi then
            (if s.castSucc = t then
              SU3Transfer.normalizedTrace ((U (s.succ, xi))⁻¹) -
                SU3Transfer.normalizedTrace (v * (U (s.succ, xi))⁻¹)
             else 0) +
            (if s.succ = t then
              SU3Transfer.normalizedTrace ((U (s.castSucc, xi))⁻¹) -
                SU3Transfer.normalizedTrace (v * (U (s.castSucc, xi))⁻¹)
             else 0)
          else 0 := by
        by_cases hxi : (x, i) = xi
        · rw [if_pos hxi, hxi]
          by_cases h1 : s.castSucc = t
          · have h2 : s.succ ≠ t := fun hc => hne_pair (h1.trans hc.symm)
            rw [if_pos h1, if_neg h2, add_zero]
            have hu1v : cylSlice (Function.update U (t, xi) v) s.castSucc xi = v := by
              simp [cylSlice, h1]
            have hu11 : cylSlice (Function.update U (t, xi) 1) s.castSucc xi = 1 := by
              simp [cylSlice, h1]
            have hu2v : cylSlice (Function.update U (t, xi) v) s.succ xi = U (s.succ, xi) := by
              simp [cylSlice, h2]
            have hu21 : cylSlice (Function.update U (t, xi) 1) s.succ xi = U (s.succ, xi) := by
              simp [cylSlice, h2]
            rw [hu1v, hu11, hu2v, hu21, one_mul]; ring
          · by_cases h2 : s.succ = t
            · rw [if_neg h1, if_pos h2, zero_add]
              have hu1v : cylSlice (Function.update U (t, xi) v) s.castSucc xi = U (s.castSucc, xi) := by
                simp [cylSlice, h1]
              have hu11 : cylSlice (Function.update U (t, xi) 1) s.castSucc xi = U (s.castSucc, xi) := by
                simp [cylSlice, h1]
              have hu2v : cylSlice (Function.update U (t, xi) v) s.succ xi = v := by
                simp [cylSlice, h2]
              have hu21 : cylSlice (Function.update U (t, xi) 1) s.succ xi = 1 := by
                simp [cylSlice, h2]
              rw [hu1v, hu11, hu2v, hu21, inv_one, mul_one]
              have hinv1 : SU3Transfer.normalizedTrace (U (s.castSucc, xi)) =
                  SU3Transfer.normalizedTrace ((U (s.castSucc, xi))⁻¹) :=
                (SU3Transfer.trace_inv _).symm
              have hinv2 : SU3Transfer.normalizedTrace (U (s.castSucc, xi) * v⁻¹) =
                  SU3Transfer.normalizedTrace (v * (U (s.castSucc, xi))⁻¹) := by
                rw [← SU3Transfer.trace_inv]; congr 1; group
              rw [hinv1, hinv2]; ring
            · rw [if_neg h1, if_neg h2, add_zero]
              simp [cylSlice, h1, h2]
        · rw [if_neg hxi]
          have h1 : (s.castSucc, (x, i)) ≠ (t, xi) := fun h => hxi (Prod.mk.inj h).2
          have h2 : (s.succ, (x, i)) ≠ (t, xi) := fun h => hxi (Prod.mk.inj h).2
          simp [cylSlice, Function.update_of_ne h1, Function.update_of_ne h2]
      simp_rw [hsingle]
      rw [← Fintype.sum_prod_type (f := fun p : SU3Transfer.Space L × Fin 3 =>
        if p = xi then
          (if s.castSucc = t then
            SU3Transfer.normalizedTrace ((U (s.succ, xi))⁻¹) -
              SU3Transfer.normalizedTrace (v * (U (s.succ, xi))⁻¹)
           else 0) +
          (if s.succ = t then
            SU3Transfer.normalizedTrace ((U (s.castSucc, xi))⁻¹) -
              SU3Transfer.normalizedTrace (v * (U (s.castSucc, xi))⁻¹)
           else 0)
        else 0)]
      simp
    simp_rw [htp_step, Finset.sum_add_distrib]
    have hA : (∑ s : Fin N, if s.castSucc = t then
          SU3Transfer.normalizedTrace ((U (s.succ, xi))⁻¹) -
            SU3Transfer.normalizedTrace (v * (U (s.succ, xi))⁻¹) else 0) =
        if ht : t.val < N then
          SU3Transfer.normalizedTrace ((U (⟨t.val + 1, by omega⟩, xi))⁻¹) -
            SU3Transfer.normalizedTrace (v * (U (⟨t.val + 1, by omega⟩, xi))⁻¹)
        else 0 := by
      by_cases ht : t.val < N
      · rw [dif_pos ht, Finset.sum_eq_single (⟨t.val, ht⟩ : Fin N)]
        · rw [if_pos (Fin.ext (by simp))]; rfl
        · intro s _ hs; rw [if_neg]; intro heq; apply hs
          have hval := congrArg Fin.val heq; exact Fin.ext (by simpa using hval)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg ht, Finset.sum_eq_zero]
        intro s _; rw [if_neg]; intro heq; exact ht (by rw [← congrArg Fin.val heq]; exact s.isLt)
    have hB : (∑ s : Fin N, if s.succ = t then
          SU3Transfer.normalizedTrace ((U (s.castSucc, xi))⁻¹) -
            SU3Transfer.normalizedTrace (v * (U (s.castSucc, xi))⁻¹) else 0) =
        if ht : 0 < t.val then
          SU3Transfer.normalizedTrace ((U (⟨t.val - 1, by omega⟩, xi))⁻¹) -
            SU3Transfer.normalizedTrace (v * (U (⟨t.val - 1, by omega⟩, xi))⁻¹)
        else 0 := by
      by_cases ht : 0 < t.val
      · rw [dif_pos ht, Finset.sum_eq_single (⟨t.val - 1, by omega⟩ : Fin N)]
        · rw [if_pos (Fin.ext (by simp; omega))]; rfl
        · intro s _ hs; rw [if_neg]; intro heq; apply hs
          have hval := congrArg Fin.val heq; simp at hval; exact Fin.ext (by simp; omega)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg ht, Finset.sum_eq_zero]
        intro s _; rw [if_neg]; intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [hA, hB]
    split_ifs <;> ring
  have hcombine :
      (∑ s : Fin N,
        (((SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.castSucc) +
            SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.succ)) / 2 +
          SU3Transfer.temporal (cylSlice (Function.update U (t, xi) v) s.castSucc)
            (cylSlice (Function.update U (t, xi) v) s.succ) (fun _ => 1)) -
         ((SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.castSucc) +
            SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.succ)) / 2 +
          SU3Transfer.temporal (cylSlice (Function.update U (t, xi) 1) s.castSucc)
            (cylSlice (Function.update U (t, xi) 1) s.succ) (fun _ => 1)))) =
      (∑ s : Fin N,
        ((SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.castSucc) +
          SU3Transfer.spatial (cylSlice (Function.update U (t, xi) v) s.succ)) / 2 -
         (SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.castSucc) +
          SU3Transfer.spatial (cylSlice (Function.update U (t, xi) 1) s.succ)) / 2)) +
      (∑ s : Fin N,
        (SU3Transfer.temporal (cylSlice (Function.update U (t, xi) v) s.castSucc)
          (cylSlice (Function.update U (t, xi) v) s.succ) (fun _ => 1) -
         SU3Transfer.temporal (cylSlice (Function.update U (t, xi) 1) s.castSucc)
          (cylSlice (Function.update U (t, xi) 1) s.succ) (fun _ => 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hcombine, hsp_sum, htp_sum, spatial_update_eq hL, cylFieldProjection_eq_sum, cylFieldProjection_eq_sum]
  simp only [one_mul]; ring

/-- Single-link heat-bath conditional probability measure on `CylConfig L N` at link `e`. -/
def cylHeatBath {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N) (e : CylEdge L N) : Measure G3 :=
  su3Haar.tilted (fun v => -cylEnergy L N β (Function.update U e v))

lemma cylHeatBath_eq_tilt {L : ℕ+} (hL : 1 < L.val) {N : ℕ} (β : ℝ)
    (U : CylConfig L N) (e : CylEdge L N) :
    cylHeatBath β U e = su3Haar.tilted (fun v => β * cylFieldProjection U e v) := by
  let C := Real.exp (-cylEnergy L N β (Function.update U e 1) - β * cylFieldProjection U e 1)
  let w := fun v : G3 => Real.exp (β * cylFieldProjection U e v)
  have hw : (fun v => Real.exp (-cylEnergy L N β (Function.update U e v))) = fun v => C * w v := by
    funext v
    dsimp [C, w]
    rw [← Real.exp_add]
    congr 1
    linarith [cylEnergy_update_diff hL β U e v]
  unfold cylHeatBath Measure.tilted
  rw [hw, integral_const_mul]
  congr 1
  funext v
  apply congrArg ENNReal.ofReal
  change Real.exp (-cylEnergy L N β (Function.update U e v)) / (C * ∫ a, w a ∂su3Haar) =
    w v / ∫ a, w a ∂su3Haar
  rw [show Real.exp (-cylEnergy L N β (Function.update U e v)) = C * w v from congrFun hw v]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem cylHeatBath_probability {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N) (e : CylEdge L N) :
    IsProbabilityMeasure (cylHeatBath β U e) := by
  unfold cylHeatBath
  have hc : Continuous (fun v : G3 => Real.exp (-cylEnergy L N β (Function.update U e v))) :=
    Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
  exact isProbabilityMeasure_tilted (cyl_cont_int hc)

/-- Exact Degree-14 neighbor incidence weight `cylNeighborWeight L N e a`:
- Same slice `a.1 = e.1`: `wSp N e.1 * (# of spatial face slots where a.2 appears around e.2)` (row sum `≤ 12`).
- Adjacent temporal slice `a.1 = e.1 ± 1` with `a.2 = e.2`: `1` (row sum `≤ 2`).
- Total row sum `≤ 14` on EVERY link `e : CylEdge L N`! -/
def cylNeighborWeight (L : ℕ+) (N : ℕ) (e a : CylEdge L N) : ℝ :=
  (if a.1 = e.1 then
    wSp N e.1 * ∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0
   else 0) +
  (if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) +
  (if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0)

lemma cylNeighborWeight_nonneg (L : ℕ+) (N : ℕ) (e a : CylEdge L N) :
    0 ≤ cylNeighborWeight L N e a := by
  unfold cylNeighborWeight
  have h1 : 0 ≤ if a.1 = e.1 then
      wSp N e.1 * ∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0
      else 0 := by
    split_ifs
    · exact mul_nonneg (wSp_nonneg N e.1)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · exact le_rfl
  have h2 : 0 ≤ if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0 := by
    split_ifs <;> norm_num
  have h3 : 0 ≤ if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0 := by
    split_ifs <;> norm_num
  linarith

lemma cylNeighborWeight_step_time {L : ℕ+} {N : ℕ} {e a : CylEdge L N}
    (hpos : 0 < cylNeighborWeight L N e a) :
    Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ)) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hz : cylNeighborWeight L N e a = 0 := by
    unfold cylNeighborWeight
    have h1 : a.1 ≠ e.1 := fun h => by rw [h] at hgt; simp at hgt
    have h2 : ∀ (ht : e.1.val < N), a ≠ (⟨e.1.val + 1, by omega⟩, e.2) := fun ht heq => by
      have : a.1.val = e.1.val + 1 := congrArg (fun p => p.1.val) heq
      omega
    have h3 : ∀ (ht : 0 < e.1.val), a ≠ (⟨e.1.val - 1, by omega⟩, e.2) := fun ht heq => by
      have : a.1.val = e.1.val - 1 := congrArg (fun p => p.1.val) heq
      omega
    have hT1 : (if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) = 0 := by
      split_ifs with hlt heq
      · exact absurd heq (h2 hlt)
      · rfl
      · rfl
    have hT2 : (if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) = 0 := by
      split_ifs with hgt0 heq
      · exact absurd heq (h3 hgt0)
      · rfl
      · rfl
    rw [if_neg h1, hT1, hT2]; norm_num
  linarith

/-- **EXACT DEGREE-14 COORDINATION BOUND (`∀ L ≥ 1, ∀ N ≥ 0, ∀ e : CylEdge L N`):**
Every interior spatial link has coordination `12 + 2 = 14`; every end-slice link (`t = 0, N`)
has coordination `6 + 1 = 7 ≤ 14`! -/
theorem cylNeighborWeight_row_le_fourteen (L : ℕ+) (N : ℕ) (e : CylEdge L N) :
    (∑ a : CylEdge L N, cylNeighborWeight L N e a) ≤ 14 := by
  unfold cylNeighborWeight
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS : (∑ a : CylEdge L N,
      if a.1 = e.1 then
        wSp N e.1 * ∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0
      else 0) = wSp N e.1 * 12 := by
    rw [Fintype.sum_prod_type]
    have hinner (t : Fin (N + 1)) :
        (∑ xi : SU3Transfer.Space L × Fin 3,
          if t = e.1 then
            wSp N e.1 * ∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = xi then (1 : ℝ) else 0
          else 0) =
        if t = e.1 then wSp N e.1 * 12 else 0 := by
      by_cases ht : t = e.1
      · simp_rw [if_pos ht]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        have hq (q : Fin 2 × Bool) :
            (∑ xi : SU3Transfer.Space L × Fin 3,
              ∑ m : Fin 3, if spFaceNeighbor e.2 q m = xi then (1 : ℝ) else 0) = 3 := by
          rw [Finset.sum_comm]
          have hm (m : Fin 3) :
              (∑ xi : SU3Transfer.Space L × Fin 3, if spFaceNeighbor e.2 q m = xi then (1 : ℝ) else 0) = 1 := by
            simp
          simp_rw [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
        simp_rw [hq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool]; norm_num
      · simp [ht]
    simp_rw [hinner]; simp
  have hT1 : (∑ a : CylEdge L N,
      if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) ≤ 1 := by
    by_cases ht : e.1.val < N
    · simp only [dif_pos ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
    · simp [dif_neg ht]
  have hT2 : (∑ a : CylEdge L N,
      if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) ≤ 1 := by
    by_cases ht : 0 < e.1.val
    · simp only [dif_pos ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
    · simp only [dif_neg ht, Finset.sum_const_zero, zero_le_one]
  rw [hS]
  have hw := wSp_le_one N e.1
  linarith

/-- Degree-14 Dobrushin influence matrix entry on `CylEdge L N`. -/
def cylInfluence (L : ℕ+) (N : ℕ) (β : ℝ) (e a : CylEdge L N) : ℝ :=
  (β / (2 * Real.sqrt 6)) * Real.sqrt (su3SharpFactor β) * cylNeighborWeight L N e a

lemma cylInfluence_nonneg {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (e a : CylEdge L N) :
    0 ≤ cylInfluence L N β e a := by
  unfold cylInfluence
  have := cylNeighborWeight_nonneg L N e a
  positivity

lemma cylInfluence_row_le {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (e : CylEdge L N) :
    (∑ a : CylEdge L N, cylInfluence L N β e a) ≤ su3RowTemporal β := by
  unfold cylInfluence
  rw [← Finset.mul_sum, su3RowTemporal_eq β]
  have hfac_nn : 0 ≤ (β / (2 * Real.sqrt 6)) * Real.sqrt (su3SharpFactor β) := by positivity
  calc (β / (2 * Real.sqrt 6)) * Real.sqrt (su3SharpFactor β) * ∑ a, cylNeighborWeight L N e a
      ≤ (β / (2 * Real.sqrt 6)) * Real.sqrt (su3SharpFactor β) * 14 :=
          mul_le_mul_of_nonneg_left (cylNeighborWeight_row_le_fourteen L N e) hfac_nn
    _ = 14 * (β / (2 * Real.sqrt 6)) * Real.sqrt (su3SharpFactor β) := by ring

-- Self-contained `L²` Minkowski & `cHigh_cLow_ratio_le` helpers (mirroring `SU3SharpClusteringGap`)
private lemma frob_norm_sq_eq (X : M3) : ‖X‖ ^ 2 = (star X * X).trace.re := by
  have h1 : ‖X‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖X i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma su3Mat_frob_norm (g : G3) : ‖su3Mat g‖ = Real.sqrt 3 := by
  have hsq : ‖su3Mat g‖ ^ 2 = 3 := by
    rw [frob_norm_sq_eq]
    have hu : star (su3Mat g) * su3Mat g = 1 := Matrix.mem_unitaryGroup_iff'.mp g.val.prop
    rw [hu, Matrix.trace_one, Fintype.card_fin]; norm_num
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at this

private lemma cylStapleMatrix_norm_le {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) :
    ‖cylStapleMatrix U e‖ ≤ 6 * Real.sqrt 3 := by
  rcases e with ⟨t, xi⟩
  unfold cylStapleMatrix
  have hsp : ‖((wSp N t : ℂ) • ∑ q : Fin 2 × Bool, su3Mat (spStaple (cylSlice U t) xi q))‖ ≤
      wSp N t * (4 * Real.sqrt 3) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wSp_nonneg N t)]
    refine mul_le_mul_of_nonneg_left ?_ (wSp_nonneg N t)
    calc ‖∑ q : Fin 2 × Bool, su3Mat (spStaple (cylSlice U t) xi q)‖
        ≤ ∑ q : Fin 2 × Bool, ‖su3Mat (spStaple (cylSlice U t) xi q)‖ := norm_sum_le _ _
      _ = ∑ _q : Fin 2 × Bool, Real.sqrt 3 := Finset.sum_congr rfl fun q _ => su3Mat_frob_norm _
      _ = 4 * Real.sqrt 3 := by
            simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have ht1 : ‖if ht : t.val < N then su3Mat (U (⟨t.val + 1, by omega⟩, xi))⁻¹ else (0 : M3)‖ ≤ Real.sqrt 3 := by
    split_ifs
    · rw [su3Mat_frob_norm]
    · simp [Real.sqrt_nonneg]
  have ht2 : ‖if ht : 0 < t.val then su3Mat (U (⟨t.val - 1, by omega⟩, xi))⁻¹ else (0 : M3)‖ ≤ Real.sqrt 3 := by
    split_ifs
    · rw [su3Mat_frob_norm]
    · simp [Real.sqrt_nonneg]
  have h1 := norm_add_le
    (((wSp N t : ℂ) • ∑ q : Fin 2 × Bool, su3Mat (spStaple (cylSlice U t) xi q)) +
      (if ht : t.val < N then su3Mat (U (⟨t.val + 1, by omega⟩, xi))⁻¹ else 0))
    (if ht : 0 < t.val then su3Mat (U (⟨t.val - 1, by omega⟩, xi))⁻¹ else 0)
  have h2 := norm_add_le
    ((wSp N t : ℂ) • ∑ q : Fin 2 × Bool, su3Mat (spStaple (cylSlice U t) xi q))
    (if ht : t.val < N then su3Mat (U (⟨t.val + 1, by omega⟩, xi))⁻¹ else 0)
  have hw := wSp_le_one N t
  nlinarith [Real.sqrt_nonneg 3]

private lemma cylFieldProjection_bounds {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) (v : G3) :
    -(3 : ℝ) ≤ cylFieldProjection U e v ∧ cylFieldProjection U e v ≤ 6 := by
  rw [cylFieldProjection_eq_sum]
  have hsp_lo : -(2 : ℝ) ≤ wSp N e.1 *
      ∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q) := by
    have hsum_lo : -(2 : ℝ) ≤ ∑ q : Fin 2 × Bool,
        SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q) := by
      calc -(2 : ℝ) = ∑ _q : Fin 2 × Bool, (-(1 / 2 : ℝ)) := by
              simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; norm_num
        _ ≤ _ := Finset.sum_le_sum fun q _ => su3_normalizedTrace_ge_neg_half _
    nlinarith [wSp_nonneg N e.1, wSp_le_one N e.1]
  have hsp_hi : wSp N e.1 *
      ∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q) ≤ 4 := by
    have hsum_hi : ∑ q : Fin 2 × Bool,
        SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q) ≤ 4 := by
      calc _ ≤ ∑ _q : Fin 2 × Bool, (1 : ℝ) :=
              Finset.sum_le_sum fun q _ => (SU3Transfer.normalizedTrace_abs_le_one _).trans_eq rfl |> fun h => (abs_le.mp h).2
        _ = 4 := by simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [wSp_nonneg N e.1, wSp_le_one N e.1]
  have ht1_lo : -(1 / 2 : ℝ) ≤
      if ht : e.1.val < N then SU3Transfer.normalizedTrace (v * (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹) else 0 := by
    split_ifs
    · exact su3_normalizedTrace_ge_neg_half _
    · norm_num
  have ht1_hi :
      (if ht : e.1.val < N then SU3Transfer.normalizedTrace (v * (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹) else 0) ≤ 1 := by
    split_ifs
    · exact (abs_le.mp (SU3Transfer.normalizedTrace_abs_le_one _)).2
    · norm_num
  have ht2_lo : -(1 / 2 : ℝ) ≤
      if ht : 0 < e.1.val then SU3Transfer.normalizedTrace (v * (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹) else 0 := by
    split_ifs
    · exact su3_normalizedTrace_ge_neg_half _
    · norm_num
  have ht2_hi :
      (if ht : 0 < e.1.val then SU3Transfer.normalizedTrace (v * (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹) else 0) ≤ 1 := by
    split_ifs
    · exact (abs_le.mp (SU3Transfer.normalizedTrace_abs_le_one _)).2
    · norm_num
  exact ⟨by linarith, by linarith⟩

private lemma cHigh_cLow_ratio_le_local {β s : ℝ} (hβ : 0 < β) (hs0 : 0 ≤ s) (hs : s ≤ 2 * β ^ 2) :
    (1 + β / 2 + 3 * cHigh β * s) / (1 + cLow β * s) ≤ su3SharpFactor β := by
  have hcH_half : 1 / 2 < cHigh β := by
    unfold cHigh
    rw [lt_div_iff₀ (by positivity)]
    have h6 : 0 < 6 * β := by positivity
    have h3 := Real.sum_le_exp_of_nonneg h6.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h3
    have hpos : 0 < (6 * β) ^ 3 / 6 := by positivity
    have h4 := Real.sum_le_exp_of_nonneg h6.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h4
    nlinarith
  have hcL_pos : 0 < cLow β := by
    unfold cLow
    apply div_pos _ (by positivity)
    have h := Real.add_one_lt_exp (show (-3 * β : ℝ) ≠ 0 by linarith)
    linarith
  have hcL_half : cLow β < 1 / 2 := by
    unfold cLow
    rw [div_lt_iff₀ (by positivity)]
    have hexp_lt : Real.exp (-3 * β) < 1 - 3 * β + (3 * β) ^ 2 / 2 := by
      let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
      have hderiv (t : ℝ) : HasDerivAt g (-1 + t + Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + t) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)
          exact this.congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
          have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          simpa only [Function.comp_def, mul_neg_one] using this
        have h3 : HasDerivAt (fun x : ℝ => (1 - x + x ^ 2 / 2) - Real.exp (-x))
            ((-1 + t) - (-Real.exp (-t))) t := h1.sub h2
        exact h3.congr_deriv (by ring)
      have hpos_d (t : ℝ) (ht : 0 < t) : 0 < -1 + t + Real.exp (-t) := by
        have := Real.add_one_lt_exp (show (-t : ℝ) ≠ 0 by linarith)
        linarith
      have hmono : StrictMonoOn g (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t ht => by
            have ht0 : 0 < t := by simpa [interior_Ici] using ht
            rw [(hderiv t).deriv]; exact hpos_d t ht0)
      have hlt := hmono Set.self_mem_Ici (by show (0 : ℝ) ≤ 3 * β; positivity) (by positivity)
      dsimp [g] at hlt; simp at hlt
      have hneg : -(3 * β) = -3 * β := by ring
      rw [hneg] at hlt; linarith
    nlinarith
  have hslope : (1 + β / 2) * cLow β < 3 * cHigh β := by
    by_cases h4 : β ≤ 4
    · nlinarith
    · push Not at h4
      have he1 : Real.exp (-3 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hcL_inv : cLow β < 1 / (3 * β) := by
        unfold cLow; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h1 : (1 + β / 2) * cLow β < (1 + β / 2) * (1 / (3 * β)) :=
        mul_lt_mul_of_pos_left hcL_inv (by linarith)
      have h2 : (1 + β / 2) * (1 / (3 * β)) < 1 / 4 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  have hden_s : 0 < 1 + cLow β * s := by nlinarith
  have hden_2 : 0 < 1 + cLow β * (2 * β ^ 2) := by nlinarith [sq_pos_of_pos hβ]
  have hfrac_le : (1 + β / 2 + 3 * cHigh β * s) / (1 + cLow β * s) ≤
      (1 + β / 2 + 3 * cHigh β * (2 * β ^ 2)) / (1 + cLow β * (2 * β ^ 2)) := by
    rw [div_le_div_iff₀ hden_s hden_2]; nlinarith
  have hident : (1 + β / 2 + 3 * cHigh β * (2 * β ^ 2)) / (1 + cLow β * (2 * β ^ 2)) =
      su3SharpFactor β := by
    unfold cHigh cLow su3SharpFactor
    have hb2 : β ^ 2 ≠ 0 := (sq_pos_of_pos hβ).ne'
    have hden_ne : 14 + 12 * β + 4 * Real.exp (-3 * β) ≠ 0 := by
      have := Real.exp_pos (-3 * β); linarith
    have hnum_eq : 1 + β / 2 + 3 * ((Real.exp (6 * β) - 1 - 6 * β) / (36 * β ^ 2)) * (2 * β ^ 2) =
        (5 - 3 * β + Real.exp (6 * β)) / 6 := by field_simp [hb2]; ring
    have hden_eq : 1 + ((Real.exp (-3 * β) - 1 + 3 * β) / (9 * β ^ 2)) * (2 * β ^ 2) =
        (14 + 12 * β + 4 * Real.exp (-3 * β)) / 18 := by field_simp [hb2]; ring
    rw [hnum_eq, hden_eq]; field_simp [hden_ne]; ring
  rwa [hident] at hfrac_le

private lemma sqrt_integral_add_sq_le_local (ν : Measure G3) [IsProbabilityMeasure ν]
    {g h : G3 → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Real.sqrt (∫ x, (g x + h x) ^ 2 ∂ν) ≤
      Real.sqrt (∫ x, g x ^ 2 ∂ν) + Real.sqrt (∫ x, h x ^ 2 ∂ν) := by
  have hcs : ∫ x, g x * h x ∂ν ≤ Real.sqrt (∫ x, g x ^ 2 ∂ν) * Real.sqrt (∫ x, h x ^ 2 ∂ν) := by
    have hA : 0 ≤ ∫ x, g x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hC : 0 ≤ ∫ x, h x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    by_cases hA0 : ∫ x, g x ^ 2 ∂ν = 0
    · have hq (t : ℝ) : 0 ≤ (∫ x, g x ^ 2 ∂ν) * t ^ 2 + 2 * (∫ x, g x * h x ∂ν) * t + ∫ x, h x ^ 2 ∂ν := by
        have h1 : 0 ≤ ∫ x, (t * g x + h x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
        have heq : (∫ x, (t * g x + h x) ^ 2 ∂ν) =
            (∫ x, g x ^ 2 ∂ν) * t ^ 2 + 2 * (∫ x, g x * h x ∂ν) * t + ∫ x, h x ^ 2 ∂ν := by
          have hx (x : G3) : (t * g x + h x) ^ 2 = (t ^ 2 * g x ^ 2 + (2 * t) * (g x * h x)) + h x ^ 2 := by ring
          simp_rw [hx]
          have i1 : Integrable (fun x => t ^ 2 * g x ^ 2) ν := cyl_cont_int (continuous_const.mul (hg.pow 2))
          have i2 : Integrable (fun x => (2 * t) * (g x * h x)) ν := cyl_cont_int (continuous_const.mul (hg.mul hh))
          have i12 : Integrable (fun x => t ^ 2 * g x ^ 2 + (2 * t) * (g x * h x)) ν := i1.add i2
          have i3 : Integrable (fun x => h x ^ 2) ν := cyl_cont_int (hh.pow 2)
          rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]; ring
        linarith
      rw [hA0] at hq ⊢; simp only [zero_mul, zero_add, Real.sqrt_zero] at hq ⊢
      by_contra hpos; push Not at hpos
      have hbad := hq (-(∫ x, h x ^ 2 ∂ν + 1) / (2 * ∫ x, g x * h x ∂ν))
      have hne : 2 * ∫ x, g x * h x ∂ν ≠ 0 := by linarith
      have hsimp : 2 * (∫ x, g x * h x ∂ν) * (-(∫ x, h x ^ 2 ∂ν + 1) / (2 * ∫ x, g x * h x ∂ν)) =
          -(∫ x, h x ^ 2 ∂ν + 1) := mul_div_cancel₀ _ hne
      linarith
    · have hApos : 0 < ∫ x, g x ^ 2 ∂ν := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq : 0 ≤ (∫ x, g x ^ 2 ∂ν) * (-(∫ x, g x * h x ∂ν) / ∫ x, g x ^ 2 ∂ν) ^ 2 +
          2 * (∫ x, g x * h x ∂ν) * (-(∫ x, g x * h x ∂ν) / ∫ x, g x ^ 2 ∂ν) + ∫ x, h x ^ 2 ∂ν := by
        let t := -(∫ x, g x * h x ∂ν) / ∫ x, g x ^ 2 ∂ν
        have h1 : 0 ≤ ∫ x, (t * g x + h x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
        have hx (x : G3) : (t * g x + h x) ^ 2 = (t ^ 2 * g x ^ 2 + (2 * t) * (g x * h x)) + h x ^ 2 := by ring
        simp_rw [hx] at h1
        have i1 : Integrable (fun x => t ^ 2 * g x ^ 2) ν := cyl_cont_int (continuous_const.mul (hg.pow 2))
        have i2 : Integrable (fun x => (2 * t) * (g x * h x)) ν := cyl_cont_int (continuous_const.mul (hg.mul hh))
        have i12 : Integrable (fun x => t ^ 2 * g x ^ 2 + (2 * t) * (g x * h x)) ν := i1.add i2
        have i3 : Integrable (fun x => h x ^ 2) ν := cyl_cont_int (hh.pow 2)
        rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul] at h1
        linarith
      have hdisc : (∫ x, g x * h x ∂ν) ^ 2 ≤ (∫ x, g x ^ 2 ∂ν) * (∫ x, h x ^ 2 ∂ν) := by
        have hmul := mul_nonneg hApos.le hq
        have hsimp : (∫ x, g x ^ 2 ∂ν) *
            ((∫ x, g x ^ 2 ∂ν) * (-(∫ x, g x * h x ∂ν) / ∫ x, g x ^ 2 ∂ν) ^ 2 +
              2 * (∫ x, g x * h x ∂ν) * (-(∫ x, g x * h x ∂ν) / ∫ x, g x ^ 2 ∂ν) + ∫ x, h x ^ 2 ∂ν) =
            (∫ x, g x ^ 2 ∂ν) * (∫ x, h x ^ 2 ∂ν) - (∫ x, g x * h x ∂ν) ^ 2 := by
          field_simp [hApos.ne']; ring
        linarith
      have hsq := Real.sqrt_le_sqrt hdisc
      rw [Real.sqrt_mul hA] at hsq
      exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hsq)
  have hA : 0 ≤ ∫ x, g x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ ∫ x, h x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hsum : ∫ x, (g x + h x) ^ 2 ∂ν =
      (∫ x, g x ^ 2 ∂ν) + 2 * (∫ x, g x * h x ∂ν) + (∫ x, h x ^ 2 ∂ν) := by
    have hx (x : G3) : (g x + h x) ^ 2 = (g x ^ 2 + 2 * (g x * h x)) + h x ^ 2 := by ring
    simp_rw [hx]
    have i1 : Integrable (fun x => g x ^ 2) ν := cyl_cont_int (hg.pow 2)
    have i2 : Integrable (fun x => 2 * (g x * h x)) ν := cyl_cont_int (continuous_const.mul (hg.mul hh))
    have i12 : Integrable (fun x => g x ^ 2 + 2 * (g x * h x)) ν := i1.add i2
    have i3 : Integrable (fun x => h x ^ 2) ν := cyl_cont_int (hh.pow 2)
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hsum, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC]; linarith

private lemma sqrt_integral_sum_sq_le_local {ι : Type*} (s : Finset ι)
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
    exact (sqrt_integral_add_sq_le_local ν hfi hfs).trans
      (add_le_add le_rfl (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma integral_tilted_eq_local {f h : G3 → ℝ} (hh : Continuous h) :
    ∫ x, f x ∂(su3Haar.tilted h) =
      (∫ x, Real.exp (h x) * f x ∂su3Haar) / (∫ x, Real.exp (h x) ∂su3Haar) :=
  integral_tilted_eq_gen hh

/-- **EXACT DEGREE-14 SINGLE-FLIP HEAT-BATH TV CONTRACTION ON THE OPEN TEMPORAL-GAUGE CYLINDER:**
Flipping ANY link `a` on `CylConfig L N` perturbs the single-link heat-bath expectation at `e`
by at most `D * cylInfluence L N β e a` (with row sum `≤ su3RowTemporal β = (7/9) * su3RowSharp β`)! -/
theorem su3_cyl_heatBath_single_flip_diff {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (e a : CylEdge L N) (U : CylConfig L N) (g' : G3)
    {F : G3 → ℝ} (cF : Continuous F) {D : ℝ} (hD : 0 ≤ D)
    (hosc : ∀ u v : G3, |F u - F v| ≤ D) :
    |(∫ v, F v ∂cylHeatBath β U e) - (∫ v, F v ∂cylHeatBath β (Function.update U a g') e)| ≤
      D * cylInfluence L N β e a := by
  by_cases hβ0 : β = 0
  · subst hβ0
    have h0U : cylHeatBath 0 U e = su3Haar := by rw [cylHeatBath_eq_tilt hL]; simp [Measure.tilted]
    have h0V : cylHeatBath 0 (Function.update U a g') e = su3Haar := by
      rw [cylHeatBath_eq_tilt hL]; simp [Measure.tilted]
    rw [h0U, h0V, sub_self, abs_zero]
    exact mul_nonneg hD (cylInfluence_nonneg le_rfl e a)
  have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
  by_cases hae : a = e
  · subst hae
    have hsame : cylHeatBath β (Function.update U a g') a = cylHeatBath β U a := by
      unfold cylHeatBath; simp only [Function.update_idem]
    rw [hsame, sub_self, abs_zero]
    exact mul_nonneg hD (cylInfluence_nonneg hβ a a)
  let V := Function.update U a g'
  let hU : G3 → ℝ := fun v => β * cylFieldProjection U e v
  let hV : G3 → ℝ := fun v => β * cylFieldProjection V e v
  let Δ : G3 → ℝ := fun v => hV v - hU v
  let μU : Measure G3 := cylHeatBath β U e
  let μV : Measure G3 := cylHeatBath β V e
  haveI : IsProbabilityMeasure μU := cylHeatBath_probability β U e
  haveI : IsProbabilityMeasure μV := cylHeatBath_probability β V e
  have hμU_eq : μU = su3Haar.tilted hU := cylHeatBath_eq_tilt hL β U e
  have hμV_eq : μV = su3Haar.tilted hV := cylHeatBath_eq_tilt hL β V e
  have hU_cont : Continuous hU := continuous_const.mul ((Complex.continuous_re.comp
    ((su3Mat_continuous.mul continuous_const).matrix_trace)).div_const _)
  have hV_cont : Continuous hV := continuous_const.mul ((Complex.continuous_re.comp
    ((su3Mat_continuous.mul continuous_const).matrix_trace)).div_const _)
  have hΔ_cont : Continuous Δ := hV_cont.sub hU_cont
  have hU_ge (v : G3) : -(3 * β) ≤ hU v := by
    have := (cylFieldProjection_bounds U e v).1; dsimp [hU]; nlinarith
  have hU_le (v : G3) : hU v ≤ 6 * β := by
    have := (cylFieldProjection_bounds U e v).2; dsimp [hU]; nlinarith
  have hV_ge (v : G3) : -(3 * β) ≤ hV v := by
    have := (cylFieldProjection_bounds V e v).1; dsimp [hV]; nlinarith
  have hV_le (v : G3) : hV v ≤ 6 * β := by
    have := (cylFieldProjection_bounds V e v).2; dsimp [hV]; nlinarith
  have hΔ_bdd (v : G3) : |Δ v| ≤ 12 * β := by
    rw [abs_le]; constructor <;> dsimp [Δ] <;> linarith [hU_ge v, hU_le v, hV_ge v, hV_le v]
  let σ : ℝ := cylNeighborWeight L N e a * (β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)
  have hσ_nn : 0 ≤ σ := mul_nonneg (mul_nonneg (cylNeighborWeight_nonneg L N e a) (by positivity))
    (Real.sqrt_nonneg _)
  have hTV : (1 / 2 : ℝ) * ∫ x, |Real.exp (Δ x) / (∫ y, Real.exp (Δ y) ∂μU) - 1| ∂μU ≤
      (1 / 2 : ℝ) * σ := by
    refine WilsonPolymer.gibbs_tilt_tv_le_half_sup_sqrt_var (μ := μU) (V := Δ)
      (M := 12 * β) (σ := σ) (by positivity) hσ_nn hΔ_cont.measurable hΔ_bdd ?_
    intro t ht
    dsimp only
    set Zt : ℝ := ∫ y, Real.exp (t * Δ y) ∂μU
    set mt : ℝ := (∫ y, Δ y * Real.exp (t * Δ y) ∂μU) / Zt
    have hZt_pos : 0 < Zt := integral_exp_pos_gen (continuous_const.mul hΔ_cont)
    -- Step A: `Var ≤ E[Δ²]`
    have hvar_le : ∫ x, (Δ x - mt) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU ≤
        ∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU := by
      have hp1 : Continuous (fun x => Real.exp (t * Δ x) / Zt) :=
        (Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).div_const Zt
      have h1 : ∫ x, Real.exp (t * Δ x) / Zt ∂μU = 1 := by rw [integral_div, div_self hZt_pos.ne']
      have hmean : ∫ x, Δ x * (Real.exp (t * Δ x) / Zt) ∂μU = mt := by
        simp_rw [← mul_div_assoc, integral_div]; rfl
      have hexp (x : G3) : (Δ x - mt) ^ 2 * (Real.exp (t * Δ x) / Zt) =
          ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) - (2 * mt) * (Δ x * (Real.exp (t * Δ x) / Zt))) +
            mt ^ 2 * (Real.exp (t * Δ x) / Zt) := by ring
      simp_rw [hexp]
      have i1 : Integrable (fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt)) μU :=
        cyl_cont_int ((hΔ_cont.pow 2).mul hp1)
      have i2 : Integrable (fun x => (2 * mt) * (Δ x * (Real.exp (t * Δ x) / Zt))) μU :=
        cyl_cont_int (continuous_const.mul (hΔ_cont.mul hp1))
      have i12 : Integrable (fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) -
          (2 * mt) * (Δ x * (Real.exp (t * Δ x) / Zt))) μU := i1.sub i2
      have i3 : Integrable (fun x => mt ^ 2 * (Real.exp (t * Δ x) / Zt)) μU :=
        cyl_cont_int (continuous_const.mul hp1)
      rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, hmean, h1]
      nlinarith [sq_nonneg mt]
    -- Step B: Rewrite tilted measure as `νt = su3Haar.tilted ht_fn`
    let ht_fn : G3 → ℝ := fun x => hU x + t * Δ x
    have hht_cont : Continuous ht_fn := hU_cont.add (continuous_const.mul hΔ_cont)
    let νt : Measure G3 := su3Haar.tilted ht_fn
    have hht_Zpos : 0 < ∫ y, Real.exp (ht_fn y) ∂su3Haar := integral_exp_pos_gen hht_cont
    haveI : IsProbabilityMeasure νt :=
      isProbabilityMeasure_tilted (cyl_cont_int (Real.continuous_exp.comp hht_cont))
    have hE_eq : ∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU = ∫ x, (Δ x) ^ 2 ∂νt := by
      have hZU_pos : 0 < ∫ y, Real.exp (hU y) ∂su3Haar := integral_exp_pos_gen hU_cont
      have hZt_haar : Zt = (∫ y, Real.exp (ht_fn y) ∂su3Haar) / (∫ y, Real.exp (hU y) ∂su3Haar) := by
        dsimp [Zt]; rw [hμU_eq, integral_tilted_eq_local hU_cont]
        congr 1; refine integral_congr_ae (.of_forall fun y => (Real.exp_add _ _).symm)
      rw [hμU_eq, integral_tilted_eq_local hU_cont]
      have hsimp : (∫ x, Real.exp (hU x) * ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt)) ∂su3Haar) =
          (∫ x, Real.exp (ht_fn x) * (Δ x) ^ 2 ∂su3Haar) / Zt := by
        rw [← integral_div]
        refine integral_congr_ae (.of_forall fun x => ?_)
        have he : Real.exp (hU x) * Real.exp (t * Δ x) = Real.exp (ht_fn x) := (Real.exp_add _ _).symm
        calc Real.exp (hU x) * ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt))
            = (Real.exp (hU x) * Real.exp (t * Δ x)) * (Δ x) ^ 2 / Zt := by ring
          _ = Real.exp (ht_fn x) * (Δ x) ^ 2 / Zt := by rw [he]
      rw [hsimp, hZt_haar, integral_tilted_eq_local hht_cont]
      field_simp [hht_Zpos.ne', hZU_pos.ne']
    -- Step C: Bounds on `ht_fn` and its Haar variance `s`
    let Mt : M3 := (((1 - t : ℝ) : ℂ) • cylStapleMatrix U e) + ((t : ℝ) : ℂ) • cylStapleMatrix V e
    have hht_mat (v : G3) : ht_fn v = (β / 3) * (su3Mat v * Mt).trace.re := by
      have h1 : ht_fn v = (1 - t) * hU v + t * hV v := by dsimp [ht_fn, Δ]; ring
      rw [h1]
      simp only [hU, hV, Mt, cylFieldProjection, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hht_le (v : G3) : ht_fn v ≤ 6 * β := by
      have h1 : ht_fn v = (1 - t) * hU v + t * hV v := by dsimp [ht_fn, Δ]; ring
      rw [h1]; nlinarith [ht.1, ht.2, hU_le v, hV_le v]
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
      dsimp [Mt]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      apply (norm_add_le _ _).trans
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      nlinarith [cylStapleMatrix_norm_le U e, cylStapleMatrix_norm_le V e, ht.1, ht.2]
    have hs_le : s ≤ 2 * β ^ 2 := by
      rw [hs_eq]
      have hsq : ‖Mt‖ ^ 2 ≤ (6 * Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMt_norm 2
      have h3 : (6 * Real.sqrt 3) ^ 2 = 108 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h3] at hsq
      nlinarith [sq_nonneg β]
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
              rw [integral_add (cyl_cont_int h12) (cyl_cont_int h3),
                integral_add (integrable_const 1) (cyl_cont_int hht_cont),
                integral_const_mul, integral_const, probReal_univ, one_smul]
        _ ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar :=
              integral_mono (cyl_cont_int (h12.add h3)) (cyl_cont_int (Real.continuous_exp.comp hht_cont)) hlow_pt
    have hden_pos : 0 < 1 + cLow β * s := by
      have hcL_pos : 0 < cLow β := by
        unfold cLow
        apply div_pos _ (by positivity)
        have := Real.add_one_lt_exp (show (-3 * β : ℝ) ≠ 0 by linarith)
        linarith
      nlinarith
    -- Helper: single-pair difference `(β/3) Re Tr(v (W₂ - W₁))` has `L²(νt)` norm `≤ (β / √6) * √(su3SharpFactor β)`!
    have hpair_L2 (W₁ W₂ : G3) :
        Real.sqrt (∫ v, ((β / 3) * (su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re) ^ 2 ∂νt) ≤
          (β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β) := by
      let f_p : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re
      have hf_cont : Continuous f_p :=
        continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
      suffices hsq_le : ∫ v, (f_p v) ^ 2 ∂νt ≤ (β ^ 2 / 6) * su3SharpFactor β by
        have h1 := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg β), Real.sqrt_sq hβ] at h1
        exact h1
      rw [integral_tilted_eq_local hht_cont]
      let A_p : M3 := su3Mat W₂ - su3Mat W₁
      let E2 : ℝ := ∫ v, (f_p v) ^ 2 ∂su3Haar
      have hE2_eq : E2 = (β ^ 2 / 54) * ‖A_p‖ ^ 2 := by
        have hsq (v : G3) : (f_p v) ^ 2 = (β / 3) ^ 2 * ((su3Mat v * A_p).trace.re) ^ 2 := by
          dsimp [f_p, A_p]; rw [mul_pow]
        dsimp [E2]; simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq]; ring
      have hE2_le : E2 ≤ β ^ 2 / 6 := by
        rw [hE2_eq]
        have hd : ‖A_p‖ ≤ 3 := su3_frobenius_diam_le_three W₂ W₁
        have hdsq : ‖A_p‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg A_p]
        nlinarith [sq_nonneg β]
      have hE2_nn : 0 ≤ E2 := integral_nonneg fun _ => sq_nonneg _
      -- Cubic bound: `∫ f_p² * ht_fn ≤ (β / 2) * E2` using `su3_haar_diff_sq_mul_staple_le`!
      have hcubic_single (W₀ : G3) :
          (∫ v, (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₀).trace.re) ∂su3Haar) ≤
            (β / 12) * E2 := by
        have hpt (v : G3) :
            (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat W₀).trace.re) =
            (β ^ 3 / 27) * (((su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re) ^ 2 *
              (su3Mat v * su3Mat W₀).trace.re) := by dsimp [f_p]; ring
        simp_rw [hpt, integral_const_mul]
        have hst := su3_haar_diff_sq_mul_staple_le W₁ W₂ W₀
        have hmul := mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℝ) ≤ β ^ 3 / 27)
        have hE2_rew : E2 = (β ^ 2 / 9) * ∫ v, ((su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re) ^ 2 ∂su3Haar := by
          have hsq (v : G3) : (f_p v) ^ 2 = (β ^ 2 / 9) * ((su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re) ^ 2 := by
            dsimp [f_p]; ring
          dsimp [E2]; simp_rw [hsq, integral_const_mul]
        rw [hE2_rew]; linarith
      have hcubic_cfg (W : CylConfig L N) :
          (∫ v, (f_p v) ^ 2 * (β * cylFieldProjection W e v) ∂su3Haar) ≤ (β / 2) * E2 := by
        have hdecomp (v : G3) :
            (f_p v) ^ 2 * (β * cylFieldProjection W e v) =
            (∑ q : Fin 2 × Bool, wSp N e.1 *
              ((f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (spStaple (cylSlice W e.1) e.2 q)).trace.re))) +
            (if ht : e.1.val < N then
              (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val + 1, by omega⟩, e.2))⁻¹).trace.re)
             else 0) +
            (if ht : 0 < e.1.val then
              (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val - 1, by omega⟩, e.2))⁻¹).trace.re)
             else 0) := by
          rw [cylFieldProjection_eq_sum]
          have htr (g : G3) : SU3Transfer.normalizedTrace (v * g) = (su3Mat v * su3Mat g).trace.re / 3 := rfl
          have hsp_eq : (f_p v) ^ 2 * (β * (wSp N e.1 * ∑ q : Fin 2 × Bool,
              SU3Transfer.normalizedTrace (v * spStaple (cylSlice W e.1) e.2 q))) =
              ∑ q : Fin 2 × Bool, wSp N e.1 * ((f_p v) ^ 2 * ((β / 3) *
                (su3Mat v * su3Mat (spStaple (cylSlice W e.1) e.2 q)).trace.re)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by rw [htr]; ring
          have hdist : (f_p v) ^ 2 * (β * (wSp N e.1 * ∑ q : Fin 2 × Bool,
              SU3Transfer.normalizedTrace (v * spStaple (cylSlice W e.1) e.2 q) +
              (if ht : e.1.val < N then SU3Transfer.normalizedTrace (v * (W (⟨e.1.val + 1, by omega⟩, e.2))⁻¹) else 0) +
              (if ht : 0 < e.1.val then SU3Transfer.normalizedTrace (v * (W (⟨e.1.val - 1, by omega⟩, e.2))⁻¹) else 0))) =
              (f_p v) ^ 2 * (β * (wSp N e.1 * ∑ q : Fin 2 × Bool,
                SU3Transfer.normalizedTrace (v * spStaple (cylSlice W e.1) e.2 q))) +
              (f_p v) ^ 2 * (β * (if ht : e.1.val < N then SU3Transfer.normalizedTrace (v * (W (⟨e.1.val + 1, by omega⟩, e.2))⁻¹) else 0)) +
              (f_p v) ^ 2 * (β * (if ht : 0 < e.1.val then SU3Transfer.normalizedTrace (v * (W (⟨e.1.val - 1, by omega⟩, e.2))⁻¹) else 0)) := by
            ring
          rw [hdist, hsp_eq]
          congr 1
          · congr 1
            split_ifs
            · rw [htr]; ring
            · ring
          · split_ifs
            · rw [htr]; ring
            · ring
        simp_rw [hdecomp]
        have hc_q (q : Fin 2 × Bool) : Continuous (fun v : G3 =>
            wSp N e.1 * ((f_p v) ^ 2 * ((β / 3) *
              (su3Mat v * su3Mat (spStaple (cylSlice W e.1) e.2 q)).trace.re))) :=
          continuous_const.mul ((hf_cont.pow 2).mul (continuous_const.mul
            (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
        have hc_t1 : Continuous (fun v : G3 =>
            if ht : e.1.val < N then
              (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val + 1, by omega⟩, e.2))⁻¹).trace.re)
            else 0) := by
          split_ifs
          · exact (hf_cont.pow 2).mul (continuous_const.mul
              (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))
          · exact continuous_const
        have hc_t2 : Continuous (fun v : G3 =>
            if ht : 0 < e.1.val then
              (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val - 1, by omega⟩, e.2))⁻¹).trace.re)
            else 0) := by
          split_ifs
          · exact (hf_cont.pow 2).mul (continuous_const.mul
              (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))
          · exact continuous_const
        have isum : Integrable (fun v : G3 => ∑ q : Fin 2 × Bool, wSp N e.1 *
            ((f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (spStaple (cylSlice W e.1) e.2 q)).trace.re))) su3Haar :=
          cyl_cont_int (continuous_finsetSum _ fun q _ => hc_q q)
        have it1 : Integrable (fun v : G3 => if ht : e.1.val < N then
            (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val + 1, by omega⟩, e.2))⁻¹).trace.re)
            else 0) su3Haar := cyl_cont_int hc_t1
        have isum_t1 : Integrable (fun v : G3 =>
            (∑ q : Fin 2 × Bool, wSp N e.1 *
              ((f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (spStaple (cylSlice W e.1) e.2 q)).trace.re))) +
            (if ht : e.1.val < N then
              (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val + 1, by omega⟩, e.2))⁻¹).trace.re)
             else 0)) su3Haar := isum.add it1
        have it2 : Integrable (fun v : G3 => if ht : 0 < e.1.val then
            (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val - 1, by omega⟩, e.2))⁻¹).trace.re)
            else 0) su3Haar := cyl_cont_int hc_t2
        rw [integral_add isum_t1 it2, integral_add isum it1,
          integral_finsetSum _ fun q _ => cyl_cont_int (hc_q q)]
        have hsum_sp : (∑ q : Fin 2 × Bool, ∫ v, wSp N e.1 *
            ((f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (spStaple (cylSlice W e.1) e.2 q)).trace.re)) ∂su3Haar) ≤
            4 * (β / 12) * E2 := by
          calc _ = ∑ q : Fin 2 × Bool, wSp N e.1 * ∫ v,
                (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (spStaple (cylSlice W e.1) e.2 q)).trace.re) ∂su3Haar := by
                refine Finset.sum_congr rfl fun q _ => integral_const_mul _ _
            _ ≤ ∑ _q : Fin 2 × Bool, wSp N e.1 * ((β / 12) * E2) :=
                Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hcubic_single _) (wSp_nonneg N e.1)
            _ = 4 * wSp N e.1 * ((β / 12) * E2) := by
                simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
            _ ≤ 4 * (β / 12) * E2 := by
                have hw := wSp_le_one N e.1
                nlinarith [mul_nonneg (show 0 ≤ β / 12 by positivity) hE2_nn]
        have hsum_t1 : (∫ v, (if ht : e.1.val < N then
            (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val + 1, by omega⟩, e.2))⁻¹).trace.re)
            else 0) ∂su3Haar) ≤ (β / 12) * E2 := by
          split_ifs
          · exact hcubic_single _
          · simp only [integral_zero]; positivity
        have hsum_t2 : (∫ v, (if ht : 0 < e.1.val then
            (f_p v) ^ 2 * ((β / 3) * (su3Mat v * su3Mat (W (⟨e.1.val - 1, by omega⟩, e.2))⁻¹).trace.re)
            else 0) ∂su3Haar) ≤ (β / 12) * E2 := by
          split_ifs
          · exact hcubic_single _
          · simp only [integral_zero]; positivity
        linarith
      have hcubic : (∫ v, (f_p v) ^ 2 * ht_fn v ∂su3Haar) ≤ (β / 2) * E2 := by
        have hpt (v : G3) : (f_p v) ^ 2 * ht_fn v =
            (1 - t) * ((f_p v) ^ 2 * hU v) + t * ((f_p v) ^ 2 * hV v) := by dsimp [ht_fn, Δ]; ring
        simp_rw [hpt]
        have iu : Integrable (fun v => (1 - t) * ((f_p v) ^ 2 * hU v)) su3Haar :=
          cyl_cont_int (continuous_const.mul ((hf_cont.pow 2).mul hU_cont))
        have iv : Integrable (fun v => t * ((f_p v) ^ 2 * hV v)) su3Haar :=
          cyl_cont_int (continuous_const.mul ((hf_cont.pow 2).mul hV_cont))
        rw [integral_add iu iv, integral_const_mul, integral_const_mul]
        nlinarith [ht.1, ht.2, hcubic_cfg U, hcubic_cfg V]
      -- Quartic bound: `∫ f_p² * ht_fn² ≤ 3 * E2 * s`
      have hquart : (∫ v, (f_p v) ^ 2 * (ht_fn v) ^ 2 ∂su3Haar) ≤ 3 * E2 * s := by
        have hpt (v : G3) : (f_p v) ^ 2 * (ht_fn v) ^ 2 =
            (β ^ 4 / 81) * (((su3Mat v * A_p).trace.re) ^ 2 * ((su3Mat v * Mt).trace.re) ^ 2) := by
          rw [hht_mat v]; dsimp [f_p, A_p]; ring
        simp_rw [hpt, integral_const_mul]
        have hq := su3_haar_re_trace_sq_mul_re_trace_sq_le A_p Mt
        have hmul := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ β ^ 4 / 81)
        rw [hE2_eq, hs_eq]; nlinarith
      -- Combine via `exp_le_quad_upper` at `b = 6 * β`!
      have hnum_le : (∫ v, Real.exp (ht_fn v) * (f_p v) ^ 2 ∂su3Haar) ≤
          (1 + β / 2 + 3 * cHigh β * s) * E2 := by
        have hpt (v : G3) : Real.exp (ht_fn v) * (f_p v) ^ 2 ≤
            ((f_p v) ^ 2 + (f_p v) ^ 2 * ht_fn v) + cHigh β * ((f_p v) ^ 2 * (ht_fn v) ^ 2) := by
          have hexp := exp_le_quad_upper (b := 6 * β) (by positivity) (hht_le v)
          have hc : (Real.exp (6 * β) - 1 - 6 * β) / (6 * β) ^ 2 = cHigh β := by
            unfold cHigh; rw [show (6 * β) ^ 2 = 36 * β ^ 2 by ring]
          rw [hc] at hexp
          nlinarith [sq_nonneg (f_p v)]
        have i1 : Integrable (fun v => (f_p v) ^ 2) su3Haar := cyl_cont_int (hf_cont.pow 2)
        have i2 : Integrable (fun v => (f_p v) ^ 2 * ht_fn v) su3Haar := cyl_cont_int ((hf_cont.pow 2).mul hht_cont)
        have i12 : Integrable (fun v => (f_p v) ^ 2 + (f_p v) ^ 2 * ht_fn v) su3Haar := i1.add i2
        have i3 : Integrable (fun v => cHigh β * ((f_p v) ^ 2 * (ht_fn v) ^ 2)) su3Haar :=
          cyl_cont_int (continuous_const.mul ((hf_cont.pow 2).mul (hht_cont.pow 2)))
        have i123 : Integrable (fun v => ((f_p v) ^ 2 + (f_p v) ^ 2 * ht_fn v) +
            cHigh β * ((f_p v) ^ 2 * (ht_fn v) ^ 2)) su3Haar := i12.add i3
        have ilhs : Integrable (fun v => Real.exp (ht_fn v) * (f_p v) ^ 2) su3Haar :=
          cyl_cont_int ((Real.continuous_exp.comp hht_cont).mul (hf_cont.pow 2))
        have hint_le := integral_mono ilhs i123 hpt
        rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul] at hint_le
        have hcH_nn : 0 ≤ cHigh β := by
          unfold cHigh
          apply div_nonneg _ (by positivity)
          have := Real.add_one_le_exp (6 * β); linarith
        nlinarith [hcubic, hquart]
      calc (∫ v, Real.exp (ht_fn v) * (f_p v) ^ 2 ∂su3Haar) / (∫ y, Real.exp (ht_fn y) ∂su3Haar)
          ≤ ((1 + β / 2 + 3 * cHigh β * s) * E2) / (1 + cLow β * s) :=
              div_le_div₀ (by
                have hcH_nn : 0 ≤ cHigh β := by
                  unfold cHigh; apply div_nonneg _ (by positivity); linarith [Real.add_one_le_exp (6 * β)]
                positivity) hnum_le hden_pos hden_ge
        _ = ((1 + β / 2 + 3 * cHigh β * s) / (1 + cLow β * s)) * E2 := by ring
        _ ≤ su3SharpFactor β * E2 :=
              mul_le_mul_of_nonneg_right (cHigh_cLow_ratio_le_local hβpos hs_nn hs_le) hE2_nn
        _ ≤ su3SharpFactor β * (β ^ 2 / 6) :=
              mul_le_mul_of_nonneg_left hE2_le (su3SharpFactor_pos hβ).le
        _ = (β ^ 2 / 6) * su3SharpFactor β := mul_comm _ _
    -- Step D: Decompose `Δ = Δ_sp + Δ_t1 + Δ_t2` and apply Minkowski `L²`!
    let Δsp : Fin 2 × Bool → G3 → ℝ := fun q v =>
      wSp N e.1 * ((β / 3) *
        (su3Mat v * (su3Mat (spStaple (cylSlice V e.1) e.2 q) - su3Mat (spStaple (cylSlice U e.1) e.2 q))).trace.re)
    let Δt1 : G3 → ℝ := fun v =>
      if ht : e.1.val < N then
        (β / 3) * (su3Mat v * (su3Mat (V (⟨e.1.val + 1, by omega⟩, e.2))⁻¹ -
          su3Mat (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹)).trace.re
      else 0
    let Δt2 : G3 → ℝ := fun v =>
      if ht : 0 < e.1.val then
        (β / 3) * (su3Mat v * (su3Mat (V (⟨e.1.val - 1, by omega⟩, e.2))⁻¹ -
          su3Mat (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹)).trace.re
      else 0
    have hΔ_eq (v : G3) : Δ v = ((∑ q : Fin 2 × Bool, Δsp q v) + Δt1 v) + Δt2 v := by
      dsimp only [Δ, hV, hU, Δsp, Δt1, Δt2]
      rw [cylFieldProjection_eq_sum, cylFieldProjection_eq_sum]
      have htr (W₁ W₂ : G3) :
          (su3Mat v * (su3Mat W₂ - su3Mat W₁)).trace.re / 3 =
            SU3Transfer.normalizedTrace (v * W₂) - SU3Transfer.normalizedTrace (v * W₁) := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_div]; rfl
      have hsp_eq : (∑ q : Fin 2 × Bool, wSp N e.1 * ((β / 3) *
          (su3Mat v * (su3Mat (spStaple (cylSlice V e.1) e.2 q) -
            su3Mat (spStaple (cylSlice U e.1) e.2 q))).trace.re)) =
          β * (wSp N e.1 * ∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice V e.1) e.2 q)) -
          β * (wSp N e.1 * ∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q)) := by
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hq := htr (spStaple (cylSlice U e.1) e.2 q) (spStaple (cylSlice V e.1) e.2 q)
        linear_combination β * wSp N e.1 * hq
      rw [hsp_eq]
      split_ifs with hlt hgt0
      · have h1 := htr (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹ (V (⟨e.1.val + 1, by omega⟩, e.2))⁻¹
        have h2 := htr (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹ (V (⟨e.1.val - 1, by omega⟩, e.2))⁻¹
        linear_combination -(β * h1) - β * h2
      · have h1 := htr (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹ (V (⟨e.1.val + 1, by omega⟩, e.2))⁻¹
        linear_combination -(β * h1)
      · have h2 := htr (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹ (V (⟨e.1.val - 1, by omega⟩, e.2))⁻¹
        linear_combination -(β * h2)
      · ring
    have hc_sp (q : Fin 2 × Bool) : Continuous (Δsp q) :=
      continuous_const.mul (continuous_const.mul
        (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))
    have hc_t1 : Continuous Δt1 := by
      dsimp only [Δt1]; split_ifs
      · exact continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
      · exact continuous_const
    have hc_t2 : Continuous Δt2 := by
      dsimp only [Δt2]; split_ifs
      · exact continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
      · exact continuous_const
    have hsp_bound (q : Fin 2 × Bool) :
        Real.sqrt (∫ v, (Δsp q v) ^ 2 ∂νt) ≤
          (if a.1 = e.1 then wSp N e.1 * ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
            ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := by
      by_cases hhit : a.1 = e.1 ∧ ∃ m : Fin 3, spFaceNeighbor e.2 q m = a.2
      · obtain ⟨ha1, m₀, hm₀⟩ := hhit
        have hge1 : (1 : ℝ) ≤ ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = if spFaceNeighbor e.2 q m₀ = a.2 then 1 else 0 := by simp [hm₀]
            _ ≤ _ := Finset.single_le_sum (f := fun m : Fin 3 => if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₀)
        have hpull : Real.sqrt (∫ v, (Δsp q v) ^ 2 ∂νt) =
            wSp N e.1 * Real.sqrt (∫ v, ((β / 3) *
              (su3Mat v * (su3Mat (spStaple (cylSlice V e.1) e.2 q) -
                su3Mat (spStaple (cylSlice U e.1) e.2 q))).trace.re) ^ 2 ∂νt) := by
          have hsq (v : G3) : (Δsp q v) ^ 2 = (wSp N e.1) ^ 2 * ((β / 3) *
              (su3Mat v * (su3Mat (spStaple (cylSlice V e.1) e.2 q) -
                su3Mat (spStaple (cylSlice U e.1) e.2 q))).trace.re) ^ 2 := by
            dsimp [Δsp]; ring
          simp_rw [hsq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (wSp_nonneg N e.1)]
        rw [hpull, if_pos ha1]
        have hp := hpair_L2 (spStaple (cylSlice U e.1) e.2 q) (spStaple (cylSlice V e.1) e.2 q)
        have h1 := mul_le_mul_of_nonneg_left hp (wSp_nonneg N e.1)
        have hfac_nn : 0 ≤ (β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β) := by positivity
        have hmul_w : wSp N e.1 ≤ wSp N e.1 * ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (wSp_nonneg N e.1)
        exact h1.trans (mul_le_mul_of_nonneg_right hmul_w hfac_nn)
      · have hsame : spStaple (cylSlice V e.1) e.2 q = spStaple (cylSlice U e.1) e.2 q := by
          by_cases ha1 : a.1 = e.1
          · have hne : ∀ m : Fin 3, spFaceNeighbor e.2 q m ≠ a.2 := fun m hm => hhit ⟨ha1, m, hm⟩
            have hsl : cylSlice V e.1 = Function.update (cylSlice U e.1) a.2 g' := by
              funext yi
              by_cases hy : yi = a.2
              · subst hy
                have ha_eq : (e.1, a.2) = a := Prod.ext ha1.symm rfl
                simp [V, cylSlice, ha_eq]
              · have hne' : (e.1, yi) ≠ a := fun h => hy (by rw [← h])
                simp [V, cylSlice, Function.update_of_ne hne', hy]
            rw [hsl]
            exact spStaple_update_other_eq (cylSlice U e.1) e.2 a.2 g' q hne
          · have hsl : cylSlice V e.1 = cylSlice U e.1 := by
              funext yi
              have hne' : (e.1, yi) ≠ a := fun h => ha1 (congrArg Prod.fst h).symm
              simp [V, cylSlice, Function.update_of_ne hne']
            rw [hsl]
        have hzero : (fun v => (Δsp q v) ^ 2) = fun _ => 0 := by
          funext v; simp [Δsp, hsame]
        rw [hzero, integral_zero, Real.sqrt_zero]
        have hfac_nn : 0 ≤ (β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β) := by positivity
        refine mul_nonneg ?_ hfac_nn
        split_ifs
        · exact mul_nonneg (wSp_nonneg N e.1) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        · exact le_rfl
    have ht1_bound :
        Real.sqrt (∫ v, (Δt1 v) ^ 2 ∂νt) ≤
          (if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) *
            ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := by
      by_cases ht : e.1.val < N
      · by_cases ha1 : a = (⟨e.1.val + 1, by omega⟩, e.2)
        · simp only [Δt1, dif_pos ht, if_pos ha1, one_mul]
          exact hpair_L2 _ _
        · have hsame : V (⟨e.1.val + 1, by omega⟩, e.2) = U (⟨e.1.val + 1, by omega⟩, e.2) := by
            dsimp [V]; exact Function.update_of_ne (Ne.symm ha1) _ _
          simp only [Δt1, dif_pos ht, if_neg ha1, hsame, sub_self, Matrix.trace_zero,
            Complex.zero_re, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
            Real.sqrt_zero, le_rfl]
      · simp only [Δt1, dif_neg ht, zero_pow (by norm_num : 2 ≠ 0), integral_zero, Real.sqrt_zero,
          zero_mul, le_rfl]
    have ht2_bound :
        Real.sqrt (∫ v, (Δt2 v) ^ 2 ∂νt) ≤
          (if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) *
            ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := by
      by_cases ht : 0 < e.1.val
      · by_cases ha2 : a = (⟨e.1.val - 1, by omega⟩, e.2)
        · simp only [Δt2, dif_pos ht, if_pos ha2, one_mul]
          exact hpair_L2 _ _
        · have hsame : V (⟨e.1.val - 1, by omega⟩, e.2) = U (⟨e.1.val - 1, by omega⟩, e.2) := by
            dsimp [V]; exact Function.update_of_ne (Ne.symm ha2) _ _
          simp only [Δt2, dif_pos ht, if_neg ha2, hsame, sub_self, Matrix.trace_zero,
            Complex.zero_re, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
            Real.sqrt_zero, le_rfl]
      · simp only [Δt2, dif_neg ht, zero_pow (by norm_num : 2 ≠ 0), integral_zero, Real.sqrt_zero,
          zero_mul, le_rfl]
    have hMink_tot : Real.sqrt (∫ v, (Δ v) ^ 2 ∂νt) ≤ σ := by
      have h1 : Real.sqrt (∫ v, (Δ v) ^ 2 ∂νt) ≤
          (∑ q : Fin 2 × Bool, Real.sqrt (∫ v, (Δsp q v) ^ 2 ∂νt)) +
            Real.sqrt (∫ v, (Δt1 v) ^ 2 ∂νt) + Real.sqrt (∫ v, (Δt2 v) ^ 2 ∂νt) := by
        simp_rw [hΔ_eq]
        have hc_sum : Continuous (fun v => ∑ q : Fin 2 × Bool, Δsp q v) :=
          continuous_finsetSum Finset.univ fun q _ => hc_sp q
        have hc_sum1 : Continuous (fun v => (∑ q : Fin 2 × Bool, Δsp q v) + Δt1 v) :=
          hc_sum.add hc_t1
        have ha1 := sqrt_integral_add_sq_le_local νt hc_sum1 hc_t2
        have ha2 := sqrt_integral_add_sq_le_local νt hc_sum hc_t1
        have ha3 := sqrt_integral_sum_sq_le_local Finset.univ Δsp (fun q _ => hc_sp q) νt
        linarith
      have hsum_sp : (∑ q : Fin 2 × Bool, Real.sqrt (∫ v, (Δsp q v) ^ 2 ∂νt)) ≤
          (if a.1 = e.1 then wSp N e.1 * ∑ q : Fin 2 × Bool, ∑ m : Fin 3,
              if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
            ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := by
        calc _ ≤ ∑ q : Fin 2 × Bool,
              (if a.1 = e.1 then wSp N e.1 * ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
                ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) :=
              Finset.sum_le_sum fun q _ => hsp_bound q
          _ = (∑ q : Fin 2 × Bool,
                if a.1 = e.1 then wSp N e.1 * ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
                ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := (Finset.sum_mul ..).symm
          _ = _ := by
              congr 1
              by_cases ha1 : a.1 = e.1
              · simp [ha1, Finset.mul_sum]
              · simp [ha1]
      have hσ_eq : σ = cylNeighborWeight L N e a * ((β / Real.sqrt 6) * Real.sqrt (su3SharpFactor β)) := by
        dsimp [σ]; ring
      rw [hσ_eq]; unfold cylNeighborWeight
      linarith [h1, hsum_sp, ht1_bound, ht2_bound]
    have hsq_goal : ∫ x, (Δ x - mt) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU ≤ σ ^ 2 := by
      calc _ ≤ ∫ x, (Δ x) ^ 2 ∂νt := hvar_le.trans_eq hE_eq
        _ = (Real.sqrt (∫ x, (Δ x) ^ 2 ∂νt)) ^ 2 :=
              (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
        _ ≤ σ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hMink_tot 2
    exact hsq_goal
  -- Step E: Convert TV bound on `μU, μV` to `|∫ F dμU - ∫ F dμV| ≤ D * (1/2) * σ = D * cylInfluence`!
  have hμV_dens : ∫ v, F v ∂μV =
      ∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU)) ∂μU := by
    have hZU_pos : 0 < ∫ y, Real.exp (hU y) ∂su3Haar := integral_exp_pos_gen hU_cont
    have hZV_pos : 0 < ∫ y, Real.exp (hV y) ∂su3Haar := integral_exp_pos_gen hV_cont
    let qZ : ℝ := (∫ y, Real.exp (hV y) ∂su3Haar) / (∫ y, Real.exp (hU y) ∂su3Haar)
    have hZΔ : (∫ y, Real.exp (Δ y) ∂μU) = qZ := by
      rw [hμU_eq, integral_tilted_eq_local hU_cont]
      dsimp only [qZ]
      congr 1; refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [← Real.exp_add]; congr 1; dsimp [Δ]; ring
    rw [hZΔ, hμV_eq, integral_tilted_eq_local hV_cont, hμU_eq, integral_tilted_eq_local hU_cont]
    have hnum : (∫ v, Real.exp (hU v) * (F v * (Real.exp (Δ v) / qZ)) ∂su3Haar) =
        (∫ v, Real.exp (hV v) * F v ∂su3Haar) / qZ := by
      rw [← integral_div]
      refine integral_congr_ae (.of_forall fun v => ?_)
      have he : Real.exp (hU v) * Real.exp (Δ v) = Real.exp (hV v) := by
        rw [← Real.exp_add]; congr 1; dsimp [Δ]; ring
      calc Real.exp (hU v) * (F v * (Real.exp (Δ v) / qZ))
          = (Real.exp (hU v) * Real.exp (Δ v)) * F v / qZ := by ring
        _ = Real.exp (hV v) * F v / qZ := by rw [he]
    rw [hnum]
    dsimp only [qZ]
    field_simp [hZU_pos.ne', hZV_pos.ne']
  -- Center `F` at midpoint `c = (inf F + sup F) / 2` (or simply `c = (F 1 + ...)` — wait: use `F_min + D/2`!)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cF.continuousOn
  let c_mid : ℝ := F u₀ + D / 2
  have hFc_bdd (v : G3) : |F v - c_mid| ≤ D / 2 := by
    have hge : F u₀ ≤ F v := hu₀ (Set.mem_univ v)
    have hle : F v - F u₀ ≤ D := (abs_le.mp (hosc v u₀)).2
    rw [abs_le]; constructor <;> dsimp [c_mid] <;> linarith
  have hZΔ_pos : 0 < ∫ y, Real.exp (Δ y) ∂μU := integral_exp_pos_gen hΔ_cont
  have hdens_int : ∫ v, (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) ∂μU = 0 := by
    have i1 : Integrable (fun v => Real.exp (Δ v) / ∫ y, Real.exp (Δ y) ∂μU) μU :=
      cyl_cont_int ((Real.continuous_exp.comp hΔ_cont).div_const _)
    rw [integral_sub i1 (integrable_const 1),
      integral_div, div_self hZΔ_pos.ne', integral_const, probReal_univ, one_smul, sub_self]
  have hdiff_eq : (∫ v, F v ∂μV) - (∫ v, F v ∂μU) =
      ∫ v, (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) ∂μU := by
    rw [hμV_dens]
    have h1 : (∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU)) ∂μU) - (∫ v, F v ∂μU) =
        ∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) ∂μU := by
      have i1 : Integrable (fun v => F v * (Real.exp (Δ v) / ∫ y, Real.exp (Δ y) ∂μU)) μU :=
        cyl_cont_int (cF.mul ((Real.continuous_exp.comp hΔ_cont).div_const _))
      rw [← integral_sub i1 (cyl_cont_int cF)]
      refine integral_congr_ae (.of_forall fun v => by ring)
    rw [h1]
    have hsub : (∫ v, (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) ∂μU) =
        (∫ v, F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) ∂μU) -
          c_mid * ∫ v, (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) ∂μU := by
      have hpt (v : G3) : (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) =
          F v * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) -
          c_mid * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) := by ring
      simp_rw [hpt]
      have i1 : Integrable (fun v => F v * (Real.exp (Δ v) / ∫ y, Real.exp (Δ y) ∂μU - 1)) μU :=
        cyl_cont_int (cF.mul (((Real.continuous_exp.comp hΔ_cont).div_const _).sub continuous_const))
      have i2 : Integrable (fun v => c_mid * (Real.exp (Δ v) / ∫ y, Real.exp (Δ y) ∂μU - 1)) μU :=
        cyl_cont_int (continuous_const.mul (((Real.continuous_exp.comp hΔ_cont).div_const _).sub continuous_const))
      rw [integral_sub i1 i2, integral_const_mul]
    rw [hsub, hdens_int, mul_zero, sub_zero]
  rw [abs_sub_comm, hdiff_eq]
  calc |∫ v, (F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1) ∂μU|
      ≤ ∫ v, |(F v - c_mid) * (Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1)| ∂μU :=
          abs_integral_le_integral_abs
    _ ≤ ∫ v, (D / 2) * |Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1| ∂μU := by
          refine integral_mono
            (cyl_cont_int (((cF.sub continuous_const).mul
              (((Real.continuous_exp.comp hΔ_cont).div_const _).sub continuous_const)).abs))
            (cyl_cont_int (continuous_const.mul
              ((((Real.continuous_exp.comp hΔ_cont).div_const _).sub continuous_const).abs))) fun v => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hFc_bdd v) (abs_nonneg _)
    _ = D * ((1 / 2 : ℝ) * ∫ v, |Real.exp (Δ v) / (∫ y, Real.exp (Δ y) ∂μU) - 1| ∂μU) := by
          rw [integral_const_mul]; ring
    _ ≤ D * ((1 / 2 : ℝ) * σ) := mul_le_mul_of_nonneg_left hTV hD
    _ = D * cylInfluence L N β e a := by dsimp [σ, cylInfluence]; ring

/-! ## 4. Degree-14 Glauber/Dobrushin Contraction & Uniform-in-`N` Exponential Temporal Decay -/

/-- Oscillation-variation predicate on `CylConfig L N`. -/
def CylOscVar {L : ℕ+} {N : ℕ} (v : CylEdge L N → ℝ) (F : CylConfig L N → ℝ) : Prop :=
  ∀ e (U : CylConfig L N) (g : G3), |F (Function.update U e g) - F U| ≤ v e

/-- Single-link heat-bath update operator on `CylConfig L N`. -/
def cylHeatBathUpdate {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
    (F : CylConfig L N → ℝ) (U : CylConfig L N) : ℝ :=
  ∫ v, F (Function.update U e v) ∂cylHeatBath β U e

private lemma cylHeatBathUpdate_continuous {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
    {F : CylConfig L N → ℝ} (cF : Continuous F) :
    Continuous (cylHeatBathUpdate β e F) := by
  have hrew : cylHeatBathUpdate β e F = fun U =>
      (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) * F (Function.update U e v) ∂su3Haar) /
        (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) := by
    funext U; unfold cylHeatBathUpdate cylHeatBath
    exact integral_tilted_eq_local ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
  rw [hrew]
  have hc_upd : Continuous (fun p : CylConfig L N × G3 => Function.update p.1 e p.2) :=
    continuous_pi fun a => by
      by_cases ha : a = e
      · subst ha; simpa using continuous_snd
      · simp_rw [Function.update_of_ne ha]; exact (continuous_apply a).comp continuous_fst
  have hc_num : Continuous (Function.uncurry fun (U : CylConfig L N) (v : G3) =>
      Real.exp (-cylEnergy L N β (Function.update U e v)) * F (Function.update U e v)) :=
    (Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hc_upd).neg).mul (cF.comp hc_upd)
  have hc_den : Continuous (Function.uncurry fun (U : CylConfig L N) (v : G3) =>
      Real.exp (-cylEnergy L N β (Function.update U e v))) :=
    Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hc_upd).neg
  have c1 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) *
      F (Function.update U e v) ∂su3Haar) := by
    simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hc_num isCompact_univ
  have c2 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) := by
    simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hc_den isCompact_univ
  refine c1.div c2 fun U => ?_
  exact (integral_exp_pos_gen ((cylEnergy_continuous L N β).comp
    (continuous_const.update e continuous_id)).neg).ne'

private lemma cylHeatBathUpdate_stationary {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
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
    funext a
    by_cases ha : a = e
    · subst ha
      rw [Function.update_self]
      have h1 : (splitE (splitE.symm (w, r))).1 = w := congrArg Prod.fst (splitE.apply_symm_apply (w, r))
      exact h1.symm
    · rw [Function.update_of_ne ha]
      have h1 : (splitE (splitE.symm (v, r))).2 ⟨a, ha⟩ = r ⟨a, ha⟩ :=
        congrFun (congrArg Prod.snd (splitE.apply_symm_apply (v, r))) ⟨a, ha⟩
      have h2 : (splitE (splitE.symm (w, r))).2 ⟨a, ha⟩ = r ⟨a, ha⟩ :=
        congrFun (congrArg Prod.snd (splitE.apply_symm_apply (w, r))) ⟨a, ha⟩
      exact h1.trans h2.symm
  have hmerge_cont : Continuous (fun p : G3 × (rest → G3) => merge p.1 p.2) := by
    refine continuous_pi fun a => ?_
    by_cases ha : a = e
    · subst ha
      have h : (fun p : G3 × (rest → G3) => merge p.1 p.2 a) = Prod.fst := by
        funext p; exact congrArg Prod.fst (splitE.apply_symm_apply p)
      rw [h]; exact continuous_fst
    · have h : (fun p : G3 × (rest → G3) => merge p.1 p.2 a) = fun p => p.2 (⟨a, ha⟩ : rest) := by
        funext p; exact congrFun (congrArg Prod.snd (splitE.apply_symm_apply p)) (⟨a, ha⟩ : rest)
      rw [h]; exact (continuous_apply (⟨a, ha⟩ : rest)).comp continuous_snd
  change cylExpect L N β (cylHeatBathUpdate β e F) = cylExpect L N β F
  rw [cylExpect_eq_ratio, cylExpect_eq_ratio]
  congr 1
  rw [← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * cylHeatBathUpdate β e F U),
      ← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * F U)]
  have hc1 : Continuous (fun p : G3 × (rest → G3) =>
      cylBondWeight L N β (merge p.1 p.2) * cylHeatBathUpdate β e F (merge p.1 p.2)) :=
    ((cylBondWeight_continuous L N β).comp hmerge_cont).mul
      ((cylHeatBathUpdate_continuous β e cF).comp hmerge_cont)
  have hc2 : Continuous (fun p : G3 × (rest → G3) => cylBondWeight L N β (merge p.1 p.2) * F (merge p.1 p.2)) :=
    ((cylBondWeight_continuous L N β).comp hmerge_cont).mul (cF.comp hmerge_cont)
  rw [integral_prod_symm _ (cyl_cont_int hc1), integral_prod_symm _ (cyl_cont_int hc2)]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hconst_upd (v : G3) : cylHeatBathUpdate β e F (merge v r) =
      (∫ w, cylBondWeight L N β (merge w r) * F (merge w r) ∂su3Haar) /
        (∫ w, cylBondWeight L N β (merge w r) ∂su3Haar) := by
    unfold cylHeatBathUpdate cylHeatBath
    have hce : Continuous (fun v₁ : G3 => -cylEnergy L N β (Function.update (merge v r) e v₁)) :=
      ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
    rw [integral_tilted_eq_local hce]
    simp_rw [hmerge_upd, ← cylBondWeight_eq_exp_neg_energy]
  simp_rw [hconst_upd, integral_mul_const]
  have hZr_pos : 0 < ∫ w, cylBondWeight L N β (merge w r) ∂su3Haar := by
    simp_rw [cylBondWeight_eq_exp_neg_energy]
    exact integral_exp_pos_gen ((cylEnergy_continuous L N β).comp
      (hmerge_cont.comp (continuous_id.prodMk continuous_const))).neg
  exact mul_div_cancel₀ _ hZr_pos.ne'

private def cylUpdateWeight {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N) (v : CylEdge L N → ℝ)
    (a : CylEdge L N) : ℝ :=
  if a = e then 0 else v a + v e * cylInfluence L N β e a

private lemma cylHeatBathUpdate_variation {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (e : CylEdge L N) {v : CylEdge L N → ℝ} (hv : ∀ a, 0 ≤ v a)
    {F : CylConfig L N → ℝ} (cF : Continuous F) (hf : CylOscVar v F) :
    CylOscVar (cylUpdateWeight β e v) (cylHeatBathUpdate β e F) := by
  intro a U g
  by_cases hae : a = e
  · subst hae
    have hsame : cylHeatBathUpdate β a F (Function.update U a g) = cylHeatBathUpdate β a F U := by
      unfold cylHeatBathUpdate cylHeatBath
      simp only [Function.update_idem]
    rw [hsame, sub_self, abs_zero]; simp [cylUpdateWeight]
  · simp only [cylUpdateWeight, if_neg hae]
    let μU := cylHeatBath β U e
    let μV := cylHeatBath β (Function.update U a g) e
    haveI : IsProbabilityMeasure μU := cylHeatBath_probability β U e
    haveI : IsProbabilityMeasure μV := cylHeatBath_probability β (Function.update U a g) e
    have htri : |cylHeatBathUpdate β e F (Function.update U a g) - cylHeatBathUpdate β e F U| ≤
        |∫ x, F (Function.update (Function.update U a g) e x) ∂μV -
          ∫ x, F (Function.update U e x) ∂μV| +
        |∫ x, F (Function.update U e x) ∂μV - ∫ x, F (Function.update U e x) ∂μU| := by
      unfold cylHeatBathUpdate
      exact abs_sub_le _ _ _
    have h1 : |∫ x, F (Function.update (Function.update U a g) e x) ∂μV -
        ∫ x, F (Function.update U e x) ∂μV| ≤ v a := by
      have i1 : Integrable (fun x => F (Function.update (Function.update U a g) e x)) μV :=
        cyl_cont_int (cF.comp (continuous_const.update e continuous_id))
      have i2 : Integrable (fun x => F (Function.update U e x)) μV :=
        cyl_cont_int (cF.comp (continuous_const.update e continuous_id))
      rw [← integral_sub i1 i2]
      calc |∫ x, (F (Function.update (Function.update U a g) e x) - F (Function.update U e x)) ∂μV|
          ≤ ∫ x, |F (Function.update (Function.update U a g) e x) - F (Function.update U e x)| ∂μV :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _x, v a ∂μV := by
              refine integral_mono
                (cyl_cont_int (((cF.comp (continuous_const.update e continuous_id)).sub
                  (cF.comp (continuous_const.update e continuous_id))).abs))
                (integrable_const _) fun x => ?_
              rw [Function.update_comm hae]
              exact hf a (Function.update U e x) g
        _ = v a := by rw [integral_const, probReal_univ, one_smul]
    have h2 : |∫ x, F (Function.update U e x) ∂μV - ∫ x, F (Function.update U e x) ∂μU| ≤
        v e * cylInfluence L N β e a := by
      rw [abs_sub_comm]
      have cFu : Continuous (fun x : G3 => F (Function.update U e x)) :=
        cF.comp (continuous_const.update e continuous_id)
      refine su3_cyl_heatBath_single_flip_diff hL hβ e a U g cFu (hv e) fun x y => ?_
      have := hf e (Function.update U e y) x
      simpa only [Function.update_idem] using this
    linarith

/-- Random-scan Glauber step on `CylConfig L N`. -/
def cylRandomScan {L : ℕ+} {N : ℕ} (β : ℝ) (F : CylConfig L N → ℝ) (U : CylConfig L N) : ℝ :=
  ((Fintype.card (CylEdge L N) : ℝ)⁻¹) * ∑ e : CylEdge L N, cylHeatBathUpdate β e F U

private def cylScanWeight {L : ℕ+} {N : ℕ} (β : ℝ) (v : CylEdge L N → ℝ) (a : CylEdge L N) : ℝ :=
  let M : ℝ := Fintype.card (CylEdge L N)
  (1 - M⁻¹) * v a + M⁻¹ * ∑ e : CylEdge L N, v e * cylInfluence L N β e a

private lemma cylCard_pos (L : ℕ+) (N : ℕ) : (0 : ℝ) < (Fintype.card (CylEdge L N) : ℝ) := by
  haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

private lemma cylRandomScan_continuous {L : ℕ+} {N : ℕ} (β : ℝ) {F : CylConfig L N → ℝ}
    (cF : Continuous F) : Continuous (cylRandomScan β F) :=
  continuous_const.mul (continuous_finsetSum _ fun e _ => cylHeatBathUpdate_continuous β e cF)

private lemma cylRandomScan_variation {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) {v : CylEdge L N → ℝ} (hv : ∀ a, 0 ≤ v a)
    {F : CylConfig L N → ℝ} (cF : Continuous F) (hf : CylOscVar v F) :
    CylOscVar (cylScanWeight β v) (cylRandomScan β F) := by
  intro a U g
  let M : ℝ := Fintype.card (CylEdge L N)
  have hM : 0 < M := cylCard_pos L N
  unfold cylRandomScan
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)]
  calc M⁻¹ * |∑ e : CylEdge L N, (cylHeatBathUpdate β e F (Function.update U a g) - cylHeatBathUpdate β e F U)|
      ≤ M⁻¹ * ∑ e : CylEdge L N, |cylHeatBathUpdate β e F (Function.update U a g) - cylHeatBathUpdate β e F U| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hM.le)
    _ ≤ M⁻¹ * ∑ e : CylEdge L N, cylUpdateWeight β e v a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => cylHeatBathUpdate_variation hL hβ e hv cF hf a U g)
            (inv_nonneg.mpr hM.le)
    _ = cylScanWeight β v a := by
          have hsum : (∑ e : CylEdge L N, cylUpdateWeight β e v a) =
              (M - 1) * v a + ∑ e : CylEdge L N, v e * cylInfluence L N β e a := by
            have hpt (e : CylEdge L N) : cylUpdateWeight β e v a =
                (if a = e then 0 else v a) + (if a = e then 0 else v e * cylInfluence L N β e a) := by
              unfold cylUpdateWeight; split_ifs <;> ring
            simp_rw [hpt, Finset.sum_add_distrib]
            have h1 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else v a) = (M - 1) * v a := by
              have hcompl : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else v a) +
                  (∑ e : CylEdge L N, if a = e then v a else (0 : ℝ)) = M * v a := by
                rw [← Finset.sum_add_distrib]
                have hpt' (e : CylEdge L N) : (if a = e then (0 : ℝ) else v a) +
                    (if a = e then v a else (0 : ℝ)) = v a := by split_ifs <;> ring
                simp_rw [hpt', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
              have hsingle : (∑ e : CylEdge L N, if a = e then v a else (0 : ℝ)) = v a := by simp
              linarith
            have h2 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else v e * cylInfluence L N β e a) =
                ∑ e : CylEdge L N, v e * cylInfluence L N β e a := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hae : a = e
              · subst hae
                rw [if_pos rfl]
                have hz : cylNeighborWeight L N a a = 0 := by
                  unfold cylNeighborWeight
                  have hsp : ∀ q m, spFaceNeighbor a.2 q m ≠ a.2 := spFaceNeighbor_ne_self hL a.2
                  have hne1 : ∀ (ht : a.1.val < N), a ≠ (⟨a.1.val + 1, by omega⟩, a.2) := fun ht h => by
                    have := congrArg (fun p => p.1.val) h; simp at this
                  have hne2 : ∀ (ht : 0 < a.1.val), a ≠ (⟨a.1.val - 1, by omega⟩, a.2) := fun ht h => by
                    have := congrArg (fun p => p.1.val) h; simp at this; omega
                  have hT1 : (if ht : a.1.val < N then if a = (⟨a.1.val + 1, by omega⟩, a.2) then (1 : ℝ) else 0 else 0) = 0 := by
                    split_ifs with h1 h2
                    · exact absurd h2 (hne1 h1)
                    · rfl
                    · rfl
                  have hT2 : (if ht : 0 < a.1.val then if a = (⟨a.1.val - 1, by omega⟩, a.2) then (1 : ℝ) else 0 else 0) = 0 := by
                    split_ifs with h1 h2
                    · exact absurd h2 (hne2 h1)
                    · rfl
                    · rfl
                  rw [hT1, hT2]; simp [hsp]
                simp [cylInfluence, hz]
              · rw [if_neg hae]
            rw [h1, h2]
          rw [hsum]; dsimp only [cylScanWeight]; field_simp [hM.ne']; ring

private lemma cylScanWeight_sum_le {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {v : CylEdge L N → ℝ} (hv : ∀ a, 0 ≤ v a) :
    (∑ a : CylEdge L N, cylScanWeight β v a) ≤
      (1 - (Fintype.card (CylEdge L N) : ℝ)⁻¹ * (1 - su3RowTemporal β)) * ∑ a : CylEdge L N, v a := by
  let M : ℝ := Fintype.card (CylEdge L N)
  have hM : 0 < M := cylCard_pos L N
  unfold cylScanWeight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hinner (e : CylEdge L N) :
      (∑ a : CylEdge L N, v e * cylInfluence L N β e a) ≤ v e * su3RowTemporal β := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cylInfluence_row_le hβ e) (hv e)
  have hsum_le : (∑ e : CylEdge L N, ∑ a : CylEdge L N, v e * cylInfluence L N β e a) ≤
      (∑ e : CylEdge L N, v e) * su3RowTemporal β := by
    calc _ ≤ ∑ e : CylEdge L N, v e * su3RowTemporal β := Finset.sum_le_sum fun e _ => hinner e
      _ = _ := (Finset.sum_mul ..).symm
  have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM.le)
  linarith

private lemma cyl_osc_bound {L : ℕ+} {N : ℕ} {v : CylEdge L N → ℝ}
    {F : CylConfig L N → ℝ} (hf : CylOscVar v F) (U W : CylConfig L N) :
    |F U - F W| ≤ ∑ e : CylEdge L N, v e := by
  classical
  have hfin (s : Finset (CylEdge L N)) :
      ∀ U₁ U₂ : CylConfig L N, (∀ e, e ∉ s → U₁ e = U₂ e) →
        |F U₁ - F U₂| ≤ ∑ e ∈ s, v e := by
    induction s using Finset.induction_on with
    | empty =>
      intro U₁ U₂ heq
      have h : U₁ = U₂ := funext fun e => heq e (Finset.notMem_empty e)
      rw [h, sub_self, abs_zero, Finset.sum_empty]
    | insert a s ha ih =>
      intro U₁ U₂ heq
      let Umid := Function.update U₁ a (U₂ a)
      have h1 : |F U₁ - F Umid| ≤ v a := by
        rw [abs_sub_comm]; exact hf a U₁ (U₂ a)
      have h2 : |F Umid - F U₂| ≤ ∑ e ∈ s, v e := by
        refine ih Umid U₂ fun e he => ?_
        by_cases hae : e = a
        · subst hae; simp [Umid]
        · rw [show Umid e = U₁ e from Function.update_of_ne hae _ _]
          exact heq e (by simp [hae, he])
      rw [Finset.sum_insert ha]
      exact (abs_sub_le (F U₁) (F Umid) (F U₂)).trans (add_le_add h1 h2)
  exact hfin Finset.univ U W fun e he => absurd (Finset.mem_univ e) he

private lemma cyl_pairing_scan {L : ℕ+} {N : ℕ} (β : ℝ)
    {v w : CylEdge L N → ℝ} (hv : ∀ e, 0 ≤ v e) (_hw : ∀ e, 0 ≤ w e)
    {F G : CylConfig L N → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : CylOscVar v F) (hg : CylOscVar w G) :
    |(∫ U, F U * G U ∂cylLaw L N β) - (∫ U, cylRandomScan β F U * G U ∂cylLaw L N β)| ≤
      (Fintype.card (CylEdge L N) : ℝ)⁻¹ * ∑ e : CylEdge L N, v e * w e := by
  let μ := cylLaw L N β
  haveI : IsProbabilityMeasure μ := cylLaw_probability L N β
  let M : ℝ := Fintype.card (CylEdge L N)
  have hM : 0 < M := cylCard_pos L N
  have hstep (e : CylEdge L N) :
      |(∫ U, F U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e F U * G U ∂μ)| ≤ v e * w e := by
    have hstat := cylHeatBathUpdate_stationary β e (F := fun U => F U * G U) (cF.mul cG)
    have hstat2 : ∫ U, cylHeatBathUpdate β e F U * G U ∂μ =
        ∫ U, cylHeatBathUpdate β e F U * cylHeatBathUpdate β e G U ∂μ := by
      have hconst (U : CylConfig L N) :
          cylHeatBathUpdate β e (fun W => cylHeatBathUpdate β e F W * G W) U =
            cylHeatBathUpdate β e F U * cylHeatBathUpdate β e G U := by
        have hfix (x : G3) : cylHeatBathUpdate β e F (Function.update U e x) = cylHeatBathUpdate β e F U := by
          unfold cylHeatBathUpdate cylHeatBath; simp only [Function.update_idem]
        change (∫ x, cylHeatBathUpdate β e F (Function.update U e x) * G (Function.update U e x) ∂cylHeatBath β U e) = _
        simp_rw [hfix, integral_const_mul]; rfl
      have hst := cylHeatBathUpdate_stationary β e (F := fun W => cylHeatBathUpdate β e F W * G W)
        ((cylHeatBathUpdate_continuous β e cF).mul cG)
      simp_rw [hconst] at hst
      exact hst.symm
    have iFG : Integrable (fun U => cylHeatBathUpdate β e (fun W => F W * G W) U) μ :=
      cyl_cont_int (cylHeatBathUpdate_continuous β e (cF.mul cG))
    have iFuGu : Integrable (fun U => cylHeatBathUpdate β e F U * cylHeatBathUpdate β e G U) μ :=
      cyl_cont_int ((cylHeatBathUpdate_continuous β e cF).mul (cylHeatBathUpdate_continuous β e cG))
    rw [← hstat, hstat2, ← integral_sub iFG iFuGu]
    calc |∫ U, (cylHeatBathUpdate β e (fun W => F W * G W) U -
            cylHeatBathUpdate β e F U * cylHeatBathUpdate β e G U) ∂μ|
        ≤ ∫ U, |cylHeatBathUpdate β e (fun W => F W * G W) U -
            cylHeatBathUpdate β e F U * cylHeatBathUpdate β e G U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _U, v e * w e ∂μ := by
            refine integral_mono
              (cyl_cont_int (((cylHeatBathUpdate_continuous β e (cF.mul cG)).sub
                ((cylHeatBathUpdate_continuous β e cF).mul (cylHeatBathUpdate_continuous β e cG))).abs))
              (integrable_const _) fun U => ?_
            let ν := cylHeatBath β U e
            haveI : IsProbabilityMeasure ν := cylHeatBath_probability β U e
            let f1 : G3 → ℝ := fun x => F (Function.update U e x)
            let g1 : G3 → ℝ := fun x => G (Function.update U e x)
            have cf1 : Continuous f1 := cF.comp (continuous_const.update e continuous_id)
            have cg1 : Continuous g1 := cG.comp (continuous_const.update e continuous_id)
            have hcov_id : (∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν) =
                ∫ x, (f1 x - F U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν := by
              have hpt (x : G3) : (f1 x - F U) * (g1 x - ∫ y, g1 y ∂ν) =
                  ((f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) - F U * g1 x) + F U * (∫ y, g1 y ∂ν) := by ring
              simp_rw [hpt]
              have i1 : Integrable (fun x => f1 x * g1 x) ν := cyl_cont_int (cf1.mul cg1)
              have i2 : Integrable (fun x => (∫ y, g1 y ∂ν) * f1 x) ν := cyl_cont_int (continuous_const.mul cf1)
              have i12 : Integrable (fun x => f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) ν := i1.sub i2
              have i3 : Integrable (fun x => F U * g1 x) ν := cyl_cont_int (continuous_const.mul cg1)
              have i123 : Integrable (fun x => (f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) - F U * g1 x) ν := i12.sub i3
              rw [integral_add i123 (integrable_const _), integral_sub i12 i3, integral_sub i1 i2,
                  integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
              ring
            change |(∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν)| ≤ v e * w e
            rw [hcov_id]
            calc |∫ x, (f1 x - F U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν|
                ≤ ∫ x, |(f1 x - F U) * (g1 x - ∫ y, g1 y ∂ν)| ∂ν := abs_integral_le_integral_abs
              _ ≤ ∫ _x, v e * w e ∂ν := by
                    refine integral_mono
                      (cyl_cont_int (((cf1.sub continuous_const).mul (cg1.sub continuous_const)).abs))
                      (integrable_const _) fun x => ?_
                    rw [abs_mul]
                    have hf1 : |f1 x - F U| ≤ v e := hf e U x
                    have hg1 : |g1 x - ∫ y, g1 y ∂ν| ≤ w e := by
                      have hsub : g1 x - ∫ y, g1 y ∂ν = ∫ y, (g1 x - g1 y) ∂ν := by
                        rw [integral_sub (integrable_const _) (cyl_cont_int cg1),
                          integral_const, probReal_univ, one_smul]
                      rw [hsub]
                      calc |∫ y, (g1 x - g1 y) ∂ν|
                          ≤ ∫ y, |g1 x - g1 y| ∂ν := abs_integral_le_integral_abs
                        _ ≤ ∫ _y, w e ∂ν := by
                              refine integral_mono (cyl_cont_int ((continuous_const.sub cg1).abs))
                                (integrable_const _) fun y => ?_
                              have := hg e (Function.update U e y) x
                              simpa only [Function.update_idem] using this
                        _ = w e := by rw [integral_const, probReal_univ, one_smul]
                    exact mul_le_mul hf1 hg1 (abs_nonneg _) (hv e)
              _ = v e * w e := by rw [integral_const, probReal_univ, one_smul]
      _ = v e * w e := by rw [integral_const, probReal_univ, one_smul]
  have havg : (∫ U, F U * G U ∂μ) - (∫ U, cylRandomScan β F U * G U ∂μ) =
      M⁻¹ * ∑ e : CylEdge L N, ((∫ U, F U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e F U * G U ∂μ)) := by
    have hrhs : (∫ U, cylRandomScan β F U * G U ∂μ) =
        M⁻¹ * ∑ e : CylEdge L N, ∫ U, cylHeatBathUpdate β e F U * G U ∂μ := by
      have hpt (U : CylConfig L N) : cylRandomScan β F U * G U =
          M⁻¹ * ∑ e : CylEdge L N, cylHeatBathUpdate β e F U * G U := by
        unfold cylRandomScan; rw [mul_assoc, Finset.sum_mul]
      simp_rw [hpt]
      have hsum_int : ∀ e ∈ (Finset.univ : Finset (CylEdge L N)),
          Integrable (fun U => cylHeatBathUpdate β e F U * G U) μ :=
        fun e _ => cyl_cont_int ((cylHeatBathUpdate_continuous β e cF).mul cG)
      rw [integral_const_mul, integral_finsetSum Finset.univ hsum_int]
    rw [hrhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
    have hcancel : M⁻¹ * (M * ∫ U, F U * G U ∂μ) = ∫ U, F U * G U ∂μ :=
      inv_mul_cancel_left₀ hM.ne' _
    rw [hcancel]
  rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => hstep e))
    (inv_nonneg.mpr hM.le)

/-- Decreasing Dobrushin comparison profile on `CylEdge L N`. -/
private def cylDomProfile {L : ℕ+} {N : ℕ} (β B : ℝ) (w : CylEdge L N → ℝ) :
    ℕ → CylEdge L N → ℝ
  | 0, _ => B / (1 - su3RowTemporal β)
  | k + 1, e => w e + ∑ a : CylEdge L N, cylInfluence L N β e a * cylDomProfile β B w k a

/-- **EXACT UNIFORM-IN-`N`, UNIFORM-IN-`L` EXPONENTIAL TEMPORAL DECAY ON THE OPEN CYLINDER (`∀ L ≥ 2, ∀ β` with `su3RowTemporal β < 1`):**
For ANY continuous `F` depending only on slice `t₁` (with variation `v`) and `G` depending only
on slice `t₂` (with variation `w ≤ B`) separated by `d ≤ |t₁ - t₂|`,
  `|cylCov L N β F G| ≤ (∑ e, v e) * (B / (1 - su3RowTemporal β)) * (su3RowTemporal β) ^ d`! -/
theorem su3_cyl_temporal_clustering {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β B : ℝ} (hβ : 0 ≤ β) (hrow : su3RowTemporal β < 1) (hB : 0 ≤ B)
    {v w : CylEdge L N → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hwB : ∀ e, w e ≤ B)
    {F G : CylConfig L N → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : CylOscVar v F) (hg : CylOscVar w G)
    (d : ℕ) (hsep : ∀ e a, v e ≠ 0 → w a ≠ 0 → d ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) :
    |cylCov L N β F G| ≤
      (∑ e : CylEdge L N, v e) * (B / (1 - su3RowTemporal β)) * (su3RowTemporal β) ^ d := by
  let q := su3RowTemporal β
  have hq0 : 0 ≤ q := su3RowTemporal_nonneg hβ
  have h1q : 0 < 1 - q := sub_pos.mpr hrow
  -- Build exact decreasing comparison profile `P := cylDomProfile β B w`:
  let P : ℕ → CylEdge L N → ℝ := cylDomProfile β B w
  have hP_bounds : ∀ k e, 0 ≤ P k e ∧ P (k + 1) e ≤ P k e := by
    intro k
    induction k with
    | zero =>
      intro e
      dsimp only [P, cylDomProfile]
      rw [← Finset.sum_mul]
      refine ⟨div_nonneg hB h1q.le, ?_⟩
      have hrow_e := cylInfluence_row_le (L := L) (N := N) hβ e
      have hmul := mul_le_mul_of_nonneg_right hrow_e (div_nonneg hB h1q.le)
      have hid : B + q * (B / (1 - q)) = B / (1 - q) := by field_simp [h1q.ne']; ring
      change w e + (∑ a, cylInfluence L N β e a) * (B / (1 - q)) ≤ B / (1 - q)
      linarith [hwB e, hmul, hid]
    | succ k ih =>
      intro e
      dsimp only [P, cylDomProfile]
      refine ⟨add_nonneg (hw e) (Finset.sum_nonneg fun a _ =>
          mul_nonneg (cylInfluence_nonneg hβ e a) (ih a).1),
        add_le_add le_rfl (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (ih a).2 (cylInfluence_nonneg hβ e a))⟩
  -- Key temporal distance induction: if `∀ a, w a ≠ 0 → k ≤ |e.1 - a.1|`, then `P k e ≤ q^k * (B / (1 - q))`!
  have hP_decay : ∀ k e,
      (∀ a, w a ≠ 0 → k ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) →
      P k e ≤ q ^ k * (B / (1 - q)) := by
    intro k
    induction k with
    | zero => intro e _; dsimp only [P, cylDomProfile, q]; simp
    | succ k ih =>
      intro e hdist
      have hwe : w e = 0 := by
        by_contra hne
        have := hdist e hne
        simp at this
      dsimp only [P, cylDomProfile]
      rw [hwe, zero_add]
      have hterm (a : CylEdge L N) :
          cylInfluence L N β e a * cylDomProfile β B w k a ≤ cylInfluence L N β e a * (q ^ k * (B / (1 - q))) := by
        by_cases hpos : 0 < cylNeighborWeight L N e a
        · have hstep := cylNeighborWeight_step_time hpos
          refine mul_le_mul_of_nonneg_left (ih a fun b hwb => ?_) (cylInfluence_nonneg hβ e a)
          have h1 := hdist b hwb
          omega
        · have hz : cylNeighborWeight L N e a = 0 := le_antisymm (not_lt.mp hpos) (cylNeighborWeight_nonneg L N e a)
          simp [cylInfluence, hz]
      calc ∑ a, cylInfluence L N β e a * cylDomProfile β B w k a
          ≤ ∑ a, cylInfluence L N β e a * (q ^ k * (B / (1 - q))) := Finset.sum_le_sum fun a _ => hterm a
        _ = (∑ a, cylInfluence L N β e a) * (q ^ k * (B / (1 - q))) := (Finset.sum_mul ..).symm
        _ ≤ q * (q ^ k * (B / (1 - q))) :=
              mul_le_mul_of_nonneg_right (cylInfluence_row_le hβ e) (mul_nonneg (pow_nonneg hq0 k) (div_nonneg hB h1q.le))
        _ = q ^ (k + 1) * (B / (1 - q)) := by rw [pow_succ']; ring
  -- Covariance comparison via telescoping `cylRandomScan` against `p := P d`!
  let p : CylEdge L N → ℝ := P d
  have hp_nn : ∀ e, 0 ≤ p e := fun e => (hP_bounds d e).1
  have hcomp : ∀ e, w e + ∑ a : CylEdge L N, cylInfluence L N β e a * p a ≤ p e :=
    fun e => (hP_bounds d e).2
  let M : ℝ := Fintype.card (CylEdge L N)
  have hM : 0 < M := cylCard_pos L N
  have hM1 : 1 ≤ M := by
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩
    have h1 : 1 ≤ Fintype.card (CylEdge L N) := Nat.succ_le_of_lt Fintype.card_pos
    dsimp only [M]
    exact_mod_cast h1
  have hscan_budget (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) :
      M⁻¹ * (∑ e, u e * w e) ≤ (∑ e, u e * p e) - (∑ e, cylScanWeight β u e * p e) := by
    have hexp : (∑ e, cylScanWeight β u e * p e) =
        (1 - M⁻¹) * (∑ e, u e * p e) + M⁻¹ * ∑ e, u e * (∑ a, cylInfluence L N β e a * p a) := by
      unfold cylScanWeight
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hexp]
    have hdiff : (∑ e, u e * p e) - ((1 - M⁻¹) * (∑ e, u e * p e) +
        M⁻¹ * ∑ e, u e * (∑ a, cylInfluence L N β e a * p a)) =
        M⁻¹ * ∑ e, u e * (p e - ∑ a, cylInfluence L N β e a * p a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (inv_nonneg.mpr hM.le)
    have := hcomp e
    exact mul_le_mul_of_nonneg_left (by linarith) (hu e)
  let T := fun n : ℕ => (cylRandomScan β)^[n] F
  let ρ : ℝ := 1 - M⁻¹ * (1 - q)
  have hρ0 : 0 ≤ ρ := by
    have hinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    dsimp [ρ]; nlinarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; have : 0 < M⁻¹ * (1 - q) := mul_pos (inv_pos.mpr hM) h1q; linarith
  have hscan_nn (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) (a : CylEdge L N) : 0 ≤ cylScanWeight β u a := by
    unfold cylScanWeight
    have h1 : 0 ≤ 1 - M⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hM1)
    exact add_nonneg (mul_nonneg h1 (hu a))
      (mul_nonneg (inv_nonneg.mpr hM.le) (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (cylInfluence_nonneg hβ e a)))
  have htel (n : ℕ) : ∃ u : CylEdge L N → ℝ, (∀ e, 0 ≤ u e) ∧
      (∑ e, u e) ≤ ρ ^ n * (∑ e, v e) ∧
      Continuous (T n) ∧ CylOscVar u (T n) ∧
      |(∫ U, F U * G U ∂cylLaw L N β) - (∫ U, T n U * G U ∂cylLaw L N β)| ≤
        (∑ e, v e * p e) - (∑ e, u e * p e) := by
    induction n with
    | zero => exact ⟨v, hv, by simp, cF, hf, by simp [T]⟩
    | succ n ih =>
      obtain ⟨u, hu, hsum_u, cTn, hvar_u, hpair_u⟩ := ih
      have he : T (n + 1) = cylRandomScan β (T n) := Function.iterate_succ_apply' ..
      rw [he]
      refine ⟨cylScanWeight β u, hscan_nn u hu, ?_, cylRandomScan_continuous β cTn,
        cylRandomScan_variation hL hβ hu cTn hvar_u, ?_⟩
      · calc ∑ e, cylScanWeight β u e
            ≤ ρ * ∑ e, u e := cylScanWeight_sum_le hβ hu
          _ ≤ ρ * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u hρ0
          _ = ρ ^ (n + 1) * ∑ e, v e := by rw [pow_succ']; ring
      · have hs := cyl_pairing_scan β hu hw cTn cG hvar_u hg
        have hb := hscan_budget u hu
        have ha := abs_sub_le (∫ U, F U * G U ∂cylLaw L N β) (∫ U, T n U * G U ∂cylLaw L N β)
          (∫ U, cylRandomScan β (T n) U * G U ∂cylLaw L N β)
        linarith
  -- Stationarity of `T n` and convergence `T n → ∫ F ∂cylLaw`!
  have hstat_scan (H : CylConfig L N → ℝ) (cH : Continuous H) :
      ∫ U, cylRandomScan β H U ∂cylLaw L N β = ∫ U, H U ∂cylLaw L N β := by
    unfold cylRandomScan
    rw [integral_const_mul, integral_finsetSum _ fun e _ => cyl_cont_int (cylHeatBathUpdate_continuous β e cH)]
    simp_rw [cylHeatBathUpdate_stationary β _ cH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hM.ne' _
  have hmean_T (n : ℕ) : ∫ U, T n U ∂cylLaw L N β = ∫ U, F U ∂cylLaw L N β := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, _, _, cTn, _, _⟩ := htel n
      rw [show T (n + 1) = cylRandomScan β (T n) from Function.iterate_succ_apply' ..,
        hstat_scan (T n) cTn, ih]
  let meanF : ℝ := ∫ U, F U ∂cylLaw L N β
  have hdiff_mean (n : ℕ) (U : CylConfig L N) : |T n U - meanF| ≤ ρ ^ n * ∑ e, v e := by
    obtain ⟨u, _, hsum_u, cTn, hvar_u, _⟩ := htel n
    have hsub : T n U - meanF = ∫ W, (T n U - T n W) ∂cylLaw L N β := by
      rw [integral_sub (integrable_const _) (cyl_cont_int cTn), integral_const, probReal_univ, one_smul,
        hmean_T n]
    rw [hsub]
    calc |∫ W, (T n U - T n W) ∂cylLaw L N β|
        ≤ ∫ W, |T n U - T n W| ∂cylLaw L N β := abs_integral_le_integral_abs
      _ ≤ ∫ _W, ∑ e, u e ∂cylLaw L N β :=
            integral_mono (cyl_cont_int ((continuous_const.sub cTn).abs)) (integrable_const _)
              fun W => cyl_osc_bound hvar_u U W
      _ = ∑ e, u e := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ρ ^ n * ∑ e, v e := hsum_u
  have hlim : Tendsto (fun n => ∫ U, T n U * G U ∂cylLaw L N β) atTop
      (𝓝 (meanF * ∫ U, G U ∂cylLaw L N β)) := by
    rw [← integral_const_mul]
    let B_dom : ℝ := |meanF| + ∑ e, v e
    refine tendsto_integral_of_dominated_convergence (fun U => B_dom * |G U|) ?_ ?_ ?_ ?_
    · intro n; obtain ⟨_, _, _, cTn, _, _⟩ := htel n
      exact (cTn.mul cG).aestronglyMeasurable
    · exact (cyl_cont_int cG.abs).const_mul B_dom
    · intro n; refine ae_of_all _ fun U => ?_
      have h1 := hdiff_mean n U
      have hp1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1.le
      have hsum_nn : 0 ≤ ∑ e, v e := Finset.sum_nonneg fun e _ => hv e
      have hT_le : |T n U| ≤ B_dom := by
        have hadd := abs_add_le (T n U - meanF) meanF
        rw [sub_add_cancel] at hadd
        dsimp [B_dom]; nlinarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hT_le (abs_nonneg _)
    · refine ae_of_all _ fun U => ?_
      have hten : Tendsto (fun n => T n U) atTop (𝓝 meanF) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [Real.dist_eq] using hdiff_mean n U) ?_
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (∑ e, v e)
      exact hten.mul_const (G U)
  have hcov_le : |cylCov L N β F G| ≤ ∑ e : CylEdge L N, v e * p e := by
    unfold cylCov
    refine le_of_tendsto (((tendsto_const_nhds (x := ∫ U, F U * G U ∂cylLaw L N β)).sub hlim).abs) ?_
    filter_upwards with n
    obtain ⟨u, hu, _, _, _, hpair_u⟩ := htel n
    exact hpair_u.trans (sub_le_self _ (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (hp_nn e)))
  -- Bound `∑ e, v e * p e` using `hP_decay`!
  calc |cylCov L N β F G|
      ≤ ∑ e : CylEdge L N, v e * p e := hcov_le
    _ ≤ ∑ e : CylEdge L N, v e * (q ^ d * (B / (1 - q))) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hve : v e = 0
          · simp [hve]
          · exact mul_le_mul_of_nonneg_left (hP_decay d e fun a hwa => hsep e a hve hwa) (hv e)
    _ = (∑ e : CylEdge L N, v e) * (B / (1 - q)) * q ^ d := by
          rw [← Finset.sum_mul]; ring

/-! ## 5. Unconditional Full-Hilbert-Space 4D `SU(3)` Spectral Mass Gap at `0 < β ≤ 71 / 250 = 0.284` -/

/-- **Uniform-in-Volume Exponential Decay of Centered Slice Autocorrelations (`∀ L ≥ 2, ∀ β` with `su3RowTemporal β < 1`):** -/
theorem su3_temporal_slice_autocorr_decay {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hrow : su3RowTemporal β < 1)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L) :
    let Ω := ground L β hβ
    ∃ C : ℝ, ∀ d : ℕ,
      ⟪centeredSliceVector a Ω, ((normalizedHilbert L β) ^ d) (centeredSliceVector a Ω)⟫_ℝ ≤
        C * (su3RowTemporal β) ^ d := by
  intro Ω
  let B : ℝ := 2 * ‖a‖
  have hB : 0 ≤ B := by positivity
  have hosc_a (U W : SU3Transfer.Slice L) : |a U - a W| ≤ B := by
    have h1 : |a U| ≤ ‖a‖ := ContinuousMap.norm_coe_le_norm a U
    have h2 : |a W| ≤ ‖a‖ := ContinuousMap.norm_coe_le_norm a W
    calc |a U - a W| ≤ |a U| + |a W| := abs_sub _ _
      _ ≤ ‖a‖ + ‖a‖ := add_le_add h1 h2
      _ = B := by dsimp [B]; ring
  let C : ℝ := ((Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B) * (B / (1 - su3RowTemporal β))
  refine ⟨C, fun d => ?_⟩
  have hlim := cyl_cov_tendsto_spectral β hβ a ha d
  refine le_of_tendsto hlim ?_
  filter_upwards with m
  let N := 2 * (m + 1) + d
  let t1 : Fin (N + 1) := ⟨m + 1, by omega⟩
  let t2 : Fin (N + 1) := ⟨m + 1 + d, by omega⟩
  let v : CylEdge L N → ℝ := fun e => if e.1 = t1 then B else 0
  let w : CylEdge L N → ℝ := fun e => if e.1 = t2 then B else 0
  have hv : ∀ e, 0 ≤ v e := fun e => by dsimp [v]; split_ifs <;> linarith
  have hw : ∀ e, 0 ≤ w e := fun e => by dsimp [w]; split_ifs <;> linarith
  have hwB : ∀ e, w e ≤ B := fun e => by dsimp [w]; split_ifs <;> linarith
  have hF_osc : CylOscVar v (fun U : CylConfig L N => a (cylSlice U t1)) := by
    intro e U g
    by_cases he : e.1 = t1
    · simp only [v, if_pos he]; exact hosc_a _ _
    · simp only [v, if_neg he]
      have hsame : cylSlice (Function.update U e g) t1 = cylSlice U t1 := by
        ext xi
        have hne : (t1, xi) ≠ e := fun h => he (congrArg Prod.fst h).symm
        simp [cylSlice, Function.update_of_ne hne]
      rw [hsame, sub_self, abs_zero]
  have hG_osc : CylOscVar w (fun U : CylConfig L N => a (cylSlice U t2)) := by
    intro e U g
    by_cases he : e.1 = t2
    · simp only [w, if_pos he]; exact hosc_a _ _
    · simp only [w, if_neg he]
      have hsame : cylSlice (Function.update U e g) t2 = cylSlice U t2 := by
        ext xi
        have hne : (t2, xi) ≠ e := fun h => he (congrArg Prod.fst h).symm
        simp [cylSlice, Function.update_of_ne hne]
      rw [hsame, sub_self, abs_zero]
  have hsep : ∀ e a', v e ≠ 0 → w a' ≠ 0 → d ≤ Int.natAbs ((e.1.val : ℤ) - (a'.1.val : ℤ)) := by
    intro e a' hve hwa'
    have he1 : e.1 = t1 := by by_contra h; exact hve (by simp [v, h])
    have ha2 : a'.1 = t2 := by by_contra h; exact hwa' (by simp [w, h])
    rw [he1, ha2]; dsimp [t1, t2]; omega
  have hcl := su3_cyl_temporal_clustering hL hβ.le hrow hB hv hw hwB
    (a.continuous.comp (cylSlice_continuous L N t1))
    (a.continuous.comp (cylSlice_continuous L N t2))
    hF_osc hG_osc d hsep
  have hsum_v : (∑ e : CylEdge L N, v e) = (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B := by
    rw [Fintype.sum_prod_type]
    have hinner (t : Fin (N + 1)) : (∑ xi : SU3Transfer.Space L × Fin 3, v (t, xi)) =
        if t = t1 then (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B else 0 := by
      by_cases ht : t = t1
      · simp [v, ht, Finset.sum_const]
      · simp [v, ht]
    simp_rw [hinner]; simp
  rw [hsum_v] at hcl
  exact (le_abs_self _).trans hcl

/-- **Unconditional Plaquette Spectral Measure Edge at `0 < β ≤ 71 / 250 = 0.284` (`∀ L ≥ 2`):** -/
theorem su3_temporal_plaquette_spectral_edge_at_0284 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 71 / 250) :
    let Ω := ground L β hβ
    let ν := latticeEnergyMeasure β (centeredSliceVector (observable L) Ω)
    0 < -Real.log (su3RowTemporal β) ∧ ν (Set.Iio (-Real.log (su3RowTemporal β))) = 0 := by
  intro Ω ν
  have hrow := su3RowTemporal_lt_one_of_le_0284 hβ.le hβmax
  have hq0 := su3RowTemporal_pos hβ
  obtain ⟨C, hdec⟩ := su3_temporal_slice_autocorr_decay hL hβ hrow (observable L) observable_physical
  exact ⟨neg_pos.mpr (Real.log_neg hq0 hrow),
    spectral_measure_edge_of_decay (observable L) observable_physical β hβ hq0 hrow hdec⟩

private theorem temporal_invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (v z : H) (r q C : ℝ)
    (hq : 0 < q) (hr : q < r) (eigen : S v = r • v)
    (decay : ∀ n : ℕ, ⟪z, (S ^ (n + n)) z⟫_ℝ ≤ C * q ^ (n + n)) : ⟪v, z⟫_ℝ = 0 := by
  have hr₀ := hq.trans hr
  have eigpow : ∀ n : ℕ, (S ^ n) v = r ^ n • v := clm_pow_eig S eigen
  have sym : ∀ n (x y : H), ⟪(S ^ n) x, y⟫_ℝ = ⟪x, (S ^ n) y⟫_ℝ := clm_pow_symm S hs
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
      _ = _ := by rw [← clm_mul_apply, ← pow_add]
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

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL FULL-HILBERT-SPACE 4D `SU(3)` SPECTRAL MASS GAP VIA DEGREE-14 TEMPORAL GAUGE:**
For EVERY spatial size `L ≥ 2`, EVERY `β > 0` with `su3RowTemporal β < 1`, and EVERY nonzero
vacuum-orthogonal physical eigenstate `v ∈ excitedSpace (ground L β hβ)` with
`normalizedHilbert L β v = r • v` (`r > 0`),
  `0 < -Real.log (su3RowTemporal β) ≤ -Real.log r`! -/
theorem su3_temporal_unconditional_spectral_mass_gap {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hrow : su3RowTemporal β < 1)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowTemporal β) ∧ -Real.log (su3RowTemporal β) ≤ -Real.log r := by
  let Ω := ground L β hβ
  let q := su3RowTemporal β
  have hq0 : 0 < q := su3RowTemporal_pos hβ
  have hmass_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hrow)
  suffices hle : -Real.log q ≤ -Real.log r from ⟨hmass_pos, hle⟩
  by_contra hbad
  push Not at hbad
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
    have ha_phys : a ∈ SU3Transfer.physicalSlices L := hprod_phys a ha
    obtain ⟨C, hdec⟩ := su3_temporal_slice_autocorr_decay hL hβ hrow a ha_phys
    exact temporal_invisible_above_rate S hsym v (centeredSliceVector a Ω) r q C hq0 habove eig
      fun n => hdec (n + n)
  have htotal : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← su3_centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩; exact hzero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (htotal hv))

/-- **CONCRETE UNCONDITIONAL FULL-HILBERT-SPACE 4D `SU(3)` SPECTRAL MASS GAP FOR ALL `0 < β ≤ 71 / 250 = 0.284` (`∀ L ≥ 2`):**
Widens Wave 7's `β ≤ 0.235` by `+20.9%` (and Wave 2's `β ≤ 0.165` by `+72.1%`) directly on
the actual 4D `SU(3)` Wilson transfer matrix for EVERY `L ≥ 2` and EVERY excited physical state! -/
theorem su3_temporal_unconditional_spectral_mass_gap_at_0284 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 71 / 250)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowTemporal β) ∧ -Real.log (su3RowTemporal β) ≤ -Real.log r :=
  su3_temporal_unconditional_spectral_mass_gap hL hβ
    (su3RowTemporal_lt_one_of_le_0284 hβ.le hβmax) v hv hne r hr eig

/-! ## 6. Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1:** At `β = 29 / 100 = 0.29`, `1 < su3RowTemporal (29 / 100)`, proving
that our `β ≤ 71 / 250 = 0.284` contraction boundary is sharp and non-vacuous! -/
theorem neg_ctrl_su3RowTemporal_gt_one_at_029 : 1 < su3RowTemporal (29 / 100) := by
  have hβ0 : (0 : ℝ) ≤ 29 / 100 := by norm_num
  have hfac_pos : 0 < su3SharpFactor (29 / 100) := su3SharpFactor_pos hβ0
  have hrow_nn : 0 ≤ su3RowTemporal (29 / 100) := su3RowTemporal_nonneg hβ0
  have he6_lo : (569 / 100 : ℝ) ≤ Real.exp (6 * (29 / 100 : ℝ)) := by
    have hsplit : (6 * (29 / 100 : ℝ)) = (87 / 100 : ℝ) + (87 / 100 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add]
    have h5 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 87 / 100 by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h5
    norm_num at h5
    nlinarith [Real.exp_pos (87 / 100 : ℝ)]
  have hem3_hi : Real.exp (-3 * (29 / 100 : ℝ)) ≤ 42 / 100 := by
    have hneg : (-3 * (29 / 100 : ℝ)) = -(87 / 100 : ℝ) := by norm_num
    rw [hneg, Real.exp_neg]
    have h5 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 87 / 100 by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h5
    norm_num at h5
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hfac_gt : (152 / 100 : ℝ) < su3SharpFactor (29 / 100) := by
    unfold su3SharpFactor
    have hden_pos : 0 < 14 + 12 * (29 / 100 : ℝ) + 4 * Real.exp (-3 * (29 / 100 : ℝ)) := by
      have := Real.exp_pos (-3 * (29 / 100 : ℝ)); linarith
    rw [lt_div_iff₀ hden_pos]
    nlinarith [he6_lo, hem3_hi]
  have hsq_eq : (su3RowTemporal (29 / 100)) ^ 2 =
      (49 / 6 : ℝ) * (29 / 100 : ℝ) ^ 2 * su3SharpFactor (29 / 100) := by
    unfold su3RowTemporal su3RowSharp
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hfac_pos.le]
    ring
  have hsq_gt : 1 < (su3RowTemporal (29 / 100)) ^ 2 := by
    rw [hsq_eq]; nlinarith [hfac_gt]
  nlinarith

/-- **Negative Control 2:** Wave 7's unfixed degree-18 bound `su3RowSharp` STRICTLY FAILS (`> 1`)
at `β = 71 / 250 = 0.284`, proving our Degree-14 open-cylinder temporal-gauge reduction (`18 → 14`)
genuinely expands the provable full-Hilbert-space mass-gap regime! -/
theorem neg_ctrl_unfixed_deg18_fails_at_0284 : 1 < su3RowSharp (71 / 250) := by
  have hmono := su3RowSharp_mono (show (0 : ℝ) ≤ 6 / 25 by norm_num) (show (6 / 25 : ℝ) ≤ 71 / 250 by norm_num)
  exact lt_of_lt_of_le neg_ctrl_su3RowSharp_gt_one_at_024 hmono

/-- **Negative Control 3 (Periodic Temporal-Gauge Polyakov Loop Obstruction):**
On a periodic time circle of length `N ≥ 1`, if EVERY temporal link `g_0, ..., g_{N-1}` in a
group `G` can be gauge-transformed to `1` (`h_t * g_t * h_{(t+1) mod N}⁻¹ = 1`), then the
ordered Polyakov loop holonomy `g_0 * g_1 * ... * g_{N-1}` MUST equal `1`! Thus periodic time
cannot fix all `N` temporal layers without a seam, confirming why our open-cylinder temporal
gauge + `powers_to_vacuum` limit is structurally indispensable. -/
theorem neg_ctrl_periodic_temporal_gauge_holonomy_obstruction {G : Type*} [Group G]
    (N : ℕ) (_hN : 0 < N) (g h : ℕ → G)
    (hper : h N = h 0)
    (hfix : ∀ t < N, h t * g t * (h (t + 1))⁻¹ = 1) :
    (List.ofFn fun t : Fin N => g t.val).prod = 1 := by
  have hstep : ∀ k ≤ N, h 0 * (List.ofFn fun t : Fin k => g t.val).prod * (h k)⁻¹ = 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.prod_concat]
      have hprev := ih (Nat.le_of_succ_le hk)
      have hcur := hfix k hk
      calc h 0 * ((List.ofFn fun t : Fin k => g t.val).prod * g k) * (h (k + 1))⁻¹
          = (h 0 * (List.ofFn fun t : Fin k => g t.val).prod * (h k)⁻¹) * (h k * g k * (h (k + 1))⁻¹) := by group
        _ = 1 * 1 := by rw [hprev, hcur]
        _ = 1 := one_mul 1
  have hfull := hstep N le_rfl
  rw [hper] at hfull
  calc (List.ofFn fun t : Fin N => g t.val).prod
      = (h 0)⁻¹ * (h 0 * (List.ofFn fun t : Fin N => g t.val).prod * (h 0)⁻¹) * h 0 := by group
    _ = (h 0)⁻¹ * 1 * h 0 := by rw [hfull]
    _ = 1 := by group

#print axioms su3RowTemporal_at_0284_lt_one
#print axioms su3RowTemporal_lt_one_of_le_0284
#print axioms cyl_temporal_gauge_eq_unfixed
#print axioms cyl_expect_eq_operator_chain
#print axioms cyl_cov_tendsto_spectral
#print axioms cylNeighborWeight_row_le_fourteen
#print axioms su3_cyl_heatBath_single_flip_diff
#print axioms su3_cyl_temporal_clustering
#print axioms su3_temporal_slice_autocorr_decay
#print axioms su3_temporal_plaquette_spectral_edge_at_0284
#print axioms su3_temporal_unconditional_spectral_mass_gap
#print axioms su3_temporal_unconditional_spectral_mass_gap_at_0284
#print axioms neg_ctrl_su3RowTemporal_gt_one_at_029
#print axioms neg_ctrl_unfixed_deg18_fails_at_0284
#print axioms neg_ctrl_periodic_temporal_gauge_holonomy_obstruction

end
end YangMills.SU3TemporalGap
