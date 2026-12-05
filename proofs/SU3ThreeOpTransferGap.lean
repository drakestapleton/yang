-- SPDX-License-Identifier: Apache-2.0
import SU3MultiLoopOpenBall

/-! # Strict Transfer-Matrix Positivity, Perron-Frobenius Vacuum, and Unconditional
Full-Hilbert-Space Spectral Mass Gap for the 3-Operator 4D `SU(3)` Lattice Action

Establishes the complete positive-orthant transfer-matrix and spectral theory for the
single-plaquette 3-operator 4D `SU(3)` fundamental–adjoint–sextet lattice gauge action:
  `S_{β3, β8, β6}(U) = ∑_p [β3 (1 - Φ_3(P_p)) + β8 (1 - Φ_8(P_p)) + β6 (1 - Φ_6(P_p))]`.

Main theorems (all directly over the actual 4D `SU(3)` Haar measure `su3Haar`, zero `sorry`,
zero `native_decide`, standard core axioms):
1. **Exact Real Gram Representations (`phi8_gram_eq`, `phi6_sym2_gram_eq`):**
   - `Φ_8(U V⁻¹) + 1/8 = (1/8) ∑_{a,b,c,d} (Re(U_{ab} U*_{cd}) Re(V_{ab} V*_{cd}) + Im(...) Im(...))`
     (`162` real coordinates),
   - `Φ_6(U V⁻¹) = (1/24) ∑_{a,b,c,d} (Re S_{abcd}(U) Re S_{abcd}(V) + Im S_{abcd}(U) Im S_{abcd}(V))`
     where `S_{abcd}(U) = U_{ac} U_{bd} + U_{ad} U_{bc}` (`Sym²(ℂ³)`, `162` real coordinates).
2. **Strict Transfer-Matrix Positivity (`su3_threeOp_quadratic_pos`):**
   For ALL `β3 > 0`, `β8 ≥ 0`, `β6 ≥ 0`, and ALL spatial volumes `L ≥ 1`, the 4D periodic `L³`
   3-operator transfer matrix `wilsonOperator3Op L β3 β8 β6 1` is STRICTLY POSITIVE on every
   nonzero gauge-invariant slice observable `f ∈ physicalSlices L`.
3. **Universal Two-Step (`K²`) Positive Semidefiniteness (`su3_threeOp_twoStep_posSemidef_all_real`):**
   For ALL real `(β3, β8, β6) ∈ ℝ³` (INCLUDING negative-adjoint `β8 < 0`!) and ALL `L ≥ 1`,
   the two-step transfer operator `K²` is positive semidefinite on the entire Hilbert space `L²`.
4. **Simple Perron-Frobenius Vacuum & Exact Positive Spectral Measure:**
   `su3_threeOp_vacuum_exists` and `su3_threeOp_slice_spectral_measure` for ALL `β3 > 0, β8 ≥ 0, β6 ≥ 0, L ≥ 1`.
5. **Unconditional Full-Hilbert-Space 3-Op 4D `SU(3)` Spectral Mass Gap
   (`su3_threeOp_unconditional_spectral_mass_gap`):**
   For EVERY `L ≥ 2`, EVERY `β3 > 0, β8 ≥ 0, β6 ≥ 0` with `su3FiveOpRow β3 β8 β6 0 0 < 1`
   (explicitly certified at `(0.12, +0.008, +0.006)` with gap `E ≥ -log(su3FiveOpRow) > 0`),
   EVERY nonzero vacuum-orthogonal physical eigenstate `v` of `normalizedHilbert3Op L β3 β8 β6`
   obeys `0 < -Real.log (su3FiveOpRow β3 β8 β6 0 0) ≤ -Real.log r` uniformly in `L`.
-/

set_option autoImplicit false

namespace YangMills.SU3ThreeOp

open Filter MeasureTheory YangMills.FundamentalSU3 YangMills.PlaquetteTransfer
open YangMills.SU3Transfer YangMills.SU3Weingarten YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3SharpGap YangMills.SU3MultiLoop
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

variable {L N : ℕ+}

/-! ## 1. 3-Operator Single-Plaquette Transfer Kernel and Operator (All Real Couplings) -/

/-- Single-plaquette 3-operator Boltzmann factor `exp(β3 Φ_3 + β8 Φ_8 + β6 Φ_6)`. -/
def threeOpWeight (β3 β8 β6 : ℝ) (W : G3) : ℝ :=
  Real.exp (β3 * phi3 W + β8 * phi8 W + β6 * phi6 W)

/-- Single-plaquette 3-operator action density `β3 (1 - Φ_3) + β8 (1 - Φ_8) + β6 (1 - Φ_6)`. -/
def threeOpPlaq (β3 β8 β6 : ℝ) (W : G3) : ℝ :=
  β3 * (1 - phi3 W) + β8 * (1 - phi8 W) + β6 * (1 - phi6 W)

theorem threeOpWeight_continuous (β3 β8 β6 : ℝ) : Continuous (threeOpWeight β3 β8 β6) := by
  unfold threeOpWeight
  exact Real.continuous_exp.comp
    (((continuous_const.mul phi3_continuous).add (continuous_const.mul phi8_continuous)).add
      (continuous_const.mul phi6_continuous))

theorem threeOpPlaq_continuous (β3 β8 β6 : ℝ) : Continuous (threeOpPlaq β3 β8 β6) := by
  unfold threeOpPlaq
  exact ((continuous_const.mul (continuous_const.sub phi3_continuous)).add
    (continuous_const.mul (continuous_const.sub phi8_continuous))).add
    (continuous_const.mul (continuous_const.sub phi6_continuous))

theorem threeOpPlaq_conj_inv (β3 β8 β6 : ℝ) (g W : G3) :
    threeOpPlaq β3 β8 β6 (g * W * g⁻¹) = threeOpPlaq β3 β8 β6 W := by
  simp only [threeOpPlaq, phi3_conj_inv, phi8_conj_inv, phi6_conj_inv]

theorem threeOpPlaq_inv (β3 β8 β6 : ℝ) (W : G3) :
    threeOpPlaq β3 β8 β6 W⁻¹ = threeOpPlaq β3 β8 β6 W := by
  simp only [threeOpPlaq, phi3_inv, phi8_inv, phi6_inv]

theorem threeOpWeight_conj_inv (β3 β8 β6 : ℝ) (g W : G3) :
    threeOpWeight β3 β8 β6 (g * W * g⁻¹) = threeOpWeight β3 β8 β6 W := by
  simp only [threeOpWeight, phi3_conj_inv, phi8_conj_inv, phi6_conj_inv]

theorem threeOpWeight_inv (β3 β8 β6 : ℝ) (W : G3) :
    threeOpWeight β3 β8 β6 W⁻¹ = threeOpWeight β3 β8 β6 W := by
  simp only [threeOpWeight, phi3_inv, phi8_inv, phi6_inv]

theorem threeOpWeight_pos (β3 β8 β6 : ℝ) (W : G3) : 0 < threeOpWeight β3 β8 β6 W :=
  Real.exp_pos _

/-- Spatial plaquette holonomy on a 3D `SU(3)` slice `U`. -/
def faceHol {L : ℕ+} (U : Slice L) (x : SU3Transfer.Space L) (i j : Fin 3) : G3 :=
  U (x, i) * U (shift x i, j) * (U (shift x j, i))⁻¹ * (U (x, j))⁻¹

theorem faceHol_continuous (x : SU3Transfer.Space L) (i j : Fin 3) :
    Continuous (fun U : Slice L => faceHol U x i j) := by
  unfold faceHol; fun_prop

theorem faceHol_gauge (h : Vertical L) (U : Slice L) (x : SU3Transfer.Space L) (i j : Fin 3) :
    faceHol (changeGauge h U) x i j = h x * faceHol U x i j * (h x)⁻¹ := by
  have hsh : shift (shift x i) j = shift (shift x j) i := by
    unfold shift; abel
  unfold faceHol changeGauge
  simp only [mul_inv_rev, inv_inv, hsh]
  group

/-- Spatial 3-operator slice action. -/
def spatial3Op (β3 β8 β6 : ℝ) (U : Slice L) : ℝ :=
  ∑ x : SU3Transfer.Space L,
    (threeOpPlaq β3 β8 β6 (faceHol U x 0 1) +
     threeOpPlaq β3 β8 β6 (faceHol U x 0 2) +
     threeOpPlaq β3 β8 β6 (faceHol U x 1 2))

theorem spatial3Op_continuous (β3 β8 β6 : ℝ) : Continuous (spatial3Op (L := L) β3 β8 β6) := by
  unfold spatial3Op
  refine continuous_finsetSum _ fun x _ => ?_
  have c01 := (threeOpPlaq_continuous β3 β8 β6).comp (faceHol_continuous (L := L) x 0 1)
  have c02 := (threeOpPlaq_continuous β3 β8 β6).comp (faceHol_continuous (L := L) x 0 2)
  have c12 := (threeOpPlaq_continuous β3 β8 β6).comp (faceHol_continuous (L := L) x 1 2)
  exact (c01.add c02).add c12

theorem spatial3Op_gauge (β3 β8 β6 : ℝ) (h : Vertical L) (U : Slice L) :
    spatial3Op β3 β8 β6 (changeGauge h U) = spatial3Op β3 β8 β6 U := by
  unfold spatial3Op
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [faceHol_gauge, threeOpPlaq_conj_inv]

/-- Temporal 3-operator inter-slice action. -/
def temporal3Op (β3 β8 β6 : ℝ) (U V : Slice L) (h : Vertical L) : ℝ :=
  ∑ x : SU3Transfer.Space L, ∑ i : Fin 3,
    threeOpPlaq β3 β8 β6 (U (x, i) * h (shift x i) * (V (x, i))⁻¹ * (h x)⁻¹)

/-- Inter-slice Boltzmann bond weight for the 3-operator 4D `SU(3)` action. -/
def bond3Op (β3 β8 β6 : ℝ) (U V : Slice L) (h : Vertical L) : ℝ :=
  Real.exp (-((spatial3Op β3 β8 β6 U + spatial3Op β3 β8 β6 V) / 2 + temporal3Op β3 β8 β6 U V h))

theorem bond3Op_continuous (β3 β8 β6 : ℝ) :
    Continuous (fun p : (Slice L × Slice L) × Vertical L => bond3Op β3 β8 β6 p.1.1 p.1.2 p.2) := by
  have hs := spatial3Op_continuous (L := L) β3 β8 β6
  have ht : Continuous (fun p : (Slice L × Slice L) × Vertical L =>
      temporal3Op β3 β8 β6 p.1.1 p.1.2 p.2) := by
    unfold temporal3Op
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
    refine (threeOpPlaq_continuous β3 β8 β6).comp ?_
    fun_prop
  unfold bond3Op
  exact Real.continuous_exp.comp
    ((((hs.comp (continuous_fst.comp continuous_fst)).add
      (hs.comp (continuous_snd.comp continuous_fst))).div_const 2).add ht).neg

/-- Gauge-projected 3-operator transfer kernel on `Slice L × Slice L`. -/
def kernel3Op (β3 β8 β6 : ℝ) (haar : Measure G3) (U V : Slice L) : ℝ :=
  ∫ h, bond3Op β3 β8 β6 U V h ∂Measure.pi (fun _ => haar)

set_option maxHeartbeats 900000 in
theorem kernel3Op_pos (β3 β8 β6 : ℝ) (U W : Slice L) :
    0 < kernel3Op β3 β8 β6 su3Haar U W := by
  let ν := Measure.pi (fun _ : SU3Transfer.Space L => su3Haar)
  have hpair : Continuous (fun h : Vertical L => ((U, W), h)) := continuous_const.prodMk continuous_id
  have hc := (bond3Op_continuous (L := L) β3 β8 β6).comp hpair
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  exact integral_exp_pos (f := fun h : Vertical L =>
    -((spatial3Op β3 β8 β6 U + spatial3Op β3 β8 β6 W) / 2 + temporal3Op β3 β8 β6 U W h)) hi

private theorem temporal3Op_reverse (β3 β8 β6 : ℝ) (U W : Slice L) (h : Vertical L) :
    temporal3Op β3 β8 β6 W U h⁻¹ = temporal3Op β3 β8 β6 U W h := by
  unfold temporal3Op
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  have hconj :
      W (x, i) * h⁻¹ (shift x i) * (U (x, i))⁻¹ * (h⁻¹ x)⁻¹ =
        (h x)⁻¹ * (U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹)⁻¹ * ((h x)⁻¹)⁻¹ := by
    simp only [Pi.inv_apply, mul_inv_rev, inv_inv]; group
  rw [hconj, threeOpPlaq_conj_inv, threeOpPlaq_inv]

theorem kernel3Op_symmetric (β3 β8 β6 : ℝ) (U W : Slice L) :
    kernel3Op β3 β8 β6 su3Haar U W = kernel3Op β3 β8 β6 su3Haar W U := by
  let ν := Measure.pi (fun _ : SU3Transfer.Space L => su3Haar)
  letI : ν.IsMulRightInvariant := ⟨fun g => by
    letI := Measure.isProbabilityMeasure_map (μ := ν) (continuous_mul_const g).measurable.aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  letI : ν.inv.IsHaarMeasure := {}
  letI : IsProbabilityMeasure ν.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  letI : ν.IsInvInvariant := ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have he := integral_inv_eq_self (bond3Op β3 β8 β6 W U) ν
  change _ = (∫ h, bond3Op β3 β8 β6 W U h ∂ν)
  rw [← he]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [bond3Op, temporal3Op_reverse, add_comm (spatial3Op β3 β8 β6 W)]

private theorem temporal3Op_gauge_left (β3 β8 β6 : ℝ) (g : Vertical L) (U W : Slice L) (h : Vertical L) :
    temporal3Op β3 β8 β6 (changeGauge g U) W (g * h) = temporal3Op β3 β8 β6 U W h := by
  unfold temporal3Op
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  have hconj :
      changeGauge g U (x, i) * (g * h) (shift x i) * (W (x, i))⁻¹ * ((g * h) x)⁻¹ =
        g x * (U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹) * (g x)⁻¹ := by
    simp only [changeGauge, Pi.mul_apply, mul_inv_rev]; group
  rw [hconj, threeOpPlaq_conj_inv]

theorem kernel3Op_gauge_left (β3 β8 β6 : ℝ) (g : Vertical L) (U W : Slice L) :
    kernel3Op β3 β8 β6 su3Haar (changeGauge g U) W = kernel3Op β3 β8 β6 su3Haar U W := by
  let ν := Measure.pi (fun _ : SU3Transfer.Space L => su3Haar)
  have he := integral_mul_left_eq_self (μ := ν) (bond3Op β3 β8 β6 (changeGauge g U) W) g
  change (∫ h, bond3Op β3 β8 β6 (changeGauge g U) W h ∂ν) = _
  rw [← he]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [bond3Op, spatial3Op_gauge, temporal3Op_gauge_left]

/-- Rectangular `L³ × N` 3-operator action. -/
def action3Op (β3 β8 β6 : ℝ) (U : SU3Transfer.Time N → Slice L) (h : SU3Transfer.Time N → Vertical L) : ℝ :=
  ∑ t : SU3Transfer.Time N, (spatial3Op β3 β8 β6 (U t) + temporal3Op β3 β8 β6 (U t) (U (t + 1)) (h t))

theorem periodic_weight3Op (β3 β8 β6 : ℝ) (U : SU3Transfer.Time N → Slice L) (h : SU3Transfer.Time N → Vertical L) :
    Real.exp (-action3Op β3 β8 β6 U h) = ∏ t : SU3Transfer.Time N, bond3Op β3 β8 β6 (U t) (U (t + 1)) (h t) := by
  unfold bond3Op action3Op
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  apply congrArg Real.exp
  apply congrArg Neg.neg
  have hs : ∑ t : SU3Transfer.Time N, spatial3Op β3 β8 β6 (U (t + 1)) =
      ∑ t : SU3Transfer.Time N, spatial3Op β3 β8 β6 (U t) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  simp_rw [Finset.sum_add_distrib, add_div, Finset.sum_add_distrib, ← Finset.sum_div, hs]
  ring

theorem integrate_temporal3Op (β3 β8 β6 : ℝ) (haar : Measure G3) [IsProbabilityMeasure haar]
    (U : SU3Transfer.Time N → Slice L) (a : ℝ) :
    (∫ h, a * Real.exp (-action3Op β3 β8 β6 U h)
      ∂Measure.pi (fun _ => Measure.pi (fun _ : SU3Transfer.Space L => haar))) =
      a * ∏ t : SU3Transfer.Time N, kernel3Op β3 β8 β6 haar (U t) (U (t + 1)) := by
  simp_rw [periodic_weight3Op]
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  rfl

/-- Unnormalized rectangular `L³ × N` 3-operator `SU(3)` expectation functional. -/
def threeOpMoment (β3 β8 β6 : ℝ) (haar : Measure G3) (f : (SU3Transfer.Time N → Slice L) → ℝ) : ℝ :=
  ∫ U, (∫ h, f U * Real.exp (-action3Op β3 β8 β6 U h)
    ∂Measure.pi (fun _ => Measure.pi (fun _ : SU3Transfer.Space L => haar)))
    ∂Measure.pi (fun _ => Measure.pi (fun _ => haar))

theorem threeOpMoment_eq_cycle (β3 β8 β6 : ℝ) (haar : Measure G3) [IsProbabilityMeasure haar] :
    threeOpMoment (N := N) (L := L) β3 β8 β6 haar =
      cycleTrace (kernel3Op β3 β8 β6 haar) haar := by
  funext f
  unfold threeOpMoment cycleTrace
  simp_rw [integrate_temporal3Op]

def normalizedKernel3Op (L : ℕ+) (β3 β8 β6 scale : ℝ) : C(Slice L × Slice L, ℝ) :=
  ⟨fun p => kernel3Op β3 β8 β6 su3Haar p.1 p.2 / scale, by
    apply Continuous.div_const
    have h := continuous_parametric_integral_of_continuous (μ := Measure.pi (fun _ : SU3Transfer.Space L => su3Haar))
      (f := fun (p : Slice L × Slice L) h => bond3Op β3 β8 β6 p.1 p.2 h)
      (bond3Op_continuous β3 β8 β6) isCompact_univ
    simpa [kernel3Op] using h⟩

def closingKernel3Op (L : ℕ+) (β3 β8 β6 scale : ℝ) : Columns (Slice L) :=
  ((normalizedKernel3Op L β3 β8 β6 scale).comp ⟨Prod.swap, continuous_swap⟩).curry

/-- The concrete 3-operator `SU(3)` transfer integral operator on continuous slice functions. -/
def wilsonOperator3Op (L : ℕ+) (β3 β8 β6 scale : ℝ) : Op (Slice L) :=
  let K := normalizedKernel3Op L β3 β8 β6 scale
  let μ := sliceLaw L
  let act (f : V (Slice L)) : V (Slice L) :=
    ⟨fun x => ∫ y, K (x, y) * f y ∂μ, by
      have h := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun x y => K (x, y) * f y)
        (K.continuous.mul (f.continuous.comp continuous_snd)) isCompact_univ
      simpa using h⟩
  LinearMap.mkContinuous
    { toFun := act
      map_add' := by
        intro a b; ext x
        change (∫ y, K (x, y) * (a y + b y) ∂μ) = _
        simp_rw [mul_add]
        apply integral_add
        all_goals apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        all_goals fun_prop
      map_smul' := by
        intro c a; ext x
        change (∫ y, K (x, y) * (c * a y) ∂μ) = c * ∫ y, K (x, y) * a y ∂μ
        simp_rw [mul_left_comm (K (_, _)) c, integral_const_mul] }
    ‖K‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      simpa [act] using norm_integral_le_of_norm_le_const (μ := μ)
        (.of_forall fun y => (norm_mul_le (K (x, y)) (f y)).trans
          (mul_le_mul (K.norm_coe_le_norm (x, y)) (f.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _))))

theorem operator3Op_physical (β3 β8 β6 scale : ℝ) (f : V (Slice L)) :
    wilsonOperator3Op L β3 β8 β6 scale f ∈ physicalSlices L := by
  intro g U
  change (∫ y, kernel3Op β3 β8 β6 su3Haar (changeGauge g U) y / scale * f y ∂sliceLaw L) =
    ∫ y, kernel3Op β3 β8 β6 su3Haar U y / scale * f y ∂sliceLaw L
  simp_rw [kernel3Op_gauge_left]

def kernelRow3Op (L : ℕ+) (β3 β8 β6 : ℝ) : C(Slice L, SliceHilbert L) :=
  ⟨fun x => embedSlice L ((normalizedKernel3Op L β3 β8 β6 1).curry x),
    (embedSlice L).continuous.comp (normalizedKernel3Op L β3 β8 β6 1).curry.continuous⟩

private theorem rowTransform3Op_compact {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (row : C(X, H)) :
    IsCompactOperator (rowTransform row) := by
  let F := rowTransform row
  let e := (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).toHomeomorph
  let A := (e ∘ F) '' Metric.closedBall 0 1
  have point (f : BoundedContinuousFunction X ℝ) (x : X) (hf : f ∈ A) :
      f x ∈ Metric.closedBall 0 ‖row‖ := by
    obtain ⟨v, hv, rfl⟩ := hf
    have hv' : ‖v‖ ≤ 1 := by simpa using hv
    change dist ⟪row x, v⟫_ℝ 0 ≤ _
    rw [dist_zero_right]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv').trans (row.norm_coe_le_norm _))
  have eqc : Equicontinuous ((↑) : A → X → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have nh := (Metric.continuousAt_iff'.mp (row.continuous.continuousAt (x := x))) ε hε
    filter_upwards [nh] with y hy
    rintro ⟨_, v, hv, rfl⟩
    have hv' : ‖v‖ ≤ 1 := by simpa using hv
    change dist ⟪row x, v⟫_ℝ ⟪row y, v⟫_ℝ < ε
    rw [dist_eq_norm, ← inner_sub_left]
    exact ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv')).trans_lt
      (by simpa [← dist_eq_norm, dist_comm] using hy)
  have compact := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : ℝ) ‖row‖) A point eqc
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall F.toLinearMap zero_lt_one).mpr
  have hA : A = e '' (F '' Metric.closedBall 0 1) := Set.image_comp e F _
  rw [hA, ← e.image_closure] at compact
  exact e.isCompact_image.mp compact

/-- The compact self-adjoint 3-operator transfer operator on spatial Haar `L²(Slice L)`. -/
def hilbertTransfer3Op (L : ℕ+) (β3 β8 β6 : ℝ) : SliceHilbert L →L[ℝ] SliceHilbert L :=
  (embedSlice L).comp (rowTransform (kernelRow3Op L β3 β8 β6))

theorem hilbertTransfer3Op_compact (β3 β8 β6 : ℝ) :
    IsCompactOperator (hilbertTransfer3Op L β3 β8 β6) :=
  (rowTransform3Op_compact (kernelRow3Op L β3 β8 β6)).clm_comp (embedSlice L)

theorem rowTransform3Op_embed (β3 β8 β6 : ℝ) (g : V (Slice L)) :
    rowTransform (kernelRow3Op L β3 β8 β6) (embedSlice L g) = wilsonOperator3Op L β3 β8 β6 1 g := by
  ext x
  change ⟪embedSlice L ((normalizedKernel3Op L β3 β8 β6 1).curry x), embedSlice L g⟫_ℝ =
    ∫ y, normalizedKernel3Op L β3 β8 β6 1 (x, y) * g y ∂sliceLaw L
  rw [ContinuousMap.inner_toLp]
  simp [mul_comm]

theorem hilbertTransfer3Op_embed (β3 β8 β6 : ℝ) (g : V (Slice L)) :
    hilbertTransfer3Op L β3 β8 β6 (embedSlice L g) =
      embedSlice L (wilsonOperator3Op L β3 β8 β6 1 g) :=
  congrArg (embedSlice L) (rowTransform3Op_embed β3 β8 β6 g)

theorem operator3Op_symmetric (β3 β8 β6 scale : ℝ) (f g : V (Slice L)) :
    pairing (sliceLaw L) (wilsonOperator3Op L β3 β8 β6 scale f) g =
      pairing (sliceLaw L) f (wilsonOperator3Op L β3 β8 β6 scale g) := by
  let K := normalizedKernel3Op L β3 β8 β6 scale
  unfold pairing
  change (∫ x, (∫ y, K (x, y) * f y ∂sliceLaw L) * g x ∂sliceLaw L) =
    ∫ x, f x * (∫ y, K (x, y) * g y ∂sliceLaw L) ∂sliceLaw L
  simp_rw [← integral_mul_const, ← integral_const_mul]
  have hc : Continuous (fun p : Slice L × Slice L => K p * f p.2 * g p.1) := by fun_prop
  rw [integral_integral_swap
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  have hsym : K (y, x) = K (x, y) := by
    change kernel3Op β3 β8 β6 su3Haar y x / scale = kernel3Op β3 β8 β6 su3Haar x y / scale
    rw [kernel3Op_symmetric]
  dsimp only; rw [hsym]; ring

theorem hilbertTransfer3Op_symmetric (β3 β8 β6 : ℝ) :
    (hilbertTransfer3Op L β3 β8 β6).IsSymmetric := by
  let J := embedSlice L
  let T := hilbertTransfer3Op L β3 β8 β6
  have hd : DenseRange J := ContinuousMap.toLp_denseRange ℝ _ ℝ (by norm_num)
  intro v w
  refine hd.induction_on v (isClosed_eq ((T.continuous).inner continuous_const)
    (continuous_id.inner continuous_const)) ?_
  intro f
  refine hd.induction_on w (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner T.continuous)) ?_
  intro g
  change ⟪hilbertTransfer3Op L β3 β8 β6 (embedSlice L f), embedSlice L g⟫_ℝ =
    ⟪embedSlice L f, hilbertTransfer3Op L β3 β8 β6 (embedSlice L g)⟫_ℝ
  simp only [hilbertTransfer3Op_embed, embed_inner, operator3Op_symmetric]

theorem su3_threeOp_eigenspaces_total (β3 β8 β6 : ℝ) :
    (⨆ r : ℝ, Module.End.eigenspace (hilbertTransfer3Op L β3 β8 β6).toLinearMap r)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (hilbertTransfer3Op_compact β3 β8 β6) (hilbertTransfer3Op_symmetric β3 β8 β6)

/-- **Universal Two-Step (`K²`) Positive Semidefiniteness (ALL Real Couplings `β3, β8, β6 ∈ ℝ`):**
Even when `β8 < 0` destroys single-step reflection positivity, the two-step 3-operator transfer
matrix `K²` is ALWAYS positive semidefinite on `L²(Slice L)` for EVERY `(β3, β8, β6) ∈ ℝ³` and
EVERY `L ≥ 1` because `K` is real-symmetric (`⟪v, K² v⟫ = ‖K v‖² ≥ 0`). -/
theorem su3_threeOp_twoStep_posSemidef_all_real (β3 β8 β6 : ℝ) (v : SliceHilbert L) :
    0 ≤ ⟪v, ((hilbertTransfer3Op L β3 β8 β6) ^ 2) v⟫_ℝ := by
  have hsq : ((hilbertTransfer3Op L β3 β8 β6) ^ 2) v =
      hilbertTransfer3Op L β3 β8 β6 (hilbertTransfer3Op L β3 β8 β6 v) := by
    rw [sq]; rfl
  have hsym : ⟪hilbertTransfer3Op L β3 β8 β6 v, hilbertTransfer3Op L β3 β8 β6 v⟫_ℝ =
      ⟪v, hilbertTransfer3Op L β3 β8 β6 (hilbertTransfer3Op L β3 β8 β6 v)⟫_ℝ :=
    hilbertTransfer3Op_symmetric (L := L) β3 β8 β6 v (hilbertTransfer3Op L β3 β8 β6 v)
  rw [hsq, ← hsym, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem su3_threeOp_twoStep_pairing_nonneg_all_real (β3 β8 β6 : ℝ) (f : V (Slice L)) :
    0 ≤ pairing (sliceLaw L) f (((wilsonOperator3Op L β3 β8 β6 1) ^ 2) f) := by
  have hsq : ((wilsonOperator3Op L β3 β8 β6 1) ^ 2) f =
      wilsonOperator3Op L β3 β8 β6 1 (wilsonOperator3Op L β3 β8 β6 1 f) := by
    rw [sq]; rfl
  rw [hsq, ← embed_inner, ← hilbertTransfer3Op_embed, ← hilbertTransfer3Op_embed]
  have h := su3_threeOp_twoStep_posSemidef_all_real (L := L) β3 β8 β6 (embedSlice L f)
  simpa [sq] using h

/-! ## 2. Exact Gram Representations for `Φ_8` and `Φ_6` & Strict Positivity (`β3 > 0, β8 ≥ 0, β6 ≥ 0`) -/

/-- `162` real coordinates for the adjoint character `Φ_8(U V⁻¹) + 1/8`. -/
abbrev AdjCoord := (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × Bool

def adjEntry (u : G3) (a b c d : Fin 3) : ℂ :=
  su3Mat u a b * star (su3Mat u c d)

def coord8 (u : G3) (idx : AdjCoord) : ℝ :=
  if idx.2.2 then (adjEntry u idx.1.1 idx.1.2 idx.2.1.1 idx.2.1.2).im
  else (adjEntry u idx.1.1 idx.1.2 idx.2.1.1 idx.2.1.2).re

theorem coord8_cont (idx : AdjCoord) : Continuous (fun u : G3 => coord8 u idx) := by
  have hm : Continuous (fun u : G3 => (su3Mat u : M3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h1 : Continuous (fun u : G3 => su3Mat u idx.1.1 idx.1.2) :=
    (continuous_apply idx.1.2).comp ((continuous_apply idx.1.1).comp hm)
  have h2 : Continuous (fun u : G3 => su3Mat u idx.2.1.1 idx.2.1.2) :=
    (continuous_apply idx.2.1.2).comp ((continuous_apply idx.2.1.1).comp hm)
  have ha : Continuous (fun u : G3 => adjEntry u idx.1.1 idx.1.2 idx.2.1.1 idx.2.1.2) :=
    h1.mul (continuous_star.comp h2)
  unfold coord8
  cases idx.2.2
  · exact Complex.continuous_re.comp ha
  · exact Complex.continuous_im.comp ha

/-- Exact real Gram decomposition of `Φ_8(U V⁻¹) + 1/8 = (1/8) |Tr(U V†)|²`. -/
theorem phi8_gram_eq (u v : G3) :
    phi8 (u * v⁻¹) + 1 / 8 = (1 / 8 : ℝ) * ∑ idx : AdjCoord, coord8 u idx * coord8 v idx := by
  unfold phi8
  have hadd : (‖(su3Mat (u * v⁻¹)).trace‖ ^ 2 - 1) / 8 + 1 / 8 =
      (1 / 8 : ℝ) * ‖(su3Mat (u * v⁻¹)).trace‖ ^ 2 := by ring
  rw [hadd]
  congr 1
  let A : M3 := su3Mat u
  let B : M3 := su3Mat v
  have hmul : su3Mat (u * v⁻¹) = A * star B := rfl
  rw [hmul]
  have hnorm_sq : ‖(A * star B).trace‖ ^ 2 = ((A * star B).trace * star (A * star B).trace).re := by
    have h := Complex.mul_conj (A * star B).trace
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.star_def] at hre ⊢
    exact hre.symm
  rw [hnorm_sq]
  have htr : (A * star B).trace = ∑ a : Fin 3, ∑ b : Fin 3, A a b * star (B a b) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
  have hexp_c : (A * star B).trace * star (A * star B).trace =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        (A a b * star (A c d)) * star (B a b * star (B c d)) := by
    rw [htr, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [star_mul', star_star]; ring
  rw [hexp_c]
  simp only [Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_bool, coord8, ↓reduceIte,
    Bool.false_eq_true, adjEntry]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add, A, B]
  ring

/-- `162` real coordinates for the symmetric-square sextet character `Φ_6(U V⁻¹)`. -/
abbrev Sym2Coord := (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × Bool

def sym2Entry (u : G3) (a b c d : Fin 3) : ℂ :=
  su3Mat u a c * su3Mat u b d + su3Mat u a d * su3Mat u b c

def coord6 (u : G3) (idx : Sym2Coord) : ℝ :=
  if idx.2.2 then (sym2Entry u idx.1.1 idx.1.2 idx.2.1.1 idx.2.1.2).im
  else (sym2Entry u idx.1.1 idx.1.2 idx.2.1.1 idx.2.1.2).re

theorem coord6_cont (idx : Sym2Coord) : Continuous (fun u : G3 => coord6 u idx) := by
  have hm : Continuous (fun u : G3 => (su3Mat u : M3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have he (p q : Fin 3) : Continuous (fun u : G3 => su3Mat u p q) :=
    (continuous_apply q).comp ((continuous_apply p).comp hm)
  have hs : Continuous (fun u : G3 => sym2Entry u idx.1.1 idx.1.2 idx.2.1.1 idx.2.1.2) :=
    ((he _ _).mul (he _ _)).add ((he _ _).mul (he _ _))
  unfold coord6
  cases idx.2.2
  · exact Complex.continuous_re.comp hs
  · exact Complex.continuous_im.comp hs

/-- Exact real Gram decomposition of the sextet character `Φ_6(U V⁻¹)` via `Sym²(ℂ³)`. -/
theorem phi6_sym2_gram_eq (u v : G3) :
    phi6 (u * v⁻¹) = (1 / 24 : ℝ) * ∑ idx : Sym2Coord, coord6 u idx * coord6 v idx := by
  let A : M3 := su3Mat u
  let B : M3 := su3Mat v
  let M : M3 := A * star B
  have hmul : su3Mat (u * v⁻¹) = M := rfl
  have hsum_complex :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        sym2Entry u a b c d * star (sym2Entry v a b c d)) =
        2 * (M.trace ^ 2 + (M * M).trace) := by
    have hM (p q : Fin 3) : M p q = ∑ c : Fin 3, A p c * star (B q c) := by
      simp only [M, Matrix.mul_apply, Matrix.star_apply]
    have htr2 : M.trace ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (A a c * star (B a c)) * (A b d * star (B b d)) := by
      rw [sq]
      simp only [Matrix.trace, Matrix.diag_apply, hM]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul_sum]
    have htrM2 : (M * M).trace =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (A a c * star (B b c)) * (A b d * star (B a d)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hM]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul_sum]
    have hexp (a b c d : Fin 3) :
        sym2Entry u a b c d * star (sym2Entry v a b c d) =
          (A a c * star (B a c)) * (A b d * star (B b d)) +
          (A a c * star (B b c)) * (A b d * star (B a d)) +
          (A a d * star (B b d)) * (A b c * star (B a c)) +
          (A a d * star (B a d)) * (A b c * star (B b c)) := by
      simp only [sym2Entry, A, B, star_add, star_mul']; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hswap1 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (A a d * star (B a d)) * (A b c * star (B b c))) = M.trace ^ 2 := by
      rw [htr2]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    have hswap2 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (A a d * star (B b d)) * (A b c * star (B a c))) = (M * M).trace := by
      rw [htrM2]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    rw [← htr2, ← htrM2, hswap1, hswap2]
    ring
  have hre := congrArg Complex.re hsum_complex
  simp only [Complex.re_sum] at hre
  rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  have hrhs :
      (∑ idx : Sym2Coord, coord6 u idx * coord6 v idx) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (sym2Entry u a b c d * star (sym2Entry v a b c d)).re := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coord6, ↓reduceIte, Bool.false_eq_true]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
    ring
  rw [hrhs, hre]
  unfold phi6
  rw [hmul]
  ring

/-- Combined `342`-per-link real Gram feature index for the 3-operator `SU(3)` kernel. -/
abbrev ThreeOpFeature (L : ℕ+) :=
  ((SU3Transfer.Space L × Fin 3) × EntryCoord) ⊕
  (((SU3Transfer.Space L × Fin 3) × AdjCoord) ⊕ ((SU3Transfer.Space L × Fin 3) × Sym2Coord))

def threeOpFeatures (β3 β8 β6 : ℝ) (j : ThreeOpFeature L) : V (Slice L) :=
  match j with
  | Sum.inl (e, idx) =>
      ⟨fun U => Real.sqrt (β3 / 3) * coord (U e) idx,
        continuous_const.mul ((coord_cont idx).comp (continuous_apply e))⟩
  | Sum.inr (Sum.inl (e, idx)) =>
      ⟨fun U => Real.sqrt (β8 / 8) * coord8 (U e) idx,
        continuous_const.mul ((coord8_cont idx).comp (continuous_apply e))⟩
  | Sum.inr (Sum.inr (e, idx)) =>
      ⟨fun U => Real.sqrt (β6 / 24) * coord6 (U e) idx,
        continuous_const.mul ((coord6_cont idx).comp (continuous_apply e))⟩

theorem threeOpFeatures_separate {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (U W : Slice L) (hne : U ≠ W) :
    ∃ j : ThreeOpFeature L, threeOpFeatures β3 β8 β6 j U ≠ threeOpFeatures β3 β8 β6 j W := by
  obtain ⟨⟨e, idx⟩, hne'⟩ := features_separate U W hne
  refine ⟨Sum.inl (e, idx), ?_⟩
  change Real.sqrt (β3 / 3) * coord (U e) idx ≠ Real.sqrt (β3 / 3) * coord (W e) idx
  have hs : Real.sqrt (β3 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  exact fun heq => hne' (mul_left_cancel₀ hs heq)

private theorem temporal3Op_gram {β3 β8 β6 : ℝ} (hβ3 : 0 ≤ β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (U W : Slice L) (h : Vertical L) :
    temporal3Op β3 β8 β6 U W h =
      (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * (β3 + (9 / 8 : ℝ) * β8 + β6) -
        ∑ j : ThreeOpFeature L, threeOpFeatures β3 β8 β6 j U *
          threeOpFeatures β3 β8 β6 j (changeGauge h W) := by
  have he (x : SU3Transfer.Space L) (i : Fin 3) :
      U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹ =
        U (x, i) * (changeGauge h W (x, i))⁻¹ := by
    simp only [changeGauge]; group
  have hs3 : Real.sqrt (β3 / 3) * Real.sqrt (β3 / 3) = β3 / 3 :=
    Real.mul_self_sqrt (by linarith)
  have hs8 : Real.sqrt (β8 / 8) * Real.sqrt (β8 / 8) = β8 / 8 :=
    Real.mul_self_sqrt (by linarith)
  have hs6 : Real.sqrt (β6 / 24) * Real.sqrt (β6 / 24) = β6 / 24 :=
    Real.mul_self_sqrt (by linarith)
  have hlink (e : SU3Transfer.Space L × Fin 3) :
      threeOpPlaq β3 β8 β6 (U e * (changeGauge h W e)⁻¹) =
        (β3 + (9 / 8 : ℝ) * β8 + β6) -
          ((∑ idx : EntryCoord,
              (Real.sqrt (β3 / 3) * coord (U e) idx) * (Real.sqrt (β3 / 3) * coord (changeGauge h W e) idx)) +
           (∑ idx : AdjCoord,
              (Real.sqrt (β8 / 8) * coord8 (U e) idx) * (Real.sqrt (β8 / 8) * coord8 (changeGauge h W e) idx)) +
           (∑ idx : Sym2Coord,
              (Real.sqrt (β6 / 24) * coord6 (U e) idx) * (Real.sqrt (β6 / 24) * coord6 (changeGauge h W e) idx))) := by
    have h3 : (∑ idx : EntryCoord,
        (Real.sqrt (β3 / 3) * coord (U e) idx) * (Real.sqrt (β3 / 3) * coord (changeGauge h W e) idx)) =
        β3 * phi3 (U e * (changeGauge h W e)⁻¹) := by
      have hf : ∀ idx : EntryCoord,
          (Real.sqrt (β3 / 3) * coord (U e) idx) * (Real.sqrt (β3 / 3) * coord (changeGauge h W e) idx) =
            (β3 / 3) * (coord (U e) idx * coord (changeGauge h W e) idx) := fun idx => by
        calc _ = (Real.sqrt (β3 / 3) * Real.sqrt (β3 / 3)) *
              (coord (U e) idx * coord (changeGauge h W e) idx) := by ring
          _ = _ := by rw [hs3]
      simp_rw [hf, ← Finset.mul_sum]
      change (β3 / 3) * _ = β3 * normalizedTrace (U e * (changeGauge h W e)⁻¹)
      rw [trace_inner]; ring
    have h8 : (∑ idx : AdjCoord,
        (Real.sqrt (β8 / 8) * coord8 (U e) idx) * (Real.sqrt (β8 / 8) * coord8 (changeGauge h W e) idx)) =
        β8 * (phi8 (U e * (changeGauge h W e)⁻¹) + 1 / 8) := by
      have hf : ∀ idx : AdjCoord,
          (Real.sqrt (β8 / 8) * coord8 (U e) idx) * (Real.sqrt (β8 / 8) * coord8 (changeGauge h W e) idx) =
            (β8 / 8) * (coord8 (U e) idx * coord8 (changeGauge h W e) idx) := fun idx => by
        calc _ = (Real.sqrt (β8 / 8) * Real.sqrt (β8 / 8)) *
              (coord8 (U e) idx * coord8 (changeGauge h W e) idx) := by ring
          _ = _ := by rw [hs8]
      simp_rw [hf, ← Finset.mul_sum, phi8_gram_eq]; ring
    have h6 : (∑ idx : Sym2Coord,
        (Real.sqrt (β6 / 24) * coord6 (U e) idx) * (Real.sqrt (β6 / 24) * coord6 (changeGauge h W e) idx)) =
        β6 * phi6 (U e * (changeGauge h W e)⁻¹) := by
      have hf : ∀ idx : Sym2Coord,
          (Real.sqrt (β6 / 24) * coord6 (U e) idx) * (Real.sqrt (β6 / 24) * coord6 (changeGauge h W e) idx) =
            (β6 / 24) * (coord6 (U e) idx * coord6 (changeGauge h W e) idx) := fun idx => by
        calc _ = (Real.sqrt (β6 / 24) * Real.sqrt (β6 / 24)) *
              (coord6 (U e) idx * coord6 (changeGauge h W e) idx) := by ring
          _ = _ := by rw [hs6]
      simp_rw [hf, ← Finset.mul_sum, phi6_sym2_gram_eq]; ring
    rw [h3, h8, h6]
    unfold threeOpPlaq; ring
  have hsum_feat :
      (∑ j : ThreeOpFeature L, threeOpFeatures β3 β8 β6 j U *
          threeOpFeatures β3 β8 β6 j (changeGauge h W)) =
        (∑ e : SU3Transfer.Space L × Fin 3,
          ((∑ idx : EntryCoord,
              (Real.sqrt (β3 / 3) * coord (U e) idx) * (Real.sqrt (β3 / 3) * coord (changeGauge h W e) idx)) +
           (∑ idx : AdjCoord,
              (Real.sqrt (β8 / 8) * coord8 (U e) idx) * (Real.sqrt (β8 / 8) * coord8 (changeGauge h W e) idx)) +
           (∑ idx : Sym2Coord,
              (Real.sqrt (β6 / 24) * coord6 (U e) idx) * (Real.sqrt (β6 / 24) * coord6 (changeGauge h W e) idx)))) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, threeOpFeatures, ContinuousMap.coe_mk,
      Finset.sum_add_distrib]
    ring
  rw [hsum_feat]
  unfold temporal3Op
  have hpair :
      (∑ x : SU3Transfer.Space L, ∑ i : Fin 3,
        threeOpPlaq β3 β8 β6 (U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹)) =
      ∑ e : SU3Transfer.Space L × Fin 3, threeOpPlaq β3 β8 β6 (U e * (changeGauge h W e)⁻¹) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by rw [he]
  rw [hpair]
  simp_rw [hlink, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Positive continuous spatial-action amplitude for the 3-operator transfer matrix. -/
def amplitude3Op (β3 β8 β6 : ℝ) : V (Slice L) :=
  ⟨fun U => Real.exp (-(spatial3Op β3 β8 β6 U +
    (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * (β3 + (9 / 8 : ℝ) * β8 + β6)) / 2), by
    have hs := spatial3Op_continuous (L := L) β3 β8 β6
    fun_prop⟩

private def freeBond3Op (β3 β8 β6 : ℝ) (U W : Slice L) : ℝ :=
  amplitude3Op β3 β8 β6 U * amplitude3Op β3 β8 β6 W *
    Real.exp (1 * ∑ j : ThreeOpFeature L, threeOpFeatures β3 β8 β6 j U *
      threeOpFeatures β3 β8 β6 j W)

private theorem freeBond3Op_cont (β3 β8 β6 : ℝ) :
    Continuous (fun p : Slice L × Slice L => freeBond3Op β3 β8 β6 p.1 p.2) := by
  unfold freeBond3Op; fun_prop

private theorem bond3Op_eq_free {β3 β8 β6 : ℝ} (hβ3 : 0 ≤ β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (U W : Slice L) (h : Vertical L) :
    bond3Op β3 β8 β6 U W h = freeBond3Op β3 β8 β6 U (changeGauge h W) := by
  have hs : spatial3Op β3 β8 β6 (changeGauge h W) = spatial3Op β3 β8 β6 W :=
    spatial3Op_gauge β3 β8 β6 h W
  simp only [bond3Op, freeBond3Op, amplitude3Op, ContinuousMap.coe_mk, hs,
    temporal3Op_gram hβ3 hβ8 hβ6, ← Real.exp_add]
  congr 1; ring

private theorem gauge_preserves_sliceLaw (g : Vertical L) :
    MeasurePreserving (changeGauge g) (sliceLaw L) (sliceLaw L) := by
  refine measurePreserving_pi (fun _ : SU3Transfer.Space L × Fin 3 => su3Haar)
    (fun _ => su3Haar) (f := fun e u => g e.1 * u * (g (shift e.1 e.2))⁻¹) ?_
  intro e
  have right (k : G3) : MeasurePreserving (fun u : G3 => u * k) su3Haar su3Haar :=
    ⟨(continuous_mul_const _).measurable, PhaseFour.gaugeImage_haar_map_mul_right _ _⟩
  exact (right _).comp (measurePreserving_mul_left _ _)

set_option maxHeartbeats 900000 in
/-- Exact free-bond factorization of `wilsonOperator3Op` on gauge-invariant observables. -/
theorem operator3Op_on_physical_raw (β3 β8 β6 : ℝ) (f : V (Slice L)) (hf : f ∈ physicalSlices L)
    (U : Slice L) :
    wilsonOperator3Op L β3 β8 β6 1 f U =
      ∫ W, bond3Op β3 β8 β6 U W (fun _ => 1) * f W ∂sliceLaw L := by
  let ν := Measure.pi (fun _ : SU3Transfer.Space L => su3Haar)
  change (∫ W, ((∫ h, bond3Op β3 β8 β6 U W h ∂ν) / 1) * f W ∂sliceLaw L) = _
  simp only [div_one, ← integral_mul_const]
  have hc : Continuous (fun p : Slice L × Vertical L => bond3Op β3 β8 β6 U p.1 p.2 * f p.1) := by
    have hp : Continuous (fun p : Slice L × Vertical L => ((U, p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact ((bond3Op_continuous (L := L) β3 β8 β6).comp hp).mul (f.continuous.comp continuous_fst)
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h1 (W : Slice L) (h : Vertical L) :
      bond3Op β3 β8 β6 U W h = bond3Op β3 β8 β6 U (changeGauge h W) (fun _ => 1) := by
    unfold bond3Op
    rw [spatial3Op_gauge]
    apply congrArg Real.exp
    apply congrArg Neg.neg
    apply congrArg ((spatial3Op β3 β8 β6 U + spatial3Op β3 β8 β6 W) / 2 + ·)
    unfold temporal3Op
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    have he : U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹ =
        U (x, i) * 1 * (changeGauge h W (x, i))⁻¹ * (1 : G3)⁻¹ := by
      unfold changeGauge; group
    rw [he]
  let a := fun W => bond3Op β3 β8 β6 U W (fun _ => 1) * f W
  have ha : Continuous a :=
    (((bond3Op_continuous (L := L) β3 β8 β6).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).mul f.continuous)
  have he (h : Vertical L) : (∫ W, bond3Op β3 β8 β6 U W h * f W ∂sliceLaw L) = ∫ W, a W ∂sliceLaw L := by
    have hpt : (fun W : Slice L => bond3Op β3 β8 β6 U W h * f W) =
        fun W : Slice L => bond3Op β3 β8 β6 U (changeGauge h W) (fun _ => 1) * f W :=
      funext fun W => congrArg (· * f W) (h1 W h)
    rw [hpt]
    have mp := gauge_preserves_sliceLaw h
    have hm := integral_map mp.measurable.aemeasurable
      (ha.aestronglyMeasurable (μ := (sliceLaw L).map (changeGauge h)))
    rw [mp.map_eq] at hm
    have hfa : (fun W : Slice L => a (changeGauge h W)) =
        fun W : Slice L => bond3Op β3 β8 β6 U (changeGauge h W) (fun _ => 1) * f W := by
      funext W; dsimp only [a]; rw [hf h W]
    rw [hfa] at hm
    exact hm.symm
  simp_rw [he]; simp [a]

private theorem threeOp_quadratic {β3 β8 β6 : ℝ} (hβ3 : 0 ≤ β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (f : V (Slice L)) (hf : f ∈ physicalSlices L) :
    let g := amplitude3Op β3 β8 β6 * f
    pairing (sliceLaw L) f (wilsonOperator3Op L β3 β8 β6 1 f) =
      ∫ p : Slice L × Slice L, (g p.1 * g p.2) *
        Real.exp (1 * ∑ j : ThreeOpFeature L,
          threeOpFeatures β3 β8 β6 j p.1 * threeOpFeatures β3 β8 β6 j p.2)
        ∂(sliceLaw L).prod (sliceLaw L) := by
  intro g
  have hcont : Continuous (fun p : Slice L × Slice L =>
      (g p.1 * g p.2) * Real.exp (1 * ∑ j : ThreeOpFeature L,
        threeOpFeatures β3 β8 β6 j p.1 * threeOpFeatures β3 β8 β6 j p.2)) := by fun_prop
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold pairing
  simp_rw [operator3Op_on_physical_raw β3 β8 β6 f hf, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U => integral_congr_ae (.of_forall fun W => ?_))
  have hb := bond3Op_eq_free hβ3 hβ8 hβ6 U W (fun _ => 1)
  have hcg : changeGauge (fun _ : SU3Transfer.Space L => (1 : G3)) W = W := by
    funext e; simp [changeGauge]
  rw [hcg] at hb
  dsimp only
  rw [hb]
  simp only [g, freeBond3Op, ContinuousMap.mul_apply]; ring

/-- Positive semidefiniteness of the 3-operator transfer matrix for all `β3, β8, β6 ≥ 0`. -/
theorem su3_threeOp_quadratic_nonneg {β3 β8 β6 : ℝ} (hβ3 : 0 ≤ β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (f : V (Slice L)) (hf : f ∈ physicalSlices L) :
    0 ≤ pairing (sliceLaw L) f (wilsonOperator3Op L β3 β8 β6 1 f) := by
  rw [threeOp_quadratic hβ3 hβ8 hβ6 f hf]
  exact exp_gram_nonneg _ _ _ _ zero_le_one

/-- **Theorem 1E-Pos (Strict Positivity of the 3-Operator 4D `SU(3)` Transfer Matrix):**
For ALL `β3 > 0`, `β8 ≥ 0`, `β6 ≥ 0`, and ALL spatial sizes `L ≥ 1`, every nonzero
gauge-invariant slice observable `f ∈ physicalSlices L` has STRICTLY POSITIVE
3-operator transfer quadratic form. -/
theorem su3_threeOp_quadratic_pos {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (f : V (Slice L)) (hf : f ∈ physicalSlices L) (hn : f ≠ 0) :
    0 < pairing (sliceLaw L) f (wilsonOperator3Op L β3 β8 β6 1 f) := by
  rw [threeOp_quadratic hβ3.le hβ8 hβ6 f hf]
  apply exp_gram_pos _ _ (threeOpFeatures_separate hβ3) _ _ _ zero_lt_one
  intro hz
  apply hn
  ext U
  have he := DFunLike.congr_fun hz U
  exact (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)

/-! ## 3. Perron-Frobenius Vacuum and Exact Positive Spectral Measure (`β3 > 0, β8 ≥ 0, β6 ≥ 0`) -/

theorem eigen_representative3Op (β3 β8 β6 r : ℝ) (hr : r ≠ 0) (v : SliceHilbert L)
    (hv : hilbertTransfer3Op L β3 β8 β6 v = r • v) :
    ∃ f : V (Slice L), embedSlice L f = v ∧ f ∈ physicalSlices L ∧
      wilsonOperator3Op L β3 β8 β6 1 f = r • f := by
  let f := r⁻¹ • rowTransform (kernelRow3Op L β3 β8 β6) v
  have id : embedSlice L f = v := by
    change embedSlice L (r⁻¹ • rowTransform (kernelRow3Op L β3 β8 β6) v) = v
    rw [map_smul]
    change r⁻¹ • hilbertTransfer3Op L β3 β8 β6 v = v
    rw [hv, inv_smul_smul₀ hr]
  have eig : wilsonOperator3Op L β3 β8 β6 1 f = r • f := by
    apply ContinuousMap.toLp_injective (sliceLaw L) (p := 2) (𝕜 := ℝ)
    change embedSlice L (wilsonOperator3Op L β3 β8 β6 1 f) = embedSlice L (r • f)
    calc
      _ = hilbertTransfer3Op L β3 β8 β6 (embedSlice L f) := (hilbertTransfer3Op_embed β3 β8 β6 f).symm
      _ = r • embedSlice L f := by rw [id, hv]
      _ = _ := ((embedSlice L).map_smul r f).symm
  refine ⟨f, id, ?_, eig⟩
  have hf := (physicalSlices L).smul_mem r⁻¹ (operator3Op_physical β3 β8 β6 1 f)
  simpa only [eig, inv_smul_smul₀ hr] using hf

theorem positive_eigenvalue3Op {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (r : ℝ) (hr : r ≠ 0)
    (h : Module.End.HasEigenvalue (hilbertTransfer3Op L β3 β8 β6).toLinearMap r) : 0 < r := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  obtain ⟨f, hf, hp, he⟩ := eigen_representative3Op β3 β8 β6 r hr v hv.apply_eq_smul
  have hn : f ≠ 0 := fun hz => hv.2 (by rw [← hf, hz, map_zero])
  have hq := su3_threeOp_quadratic_pos hβ3 hβ8 hβ6 f hp hn
  rw [he] at hq
  have hscalar : pairing (sliceLaw L) f (r • f) = r * pairing (sliceLaw L) f f := by
    unfold pairing
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (f _) r, integral_const_mul]
  rw [hscalar] at hq
  exact pos_of_mul_pos_left hq (integral_nonneg fun x => mul_self_nonneg (f x))

private theorem hilbertTransfer3Op_ne_zero {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6) :
    hilbertTransfer3Op L β3 β8 β6 ≠ 0 := by
  intro hz
  have he := hilbertTransfer3Op_embed (L := L) β3 β8 β6 (1 : V (Slice L))
  simp only [hz, zero_apply] at he
  have hn : wilsonOperator3Op L β3 β8 β6 1 1 = 0 :=
    ContinuousMap.toLp_injective (sliceLaw L) (p := 2) (𝕜 := ℝ) (he.symm.trans (map_zero _).symm)
  have hp := su3_threeOp_quadratic_pos hβ3 hβ8 hβ6 (1 : V (Slice L)) (by intro g U; rfl) one_ne_zero
  simp [hn, pairing] at hp

theorem su3_threeOp_top_eigenvalue {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6) :
    0 < ‖hilbertTransfer3Op L β3 β8 β6‖ ∧
      Module.End.HasEigenvalue (hilbertTransfer3Op L β3 β8 β6).toLinearMap
        ‖hilbertTransfer3Op L β3 β8 β6‖ := by
  let T := hilbertTransfer3Op L β3 β8 β6
  have hT : T ≠ 0 := hilbertTransfer3Op_ne_zero hβ3 hβ8 hβ6
  have hp : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hc := hilbertTransfer3Op_compact (L := L) β3 β8 β6
  have hs := hilbertTransfer3Op_symmetric (L := L) β3 β8 β6
  have hex : ∃ r : ℝ, Module.End.HasEigenvalue T.toLinearMap r ∧ r ≠ 0 := by
    by_contra! h
    exact hT ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hc hs).mp h)
  obtain ⟨r, hr, hz⟩ := hex
  have nonempty : (spectrum ℝ T).Nonempty := ⟨r, (hc.hasEigenvalue_iff_mem_spectrum hz).mp hr⟩
  obtain ⟨q, hq, eq⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty nonempty
  rw [T.spectralRadius_eq_nnnorm hs.isSelfAdjoint] at eq
  have hab : |q| = ‖T‖ := by simpa [Real.norm_eq_abs] using congrArg ENNReal.toReal eq
  have hq0 : q ≠ 0 := by intro he; rw [he, abs_zero] at hab; exact hp.ne hab
  have eigen := (hc.hasEigenvalue_iff_mem_spectrum hq0).mpr hq
  have hqpos := positive_eigenvalue3Op hβ3 hβ8 hβ6 q hq0 eigen
  rw [abs_of_pos hqpos] at hab
  exact ⟨hp, hab ▸ eigen⟩

private def absFun3 (f : V (Slice L)) : V (Slice L) := ⟨fun x => |f x|, f.continuous.abs⟩

private theorem positivity_improving3Op (β3 β8 β6 : ℝ) (f : V (Slice L)) (hn : f ≠ 0)
    (hf : ∀ x, 0 ≤ f x) (x : Slice L) :
    0 < wilsonOperator3Op L β3 β8 β6 1 f x := by
  let K := normalizedKernel3Op L β3 β8 β6 1
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! h; exact hn (ContinuousMap.ext h)
  have hk (y : Slice L) : 0 < K (x, y) := by
    simpa [K, normalizedKernel3Op] using kernel3Op_pos β3 β8 β6 x y
  have hc : Continuous (fun y => K (x, y) * f y) :=
    ((K.continuous.comp (continuous_const.prodMk continuous_id)).mul f.continuous)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := sliceLaw L)
    (HasCompactSupport.of_compactSpace _)
    (fun y => mul_nonneg (hk y).le (hf y)) (mul_ne_zero (hk y).ne' hy)

private theorem abs_top_eigen3Op (β3 β8 β6 : ℝ) (f : V (Slice L))
    (he : wilsonOperator3Op L β3 β8 β6 1 f = ‖hilbertTransfer3Op L β3 β8 β6‖ • f) :
    wilsonOperator3Op L β3 β8 β6 1 (absFun3 f) = ‖hilbertTransfer3Op L β3 β8 β6‖ • absFun3 f := by
  let T := hilbertTransfer3Op L β3 β8 β6
  let J := embedSlice L
  let A := wilsonOperator3Op L β3 β8 β6 1
  let g := absFun3 f
  let radius := ‖T‖
  have hl : 0 ≤ radius := norm_nonneg _
  have hpos (x) : 0 ≤ (radius • g) x := mul_nonneg hl (abs_nonneg _)
  have hle (x) : (radius • g) x ≤ A g x := by
    let K := normalizedKernel3Op L β3 β8 β6 1
    have hp (y : Slice L) : 0 < K (x, y) := by
      simpa [K, normalizedKernel3Op] using kernel3Op_pos β3 β8 β6 x y
    change radius * |f x| ≤ _
    rw [← abs_of_nonneg hl, ← abs_mul, ← show (A f) x = radius * f x from DFunLike.congr_fun he x]
    have hi := norm_integral_le_integral_norm (μ := sliceLaw L) (fun y => K (x, y) * f y)
    change |∫ y, K (x, y) * f y ∂sliceLaw L| ≤ ∫ y, K (x, y) * |f y| ∂sliceLaw L
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (hp _)] using hi
  have hn : ‖J (A g)‖ ≤ ‖J (radius • g)‖ := by
    rw [J.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    exact (hilbertTransfer3Op_embed β3 β8 β6 g) ▸ T.le_opNorm (J g)
  have hi : ⟪J (A g), J (radius • g)⟫_ℝ = ‖J (radius • g)‖ ^ 2 := by
    apply le_antisymm
    · exact (real_inner_le_norm _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    · rw [← real_inner_self_eq_norm_sq, embed_inner, embed_inner]
      apply integral_mono
      · exact ((radius • g).continuous.mul (radius • g).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact ((A g).continuous.mul (radius • g).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact fun x => mul_le_mul_of_nonneg_right (hle x) (hpos x)
  exact ContinuousMap.toLp_injective (sliceLaw L) (p := 2) (𝕜 := ℝ)
    (eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) hn hi)

private theorem top_no_node3Op (β3 β8 β6 : ℝ) (f : V (Slice L)) (hn : f ≠ 0)
    (he : wilsonOperator3Op L β3 β8 β6 1 f = ‖hilbertTransfer3Op L β3 β8 β6‖ • f) (x : Slice L) :
    f x ≠ 0 := by
  have hg : absFun3 f ≠ 0 := by
    intro h; apply hn; ext y; exact abs_eq_zero.mp (DFunLike.congr_fun h y)
  have hpos := positivity_improving3Op β3 β8 β6 (absFun3 f) hg (fun _ => abs_nonneg _) x
  rw [abs_top_eigen3Op β3 β8 β6 f he] at hpos
  change 0 < ‖hilbertTransfer3Op L β3 β8 β6‖ * |f x| at hpos
  intro hx; simp [hx] at hpos

/-- The unique simple strictly positive Perron-Frobenius ground state of the 3-operator 4D `SU(3)`
transfer matrix at spatial size `L` and positive couplings `(β3 > 0, β8 ≥ 0, β6 ≥ 0)`. -/
structure SU3ThreeOpVacuum (L : ℕ+) (β3 β8 β6 : ℝ) where
  ψ : V (Slice L)
  positive : ∀ x, 0 < ψ x
  normalized : ‖embedSlice L ψ‖ = 1
  eigen : wilsonOperator3Op L β3 β8 β6 1 ψ = ‖hilbertTransfer3Op L β3 β8 β6‖ • ψ
  physical : ψ ∈ physicalSlices L
  simple : ∀ v : SliceHilbert L,
    hilbertTransfer3Op L β3 β8 β6 v = ‖hilbertTransfer3Op L β3 β8 β6‖ • v →
      ∃ c : ℝ, v = c • embedSlice L ψ

set_option maxHeartbeats 1300000 in
/-- **Perron-Frobenius Simple Strictly Positive Vacuum for the 3-Operator 4D `SU(3)` Action.** -/
theorem su3_threeOp_vacuum_exists {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6) :
    Nonempty (SU3ThreeOpVacuum L β3 β8 β6) := by
  let T := hilbertTransfer3Op L β3 β8 β6
  let J := embedSlice L
  obtain ⟨hr, hev⟩ := su3_threeOp_top_eigenvalue (L := L) hβ3 hβ8 hβ6
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  obtain ⟨f, hf, hphy, he⟩ := eigen_representative3Op β3 β8 β6 ‖T‖ hr.ne' v hv.apply_eq_smul
  have hn : f ≠ 0 := fun hz => hv.2 (by rw [← hf, hz, map_zero])
  let g := absFun3 f
  have hpos (x) : 0 < g x := abs_pos.mpr (top_no_node3Op β3 β8 β6 f hn he x)
  have hg : g ≠ 0 := by intro hz; exact (hpos 1).ne' (DFunLike.congr_fun hz 1)
  have hgn : 0 < ‖J g‖ := norm_pos_iff.mpr fun hz =>
    hg (ContinuousMap.toLp_injective (sliceLaw L) (p := 2) (𝕜 := ℝ) (hz.trans (map_zero J).symm))
  let ψ := ‖J g‖⁻¹ • g
  have hψ (x) : 0 < ψ x := mul_pos (inv_pos.mpr hgn) (hpos x)
  have eig : wilsonOperator3Op L β3 β8 β6 1 ψ = ‖T‖ • ψ := by
    change wilsonOperator3Op L β3 β8 β6 1 (‖J g‖⁻¹ • g) = ‖T‖ • ‖J g‖⁻¹ • g
    rw [map_smul, show wilsonOperator3Op L β3 β8 β6 1 g = ‖T‖ • g from abs_top_eigen3Op β3 β8 β6 f he]
    exact smul_comm _ _ _
  have phys : ψ ∈ physicalSlices L := by
    have hp := (physicalSlices L).smul_mem ‖T‖⁻¹ (operator3Op_physical β3 β8 β6 1 ψ)
    rw [eig, inv_smul_smul₀ (show ‖T‖ ≠ 0 from hr.ne')] at hp
    exact hp
  refine ⟨⟨ψ, hψ, ?_, eig, phys, ?_⟩⟩
  · change ‖J (‖J g‖⁻¹ • g)‖ = 1
    rw [J.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
  · intro w hw
    obtain ⟨a, ha, _, hea⟩ := eigen_representative3Op β3 β8 β6 ‖T‖ hr.ne' w hw
    let c := a 1 / ψ 1
    let b := a - c • ψ
    have zero : b 1 = 0 := by
      change a 1 - (a 1 / ψ 1) * ψ 1 = 0
      rw [div_mul_cancel₀ _ (hψ 1).ne', sub_self]
    have eqe : wilsonOperator3Op L β3 β8 β6 1 b = ‖T‖ • b := by
      change wilsonOperator3Op L β3 β8 β6 1 (a - c • ψ) = ‖T‖ • (a - c • ψ)
      rw [map_sub, map_smul, hea, eig, smul_sub, smul_comm c ‖T‖ ψ]
    have hb : b = 0 := by by_contra hn; exact top_no_node3Op β3 β8 β6 b hn eqe 1 zero
    have haψ : a = c • ψ := sub_eq_zero.mp hb
    exact ⟨c, by rw [← ha, haψ, map_smul]⟩

noncomputable def ground3Op (L : ℕ+) {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6) :
    SU3ThreeOpVacuum L β3 β8 β6 :=
  Classical.choice (su3_threeOp_vacuum_exists hβ3 hβ8 hβ6)

abbrev normalizedHilbert3Op (L : ℕ+) (β3 β8 β6 : ℝ) :=
  ‖hilbertTransfer3Op L β3 β8 β6‖⁻¹ • hilbertTransfer3Op L β3 β8 β6

abbrev mode3Op (L : ℕ+) (β3 β8 β6 r : ℝ) :=
  Module.End.eigenspace (hilbertTransfer3Op L β3 β8 β6).toLinearMap r

private theorem modeSum3Op (L : ℕ+) (β3 β8 β6 : ℝ) :
    IsHilbertSum ℝ (fun r : ℝ => mode3Op L β3 β8 β6 r) (fun r => (mode3Op L β3 β8 β6 r).subtypeₗᵢ) := by
  letI (r : ℝ) : CompleteSpace (mode3Op L β3 β8 β6 r) :=
    (ContinuousLinearMap.isClosed_eigenspace (hilbertTransfer3Op L β3 β8 β6) r).completeSpace_coe
  apply IsHilbertSum.mkInternal _ (hilbertTransfer3Op_symmetric β3 β8 β6).orthogonalFamily_eigenspaces
  simp [← Submodule.orthogonal_orthogonal_eq_closure, su3_threeOp_eigenspaces_total]

def component3Op (β3 β8 β6 : ℝ) (v : SliceHilbert L) (r : ℝ) : SliceHilbert L :=
  ((modeSum3Op L β3 β8 β6).linearIsometryEquiv v r : mode3Op L β3 β8 β6 r)

set_option maxHeartbeats 1400000 in
theorem component3Op_sum (β3 β8 β6 : ℝ) (v : SliceHilbert L) :
    HasSum (component3Op β3 β8 β6 v) v := by
  let E := (modeSum3Op L β3 β8 β6).linearIsometryEquiv
  have h := (modeSum3Op L β3 β8 β6).hasSum_linearIsometryEquiv_symm (E v)
  rw [show (modeSum3Op L β3 β8 β6).linearIsometryEquiv.symm (E v) = v from E.symm_apply_apply v] at h
  exact h.congr_fun (fun _ => rfl)

theorem component3Op_eigen (β3 β8 β6 : ℝ) (v : SliceHilbert L) (r : ℝ) :
    hilbertTransfer3Op L β3 β8 β6 (component3Op β3 β8 β6 v r) = r • component3Op β3 β8 β6 v r :=
  Module.End.mem_eigenspace_iff.mp (((modeSum3Op L β3 β8 β6).linearIsometryEquiv v r).property)

private theorem component3Op_inner (β3 β8 β6 : ℝ) (v : SliceHilbert L) (r : ℝ) :
    ⟪v, component3Op β3 β8 β6 v r⟫_ℝ = ‖component3Op β3 β8 β6 v r‖ ^ 2 := by
  rw [real_inner_comm]
  have h := (innerSL ℝ (component3Op β3 β8 β6 v r)).hasSum (component3Op_sum β3 β8 β6 v)
  change (innerSL ℝ (component3Op β3 β8 β6 v r)) v = _
  rw [← h.tsum_eq, tsum_eq_single r]
  · exact real_inner_self_eq_norm_sq (component3Op β3 β8 β6 v r)
  · intro s hs
    exact (hilbertTransfer3Op_symmetric (L := L) β3 β8 β6).orthogonalFamily_eigenspaces hs.symm
      ((modeSum3Op L β3 β8 β6).linearIsometryEquiv v r)
      ((modeSum3Op L β3 β8 β6).linearIsometryEquiv v s)

private theorem component3Op_range {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (v : SliceHilbert L) (r : ℝ) (hn : component3Op β3 β8 β6 v r ≠ 0) :
    0 ≤ r ∧ r ≤ ‖hilbertTransfer3Op L β3 β8 β6‖ := by
  have he := component3Op_eigen β3 β8 β6 v r
  have eig : Module.End.HasEigenvalue (hilbertTransfer3Op L β3 β8 β6).toLinearMap r :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hn⟩
  have hp : 0 ≤ r := by
    rcases eq_or_ne r 0 with h | h
    · exact h.ge
    · exact (positive_eigenvalue3Op hβ3 hβ8 hβ6 r h eig).le
  have hle := (hilbertTransfer3Op L β3 β8 β6).le_opNorm (component3Op β3 β8 β6 v r)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp] at hle
  exact ⟨hp, le_of_mul_le_mul_right hle (norm_pos_iff.mpr hn)⟩

private theorem component3Op_power (β3 β8 β6 : ℝ) (v : SliceHilbert L) (r : ℝ) (n : ℕ) :
    ((normalizedHilbert3Op L β3 β8 β6) ^ n) (component3Op β3 β8 β6 v r) =
      (r / ‖hilbertTransfer3Op L β3 β8 β6‖) ^ n • component3Op β3 β8 β6 v r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
    simp only [normalizedHilbert3Op, smul_apply, component3Op_eigen,
      smul_smul, pow_succ, div_eq_inv_mul]

private theorem functional_moment3Op (β3 β8 β6 : ℝ) (v : SliceHilbert L)
    (F : SliceHilbert L →L[ℝ] ℝ) (n : ℕ) :
    HasSum (fun r => (r / ‖hilbertTransfer3Op L β3 β8 β6‖) ^ n * F (component3Op β3 β8 β6 v r))
      (F (((normalizedHilbert3Op L β3 β8 β6) ^ n) v)) := by
  have h := (F.comp (normalizedHilbert3Op L β3 β8 β6 ^ n)).hasSum (component3Op_sum β3 β8 β6 v)
  simpa only [ContinuousLinearMap.comp_apply, component3Op_power, map_smul, smul_eq_mul] using h

private theorem top_component3Op (β3 β8 β6 : ℝ) (Ω : SU3ThreeOpVacuum L β3 β8 β6)
    (v : SliceHilbert L) :
    component3Op β3 β8 β6 v ‖hilbertTransfer3Op L β3 β8 β6‖ =
      ⟪embedSlice L Ω.ψ, v⟫_ℝ • embedSlice L Ω.ψ := by
  let t := ‖hilbertTransfer3Op L β3 β8 β6‖
  let ψ := embedSlice L Ω.ψ
  obtain ⟨c, hc⟩ := Ω.simple _ (component3Op_eigen β3 β8 β6 v t)
  have hψ : ⟪ψ, ψ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖ψ‖ = 1 from Ω.normalized, one_pow]
  have heig : hilbertTransfer3Op L β3 β8 β6 ψ = t • ψ := by
    change hilbertTransfer3Op L β3 β8 β6 (embedSlice L Ω.ψ) = _
    rw [hilbertTransfer3Op_embed, Ω.eigen, map_smul]
  have hsum := (innerSL ℝ ψ).hasSum (component3Op_sum β3 β8 β6 v)
  have hce : ⟪ψ, v⟫_ℝ = c := by
    change (innerSL ℝ ψ) v = c
    rw [← hsum.tsum_eq, tsum_eq_single t]
    · change ⟪ψ, component3Op β3 β8 β6 v t⟫_ℝ = c
      rw [hc, real_inner_smul_right, hψ, mul_one]
    · intro s hs
      have hm : ψ ∈ mode3Op L β3 β8 β6 t := Module.End.mem_eigenspace_iff.mpr heig
      exact (hilbertTransfer3Op_symmetric (L := L) β3 β8 β6).orthogonalFamily_eigenspaces hs.symm
        ⟨ψ, hm⟩ ((modeSum3Op L β3 β8 β6).linearIsometryEquiv v s)
  rw [hc, hce]

private theorem powers_to_vacuum3Op {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (Ω : SU3ThreeOpVacuum L β3 β8 β6) (v : SliceHilbert L) (F : SliceHilbert L →L[ℝ] ℝ) :
    Tendsto (fun n : ℕ => F (((normalizedHilbert3Op L β3 β8 β6) ^ n) v)) atTop
      (𝓝 (⟪embedSlice L Ω.ψ, v⟫_ℝ * F (embedSlice L Ω.ψ))) := by
  let t := ‖hilbertTransfer3Op L β3 β8 β6‖
  have ht : 0 < t := (su3_threeOp_top_eigenvalue hβ3 hβ8 hβ6).1
  let b := fun r => F (component3Op β3 β8 β6 v r)
  have hb := (F.hasSum (component3Op_sum β3 β8 β6 v)).summable.abs
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n : ℕ) r => (r / t) ^ n * b r) (g := fun r => if r = t then b t else 0) hb (by
      intro r
      by_cases he : r = t
      · subst r; simp [ht.ne']
      by_cases hz : component3Op β3 β8 β6 v r = 0
      · simp [b, hz, he]
      obtain ⟨h₁, h₂⟩ := component3Op_range hβ3 hβ8 hβ6 v r hz
      simpa [he] using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h₁ ht.le)
        ((div_lt_one ht).mpr (lt_of_le_of_ne h₂ he))).mul_const (b r)) (by
      filter_upwards with n r
      by_cases hz : component3Op β3 β8 β6 v r = 0
      · simp [b, hz]
      obtain ⟨h₁, h₂⟩ := component3Op_range hβ3 hβ8 hβ6 v r hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg h₁ ht.le) _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (div_nonneg h₁ ht.le) ((div_le_one ht).mpr h₂)))
  rw [(hasSum_ite_eq t (b t)).tsum_eq] at hlim
  simpa only [b, t, (functional_moment3Op β3 β8 β6 v F _).tsum_eq,
    top_component3Op β3 β8 β6 Ω v, map_smul, smul_eq_mul] using hlim

set_option maxHeartbeats 1200000 in
private theorem physical_kernel_trivial3Op {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8)
    (hβ6 : 0 ≤ β6) (v : SliceHilbert L) (hv : v ∈ physicalHilbert L)
    (hz : hilbertTransfer3Op L β3 β8 β6 v = 0) : v = 0 := by
  let T := hilbertTransfer3Op L β3 β8 β6
  let J := embedSlice L
  have hword (f : V (Slice L)) (hf : f ∈ physicalSlices L) :
      ∀ (n : ℕ) (w : Fin n → ThreeOpFeature L),
        (n.factorial : ℝ)⁻¹ * (pairing (sliceLaw L) (amplitude3Op β3 β8 β6 * word (threeOpFeatures β3 β8 β6) w) f) ^ 2 ≤
          pairing (sliceLaw L) f (wilsonOperator3Op L β3 β8 β6 1 f) := by
    intro n w
    let g := amplitude3Op β3 β8 β6 * f
    have hs := exp_gram_series (sliceLaw L) (threeOpFeatures β3 β8 β6) g 1
    have h1 := hs.summable.le_tsum n (fun _ _ => by positivity)
    have hq := threeOp_quadratic hβ3.le hβ8 hβ6 f hf
    dsimp only at hq
    rw [hs.tsum_eq, ← hq] at h1
    have h2 : (∫ x, (g * word (threeOpFeatures β3 β8 β6) w) x ∂sliceLaw L) ^ 2 ≤
        ∑ u : Fin n → ThreeOpFeature L, (∫ x, (g * word (threeOpFeatures β3 β8 β6) u) x ∂sliceLaw L) ^ 2 :=
      Finset.single_le_sum
        (f := fun u : Fin n → ThreeOpFeature L => (∫ x, (g * word (threeOpFeatures β3 β8 β6) u) x ∂sliceLaw L) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
    have h3 : (n.factorial : ℝ)⁻¹ * (∫ x, (g * word (threeOpFeatures β3 β8 β6) w) x ∂sliceLaw L) ^ 2 ≤
        (n.factorial : ℝ)⁻¹ * 1 ^ n *
          ∑ u : Fin n → ThreeOpFeature L, (∫ x, (g * word (threeOpFeatures β3 β8 β6) u) x ∂sliceLaw L) ^ 2 := by
      rw [one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : pairing (sliceLaw L) (amplitude3Op β3 β8 β6 * word (threeOpFeatures β3 β8 β6) w) f =
        ∫ x, (g * word (threeOpFeatures β3 β8 β6) w) x ∂sliceLaw L := by
      unfold pairing; refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [g, ContinuousMap.mul_apply]; ring
    rw [h4]
    exact h3.trans h1
  have hword_v (n : ℕ) (w : Fin n → ThreeOpFeature L) :
      ⟪J (amplitude3Op β3 β8 β6 * word (threeOpFeatures β3 β8 β6) w), v⟫_ℝ = 0 := by
    let α := amplitude3Op β3 β8 β6 * word (threeOpFeatures β3 β8 β6) w
    let S : Set (SliceHilbert L) := {u | (n.factorial : ℝ)⁻¹ * ⟪J α, u⟫_ℝ ^ 2 ≤ ⟪u, T u⟫_ℝ}
    have hclosed : IsClosed S := isClosed_le
      (continuous_const.mul ((continuous_const.inner continuous_id).pow 2))
      (continuous_id.inner T.continuous)
    have hinside : (↑((physicalSlices L).map J.toLinearMap) : Set _) ⊆ S := by
      rintro _ ⟨f, hf, rfl⟩
      change (n.factorial : ℝ)⁻¹ * ⟪J α, J f⟫_ℝ ^ 2 ≤ ⟪J f, T (J f)⟫_ℝ
      rw [hilbertTransfer3Op_embed, embed_inner, embed_inner]
      exact hword f hf n w
    have hvS : v ∈ S := closure_minimal hinside hclosed hv
    change (n.factorial : ℝ)⁻¹ * ⟪J α, v⟫_ℝ ^ 2 ≤ ⟪v, T v⟫_ℝ at hvS
    rw [hz, inner_zero_right] at hvS
    have hsq : ⟪J α, v⟫_ℝ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hvS (by positivity)
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  let ℓ : V (Slice L) →L[ℝ] ℝ :=
    ((innerSL ℝ v).comp J).comp (ContinuousLinearMap.mul ℝ (V (Slice L)) (amplitude3Op β3 β8 β6))
  have hall (n : ℕ) (w : Fin n → ThreeOpFeature L) : ℓ (word (threeOpFeatures β3 β8 β6) w) = 0 := by
    change ⟪v, J (amplitude3Op β3 β8 β6 * word (threeOpFeatures β3 β8 β6) w)⟫_ℝ = 0
    rw [real_inner_comm]
    exact hword_v n w
  have hzero_all (g : V (Slice L)) : ⟪v, J (amplitude3Op β3 β8 β6 * g)⟫_ℝ = 0 :=
    zero_of_word_tests (threeOpFeatures β3 β8 β6) (threeOpFeatures_separate hβ3) ℓ hall g
  have hzero_J (f : V (Slice L)) : ⟪v, J f⟫_ℝ = 0 := by
    have hne (x : Slice L) : amplitude3Op β3 β8 β6 x ≠ 0 := Real.exp_ne_zero _
    let g : V (Slice L) := ⟨fun x => f x / amplitude3Op β3 β8 β6 x,
      f.continuous.div (amplitude3Op β3 β8 β6).continuous hne⟩
    have hmul : amplitude3Op β3 β8 β6 * g = f := ContinuousMap.ext fun x => by
      change amplitude3Op β3 β8 β6 x * (f x / amplitude3Op β3 β8 β6 x) = f x
      exact mul_div_cancel₀ _ (hne x)
    simpa [hmul] using hzero_all g
  have dense : DenseRange J :=
    ContinuousMap.toLp_denseRange (E := ℝ) (μ := sliceLaw L) (p := 2) ℝ
      (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hself : ⟪v, v⟫_ℝ = 0 :=
    congrFun (dense.equalizer (continuous_const.inner continuous_id) continuous_const
      (funext hzero_J)) v
  exact inner_self_eq_zero.mp hself

private def wilsonSteps3Op (β3 β8 β6 : ℝ) : ℕ → (Slice L → ℝ) → Slice L → ℝ
  | 0, f => f
  | n + 1, f => fun x => ∫ y, (∫ h, bond3Op β3 β8 β6 x y h * wilsonSteps3Op β3 β8 β6 n f y
      ∂Measure.pi (fun _ => su3Haar)) ∂sliceLaw L

private theorem steps_operator3Op (β3 β8 β6 scale : ℝ) (hs : scale ≠ 0) (n : ℕ) (c : ℝ)
    (f : V (Slice L)) (x : Slice L) :
    wilsonSteps3Op β3 β8 β6 n (fun y => c * f y) x =
      c * scale ^ n * ((wilsonOperator3Op L β3 β8 β6 scale ^ n) f) x := by
  induction n generalizing x with
  | zero => simp [wilsonSteps3Op]
  | succ n ih =>
    simp_rw [wilsonSteps3Op, ih, integral_mul_const]
    rw [pow_succ' (wilsonOperator3Op L β3 β8 β6 scale), mul_apply_eq_comp]
    change (∫ y, kernel3Op β3 β8 β6 su3Haar x y * (c * scale ^ n * _) ∂sliceLaw L) =
      c * scale ^ (n + 1) * ∫ y, (kernel3Op β3 β8 β6 su3Haar x y / scale) * _ ∂sliceLaw L
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    field_simp; ring

private def markedRing3Op (β3 β8 β6 : ℝ) (a b : V (Slice L)) (d r : ℕ) :=
  ∫ x, a x * wilsonSteps3Op β3 β8 β6 d (fun y => b y * wilsonSteps3Op β3 β8 β6 r
    (fun z => kernel3Op β3 β8 β6 su3Haar z x) y) x ∂sliceLaw L

set_option maxHeartbeats 900000 in
private theorem markedRing3Op_trace (β3 β8 β6 scale : ℝ) (hs : scale ≠ 0)
    (a b : V (Slice L)) (d r : ℕ) :
    let T := wilsonOperator3Op L β3 β8 β6 scale
    let M := ContinuousLinearMap.mul ℝ (V (Slice L))
    markedRing3Op β3 β8 β6 a b d r = (scale * scale ^ r * scale ^ d) *
      cutTrace (sliceLaw L) ((((M a).comp (T ^ d)).comp (M b)).comp (T ^ r))
        (closingKernel3Op L β3 β8 β6 scale) := by
  intro T M
  unfold markedRing3Op
  change _ = _ * (∫ x, _ ∂sliceLaw L)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  let k := closingKernel3Op L β3 β8 β6 scale x
  have hk : (fun z => kernel3Op β3 β8 β6 su3Haar z x) = (fun z => scale * k z) := by
    funext z; change _ = scale * (kernel3Op β3 β8 β6 su3Haar z x / scale); field_simp
  dsimp only
  rw [hk]
  have hr : wilsonSteps3Op β3 β8 β6 r (fun z => scale * k z) =
      fun y => scale * scale ^ r * (((T ^ r) k) y) := funext (steps_operator3Op β3 β8 β6 scale hs r scale k)
  rw [hr]
  have hf : (fun y => b y * (scale * scale ^ r * ((T ^ r) k) y)) =
      (fun y => (scale * scale ^ r) * (b * (T ^ r) k) y) := by
    funext y; simp only [ContinuousMap.mul_apply]; ring
  rw [hf, steps_operator3Op β3 β8 β6 scale hs d (scale * scale ^ r) (b * (T ^ r) k)]
  change a x * (_ * (((T ^ d) (b * (T ^ r) k)) x)) = _ * (a x * (((T ^ d) (b * (T ^ r) k)) x))
  ring

private theorem steps3Op_eq (β3 β8 β6 : ℝ) (n : ℕ) (f : Slice L → ℝ) :
    KernelCycle.steps (sliceLaw L) (normalizedKernel3Op L β3 β8 β6 1) n f =
      wilsonSteps3Op β3 β8 β6 n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [KernelCycle.steps, wilsonSteps3Op, ih, integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change (kernel3Op β3 β8 β6 su3Haar x y / 1) * _ = kernel3Op β3 β8 β6 su3Haar x y * _
    rw [div_one]

private theorem cycle_eq_ring3Op (β3 β8 β6 : ℝ) (a b : V (Slice L)) (d r : ℕ) :
    cycleTrace (N := extent d r) (kernel3Op β3 β8 β6 su3Haar) su3Haar
      (fun U => a (U 0) * b (U (KernelCycle.mark r d))) =
      markedRing3Op β3 β8 β6 a b d r := by
  have h := KernelCycle.cycle_integral (sliceLaw L) (normalizedKernel3Op L β3 β8 β6 1) a b d r
  have hk (x y : Slice L) : normalizedKernel3Op L β3 β8 β6 1 (x, y) = kernel3Op β3 β8 β6 su3Haar x y := div_one _
  change (∫ U : Fin (r + d + 1) → Slice L, _ * ∏ t, normalizedKernel3Op L β3 β8 β6 1 (U t, U (t + 1)) ∂_) =
      (∫ x, a x * KernelCycle.steps (sliceLaw L) (normalizedKernel3Op L β3 β8 β6 1) d _ x ∂_) at h
  simp only [steps3Op_eq, hk] at h
  exact h

private def ringConnectedSlice3Op (β3 β8 β6 : ℝ) (a : V (Slice L)) (d r : ℕ) : ℝ :=
  let Z := markedRing3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r
  markedRing3Op β3 β8 β6 a a d r / Z - (markedRing3Op β3 β8 β6 a (1 : V (Slice L)) d r / Z) ^ 2

private theorem connectedSlice3Op_eq_ring (a : V (Slice L)) (β3 β8 β6 : ℝ) (d r : ℕ) :
    connectedSlice (N := extent d r) a (threeOpMoment (L := L) β3 β8 β6 su3Haar) d =
      ringConnectedSlice3Op β3 β8 β6 a d r := by
  rw [threeOpMoment_eq_cycle]
  let tr := cycleTrace (N := extent d r) (L := L) (kernel3Op β3 β8 β6 su3Haar) su3Haar
  have hd : Fin.ofNat (extent d r).val d = KernelCycle.mark r d := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (show d < r + d + 1 by omega)
  have z : tr (fun _ => (1 : ℝ)) = markedRing3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r := by
    simpa only [ContinuousMap.one_apply, mul_one] using
      cycle_eq_ring3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r
  have one : tr (fun U => a (U 0)) = markedRing3Op β3 β8 β6 a (1 : V (Slice L)) d r := by
    simpa only [ContinuousMap.one_apply, mul_one] using cycle_eq_ring3Op β3 β8 β6 a 1 d r
  have two := cycle_eq_ring3Op β3 β8 β6 a a d r
  change tr (fun U => a (U 0) * a (U (Fin.ofNat (extent d r).val d))) / tr (fun _ => (1 : ℝ)) -
    (tr (fun U => a (U 0)) / tr (fun _ => (1 : ℝ))) ^ 2 = _
  rw [hd, z, one]
  exact congrArg (fun v => v / markedRing3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r -
    (markedRing3Op β3 β8 β6 a (1 : V (Slice L)) d r /
      markedRing3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r) ^ 2) two

private def smoothing3Op (L : ℕ+) (β3 β8 β6 : ℝ) :=
  ‖hilbertTransfer3Op L β3 β8 β6‖⁻¹ • rowTransform (kernelRow3Op L β3 β8 β6)

private theorem normalized3Op_apply (β3 β8 β6 t : ℝ) (f : V (Slice L)) :
    wilsonOperator3Op L β3 β8 β6 t f = t⁻¹ • wilsonOperator3Op L β3 β8 β6 1 f := by
  ext x
  change (∫ y, (kernel3Op β3 β8 β6 su3Haar x y / t) * f y ∂sliceLaw L) =
    t⁻¹ * ∫ y, (kernel3Op β3 β8 β6 su3Haar x y / 1) * f y ∂sliceLaw L
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_); ring

private theorem smooth3Op_embed (β3 β8 β6 : ℝ) (f : V (Slice L)) :
    smoothing3Op L β3 β8 β6 (embedSlice L f) =
      wilsonOperator3Op L β3 β8 β6 ‖hilbertTransfer3Op L β3 β8 β6‖ f := by
  change ‖hilbertTransfer3Op L β3 β8 β6‖⁻¹ • rowTransform (kernelRow3Op L β3 β8 β6) (embedSlice L f) = _
  rw [rowTransform3Op_embed, ← normalized3Op_apply]

set_option maxHeartbeats 900000 in
private theorem normalized3Op_embed (β3 β8 β6 : ℝ) (f : V (Slice L)) (n : ℕ) :
    (normalizedHilbert3Op L β3 β8 β6 ^ n) (embedSlice L f) =
      embedSlice L ((wilsonOperator3Op L β3 β8 β6 ‖hilbertTransfer3Op L β3 β8 β6‖ ^ n) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    change ‖hilbertTransfer3Op L β3 β8 β6‖⁻¹ • hilbertTransfer3Op L β3 β8 β6 (embedSlice L _) = _
    rw [hilbertTransfer3Op_embed, ← map_smul, ← normalized3Op_apply]

private theorem normalized3Op_ground {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (Ω : SU3ThreeOpVacuum L β3 β8 β6) :
    wilsonOperator3Op L β3 β8 β6 ‖hilbertTransfer3Op L β3 β8 β6‖ Ω.ψ = Ω.ψ := by
  rw [normalized3Op_apply, Ω.eigen, inv_smul_smul₀ (su3_threeOp_top_eigenvalue hβ3 hβ8 hβ6).1.ne']

set_option maxHeartbeats 1800000 in
private theorem wilson_cut_limit3Op {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (Ω : SU3ThreeOpVacuum L β3 β8 β6) (F : Op (Slice L)) :
    let t := ‖hilbertTransfer3Op L β3 β8 β6‖
    Tendsto (fun r : ℕ => cutTrace (sliceLaw L)
      (F.comp (wilsonOperator3Op L β3 β8 β6 t ^ r)) (closingKernel3Op L β3 β8 β6 t))
      atTop (𝓝 (pairing (sliceLaw L) Ω.ψ (F Ω.ψ))) := by
  intro t
  let A := wilsonOperator3Op L β3 β8 β6 t
  let K := closingKernel3Op L β3 β8 β6 t
  let S := normalizedHilbert3Op L β3 β8 β6
  let D := smoothing3Op L β3 β8 β6
  let J := embedSlice L
  let B := fun (n : ℕ) (x : Slice L) => F ((A ^ (n + 1)) (K x)) x
  have identity (n : ℕ) (x : Slice L) : (A ^ (n + 1)) (K x) = D ((S ^ n) (J (K x))) := by
    rw [pow_succ', mul_apply_eq_comp, normalized3Op_embed, smooth3Op_embed]
  have limit (x : Slice L) : Tendsto (fun n => B n x) atTop (𝓝 (Ω.ψ x * F Ω.ψ x)) := by
    let H : SliceHilbert L →L[ℝ] ℝ := ((ContinuousMap.evalCLM ℝ x).comp F).comp D
    have h := powers_to_vacuum3Op hβ3 hβ8 hβ6 Ω (J (K x)) H
    have hc : ⟪J Ω.ψ, J (K x)⟫_ℝ = Ω.ψ x := by
      rw [embed_inner]
      calc
        _ = (A Ω.ψ) x := by
          refine integral_congr_ae (.of_forall fun y => ?_)
          change Ω.ψ y * (kernel3Op β3 β8 β6 su3Haar y x / t) =
            (kernel3Op β3 β8 β6 su3Haar x y / t) * Ω.ψ y
          rw [kernel3Op_symmetric β3 β8 β6 y x, mul_comm]
        _ = _ := DFunLike.congr_fun (normalized3Op_ground hβ3 hβ8 hβ6 Ω) x
    have hd : D (J Ω.ψ) = Ω.ψ := (smooth3Op_embed β3 β8 β6 Ω.ψ).trans (normalized3Op_ground hβ3 hβ8 hβ6 Ω)
    change Tendsto (fun n => F (D ((S ^ n) (J (K x)))) x) atTop
      (𝓝 (⟪J Ω.ψ, J (K x)⟫_ℝ * F (D (J Ω.ψ)) x)) at h
    simpa only [B, identity, hc, hd] using h
  have hn (n : ℕ) : ‖S ^ n‖ ≤ 1 := by
    have hs : ‖S‖ ≤ 1 := by
      change ‖t⁻¹ • hilbertTransfer3Op L β3 β8 β6‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
    induction n with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le S (S ^ n)).trans (by nlinarith [norm_nonneg (S ^ n)])
  let Mbound : ℝ := ‖F‖ * ‖D‖ * (‖J‖ * ‖normalizedKernel3Op L β3 β8 β6 t‖)
  have hbound (n : ℕ) (x : Slice L) : ‖B n x‖ ≤ Mbound := by
    have hK : ‖K x‖ ≤ ‖normalizedKernel3Op L β3 β8 β6 t‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro y
      exact (normalizedKernel3Op L β3 β8 β6 t).norm_coe_le_norm (y, x)
    calc ‖B n x‖ ≤ ‖F ((A ^ (n + 1)) (K x))‖ := (F ((A ^ (n + 1)) (K x))).norm_coe_le_norm x
      _ = ‖F (D ((S ^ n) (J (K x))))‖ := by rw [identity]
      _ ≤ ‖F‖ * ‖D ((S ^ n) (J (K x)))‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (‖D‖ * ‖(S ^ n) (J (K x))‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg F)
      _ ≤ ‖F‖ * (‖D‖ * (‖S ^ n‖ * ‖J (K x)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((S ^ n).le_opNorm _) (norm_nonneg D)) (norm_nonneg F)
      _ ≤ ‖F‖ * (‖D‖ * (1 * (‖J‖ * ‖K x‖))) := by
          gcongr; exact hn n; exact J.le_opNorm _
      _ ≤ Mbound := by
          simp only [one_mul, Mbound]
          have h1 : ‖J‖ * ‖K x‖ ≤ ‖J‖ * ‖normalizedKernel3Op L β3 β8 β6 t‖ :=
            mul_le_mul_of_nonneg_left hK (norm_nonneg _)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg F) (norm_nonneg D))
          linarith
  have hcont_B (n : ℕ) : Continuous (B n) := by
    have hKcont : Continuous (fun x => J (K x)) := J.continuous.comp K.continuous
    have hFn : Continuous (fun x => F (D ((S ^ n) (J (K x))))) :=
      F.continuous.comp (D.continuous.comp ((S ^ n).continuous.comp hKcont))
    have heval : Continuous (fun x : Slice L => (F (D ((S ^ n) (J (K x))))) x) :=
      continuous_eval.comp (hFn.prodMk continuous_id)
    simpa only [B, identity] using heval
  have hdom := tendsto_integral_of_dominated_convergence (μ := sliceLaw L) (fun _ => Mbound)
    (fun n => (hcont_B n).aestronglyMeasurable) (integrable_const Mbound)
    (fun n => .of_forall (hbound n)) (.of_forall limit)
  have hshift : Tendsto (fun n : ℕ => cutTrace (sliceLaw L) (F.comp (A ^ (n + 1))) K) atTop
      (𝓝 (pairing (sliceLaw L) Ω.ψ (F Ω.ψ))) := hdom
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Centered observable vector `a Ω.ψ - ⟨Ω.ψ, a Ω.ψ⟩ Ω.ψ` for the 3-operator vacuum `Ω`. -/
def centeredSliceVector3Op {β3 β8 β6 : ℝ} (a : V (Slice L)) (Ω : SU3ThreeOpVacuum L β3 β8 β6) :
    SliceHilbert L :=
  let p := embedSlice L Ω.ψ
  let v := embedSlice L (a * Ω.ψ)
  v - ⟪p, v⟫_ℝ • p

set_option maxHeartbeats 1400000 in
theorem centeredSliceVector3Op_tendsto (a : V (Slice L)) {β3 β8 β6 : ℝ}
    (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (Ω : SU3ThreeOpVacuum L β3 β8 β6) (d : ℕ) :
    Tendsto (fun r => connectedSlice (N := extent d r) a (threeOpMoment (L := L) β3 β8 β6 su3Haar) d)
      atTop (𝓝 ⟪centeredSliceVector3Op a Ω,
        ((normalizedHilbert3Op L β3 β8 β6) ^ d) (centeredSliceVector3Op a Ω)⟫_ℝ) := by
  let t := ‖hilbertTransfer3Op L β3 β8 β6‖
  have ht : 0 < t := (su3_threeOp_top_eigenvalue hβ3 hβ8 hβ6).1
  let A := wilsonOperator3Op L β3 β8 β6 t
  let M := ContinuousLinearMap.mul ℝ (V (Slice L))
  let J := embedSlice L
  let p := J Ω.ψ
  let v := J (a * Ω.ψ)
  let m := ⟪p, v⟫_ℝ
  let S := normalizedHilbert3Op L β3 β8 β6
  have hpow_g (n : ℕ) : (A ^ n) Ω.ψ = Ω.ψ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, normalized3Op_ground hβ3 hβ8 hβ6 Ω]
  have hp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖p‖ = 1 from Ω.normalized, one_pow]
  have hsym : S.IsSymmetric := by
    intro u w
    change ⟪t⁻¹ • hilbertTransfer3Op L β3 β8 β6 u, w⟫_ℝ =
      ⟪u, t⁻¹ • hilbertTransfer3Op L β3 β8 β6 w⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
    exact congrArg (t⁻¹ * ·) (hilbertTransfer3Op_symmetric β3 β8 β6 u w)
  have hSp : S p = p := by
    have he := normalized3Op_embed β3 β8 β6 Ω.ψ 1
    simpa only [pow_one, normalized3Op_ground hβ3 hβ8 hβ6 Ω] using he
  have hpowp : (S ^ d) p = p := by
    change (normalizedHilbert3Op L β3 β8 β6 ^ d) (embedSlice L Ω.ψ) = embedSlice L Ω.ψ
    rw [normalized3Op_embed]
    exact congrArg (embedSlice L) (hpow_g d)
  have hleft (n : ℕ) : ⟪p, (S ^ n) v⟫_ℝ = m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have e : ⟪S p, (S ^ n) v⟫_ℝ = ⟪p, S ((S ^ n) v)⟫_ℝ := hsym p ((S ^ n) v)
      rw [← e, hSp, ih]
  have hautocorr :
      ⟪centeredSliceVector3Op a Ω, (S ^ d) (centeredSliceVector3Op a Ω)⟫_ℝ =
        ⟪v, (S ^ d) v⟫_ℝ - m ^ 2 := by
    have hR : ⟪v, p⟫_ℝ = m := real_inner_comm p v
    change ⟪v - m • p, (S ^ d) (v - m • p)⟫_ℝ = _
    rw [map_sub, map_smul, hpowp]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hp, hleft d, hR]
    ring
  rw [hautocorr]
  have hratio (b c : V (Slice L)) :
      Tendsto (fun r : ℕ => markedRing3Op (L := L) β3 β8 β6 b c d r /
        markedRing3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r) atTop
        (𝓝 (pairing (sliceLaw L) Ω.ψ (b * (A ^ d) (c * Ω.ψ)))) := by
    have hnum := wilson_cut_limit3Op hβ3 hβ8 hβ6 Ω (((M b).comp (A ^ d)).comp (M c))
    have hden := wilson_cut_limit3Op hβ3 hβ8 hβ6 Ω (((M (1 : V (Slice L))).comp (A ^ d)).comp (M 1))
    have hden_val : pairing (sliceLaw L) Ω.ψ ((((M (1 : V (Slice L))).comp (A ^ d)).comp (M 1)) Ω.ψ) = 1 := by
      change pairing (sliceLaw L) Ω.ψ (1 * (A ^ d) (1 * Ω.ψ)) = 1
      rw [one_mul, one_mul, hpow_g d, ← embed_inner]
      exact hp
    rw [hden_val] at hden
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun r => ?_
    let X : ℝ := cutTrace (sliceLaw L) ((((M b).comp (A ^ d)).comp (M c)).comp (A ^ r)) (closingKernel3Op L β3 β8 β6 t)
    let Y : ℝ := cutTrace (sliceLaw L) ((((M (1 : V (Slice L))).comp (A ^ d)).comp (M 1)).comp (A ^ r)) (closingKernel3Op L β3 β8 β6 t)
    have h1 : markedRing3Op (L := L) β3 β8 β6 b c d r = (t * t ^ r * t ^ d) * X :=
      markedRing3Op_trace (L := L) β3 β8 β6 t ht.ne' b c d r
    have h2 : markedRing3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r = (t * t ^ r * t ^ d) * Y :=
      markedRing3Op_trace (L := L) β3 β8 β6 t ht.ne' (1 : V (Slice L)) 1 d r
    have hsc : t * t ^ r * t ^ d ≠ 0 := by positivity
    change X / Y = markedRing3Op (L := L) β3 β8 β6 b c d r /
      markedRing3Op (L := L) β3 β8 β6 (1 : V (Slice L)) 1 d r
    rw [h1, h2, mul_div_mul_left _ _ hsc]
  have haa := hratio a a
  have ha1 := hratio a 1
  have hlim_aa : pairing (sliceLaw L) Ω.ψ (a * (A ^ d) (a * Ω.ψ)) = ⟪v, (S ^ d) v⟫_ℝ := by
    have h1 : pairing (sliceLaw L) Ω.ψ (a * (A ^ d) (a * Ω.ψ)) =
        pairing (sliceLaw L) (a * Ω.ψ) ((A ^ d) (a * Ω.ψ)) := by
      unfold pairing; refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [ContinuousMap.mul_apply]; ring
    rw [h1, ← embed_inner]
    exact congrArg (⟪v, ·⟫_ℝ) (normalized3Op_embed β3 β8 β6 (a * Ω.ψ) d).symm
  have hlim_a1 : pairing (sliceLaw L) Ω.ψ (a * (A ^ d) (1 * Ω.ψ)) = m := by
    rw [one_mul, hpow_g d]
    have h1 : pairing (sliceLaw L) Ω.ψ (a * Ω.ψ) = ⟪p, v⟫_ℝ := (embed_inner Ω.ψ (a * Ω.ψ)).symm
    exact h1
  rw [hlim_aa] at haa
  rw [hlim_a1] at ha1
  have hsub := haa.sub (ha1.pow 2)
  exact hsub.congr fun r => (connectedSlice3Op_eq_ring a β3 β8 β6 d r).symm

/-- Spectral mode weight and exact positive spectral energy measure for the 3-operator action. -/
def modeWeight3Op (β3 β8 β6 : ℝ) (v : SliceHilbert L) (r : ℝ) : ℝ :=
  ‖component3Op β3 β8 β6 v r‖ ^ 2

private abbrev Occupied3Op (β3 β8 β6 : ℝ) (v : SliceHilbert L) :=
  Function.support (modeWeight3Op β3 β8 β6 v)

def latticeEnergyMeasure3Op (β3 β8 β6 : ℝ) (v : SliceHilbert L) : Measure ℝ :=
  Measure.sum fun r : Occupied3Op β3 β8 β6 v =>
    ENNReal.ofReal (modeWeight3Op β3 β8 β6 v r) •
      Measure.dirac (-Real.log (r.val / ‖hilbertTransfer3Op L β3 β8 β6‖))

set_option maxHeartbeats 1200000 in
/-- **Theorem 1E-Spec (Exact Positive Spectral Energy Measure for the 3-Op 4D `SU(3)` Action):**
For EVERY `L ≥ 1`, EVERY `β3 > 0, β8 ≥ 0, β6 ≥ 0`, and EVERY gauge-invariant slice observable
`a ∈ physicalSlices L`, the infinite-time limit of the 3-operator connected correlator is the
exact Laplace transform `∫ E, exp (-d * E) ∂ν` of a finite positive measure `ν` with `ν (Set.Iic 0) = 0`. -/
theorem su3_threeOp_slice_spectral_measure (a : V (Slice L)) (ha : a ∈ physicalSlices L)
    {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6) (d : ℕ) :
    let Ω := ground3Op L hβ3 hβ8 hβ6
    let ν := latticeEnergyMeasure3Op β3 β8 β6 (centeredSliceVector3Op a Ω)
    IsFiniteMeasure ν ∧ ν (Set.Iic 0) = 0 ∧
      Tendsto (fun r => connectedSlice (N := extent d r) a (threeOpMoment (L := L) β3 β8 β6 su3Haar) d)
        atTop (𝓝 (∫ E, Real.exp (-(d : ℝ) * E) ∂ν)) := by
  intro Ω ν
  let t := ‖hilbertTransfer3Op L β3 β8 β6‖
  have ht : 0 < t := (su3_threeOp_top_eigenvalue hβ3 hβ8 hβ6).1
  let J := embedSlice L
  let p := J Ω.ψ
  let f := a * Ω.ψ
  let v := J f
  let m := ⟪p, v⟫_ℝ
  let z := centeredSliceVector3Op a Ω
  have hp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖p‖ = 1 from Ω.normalized, one_pow]
  have horth : ⟪p, z⟫_ℝ = 0 := by
    change ⟪p, v - m • p⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, hp, mul_one, sub_self]
  have hphy : z ∈ physicalHilbert L := by
    apply ((physicalSlices L).map J.toLinearMap).le_topologicalClosure
    refine ⟨f - m • Ω.ψ, (physicalSlices L).sub_mem (mul_physical ha Ω.physical)
      ((physicalSlices L).smul_mem m Ω.physical), ?_⟩
    change J (f - m • Ω.ψ) = v - m • p
    rw [map_sub, map_smul]
  have hocc (r : Occupied3Op β3 β8 β6 z) : 0 < r.val ∧ r.val < t := by
    have hnz : component3Op β3 β8 β6 z r.val ≠ 0 := by
      intro hz; apply r.property; simp [modeWeight3Op, hz]
    obtain ⟨h0, hle⟩ := component3Op_range hβ3 hβ8 hβ6 z r.val hnz
    have hpos : 0 < r.val := by
      refine lt_of_le_of_ne h0 fun hr0 => hnz ?_
      have he := component3Op_eigen β3 β8 β6 z r.val
      rw [← hr0, zero_smul] at he
      -- component at 0 is in physicalHilbert L because z is in physicalHilbert L and every nonzero
      -- eigenspace lies in physicalHilbert L (by eigen_representative3Op), so subtracting the sum
      -- of nonzero components leaves component 0 in physicalHilbert L!
      have hphy_nz (s : ℝ) (hs : s ≠ 0) : component3Op β3 β8 β6 z s ∈ physicalHilbert L := by
        obtain ⟨g, hg, hpg, _⟩ := eigen_representative3Op β3 β8 β6 s hs _ (component3Op_eigen β3 β8 β6 z s)
        exact ((physicalSlices L).map J.toLinearMap).le_topologicalClosure ⟨g, hpg, hg⟩
      have hcomp0_phy : component3Op β3 β8 β6 z 0 ∈ physicalHilbert L := by
        have hsum := component3Op_sum β3 β8 β6 z
        have hsub_mem : ∀ s : Finset ℝ,
            z - ∑ r' ∈ s.erase 0, component3Op β3 β8 β6 z r' ∈ physicalHilbert L := by
          intro s
          exact (physicalHilbert L).sub_mem hphy
            ((physicalHilbert L).sum_mem fun r' hr' => hphy_nz r' (Finset.ne_of_mem_erase hr'))
        have htend : Tendsto (fun s : Finset ℝ => z - ∑ r' ∈ s.erase 0, component3Op β3 β8 β6 z r')
            atTop (𝓝 (component3Op β3 β8 β6 z 0)) := by
          have h0in : ∀ᶠ s : Finset ℝ in atTop, (0 : ℝ) ∈ s :=
            Filter.eventually_atTop.mpr ⟨{0}, fun s hs => hs (Finset.mem_singleton_self 0)⟩
          have heq : (fun s : Finset ℝ => z - ∑ r' ∈ s.erase 0, component3Op β3 β8 β6 z r') =ᶠ[atTop]
              (fun s : Finset ℝ => z - ((∑ r' ∈ s, component3Op β3 β8 β6 z r') - component3Op β3 β8 β6 z 0)) := by
            filter_upwards [h0in] with s hs
            rw [Finset.sum_erase_eq_sub hs]
          have ht2 : Tendsto (fun s : Finset ℝ =>
              z - ((∑ r' ∈ s, component3Op β3 β8 β6 z r') - component3Op β3 β8 β6 z 0))
              atTop (𝓝 (z - (z - component3Op β3 β8 β6 z 0))) :=
            tendsto_const_nhds.sub (Tendsto.sub hsum tendsto_const_nhds)
          rw [sub_sub_cancel] at ht2
          exact ht2.congr' heq.symm
        exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend (.of_forall hsub_mem)
      rw [← hr0]
      exact physical_kernel_trivial3Op hβ3 hβ8 hβ6 _ hcomp0_phy he
    have hlt : r.val < t := by
      refine lt_of_le_of_ne hle fun hrt => hnz ?_
      rw [hrt, top_component3Op β3 β8 β6 Ω z, horth, zero_smul]
    exact ⟨hpos, hlt⟩
  have hws : Summable (modeWeight3Op β3 β8 β6 z) := by
    have hs := ((innerSL ℝ z).hasSum (component3Op_sum β3 β8 β6 z)).summable
    exact hs.congr fun r => by
      change ⟪z, component3Op β3 β8 β6 z r⟫_ℝ = ‖component3Op β3 β8 β6 z r‖ ^ 2
      exact component3Op_inner β3 β8 β6 z r
  have hmom : HasSum (fun r : ℝ => modeWeight3Op β3 β8 β6 z r * (r / t) ^ d)
      ⟪z, ((normalizedHilbert3Op L β3 β8 β6) ^ d) z⟫_ℝ := by
    have h := functional_moment3Op β3 β8 β6 z (innerSL ℝ z) d
    refine h.congr_fun fun r => ?_
    change modeWeight3Op β3 β8 β6 z r * (r / t) ^ d = (r / t) ^ d * ⟪z, component3Op β3 β8 β6 z r⟫_ℝ
    rw [component3Op_inner, mul_comm]; rfl
  haveI : Countable (Occupied3Op β3 β8 β6 z) := hws.countable_support
  have hwf : ∀ r : Occupied3Op β3 β8 β6 z, 0 ≤ modeWeight3Op β3 β8 β6 z r := fun _ => sq_nonneg _
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · change latticeEnergyMeasure3Op β3 β8 β6 z Set.univ < ⊤
    rw [latticeEnergyMeasure3Op, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hwf (hws.subtype _)]
    exact ENNReal.ofReal_lt_top
  · change latticeEnergyMeasure3Op β3 β8 β6 z (Set.Iic 0) = 0
    rw [latticeEnergyMeasure3Op, Measure.sum_apply _ measurableSet_Iic]
    apply ENNReal.tsum_eq_zero.mpr
    intro r
    have e := neg_pos.mpr (Real.log_neg (div_pos (hocc r).1 ht) ((div_lt_one ht).mpr (hocc r).2))
    simp [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
    exact Or.inr (neg_pos.mp e)
  · have hint : (∫ E, Real.exp (-(d : ℝ) * E) ∂ν) =
        ⟪z, ((normalizedHilbert3Op L β3 β8 β6) ^ d) z⟫_ℝ := by
      change (∫ E, Real.exp (-(d : ℝ) * E) ∂latticeEnergyMeasure3Op β3 β8 β6 z) = _
      rw [latticeEnergyMeasure3Op, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
      have he (r : Occupied3Op β3 β8 β6 z) :
          (ENNReal.ofReal (modeWeight3Op β3 β8 β6 z r.val)).toReal •
            Real.exp (-(d : ℝ) * -Real.log (r.val / ‖hilbertTransfer3Op L β3 β8 β6‖)) =
          modeWeight3Op β3 β8 β6 z r.val * (r.val / t) ^ d := by
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hwf r), neg_mul_neg, Real.exp_nat_mul,
          Real.exp_log (div_pos (hocc r).1 ht)]
      simp_rw [he]
      rw [← hmom.tsum_eq]
      refine tsum_subtype_eq_of_support_subset (s := Function.support (modeWeight3Op β3 β8 β6 z))
        (f := fun r : ℝ => modeWeight3Op β3 β8 β6 z r * (r / t) ^ d) ?_
      intro r hr hz
      exact hr (by simp [show modeWeight3Op β3 β8 β6 z r = 0 from hz])
    rw [hint]
    exact centeredSliceVector3Op_tendsto a hβ3 hβ8 hβ6 Ω d

/-! ## 4. Unconditional Full-Hilbert-Space 3-Op 4D `SU(3)` Spectral Mass Gap (`su3FiveOpRow < 1`) -/

/-- Exact equality between the rectangular `L³ × N` 5-operator energy at `βR = βCr = 0`
and the periodic transfer-matrix action `action3Op`. -/
theorem rect_threeOpEnergy_eq_action3Op (β3 β8 β6 : ℝ) (W : BoxConfig (rectDims L N)) :
    su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 W =
      action3Op β3 β8 β6 (fun t => rectSlice t W) (fun t => rectVertical t W) := by
  let eSite : SU3Transfer.Time N × SU3Transfer.Space L ≃ BoxSite (rectDims L N) :=
    { toFun := fun p => rectSiteOf p.2 p.1
      invFun := fun s => (rectTimeOf s, rectSpaceOf s)
      left_inv := fun ⟨t, x⟩ => Prod.ext (rectSiteOf_time x t) (rectSiteOf_space x t)
      right_inv := fun s => rectSiteOf_inv s }
  have hsum_combine :
      su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 W =
        ∑ p : BoxFace (rectDims L N), threeOpPlaq β3 β8 β6 (boxPlaquette W p.1 p.2.val.1 p.2.val.2) := by
    unfold su3FiveOpEnergy threeOpPlaq
    simp only [zero_mul, Finset.mul_sum, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsum_combine]
  unfold action3Op spatial3Op temporal3Op
  rw [Fintype.sum_prod_type (f := fun p : BoxSite (rectDims L N) × Directions =>
    threeOpPlaq β3 β8 β6 (boxPlaquette W p.1 p.2.val.1 p.2.val.2))]
  rw [← Equiv.sum_comp eSite]
  rw [Fintype.sum_prod_type (f := fun p : SU3Transfer.Time N × SU3Transfer.Space L =>
    ∑ y : Directions, threeOpPlaq β3 β8 β6 (boxPlaquette W (eSite p) y.val.1 y.val.2))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdirs : (Finset.univ : Finset Directions) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩,
       ⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [hdirs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.sum_univ_three, eSite, Equiv.coe_fn_mk]
  have hshift_sp (y : SU3Transfer.Space L) (s : SU3Transfer.Time N) (i : Fin 3) :
      rectSiteOf (shift y i) s = rectSiteOf y s + boxShift i.castSucc := by
    funext μ; fin_cases i <;> fin_cases μ <;> simp [rectSiteOf, shift, boxShift] <;> rfl
  have hshift_tm (y : SU3Transfer.Space L) (s : SU3Transfer.Time N) :
      rectSiteOf y (s + 1) = rectSiteOf y s + boxShift (Fin.last 3) := by
    funext μ
    fin_cases μ
    · simp [rectSiteOf, boxShift]
    · simp [rectSiteOf, boxShift]
    · simp [rectSiteOf, boxShift]
    · change (((s + 1 : SU3Transfer.Time N).val : ZMod N.val)) = (s.val : ZMod N.val) + 1
      have hval : (s + 1 : Fin N.val).val = (s.val + 1) % N.val := by
        haveI : NeZero N.val := ⟨N.prop.ne'⟩; simp [Fin.val_add]
      rw [hval, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  have hsp (i j : Fin 3) :
      boxPlaquette W (rectSiteOf x t) i.castSucc j.castSucc = faceHol (rectSlice t W) x i j := by
    unfold boxPlaquette faceHol rectSlice
    simp only [← hshift_sp, mul_assoc]
  have htm (i : Fin 3) :
      boxPlaquette W (rectSiteOf x t) i.castSucc (Fin.last 3) =
        rectSlice t W (x, i) * rectVertical t W (shift x i) *
          (rectSlice (t + 1) W (x, i))⁻¹ * (rectVertical t W x)⁻¹ := by
    unfold boxPlaquette rectSlice rectVertical
    simp only [← hshift_sp, ← hshift_tm, mul_assoc]
  change threeOpPlaq β3 β8 β6 (boxPlaquette W (rectSiteOf x t) (0 : Fin 3).castSucc (1 : Fin 3).castSucc) +
    (threeOpPlaq β3 β8 β6 (boxPlaquette W (rectSiteOf x t) (0 : Fin 3).castSucc (2 : Fin 3).castSucc) +
    (threeOpPlaq β3 β8 β6 (boxPlaquette W (rectSiteOf x t) (1 : Fin 3).castSucc (2 : Fin 3).castSucc) +
    (threeOpPlaq β3 β8 β6 (boxPlaquette W (rectSiteOf x t) (0 : Fin 3).castSucc (Fin.last 3)) +
    (threeOpPlaq β3 β8 β6 (boxPlaquette W (rectSiteOf x t) (1 : Fin 3).castSucc (Fin.last 3)) +
     threeOpPlaq β3 β8 β6 (boxPlaquette W (rectSiteOf x t) (2 : Fin 3).castSucc (Fin.last 3)))))) = _
  rw [hsp 0 1, hsp 0 2, hsp 1 2, htm 0, htm 1, htm 2]
  ring

private def rectEdgeEquiv3Op (L N : ℕ+) :
    BoxEdge (rectDims L N) ≃
      (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕ (SU3Transfer.Time N × SU3Transfer.Space L) where
  toFun := fun ⟨s, μ⟩ =>
    match μ with
    | ⟨0, _⟩ => Sum.inl (rectTimeOf s, (rectSpaceOf s, 0))
    | ⟨1, _⟩ => Sum.inl (rectTimeOf s, (rectSpaceOf s, 1))
    | ⟨2, _⟩ => Sum.inl (rectTimeOf s, (rectSpaceOf s, 2))
    | ⟨3, _⟩ => Sum.inr (rectTimeOf s, rectSpaceOf s)
  invFun := fun p =>
    match p with
    | Sum.inl (t, (x, i)) => (rectSiteOf x t, i.castSucc)
    | Sum.inr (t, x) => (rectSiteOf x t, Fin.last 3)
  left_inv := fun ⟨s, μ⟩ => by fin_cases μ <;> exact Prod.ext (rectSiteOf_inv s) rfl
  right_inv := fun p => by
    rcases p with ⟨t, ⟨x, i⟩⟩ | ⟨t, x⟩
    · fin_cases i <;>
        exact congrArg Sum.inl (Prod.ext (rectSiteOf_time x t) (Prod.ext (rectSiteOf_space x t) rfl))
    · exact congrArg Sum.inr (Prod.ext (rectSiteOf_time x t) (rectSiteOf_space x t))

private def rectConfigEquiv3Op (L N : ℕ+) :
    BoxConfig (rectDims L N) ≃ᵐ
      (SU3Transfer.Time N → Slice L) × (SU3Transfer.Time N → Vertical L) :=
  (MeasurableEquiv.piCongrLeft (fun _ => G3) (rectEdgeEquiv3Op L N)).trans
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕
        (SU3Transfer.Time N × SU3Transfer.Space L) => G3)).trans
      ((MeasurableEquiv.curry (SU3Transfer.Time N) (SU3Transfer.Space L × Fin 3) G3).prodCongr
        (MeasurableEquiv.curry (SU3Transfer.Time N) (SU3Transfer.Space L) G3)))

private theorem rectEquiv_mp (L N : ℕ+) :
    MeasurePreserving (rectConfigEquiv3Op L N) (boxPrior (rectDims L N))
      ((Measure.pi fun _ : SU3Transfer.Time N => sliceLaw L).prod
       (Measure.pi fun _ : SU3Transfer.Time N => Measure.pi fun _ : SU3Transfer.Space L => su3Haar)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => G3) (rectEdgeEquiv3Op L N))
      (boxPrior (rectDims L N))
      (Measure.pi fun _ : (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕ (SU3Transfer.Time N × SU3Transfer.Space L) => su3Haar) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => su3Haar) (rectEdgeEquiv3Op L N)
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ => G3))
      (Measure.pi fun _ : (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕ (SU3Transfer.Time N × SU3Transfer.Space L) => su3Haar)
      ((Measure.pi fun _ : SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3) => su3Haar).prod
       (Measure.pi fun _ : SU3Transfer.Time N × SU3Transfer.Space L => su3Haar)) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi _
  have hcurry {ι κ : Type} [Fintype ι] [Fintype κ] :
      MeasurePreserving (MeasurableEquiv.curry ι κ G3)
        (Measure.pi fun _ : ι × κ => su3Haar)
        (Measure.pi fun _ : ι => Measure.pi fun _ : κ => su3Haar) := by
    have hsymm : MeasurePreserving (MeasurableEquiv.curry ι κ G3).symm
        (Measure.pi fun _ : ι => Measure.pi fun _ : κ => su3Haar)
        (Measure.pi fun _ : ι × κ => su3Haar) := by
      refine ⟨(MeasurableEquiv.curry ι κ G3).symm.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply (MeasurableEquiv.curry ι κ G3).symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : (MeasurableEquiv.curry ι κ G3).symm ⁻¹' (Set.univ.pi s) =
          Set.univ.pi fun i : ι => Set.univ.pi fun j : κ => s (i, j) := by
        ext f; simp [MeasurableEquiv.curry, Equiv.curry]
      rw [hpre, Measure.pi_pi]
      simp_rw [Measure.pi_pi]
      exact (Fintype.prod_prod_type (fun p : ι × κ => su3Haar (s p))).symm
    refine ⟨(MeasurableEquiv.curry ι κ G3).measurable, ?_⟩
    rw [← hsymm.map_eq, Measure.map_map (MeasurableEquiv.curry ι κ G3).measurable
      (MeasurableEquiv.curry ι κ G3).symm.measurable]
    simp
  have h3a := hcurry (ι := SU3Transfer.Time N) (κ := SU3Transfer.Space L × Fin 3)
  have h3b := hcurry (ι := SU3Transfer.Time N) (κ := SU3Transfer.Space L)
  exact (h3a.prod h3b).comp (h2.comp h1)

theorem rect_threeOpLaw_integral_eq_moment (β3 β8 β6 : ℝ)
    (f : (SU3Transfer.Time N → Slice L) → ℝ) (hf : Continuous f) :
    (∫ W, f (fun t => rectSlice t W) ∂su3FiveOpLaw (rectDims L N) β3 β8 β6 0 0) =
      threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar f /
        threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar 1 := by
  let μU : Measure (SU3Transfer.Time N → Slice L) := Measure.pi fun _ => sliceLaw L
  let μh : Measure (SU3Transfer.Time N → Vertical L) := Measure.pi fun _ => Measure.pi fun _ => su3Haar
  have hmp := rectEquiv_mp L N
  have hsymm_cont : Continuous (rectConfigEquiv3Op L N).symm := by
    apply continuous_pi; intro e; rcases e with ⟨s, μ⟩
    fin_cases μ
    · exact (continuous_apply (rectSpaceOf s, (0 : Fin 3))).comp ((continuous_apply (rectTimeOf s)).comp continuous_fst)
    · exact (continuous_apply (rectSpaceOf s, (1 : Fin 3))).comp ((continuous_apply (rectTimeOf s)).comp continuous_fst)
    · exact (continuous_apply (rectSpaceOf s, (2 : Fin 3))).comp ((continuous_apply (rectTimeOf s)).comp continuous_fst)
    · exact (continuous_apply (rectSpaceOf s)).comp ((continuous_apply (rectTimeOf s)).comp continuous_snd)
  have happly (W : BoxConfig (rectDims L N)) :
      rectConfigEquiv3Op L N W = (fun t => rectSlice t W, fun t => rectVertical t W) := by
    apply Prod.ext
    · funext t e; rcases e with ⟨x, i⟩
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G3) (rectEdgeEquiv3Op L N) W
        (rectSiteOf x t, i.castSucc)
      have he : rectEdgeEquiv3Op L N (rectSiteOf x t, i.castSucc) = Sum.inl (t, (x, i)) := by
        fin_cases i <;> simp [rectEdgeEquiv3Op, rectSiteOf_time, rectSiteOf_space]
      rw [he] at h; exact h
    · funext t x
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G3) (rectEdgeEquiv3Op L N) W
        (rectSiteOf x t, Fin.last 3)
      have he : rectEdgeEquiv3Op L N (rectSiteOf x t, Fin.last 3) = Sum.inr (t, x) := by
        simp [rectEdgeEquiv3Op, rectSiteOf_time, rectSiteOf_space]
      rw [he] at h; exact h
  have hprior (g : (SU3Transfer.Time N → Slice L) → ℝ) (hg : Continuous g) :
      (∫ W, g (fun t => rectSlice t W) *
          Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 W) ∂boxPrior (rectDims L N)) =
        threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar g := by
    let F : (SU3Transfer.Time N → Slice L) × (SU3Transfer.Time N → Vertical L) → ℝ :=
      fun p => g p.1 * Real.exp (-action3Op β3 β8 β6 p.1 p.2)
    have hact_eq : (fun p : (SU3Transfer.Time N → Slice L) × (SU3Transfer.Time N → Vertical L) => action3Op β3 β8 β6 p.1 p.2) =
        fun p => su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 ((rectConfigEquiv3Op L N).symm p) := by
      funext p
      have hinv := (rectConfigEquiv3Op L N).apply_symm_apply p
      rw [happly] at hinv
      have h1 : (fun t => rectSlice t ((rectConfigEquiv3Op L N).symm p)) = p.1 := congrArg Prod.fst hinv
      have h2 : (fun t => rectVertical t ((rectConfigEquiv3Op L N).symm p)) = p.2 := congrArg Prod.snd hinv
      rw [rect_threeOpEnergy_eq_action3Op, h1, h2]
    have hF_cont : Continuous F := by
      have hact_c : Continuous (fun p : (SU3Transfer.Time N → Slice L) × (SU3Transfer.Time N → Vertical L) => action3Op β3 β8 β6 p.1 p.2) := by
        rw [hact_eq]
        exact (su3FiveOpEnergy_continuous (rectDims L N) β3 β8 β6 0 0).comp hsymm_cont
      exact (hg.comp continuous_fst).mul (Real.continuous_exp.comp hact_c.neg)
    have hF_int : Integrable F (μU.prod μh) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomp : (fun W => g (fun t => rectSlice t W) *
        Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 W)) =
        fun W => F (rectConfigEquiv3Op L N W) := by
      funext W; dsimp [F]; rw [happly, rect_threeOpEnergy_eq_action3Op]
    rw [hcomp, hmp.integral_comp' (g := F), integral_prod F hF_int]
    rfl
  unfold su3FiveOpLaw Measure.tilted
  have hcont_w : Continuous (fun W : BoxConfig (rectDims L N) =>
      Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 W)) :=
    Real.continuous_exp.comp (su3FiveOpEnergy_continuous (rectDims L N) β3 β8 β6 0 0).neg
  have hint_w : Integrable (fun W => Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 W))
      (boxPrior (rectDims L N)) :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZpos : 0 < ∫ V, Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 V) ∂boxPrior (rectDims L N) :=
    integral_exp_pos hint_w
  dsimp only
  have hmeas_w : Measurable (fun x : BoxConfig (rectDims L N) =>
      ENNReal.ofReal (Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 x) /
        ∫ V, Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 V) ∂boxPrior (rectDims L N))) :=
    ENNReal.measurable_ofReal.comp ((hcont_w.div_const _).measurable)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]
  have hnum : (∫ W, Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 W) *
      f (fun t => rectSlice t W) ∂boxPrior (rectDims L N)) =
      threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar f := by
    simp_rw [mul_comm (Real.exp _)]
    exact hprior f hf
  have hden : (∫ V, Real.exp (-su3FiveOpEnergy (rectDims L N) β3 β8 β6 0 0 V) ∂boxPrior (rectDims L N)) =
      threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar 1 := by
    have h1 := hprior 1 continuous_const
    simpa only [Pi.one_apply, one_mul] using h1
  rw [hnum, hden]

private theorem connectedSlice3Op_eq_rectCovariance (a : V (Slice L)) (β3 β8 β6 : ℝ) (d r : ℕ) :
    connectedSlice (N := extent d r) a (threeOpMoment (L := L) β3 β8 β6 su3Haar) d =
      su3FiveOpCovariance (rectDims L (extent d r)) β3 β8 β6 0 0
        (fun W => a (rectSlice 0 W))
        (fun W => a (rectSlice (Fin.ofNat (extent d r).val d) W)) := by
  let N := extent d r
  have hc0 : Continuous (fun U : SU3Transfer.Time N → Slice L => a (U 0)) :=
    a.continuous.comp (continuous_apply 0)
  have hcd : Continuous (fun U : SU3Transfer.Time N → Slice L => a (U (Fin.ofNat N.val d))) :=
    a.continuous.comp (continuous_apply (Fin.ofNat N.val d))
  have h1 := rect_threeOpLaw_integral_eq_moment (L := L) (N := N) β3 β8 β6
    (fun U => a (U 0) * a (U (Fin.ofNat N.val d))) (hc0.mul hcd)
  have h2 := rect_threeOpLaw_integral_eq_moment (L := L) (N := N) β3 β8 β6 (fun U => a (U 0)) hc0
  have h3 := rect_threeOpLaw_integral_eq_moment (L := L) (N := N) β3 β8 β6
    (fun U => a (U (Fin.ofNat N.val d))) hcd
  have hshift : threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar (fun U => a (U (Fin.ofNat N.val d))) =
      threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar (fun U => a (U 0)) := by
    rw [threeOpMoment_eq_cycle]
    have hc := cycle_time_shift (N := N) (L := L) (kernel3Op β3 β8 β6 su3Haar) su3Haar
      (Fin.ofNat N.val d) (fun U => a (U 0))
    simpa [zero_add] using hc
  unfold su3FiveOpCovariance connectedSlice
  dsimp only
  change (threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar
      (fun U => a (U 0) * a (U (Fin.ofNat N.val d))) /
      threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar 1) -
      (threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar (fun U => a (U 0)) /
      threeOpMoment (N := N) (L := L) β3 β8 β6 su3Haar 1) ^ 2 =
    (∫ W, a (rectSlice 0 W) * a (rectSlice (Fin.ofNat N.val d) W) ∂su3FiveOpLaw (rectDims L N) β3 β8 β6 0 0) -
    (∫ W, a (rectSlice 0 W) ∂su3FiveOpLaw (rectDims L N) β3 β8 β6 0 0) *
    (∫ W, a (rectSlice (Fin.ofNat N.val d) W) ∂su3FiveOpLaw (rectDims L N) β3 β8 β6 0 0)
  rw [h1, h2, h3, hshift, sq]

/-- Uniform-in-volume rectangular `L³ × (2n + r + 1)` 3-operator slice clustering at rate
`(su3FiveOpRow β3 β8 β6 0 0)^n = (Real.sqrt (su3FiveOpRow β3 β8 β6 0 0))^(2n)`. -/
theorem su3_threeOp_rect_slice_clustering {L : ℕ+} (hL : 2 < L.val) {β3 β8 β6 B : ℝ}
    (hrow : su3FiveOpRow β3 β8 β6 0 0 < 1) (hB : 0 ≤ B)
    (a : V (Slice L)) (vs : SU3Transfer.Space L × Fin 3 → ℝ)
    (hvs0 : ∀ e, 0 ≤ vs e) (hvsB : ∀ e, vs e ≤ B)
    (hosc : ∀ U W : Slice L, |a U - a W| ≤ ∑ e, vs e * linkDist (U e) (W e))
    (n r : ℕ) (hr2 : 2 ≤ r) (hrd : n + n ≤ r) :
    |connectedSlice (N := extent (n + n) r) a (threeOpMoment (L := L) β3 β8 β6 su3Haar) (n + n)| ≤
      ((∑ e, vs e) * B / (1 - su3FiveOpRow β3 β8 β6 0 0)) *
        (su3FiveOpRow β3 β8 β6 0 0) ^ n := by
  let d := n + n
  let N := extent d r
  have hN3 : 2 < N.val := by change 2 < r + d + 1; omega
  have hdims3 : ∀ μ : Axis, 2 < (rectDims L N μ).val := by
    intro μ; fin_cases μ <;> first | exact hL | exact hN3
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
  have hsep : FiveOpSupportsSeparated (liftW 0) (liftW td) n := by
    apply fiveOpSupportsSeparated_of_axis (Fin.last 3)
    intro e b he hb
    rw [boxAxisDistance, hlift_time 0 e he, hlift_time td b hb, htd_val]
    have hhalf : d ≤ N.val / 2 := by change d ≤ (r + d + 1) / 2; omega
    have hmin := ZMod.valMinAbs_natCast_of_le_half (n := N.val) (a := d) hhalf
    change 2 * n ≤ ((d : ZMod N.val) - ((0 : Fin N.val).val : ZMod N.val)).valMinAbs.natAbs
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, hmin]
    change 2 * n ≤ d; omega
  have hcont (t : SU3Transfer.Time N) :
      Continuous (fun W : BoxConfig (rectDims L N) => a (rectSlice t W)) :=
    a.continuous.comp (continuous_pi fun e => continuous_apply (rectSiteOf e.1 t, e.2.castSucc))
  rw [connectedSlice3Op_eq_rectCovariance a β3 β8 β6 d r]
  have hcov := su3_fiveOp_box_spatial_clustering hdims3 hrow hB
    (hlift_nn 0) (hlift_nn td) (hlift_B td)
    (hcont 0) (hcont td) (hlift_osc 0) (hlift_osc td) n hsep
  rwa [hlift_sum 0] at hcov

/-- Vacuum-orthogonal physical subspace for the 3-operator `SU(3)` vacuum `Ω`. -/
def excitedSpace3Op {β3 β8 β6 : ℝ} (Ω : SU3ThreeOpVacuum L β3 β8 β6) :
    Submodule ℝ (SliceHilbert L) :=
  physicalHilbert L ⊓ LinearMap.ker (innerSL ℝ (embedSlice L Ω.ψ)).toLinearMap

private def removeVacuum3Op {β3 β8 β6 : ℝ} (Ω : SU3ThreeOpVacuum L β3 β8 β6) :
    SliceHilbert L →L[ℝ] SliceHilbert L :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (embedSlice L Ω.ψ)).smulRight (embedSlice L Ω.ψ)

private theorem product_physical3Op {a : V (Slice L)} (ha : a ∈ loopProducts L) :
    a ∈ physicalSlices L := by
  induction ha using Submonoid.closure_induction with
  | mem f hf => obtain ⟨q, rfl⟩ := hf; exact loopObs_physical q.1 q.2
  | one => intro g U; rfl
  | mul _ _ _ _ ih jh => exact mul_physical ih jh

/-- Centered products of located `SU(3)` spatial Wilson loops are dense in the ENTIRE
3-operator vacuum-orthogonal physical Hilbert space `excitedSpace3Op Ω`. -/
theorem su3_threeOp_centered_located_loops_dense {β3 β8 β6 : ℝ} (Ω : SU3ThreeOpVacuum L β3 β8 β6) :
    (Submodule.span ℝ ((fun a => centeredSliceVector3Op (L := L) a Ω) ''
      (loopProducts L : Set (V (Slice L))))).topologicalClosure =
      excitedSpace3Op Ω := by
  let J := embedSlice L
  let p := J Ω.ψ
  let P := removeVacuum3Op Ω
  let B := (P.comp J).comp (ContinuousLinearMap.mul ℝ _ Ω.ψ)
  let V₀ := Submodule.span ℝ ((fun a => centeredSliceVector3Op (L := L) a Ω) ''
    (loopProducts L : Set (V (Slice L))))
  have eqB (a : V (Slice L)) : B a = centeredSliceVector3Op a Ω := by
    change P (J (Ω.ψ * a)) = P (J (a * Ω.ψ)); rw [mul_comm]
  have hp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖p‖ = 1 from Ω.normalized, one_pow]
  have lift (f : V (Slice L)) (hf : f ∈ physicalSlices L) : J f ∈ physicalHilbert L :=
    ((physicalSlices L).map J.toLinearMap).le_topologicalClosure ⟨f, hf, rfl⟩
  have Pphy (v : SliceHilbert L) (hv : v ∈ physicalHilbert L) : P v ∈ excitedSpace3Op Ω := by
    change v - ⟪p, v⟫_ℝ • p ∈ excitedSpace3Op Ω
    constructor
    · exact (physicalHilbert L).sub_mem hv ((physicalHilbert L).smul_mem _ (lift Ω.ψ Ω.physical))
    · change ⟪p, v - ⟪p, v⟫_ℝ • p⟫_ℝ = 0
      rw [inner_sub_right, real_inner_smul_right, hp, mul_one, sub_self]
  apply le_antisymm
  · apply V₀.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact Pphy _ (lift (a * Ω.ψ) (mul_physical (product_physical3Op ha) Ω.physical))
    · exact (Submodule.isClosed_topologicalClosure _).inter (innerSL ℝ p).isClosed_ker
  · intro v hv
    have map_words : (loopAlgebra L).toSubmodule ≤ V₀.comap B.toLinearMap := by
      rw [show (loopAlgebra L).toSubmodule = _ from Algebra.adjoin_eq_span ℝ (loopGenerators L),
        Submodule.span_le]
      intro a ha
      change B a ∈ V₀; rw [eqB]
      exact Submodule.subset_span ⟨a, ha, rfl⟩
    have fromObs (a : V (Slice L)) (ha : a ∈ physicalSlices L) : B a ∈ V₀.topologicalClosure :=
      map_mem_closure B.continuous (su3_located_loops_uniformly_dense a ha) map_words
    have covered (f : V (Slice L)) (hf : f ∈ physicalSlices L) : P (J f) ∈ V₀.topologicalClosure := by
      let a : V (Slice L) :=
        ⟨fun x => f x / Ω.ψ x, f.continuous.div Ω.ψ.continuous (fun x => (Ω.positive x).ne')⟩
      have ha : a ∈ physicalSlices L := fun h x => by
        change f (changeGauge h x) / Ω.ψ (changeGauge h x) = f x / Ω.ψ x
        rw [hf h x, Ω.physical h x]
      have cancel : Ω.ψ * a = f := ContinuousMap.ext fun x => by
        change Ω.ψ x * (f x / Ω.ψ x) = f x; field_simp [(Ω.positive x).ne']
      have e := fromObs a ha
      change P (J (Ω.ψ * a)) ∈ _ at e
      rwa [cancel] at e
    have live : P v ∈ V₀.topologicalClosure :=
      closure_minimal (s := (((physicalSlices L).map J.toLinearMap) : Set _))
        (t := P ⁻¹' (V₀.topologicalClosure : Set _))
        (by rintro _ ⟨f, hf, rfl⟩; exact covered f hf)
        ((Submodule.isClosed_topologicalClosure _).preimage P.continuous) hv.1
    have hPv : P v = v := by
      change v - ⟪p, v⟫_ℝ • p = v
      have h0 : ⟪p, v⟫_ℝ = 0 := hv.2
      rw [h0, zero_smul, sub_zero]
    rwa [hPv] at live

private theorem threeOp_loopProduct_bounded_oscillation
    (a : V (Slice L)) (ha : a ∈ loopProducts L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U W : Slice L,
      |a U - a W| ≤ ∑ e : SU3Transfer.Space L × Fin 3, B * linkDist (U e) (W e) := by
  have habs : ∀ U : Slice L, |a U| ≤ 1 := by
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

private theorem threeOp_invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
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
      calc ⟪(S ^ (n + 1)) x, y⟫_ℝ = ⟪S ((S ^ n) x), y⟫_ℝ := by rw [pow_succ', mul_apply_eq_comp]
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

/-- **Theorem 1E-Gap (Unconditional Full-Hilbert-Space 3-Operator 4D `SU(3)` Spectral Mass Gap):**
For EVERY spatial volume `L ≥ 3`, EVERY positive-orthant 3-operator coupling `(β3 > 0, β8 ≥ 0, β6 ≥ 0)`
satisfying `su3FiveOpRow β3 β8 β6 0 0 < 1`, and EVERY nonzero vacuum-orthogonal physical eigenstate
`v ∈ excitedSpace3Op (ground3Op L hβ3 hβ8 hβ6)` of the actual 4D `SU(3)` 3-operator transfer matrix
(`normalizedHilbert3Op L β3 β8 β6 v = r • v`, `r > 0`), its energy obeys the uniform-in-`L` positive
lower bound:
  `0 < -(1 / 2) * Real.log (su3FiveOpRow β3 β8 β6 0 0) ≤ -Real.log r`! -/
theorem su3_threeOp_unconditional_spectral_mass_gap {L : ℕ+} (hL : 2 < L.val)
    {β3 β8 β6 : ℝ} (hβ3 : 0 < β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6)
    (hrow : su3FiveOpRow β3 β8 β6 0 0 < 1)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace3Op (ground3Op L hβ3 hβ8 hβ6)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert3Op L β3 β8 β6 v = r • v) :
    0 < -(1 / 2 : ℝ) * Real.log (su3FiveOpRow β3 β8 β6 0 0) ∧
      -(1 / 2 : ℝ) * Real.log (su3FiveOpRow β3 β8 β6 0 0) ≤ -Real.log r := by
  let Ω := ground3Op L hβ3 hβ8 hβ6
  let q := su3FiveOpRow β3 β8 β6 0 0
  have hq0 : 0 < q := by
    unfold q su3FiveOpRow
    have hexp : 0 < Real.exp (su3FiveOpMPlus β3 β8 β6 0 0 / 2) := Real.exp_pos _
    have h1 : 0 < 18 * |β3| / Real.sqrt 6 :=
      div_pos (mul_pos (by norm_num) (abs_pos.mpr hβ3.ne')) (Real.sqrt_pos.mpr (by norm_num))
    have hrest : 0 ≤ 18 * |β8| * (3 / 16) + 18 * |β6| * (5 / 24) +
        90 * |(0 : ℝ)| / Real.sqrt 6 + 120 * |(0 : ℝ)| / Real.sqrt 6 := by positivity
    nlinarith
  let qrt := Real.sqrt q
  have hqrt0 : 0 < qrt := Real.sqrt_pos.mpr hq0
  have hqrt1 : qrt < 1 := by
    have := Real.sqrt_lt_sqrt hq0.le hrow; rwa [Real.sqrt_one] at this
  have hlog_eq : -Real.log qrt = -(1 / 2 : ℝ) * Real.log q := by
    rw [Real.log_sqrt hq0.le]; ring
  have hmass_pos : 0 < -(1 / 2 : ℝ) * Real.log q := by
    rw [← hlog_eq]; exact neg_pos.mpr (Real.log_neg hqrt0 hqrt1)
  suffices hle : -Real.log qrt ≤ -Real.log r by
    rw [hlog_eq] at hle; exact ⟨hmass_pos, hle⟩
  by_contra hbad
  push Not at hbad
  have habove : qrt < r := (Real.log_lt_log_iff hqrt0 hr).mp (by linarith)
  let S := normalizedHilbert3Op L β3 β8 β6
  have hsym : S.IsSymmetric := by
    intro x y
    change ⟪‖hilbertTransfer3Op L β3 β8 β6‖⁻¹ • hilbertTransfer3Op L β3 β8 β6 x, y⟫_ℝ =
      ⟪x, ‖hilbertTransfer3Op L β3 β8 β6‖⁻¹ • hilbertTransfer3Op L β3 β8 β6 y⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
    exact congrArg (‖hilbertTransfer3Op L β3 β8 β6‖⁻¹ * ·) (hilbertTransfer3Op_symmetric β3 β8 β6 x y)
  have hzero (a : V (Slice L)) (ha : a ∈ loopProducts L) :
      ⟪v, centeredSliceVector3Op a Ω⟫_ℝ = 0 := by
    obtain ⟨B, hB, hosc⟩ := threeOp_loopProduct_bounded_oscillation a ha
    let C : ℝ := (∑ _e : SU3Transfer.Space L × Fin 3, B) * B / (1 - q)
    apply threeOp_invisible_above_rate S hsym v _ r qrt C hqrt0 habove eig
    intro n
    have hlim := centeredSliceVector3Op_tendsto a hβ3 hβ8 hβ6 Ω (n + n)
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop (max 2 (n + n))] with k hk
    have hbound := su3_threeOp_rect_slice_clustering hL hrow hB a (fun _ => B)
      (fun _ => hB) (fun _ => le_rfl) hosc n k
      (le_trans (le_max_left 2 (n + n)) hk) (le_trans (le_max_right 2 (n + n)) hk)
    have hpow_eq : q ^ n = qrt ^ (n + n) := by
      rw [← two_mul, pow_mul, show qrt ^ 2 = q from Real.sq_sqrt hq0.le]
    rw [hpow_eq] at hbound
    exact (le_abs_self _).trans hbound
  have htotal : excitedSpace3Op Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← su3_threeOp_centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩; exact hzero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (htotal hv))

/-- Concrete positive-orthant 3-operator contraction certificate at `(0.12, +0.008, +0.006)`
(exact mirror of the negative-adjoint point `(0.12, -0.008, 0)` where RP fails!). -/
theorem su3FiveOpRow_at_012_008_006_lt_one :
    su3FiveOpRow (3 / 25) (8 / 1000) (6 / 1000) 0 0 < 1 := by
  unfold su3FiveOpRow
  have hM : su3FiveOpMPlus (3 / 25) (8 / 1000) (6 / 1000) 0 0 = 201 / 250 := by
    unfold su3FiveOpMPlus posMax; norm_num
  have hsqrt6 : (24 / 10 : ℝ) ≤ Real.sqrt 6 := by
    have hsq : (24 / 10 : ℝ) ^ 2 ≤ 6 := by norm_num
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hinv6 : 1 / Real.sqrt 6 ≤ 10 / 24 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
  have hexp : Real.exp ((201 / 250 : ℝ) / 2) ≤ 3 / 2 := by
    have hx : (201 / 250 : ℝ) / 2 ≤ 402 / 1000 := by norm_num
    have h1 := Real.exp_bound (x := (201 / 250 : ℝ) / 2) (n := 4)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add] at h1
    have hab := (abs_le.mp h1).2
    norm_num at hab ⊢; linarith
  have hlin : 18 * |(3 / 25 : ℝ)| / Real.sqrt 6 + 18 * |(8 / 1000 : ℝ)| * (3 / 16) +
      18 * |(6 / 1000 : ℝ)| * (5 / 24) + 90 * |(0 : ℝ)| / Real.sqrt 6 +
      120 * |(0 : ℝ)| / Real.sqrt 6 ≤ 1 := by
    have habs : 18 * |(3 / 25 : ℝ)| / Real.sqrt 6 + 18 * |(8 / 1000 : ℝ)| * (3 / 16) +
        18 * |(6 / 1000 : ℝ)| * (5 / 24) + 90 * |(0 : ℝ)| / Real.sqrt 6 +
        120 * |(0 : ℝ)| / Real.sqrt 6 =
        (54 / 25 : ℝ) * (1 / Real.sqrt 6) + 99 / 2000 := by norm_num; ring
    rw [habs]; nlinarith [hinv6]
  have hlin_nn : 0 ≤ 18 * |(3 / 25 : ℝ)| / Real.sqrt 6 + 18 * |(8 / 1000 : ℝ)| * (3 / 16) +
      18 * |(6 / 1000 : ℝ)| * (5 / 24) + 90 * |(0 : ℝ)| / Real.sqrt 6 +
      120 * |(0 : ℝ)| / Real.sqrt 6 := by positivity
  rw [hM]
  nlinarith [Real.exp_pos ((201 / 250 : ℝ) / 2)]

/-- Concrete unconditional full-Hilbert-space 3-operator 4D `SU(3)` spectral mass gap at
`(β3, β8, β6) = (0.12, +0.008, +0.006)` uniformly for all `L ≥ 3`. -/
theorem su3_threeOp_unconditional_spectral_mass_gap_at_012_008_006 {L : ℕ+} (hL : 2 < L.val)
    (v : SliceHilbert L)
    (hv : v ∈ excitedSpace3Op (ground3Op L (β3 := 3 / 25) (β8 := 8 / 1000) (β6 := 6 / 1000)
      (by norm_num) (by norm_num) (by norm_num)))
    (hne : v ≠ 0) (r : ℝ) (hr : 0 < r)
    (eig : normalizedHilbert3Op L (3 / 25) (8 / 1000) (6 / 1000) v = r • v) :
    0 < -(1 / 2 : ℝ) * Real.log (su3FiveOpRow (3 / 25) (8 / 1000) (6 / 1000) 0 0) ∧
      -(1 / 2 : ℝ) * Real.log (su3FiveOpRow (3 / 25) (8 / 1000) (6 / 1000) 0 0) ≤ -Real.log r :=
  su3_threeOp_unconditional_spectral_mass_gap hL (by norm_num) (by norm_num) (by norm_num)
    su3FiveOpRow_at_012_008_006_lt_one v hv hne r hr eig

#print axioms phi8_gram_eq
#print axioms phi6_sym2_gram_eq
#print axioms su3_threeOp_quadratic_nonneg
#print axioms su3_threeOp_quadratic_pos
#print axioms su3_threeOp_twoStep_posSemidef_all_real
#print axioms su3_threeOp_twoStep_pairing_nonneg_all_real
#print axioms su3_threeOp_top_eigenvalue
#print axioms su3_threeOp_vacuum_exists
#print axioms su3_threeOp_slice_spectral_measure
#print axioms rect_threeOpEnergy_eq_action3Op
#print axioms su3_threeOp_rect_slice_clustering
#print axioms su3_threeOp_centered_located_loops_dense
#print axioms su3_threeOp_unconditional_spectral_mass_gap
#print axioms su3FiveOpRow_at_012_008_006_lt_one
#print axioms su3_threeOp_unconditional_spectral_mass_gap_at_012_008_006

end
end YangMills.SU3ThreeOp

