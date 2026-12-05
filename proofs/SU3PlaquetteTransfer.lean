-- SPDX-License-Identifier: Apache-2.0
import FundamentalSU3
import PlaquetteKernelTrace
import PlaquetteKernelCycle
import Mathlib.MeasureTheory.Integral.Pi

/-! # 4D SU(3) Periodic Wilson Transfer Matrix and Operator Trace

Finite spatial volume `L^3`, periodic Euclidean time `N`. Axes 0,1,2 are spatial,
axis 3 is time. Establishes the exact transfer kernel identity for `SU(3)` with
normalized fundamental trace `(1/3) Re Tr U`.
-/

set_option autoImplicit false

namespace YangMills.SU3Transfer

open MeasureTheory Filter Matrix YangMills.FundamentalSU3 YangMills.PlaquetteTransfer
open scoped BigOperators Topology ENNReal ComplexConjugate

noncomputable section

abbrev Space (L : ℕ+) := Fin 3 → ZMod L.val
abbrev Slice (L : ℕ+) := Space L × Fin 3 → G3
abbrev Vertical (L : ℕ+) := Space L → G3

def shift {L : ℕ+} (x : Space L) (i : Fin 3) : Space L := x + Pi.single i 1

def normalizedTrace (u : G3) : ℝ := u.val.val.trace.re / 3

theorem normalizedTrace_one : normalizedTrace (1 : G3) = 1 := by
  change ((1 : M3).trace.re) / 3 = 1
  simp [Matrix.trace]

theorem normalizedTrace_abs_le_one (u : G3) : |normalizedTrace u| ≤ 1 := by
  let A : M3 := u.val.val
  change |A.trace.re / 3| ≤ 1
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
  have htr : A.trace.re = (A 0 0).re + (A 1 1).re + (A 2 2).re := by
    rw [Matrix.trace, Complex.re_sum, Fin.sum_univ_three]
    rfl
  have hdiag (i : Fin 3) : |(A i i).re| ≤ 1 :=
    (Complex.abs_re_le_norm (A i i)).trans (entry_norm_bound_of_unitary u.val.prop i i)
  rw [htr]
  linarith [abs_add_le ((A 0 0).re + (A 1 1).re) (A 2 2).re,
    abs_add_le (A 0 0).re (A 1 1).re, hdiag 0, hdiag 1, hdiag 2]

theorem trace_swap (a b : G3) : normalizedTrace (a * b) = normalizedTrace (b * a) := by
  change (a.val.val * b.val.val).trace.re / 3 = (b.val.val * a.val.val).trace.re / 3
  rw [Matrix.trace_mul_comm]

theorem trace_inv (u : G3) : normalizedTrace u⁻¹ = normalizedTrace u := by
  change (u.val.val.conjTranspose).trace.re / 3 = u.val.val.trace.re / 3
  rw [Matrix.trace_conjTranspose]
  rfl

def face {L : ℕ+} (U : Slice L) (x : Space L) (i j : Fin 3) : ℝ :=
  normalizedTrace (U (x, i) * U (shift x i, j) * (U (shift x j, i))⁻¹ * (U (x, j))⁻¹)

/-- The translation average of one oriented spatial `SU(3)` plaquette. -/
def plaquette01 {L : ℕ+} (U : Slice L) : ℝ :=
  (∑ x, face U x 0 1) / Fintype.card (Space L)

theorem plaquette_space_shift {L : ℕ+} (k : Space L) (U : Slice L) :
    plaquette01 (fun (e : Space L × Fin 3) => U (e.1 + k, e.2)) = plaquette01 U := by
  let W : Slice L := fun e => U (e.1 + k, e.2)
  have he (x : Space L) : face W x 0 1 = face U (x + k) 0 1 := by
    have hs (i : Fin 3) : shift x i + k = shift (x + k) i := by unfold shift; abel
    simp only [W, face, hs]
  exact congrArg (· / (Fintype.card (Space L) : ℝ))
    (Fintype.sum_equiv (Equiv.addRight k) (fun x => face W x 0 1) (fun x => face U x 0 1) he)

def spatial {L : ℕ+} (U : Slice L) : ℝ :=
  ∑ x, ((1 - face U x 0 1) + (1 - face U x 0 2) + (1 - face U x 1 2))

def temporal {L : ℕ+} (U V : Slice L) (h : Vertical L) : ℝ :=
  ∑ x, ∑ i, (1 - normalizedTrace (U (x, i) * h (shift x i) * (V (x, i))⁻¹ * (h x)⁻¹))

def bond {L : ℕ+} (β : ℝ) (U V : Slice L) (h : Vertical L) : ℝ :=
  Real.exp (-β * ((spatial U + spatial V) / 2 + temporal U V h))

def kernel {L : ℕ+} (β : ℝ) (haar : Measure G3) (U V : Slice L) : ℝ :=
  ∫ h, bond β U V h ∂Measure.pi (fun _ => haar)

variable {L N : ℕ+}
abbrev Time (N : ℕ+) := Fin N.val

def action (U : Time N → Slice L) (h : Time N → Vertical L) : ℝ :=
  ∑ t, (spatial (U t) + temporal (U t) (U (t + 1)) (h t))

/-- Half of each spatial action belongs to each adjacent bond, including the wrap. -/
theorem periodic_weight (β : ℝ) (U : Time N → Slice L) (h : Time N → Vertical L) :
    Real.exp (-β * action U h) = ∏ t, bond β (U t) (U (t + 1)) (h t) := by
  unfold bond action
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  have hs : ∑ t : Time N, spatial (U (t + 1)) = ∑ t : Time N, spatial (U t) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hs]
  ring

/-- Integrating all temporal links of the rectangular `SU(3)` Wilson lattice yields the
closed product of `SU(3)` Wilson transfer kernels. -/
theorem integrate_temporal (β : ℝ) (haar : Measure G3) [IsProbabilityMeasure haar]
    (U : Time N → Slice L) (a : ℝ) :
    (∫ h, a * Real.exp (-β * action U h)
      ∂Measure.pi (fun _ => Measure.pi (fun _ : Space L => haar))) =
      a * ∏ t, kernel β haar (U t) (U (t + 1)) := by
  simp_rw [periodic_weight]
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  rfl

/-- Unnormalized rectangular `L^3 × N` `SU(3)` Wilson integral. -/
def wilsonMoment (β : ℝ) (haar : Measure G3) (f : (Time N → Slice L) → ℝ) : ℝ :=
  ∫ U, (∫ h, f U * Real.exp (-β * action U h)
    ∂Measure.pi (fun _ => Measure.pi (fun _ : Space L => haar)))
    ∂Measure.pi (fun _ => Measure.pi (fun _ => haar))

def cycleTrace (K : Slice L → Slice L → ℝ) (haar : Measure G3)
    (f : (Time N → Slice L) → ℝ) : ℝ :=
  ∫ U, f U * ∏ t, K (U t) (U (t + 1))
    ∂Measure.pi (fun _ => Measure.pi (fun _ => haar))

def connectedSlice (a : Slice L → ℝ) (moment : ((Time N → Slice L) → ℝ) → ℝ) (d : ℕ) : ℝ :=
  let Z := moment 1
  moment (fun U => a (U 0) * a (U (Fin.ofNat N.val d))) / Z -
    (moment (fun U => a (U 0)) / Z) ^ 2

def connected (moment : ((Time N → Slice L) → ℝ) → ℝ) (d : ℕ) : ℝ :=
  connectedSlice plaquette01 moment d

theorem wilsonMoment_eq_cycle (β : ℝ) (haar : Measure G3) [IsProbabilityMeasure haar] :
    wilsonMoment (N := N) (L := L) β haar = cycleTrace (kernel β haar) haar := by
  funext f
  unfold wilsonMoment cycleTrace
  simp_rw [integrate_temporal]

theorem finite_periodic_trace (β : ℝ) (haar : Measure G3) [IsProbabilityMeasure haar] (d : ℕ) :
    connected (N := N) (L := L) (wilsonMoment β haar) d =
      connected (N := N) (L := L) (cycleTrace (kernel β haar) haar) d := by
  rw [wilsonMoment_eq_cycle]

abbrev sliceLaw (L : ℕ+) := Measure.pi (fun _ : Space L × Fin 3 => su3Haar)

theorem trace_continuous : Continuous normalizedTrace :=
  (Complex.continuous_re.comp ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace)).div_const _

theorem face_continuous (x : Space L) (i j : Fin 3) :
    Continuous (fun U : Slice L => face U x i j) := by
  unfold face
  apply trace_continuous.comp
  fun_prop

def observable (L : ℕ+) : V (Slice L) :=
  ⟨plaquette01, (continuous_finsetSum _ (fun x _ => face_continuous x 0 1)).div_const _⟩

theorem bond_continuous (β : ℝ) :
    Continuous (fun p : (Slice L × Slice L) × Vertical L => bond β p.1.1 p.1.2 p.2) := by
  have hs : Continuous (spatial (L := L)) := by
    unfold spatial
    exact continuous_finsetSum _ fun x _ =>
      (((continuous_const.sub (face_continuous x 0 1)).add
        (continuous_const.sub (face_continuous x 0 2))).add (continuous_const.sub (face_continuous x 1 2)))
  have ht : Continuous (fun p : (Slice L × Slice L) × Vertical L => temporal p.1.1 p.1.2 p.2) := by
    unfold temporal
    apply continuous_finsetSum; intro x _
    apply continuous_finsetSum; intro i _
    apply continuous_const.sub
    apply trace_continuous.comp
    fun_prop
  exact Real.continuous_exp.comp (continuous_const.mul (((hs.comp (continuous_fst.comp continuous_fst)).add
    (hs.comp (continuous_snd.comp continuous_fst))).div_const _ |>.add ht))

def normalizedKernel (L : ℕ+) (β scale : ℝ) : C(Slice L × Slice L, ℝ) :=
  ⟨fun p => kernel β su3Haar p.1 p.2 / scale, by
    apply Continuous.div_const
    have h := continuous_parametric_integral_of_continuous (μ := Measure.pi (fun _ : Space L => su3Haar))
      (f := fun (p : Slice L × Slice L) h => bond β p.1 p.2 h) (bond_continuous β) isCompact_univ
    simpa [kernel] using h⟩

def closingKernel (L : ℕ+) (β scale : ℝ) : Columns (Slice L) :=
  ((normalizedKernel L β scale).comp ⟨Prod.swap, continuous_swap⟩).curry

/-- The concrete `SU(3)` Wilson transfer integral operator on spatial slice functions. -/
def wilsonOperator (L : ℕ+) (β scale : ℝ) : Op (Slice L) :=
  let K := normalizedKernel L β scale
  let μ := sliceLaw L
  let act (f : V (Slice L)) : V (Slice L) :=
    ⟨fun x => ∫ y, K (x, y) * f y ∂μ, by
      have h := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun x y => K (x, y) * f y) (K.continuous.mul (f.continuous.comp continuous_snd)) isCompact_univ
      simpa using h⟩
  LinearMap.mkContinuous
    { toFun := act
      map_add' := by
        intro a b
        ext x
        change (∫ y, K (x, y) * (a y + b y) ∂μ) = _
        simp_rw [mul_add]
        apply integral_add
        all_goals apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        all_goals fun_prop
      map_smul' := by
        intro c a
        ext x
        change (∫ y, K (x, y) * (c * a y) ∂μ) = c * ∫ y, K (x, y) * a y ∂μ
        simp_rw [mul_left_comm (K (_, _)) c, integral_const_mul] }
    ‖K‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      simpa [act] using norm_integral_le_of_norm_le_const (μ := μ)
        (.of_forall fun y => (norm_mul_le (K (x, y)) (f y)).trans
          (mul_le_mul (K.norm_coe_le_norm (x, y)) (f.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _))))

def wilsonSteps (β : ℝ) : ℕ → (Slice L → ℝ) → Slice L → ℝ
  | 0, f => f
  | n + 1, f => fun x => ∫ y, (∫ h, bond β x y h * wilsonSteps β n f y
      ∂Measure.pi (fun _ => su3Haar)) ∂sliceLaw L

theorem steps_operator (β scale : ℝ) (hs : scale ≠ 0) (n : ℕ) (c : ℝ) (f : V (Slice L)) (x : Slice L) :
    wilsonSteps β n (fun y => c * f y) x = c * scale ^ n * ((wilsonOperator L β scale ^ n) f) x := by
  induction n generalizing x with
  | zero => simp [wilsonSteps]
  | succ n ih =>
    simp_rw [wilsonSteps, ih, integral_mul_const]
    rw [pow_succ' (wilsonOperator L β scale), mul_apply_eq_comp]
    change (∫ y, kernel β su3Haar x y * (c * scale ^ n * _) ∂sliceLaw L) =
      c * scale ^ (n + 1) * ∫ y, (kernel β su3Haar x y / scale) * _ ∂sliceLaw L
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    field_simp
    ring

def markedRing (β : ℝ) (a b : V (Slice L)) (d r : ℕ) :=
  ∫ x, a x * wilsonSteps β d (fun y => b y * wilsonSteps β r
    (fun z => kernel β su3Haar z x) y) x ∂sliceLaw L

set_option maxHeartbeats 900000 in
theorem markedRing_trace (β scale : ℝ) (hs : scale ≠ 0) (a b : V (Slice L)) (d r : ℕ) :
    let T := wilsonOperator L β scale
    let M := ContinuousLinearMap.mul ℝ (V (Slice L))
    markedRing β a b d r = (scale * scale ^ r * scale ^ d) *
      cutTrace (sliceLaw L) ((((M a).comp (T ^ d)).comp (M b)).comp (T ^ r)) (closingKernel L β scale) := by
  intro T M
  unfold markedRing
  change _ = _ * (∫ x, _ ∂sliceLaw L)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let k := closingKernel L β scale x
  have hk : (fun z => kernel β su3Haar z x) = (fun z => scale * k z) := by
    funext z
    change _ = scale * (kernel β su3Haar z x / scale)
    field_simp
  rw [hk]
  have hr : wilsonSteps β r (fun z => scale * k z) =
      fun y => scale * scale ^ r * (((T ^ r) k) y) := funext (steps_operator β scale hs r scale k)
  rw [hr]
  have hf : (fun y => b y * (scale * scale ^ r * ((T ^ r) k) y)) =
      (fun y => (scale * scale ^ r) * (b * (T ^ r) k) y) := by
    funext y; simp only [ContinuousMap.mul_apply]; ring
  rw [hf, steps_operator β scale hs]
  change a x * (_ * (((T ^ d) (b * (T ^ r) k)) x)) = _ * (a x * (((T ^ d) (b * (T ^ r) k)) x))
  ring

def ringConnectedSlice (β : ℝ) (a : V (Slice L)) (d r : ℕ) :=
  let m := markedRing (L := L) β
  m a a d r / m 1 1 d r - (m a 1 d r / m 1 1 d r) ^ 2

theorem ringConnectedSlice_thermal (a : V (Slice L)) (β scale : ℝ) (hs : scale ≠ 0) (d r : ℕ) :
    ringConnectedSlice β a d r = thermal (sliceLaw L) (wilsonOperator L β scale)
      (closingKernel L β scale) a d r := by
  unfold ringConnectedSlice thermal
  simp only [markedRing_trace β scale hs]
  have h1 : ContinuousLinearMap.mul ℝ (V (Slice L)) 1 = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro f
    exact one_mul f
  simp [h1, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ hs)) (pow_ne_zero _ hs))]

def ringConnected (β : ℝ) (L : ℕ+) := ringConnectedSlice β (observable L)

theorem ringConnected_thermal (β scale : ℝ) (hs : scale ≠ 0) (d r : ℕ) :
    ringConnected β L d r = thermal (sliceLaw L) (wilsonOperator L β scale)
      (closingKernel L β scale) (observable L) d r :=
  ringConnectedSlice_thermal (observable L) β scale hs d r

def changeGauge (h : Vertical L) (U : Slice L) : Slice L :=
  fun e => h e.1 * U e * (h (shift e.1 e.2))⁻¹

def physicalSlices (L : ℕ+) : Submodule ℝ (V (Slice L)) where
  carrier := {f | ∀ h U, f (changeGauge h U) = f U}
  zero_mem' := by intro h U; rfl
  add_mem' := fun hf hg h U => by simp [ContinuousMap.add_apply, hf h U, hg h U]
  smul_mem' := fun r f hf h U => by simp [hf h U]

theorem face_gauge (h : Vertical L) (U : Slice L) (x : Space L) (i j : Fin 3) :
    face (changeGauge h U) x i j = face U x i j := by
  have hs : shift (shift x i) j = shift (shift x j) i := by unfold shift; abel
  unfold face changeGauge
  have he : (h x * U (x, i) * (h (shift x i))⁻¹) *
      (h (shift x i) * U (shift x i, j) * (h (shift (shift x i) j))⁻¹) *
      (h (shift x j) * U (shift x j, i) * (h (shift (shift x j) i))⁻¹)⁻¹ *
      (h x * U (x, j) * (h (shift x j))⁻¹)⁻¹ =
      h x * (U (x, i) * U (shift x i, j) * (U (shift x j, i))⁻¹ * (U (x, j))⁻¹) * (h x)⁻¹ := by
    rw [hs]; group
  rw [he, trace_swap _ ((h x)⁻¹)]
  simp

theorem observable_physical : observable L ∈ physicalSlices L := by
  intro h U
  change plaquette01 (changeGauge h U) = plaquette01 U
  simp only [plaquette01, face_gauge]

theorem mul_physical {a f : V (Slice L)} (ha : a ∈ physicalSlices L) (hf : f ∈ physicalSlices L) :
    a * f ∈ physicalSlices L := by
  intro h U
  simp only [ContinuousMap.mul_apply, ha h U, hf h U]

theorem observable_preserves_physical {f : V (Slice L)} (hf : f ∈ physicalSlices L) :
    observable L * f ∈ physicalSlices L := mul_physical observable_physical hf

private theorem temporal_gauge_left (g h : Vertical L) (U W : Slice L) :
    temporal (changeGauge g U) W (g * h) = temporal U W h := by
  unfold temporal
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have he : changeGauge g U (x, i) * (g * h) (shift x i) * (W (x, i))⁻¹ * ((g * h) x)⁻¹ =
      g x * (U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹) * (g x)⁻¹ := by
    simp only [changeGauge, Pi.mul_apply]; group
  rw [he, trace_swap _ ((g x)⁻¹)]
  simp

theorem kernel_gauge_left (β : ℝ) (g : Vertical L) (U W : Slice L) :
    kernel β su3Haar (changeGauge g U) W = kernel β su3Haar U W := by
  let ν := Measure.pi (fun _ : Space L => su3Haar)
  have he := integral_mul_left_eq_self (μ := ν) (bond β (changeGauge g U) W) g
  change (∫ h, bond β (changeGauge g U) W h ∂ν) = _
  rw [← he]
  simp only [bond, spatial, face_gauge, temporal_gauge_left]
  rfl

theorem operator_physical (β scale : ℝ) (f : V (Slice L)) :
    wilsonOperator L β scale f ∈ physicalSlices L := by
  intro g U
  change (∫ y, (kernel β _ (changeGauge g U) y / scale) * f y ∂sliceLaw L) =
    ∫ y, (kernel β _ U y / scale) * f y ∂sliceLaw L
  simp only [kernel_gauge_left]

private theorem temporal_reverse (U W : Slice L) (h : Vertical L) :
    temporal W U h⁻¹ = temporal U W h := by
  unfold temporal
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [Pi.inv_apply, inv_inv]
  rw [trace_swap _ (h x), ← trace_inv (U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹)]
  congr 1
  group

/-- Reversing a single Euclidean time bond preserves its integrated `SU(3)` Wilson weight. -/
theorem kernel_symmetric (β : ℝ) (U W : Slice L) :
    kernel β su3Haar U W = kernel β su3Haar W U := by
  let ν := Measure.pi (fun _ : Space L => su3Haar)
  letI : ν.IsMulRightInvariant := ⟨fun g => by
    letI := Measure.isProbabilityMeasure_map (μ := ν) (continuous_mul_const g).measurable.aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  letI : ν.inv.IsHaarMeasure := {}
  letI : IsProbabilityMeasure ν.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  letI : ν.IsInvInvariant := ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have he := integral_inv_eq_self (bond β W U) ν
  change _ = (∫ h, bond β W U h ∂ν)
  rw [← he]
  apply integral_congr_ae
  filter_upwards with h
  simp only [bond, temporal_reverse, add_comm (spatial W) (spatial U)]

set_option maxHeartbeats 900000 in
theorem kernel_pos (β : ℝ) (U W : Slice L) : 0 < kernel β su3Haar U W := by
  let ν := Measure.pi (fun _ : Space L => su3Haar)
  have hpair : Continuous (fun h : Vertical L => ((U, W), h)) := continuous_const.prodMk continuous_id
  have hc := (bond_continuous (L := L) β).comp hpair
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  exact integral_exp_pos (f := fun h : Vertical L => -β * ((spatial U + spatial W) / 2 + temporal U W h)) hi

theorem positive_partition (β : ℝ) :
    0 < wilsonMoment (N := N) (L := L) β su3Haar 1 := by
  unfold wilsonMoment
  simp_rw [Pi.one_apply, integrate_temporal, one_mul]
  let w := fun U : Time N → Slice L => ∏ t, kernel β su3Haar (U t) (U (t + 1))
  have hp (U) : 0 < w U := Finset.prod_pos fun t _ => kernel_pos β _ _
  have hc : Continuous w := by
    apply continuous_finsetProd
    intro t _
    have hpair : Continuous (fun U : Time N → Slice L => (U t, U (t + 1))) :=
      (continuous_apply t).prodMk (continuous_apply (t + 1))
    have hk := (normalizedKernel L β 1).continuous.comp hpair
    simpa [normalizedKernel, Function.comp_def] using hk
  apply (integral_pos_iff_support_of_nonneg (fun U => (hp U).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  have full : Function.support w = Set.univ := by ext x; simp [(hp x).ne', Function.mem_support]
  simp [full]

theorem cycle_time_shift (K : Slice L → Slice L → ℝ) (haar : Measure G3) [IsProbabilityMeasure haar]
    (s : Time N) (f : (Time N → Slice L) → ℝ) :
    cycleTrace K haar (fun U => f (fun t => U (t + s))) = cycleTrace K haar f := by
  let e := Equiv.addRight s
  let μ := Measure.pi (fun _ : Space L × Fin 3 => haar)
  let p := (MeasurableEquiv.piCongrLeft (fun _ : Time N => Slice L) e).symm
  have mp := (measurePreserving_piCongrLeft (fun _ : Time N => μ) e).symm
  have hp (U : Time N → Slice L) : p U = fun t => U (t + s) := by
    funext t
    exact Equiv.piCongrLeft_symm_apply (fun _ => Slice L) e U t
  have hprod (U : Time N → Slice L) : (∏ t, K ((p U) t) ((p U) (t + 1))) =
      ∏ t, K (U t) (U (t + 1)) := by
    rw [hp]
    apply Fintype.prod_equiv e
    intro t
    dsimp [e]
    rw [add_right_comm]
  have hh := mp.integral_comp' (fun U => f U * ∏ t, K (U t) (U (t + 1)))
  change (∫ U, f (p U) * ∏ t, K ((p U) t) ((p U) (t + 1)) ∂Measure.pi (fun _ => μ)) = _ at hh
  simp_rw [hprod, hp] at hh
  exact hh

theorem wilson_time_shift (β : ℝ) (s : Time N) (f : (Time N → Slice L) → ℝ) :
    wilsonMoment β su3Haar (fun U => f (fun t => U (t + s))) =
      wilsonMoment β su3Haar f := by
  rw [wilsonMoment_eq_cycle]
  exact cycle_time_shift _ _ _ _

private theorem steps_eq (β : ℝ) (n : ℕ) (f : Slice L → ℝ) (x : Slice L) :
    KernelCycle.steps (sliceLaw L) (normalizedKernel L β 1) n f x = wilsonSteps β n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [KernelCycle.steps, wilsonSteps, integral_mul_const, ih]
    apply integral_congr_ae
    filter_upwards with y
    change (kernel β su3Haar x y / 1) * _ = kernel β su3Haar x y * _
    rw [div_one]

abbrev extent (d r : ℕ) : ℕ+ := ⟨r + d + 1, by omega⟩

theorem cycle_eq_ring (β : ℝ) (a b : V (Slice L)) (d r : ℕ) :
    cycleTrace (N := extent d r) (kernel β su3Haar) su3Haar
      (fun U => a (U 0) * b (U (KernelCycle.mark r d))) = markedRing β a b d r := by
  have h := KernelCycle.cycle_integral (sliceLaw L) (normalizedKernel L β 1) a b d r
  have hk (x y : Slice L) : normalizedKernel L β 1 (x, y) = kernel β su3Haar x y := div_one _
  change (∫ U : Fin (r + d + 1) → Slice L, _ * ∏ t, normalizedKernel L β 1 (U t, U (t + 1)) ∂_) =
      (∫ x, a x * KernelCycle.steps (sliceLaw L) (normalizedKernel L β 1) d _ x ∂_) at h
  simp only [steps_eq, hk] at h
  exact h

theorem connectedSlice_eq_ring (a : V (Slice L)) (β : ℝ) (d r : ℕ) :
    connectedSlice (N := extent d r) a (wilsonMoment (L := L) β su3Haar) d =
      ringConnectedSlice β a d r := by
  rw [wilsonMoment_eq_cycle]
  let tr := cycleTrace (N := extent d r) (L := L) (kernel β su3Haar) su3Haar
  have hd : Fin.ofNat (extent d r).val d = KernelCycle.mark r d := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (show d < r + d + 1 by omega)
  have z : tr (fun _ => (1 : ℝ)) = markedRing β (1 : V (Slice L)) 1 d r := by
    simpa only [ContinuousMap.one_apply, mul_one] using cycle_eq_ring (L := L) β (1 : V (Slice L)) 1 d r
  have one : tr (fun U => a (U 0)) = markedRing β a 1 d r := by
    simpa only [ContinuousMap.one_apply, mul_one] using cycle_eq_ring β a 1 d r
  have two := cycle_eq_ring β a a d r
  change tr (fun U => a (U 0) * a (U (Fin.ofNat (extent d r).val d))) / tr (fun _ => (1 : ℝ)) -
    (tr (fun U => a (U 0)) / tr (fun _ => (1 : ℝ))) ^ 2 = _
  rw [hd, z, one]
  exact congrArg (fun v => v / markedRing β (1 : V (Slice L)) 1 d r -
    (markedRing β a 1 d r / markedRing β (1 : V (Slice L)) 1 d r) ^ 2) two

theorem connected_eq_ring (β : ℝ) (d r : ℕ) :
    connected (N := extent d r) (wilsonMoment (L := L) β su3Haar) d =
      ringConnected β L d r :=
  connectedSlice_eq_ring (observable L) β d r

/-- Finite rectangular 4D `SU(3)` Wilson expectation at `N = d + r + 1`, in transfer-operator form. -/
theorem su3_wilson_plaquette_periodic_trace (β : ℝ) (d r : ℕ) :
    connected (N := extent d r) (wilsonMoment (L := L) β su3Haar) d =
      thermal (sliceLaw L) (wilsonOperator L β 1) (closingKernel L β 1) (observable L) d r :=
  (connected_eq_ring β d r).trans (ringConnected_thermal β 1 one_ne_zero d r)

theorem operator_symmetric (β scale : ℝ) (f g : V (Slice L)) :
    pairing (sliceLaw L) f (wilsonOperator L β scale g) =
      pairing (sliceLaw L) (wilsonOperator L β scale f) g := by
  let K := normalizedKernel L β scale
  let μ := sliceLaw L
  have hc : Continuous (fun p : Slice L × Slice L => f p.1 * (K p * g p.2)) :=
    (f.continuous.comp continuous_fst).mul (K.continuous.mul (g.continuous.comp continuous_snd))
  change (∫ x, f x * (∫ y, K (x, y) * g y ∂μ) ∂μ) =
    ∫ y, (∫ x, K (y, x) * f x ∂μ) * g y ∂μ
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  change f x * (kernel β _ x y / scale * g y) = kernel β _ y x / scale * f x * g y
  rw [kernel_symmetric β x y]
  ring

/-! ## Broken-Model Negative Control -/

/-- Negative control: dropping unitarity violates the `|Re Tr(U)/3| ≤ 1` bound. -/
theorem neg_ctrl_nonunitary_trace_gt_one :
    ∃ A : M3, 1 < |A.trace.re / 3| := by
  refine ⟨(2 : ℂ) • (1 : M3), ?_⟩
  simp [Matrix.trace]

#print axioms normalizedTrace_abs_le_one
#print axioms wilsonMoment_eq_cycle
#print axioms su3_wilson_plaquette_periodic_trace
#print axioms operator_symmetric
#print axioms operator_physical
#print axioms kernel_symmetric
#print axioms kernel_pos
#print axioms positive_partition
#print axioms neg_ctrl_nonunitary_trace_gt_one

end
end YangMills.SU3Transfer
