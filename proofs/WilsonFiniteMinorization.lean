-- SPDX-License-Identifier: Apache-2.0
import WilsonLoopDensity

/-! A quantitative finite-volume gap from the common lower bound on the
whole-slice Wilson transition kernel. Its volume dependence is explicit. -/
namespace YangMills.PlaquetteTransfer
open MeasureTheory FundamentalSU2
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate
noncomputable section
variable {L : ℕ+}

private theorem trace_bounds (u : G) : -1 ≤ normalizedTrace u ∧ normalizedTrace u ≤ 1 := by
  rw [normalizedTrace_scalar]
  let A : M := u.val.val
  have h := congrArg (fun B : M => (B 0 0).re) (show A * star A = 1 from u.val.prop.2)
  change ((A * star A) 0 0).re = ((1 : M) 0 0).re at h
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Complex.mul_re] at h
  have sq : (A 0 0).re^2 ≤ (1:ℝ)^2 := by
    nlinarith [sq_nonneg (A 0 0).im,sq_nonneg (A 0 1).re,sq_nonneg (A 0 1).im]
  change -1 ≤ (A 0 0).re ∧ (A 0 0).re ≤ 1
  exact abs_le.mp (by simpa only [abs_one] using sq_le_sq.mp sq)

private theorem spatial_range (U : Slice L) :
    0 ≤ spatial U ∧ spatial U ≤ 6 * Fintype.card (Space L) := by
  have h (x : Space L) (i j : Fin 3) : 0 ≤ 1-face U x i j ∧ 1-face U x i j ≤ 2 := by
    obtain ⟨lo,hi⟩ := trace_bounds (U (x,i) * U (shift x i,j) * (U (shift x j,i))⁻¹ * (U (x,j))⁻¹)
    unfold face; constructor <;> linarith
  refine ⟨Finset.sum_nonneg (fun x _ => by linarith [(h x 0 1).1,(h x 0 2).1,(h x 1 2).1]),?_⟩
  calc
    spatial U ≤ ∑ _ : Space L, (6:ℝ) := Finset.sum_le_sum fun x _ => by
      linarith [(h x 0 1).2,(h x 0 2).2,(h x 1 2).2]
    _ = _ := by simp [mul_comm]

private theorem temporal_range (U V : Slice L) (h : Vertical L) :
    0 ≤ temporal U V h ∧ temporal U V h ≤ 6 * Fintype.card (Space L) := by
  let g := fun x i => U (x,i) * h (shift x i) * (V (x,i))⁻¹ * (h x)⁻¹
  have lo (x i) : 0 ≤ 1 - normalizedTrace (g x i) := sub_nonneg.mpr (trace_bounds _).2
  have hi (x i) : 1 - normalizedTrace (g x i) ≤ 2 := by linarith [(trace_bounds (g x i)).1]
  refine ⟨Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun i _ => lo x i)),?_⟩
  calc
    temporal U V h ≤ ∑ _ : Space L, ∑ _ : Fin 3, (2:ℝ) :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun i _ => hi x i))
    _ = _ := by simp; ring

private theorem bond_range (β : ℝ) (hβ : 0 ≤ β) (U V : Slice L) (h : Vertical L) :
    Real.exp (-β * (12 * Fintype.card (Space L))) ≤ bond β U V h ∧ bond β U V h ≤ 1 := by
  obtain ⟨ul,uh⟩ := spatial_range U
  obtain ⟨vl,vh⟩ := spatial_range V
  obtain ⟨tl,th⟩ := temporal_range U V h
  have upper : (spatial U + spatial V)/2 + temporal U V h ≤ 12 * Fintype.card (Space L) := by linarith
  have lower : 0 ≤ (spatial U + spatial V)/2 + temporal U V h := by linarith
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left upper (neg_nonpos.mpr hβ)),
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) lower)⟩

/-- Each spatial or temporal face has Wilson action between zero and two.
There are three of each per spatial site in a temporal bond. -/
theorem wilson_kernel_minorization (β : ℝ) (hβ : 0 ≤ β) (U V : Slice L) :
    Real.exp (-β * (12 * Fintype.card (Space L))) ≤ kernel β PeriodicWilson.su2Haar U V ∧
    kernel β PeriodicWilson.su2Haar U V ≤ 1 := by
  let μ := Measure.pi (fun _ : Space L => PeriodicWilson.su2Haar)
  let b := Real.exp (-β * (12 * Fintype.card (Space L)))
  have hpair : Continuous (fun h : Vertical L => ((U,V),h)) := continuous_const.prodMk continuous_id
  have hi : Integrable (bond β U V) μ := ((bond_continuous β).comp hpair).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have low := integral_mono (integrable_const (μ := μ) b) hi (fun h => (bond_range β hβ U V h).1)
  have high := integral_mono hi (integrable_const (μ := μ) (1:ℝ)) (fun h => (bond_range β hβ U V h).2)
  change b ≤ ∫ h, bond β U V h ∂μ ∧ (∫ h, bond β U V h ∂μ) ≤ 1
  simpa only [integral_const,probReal_univ,one_smul] using And.intro low high

private theorem wilson_apply (β : ℝ) (f : V (Slice L)) (x : Slice L) :
    wilsonOperator L β 1 f x = ∫ y, kernel β PeriodicWilson.su2Haar x y * f y ∂sliceLaw L := by
  change (∫ y, (kernel β PeriodicWilson.su2Haar x y / 1) * f y ∂sliceLaw L) = _
  simp

set_option maxHeartbeats 1200000 in
/-- Pointwise common mass gives an oscillation contraction of the normalized
transfer transition. The minorizing probability has density ψ / ∫ψ. -/
theorem finite_volume_excited_multiplier (β : ℝ) (hβ : 0 < β) (Ω : WilsonVacuum L β)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace Ω) (hne : v ≠ 0) (r : ℝ) (hr : 0 < r)
    (eig : normalizedHilbert L β v = r • v) :
    r ≤ 1 - Real.exp (-β * (12 * Fintype.card (Space L))) := by
  let t := ‖hilbertTransfer L β‖
  let b := Real.exp (-β * (12 * Fintype.card (Space L)))
  have ht : 0 < t := (wilson_top_eigenvalue (L := L) β hβ).1
  have unnorm : hilbertTransfer L β v = (t*r) • v := by
    have h := congrArg (t • ·) eig
    change t • (t⁻¹ • hilbertTransfer L β v) = t • (r • v) at h
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using h
  obtain ⟨f,hf,_,he⟩ := eigen_representative β (t*r) (mul_pos ht hr).ne' v unnorm
  let g : V (Slice L) := ⟨fun x => f x / Ω.ψ x, f.continuous.div Ω.ψ.continuous (fun x => (Ω.positive x).ne')⟩
  have gf (x) : Ω.ψ x * g x = f x := by
    change Ω.ψ x * (f x / Ω.ψ x) = f x; field_simp [(Ω.positive x).ne']
  obtain ⟨lo,_,hlo⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  obtain ⟨hi,_,hhi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  have range : g lo < g hi := by
    by_contra! htight
    have c (x) : g x = g lo := le_antisymm ((hhi (Set.mem_univ x)).trans htight) (hlo (Set.mem_univ x))
    have proportional : f = g lo • Ω.ψ := ContinuousMap.ext fun x => by
      rw [← gf x, c x, mul_comm]; rfl
    have vprop : v = g lo • embedSlice L Ω.ψ := by rw [← hf,proportional,map_smul]
    have hz : ⟪embedSlice L Ω.ψ,v⟫_ℝ = 0 := hv.2
    rw [vprop,real_inner_smul_right,real_inner_self_eq_norm_sq,Ω.normalized,one_pow,mul_one] at hz
    exact hne (by rw [vprop,hz,zero_smul])
  let μ := sliceLaw L
  let Z := ∫ y, Ω.ψ y ∂μ
  have hZ : 0 < Z := Ω.ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun y => (Ω.positive y).le) (x := 1) (Ω.positive _).ne'
  let K := kernel (L := L) β PeriodicWilson.su2Haar
  have kc (x : Slice L) : Continuous (K x) := by
    have cont := (normalizedKernel L β 1).continuous.comp ((continuous_const (y := x)).prodMk (continuous_id (X := Slice L)))
    simpa [Function.comp_def,normalizedKernel,K] using cont
  have intg {u : Slice L → ℝ} (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have vac (x) : ∫ y, K x y * Ω.ψ y ∂μ = t * Ω.ψ x :=
    (wilson_apply β Ω.ψ x).symm.trans (DFunLike.congr_fun Ω.eigen x)
  have exc (x) : ∫ y, K x y * f y ∂μ = (t*r) * f x :=
    (wilson_apply β f x).symm.trans (DFunLike.congr_fun he x)
  have cap (x) : t * Ω.ψ x ≤ Z := by
    rw [← vac]; apply integral_mono (intg ((kc x).mul Ω.ψ.continuous)) (intg Ω.ψ.continuous)
    exact fun y => mul_le_of_le_one_left (Ω.positive y).le (wilson_kernel_minorization β hβ.le x y).2
  -- After removing the common measure, the remaining kernel is positive;
  -- normalized residual expectations lie between the same extrema for every x.
  let D (x y : Slice L) := K x y * Ω.ψ y / (t*Ω.ψ x) - b * Ω.ψ y / Z
  have Dpos (x y) : 0 ≤ D x y := by
    apply sub_nonneg.mpr
    apply le_trans (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Ω.positive y).le)
      (mul_pos ht (Ω.positive x)) (cap x))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (wilson_kernel_minorization β hβ.le x y).1 (Ω.positive y).le) (mul_pos ht (Ω.positive x)).le
  have Dc (x) : Continuous (D x) :=
    (((kc x).mul Ω.ψ.continuous).div_const _).sub ((continuous_const.mul Ω.ψ.continuous).div_const _)
  have total (x) : ∫ y, D x y ∂μ = 1-b := by
    dsimp [D]
    rw [integral_sub (f := fun y => K x y * Ω.ψ y / (t*Ω.ψ x))
      (g := fun y => b * Ω.ψ y / Z) (intg (((kc x).mul Ω.ψ.continuous).div_const _))
      (intg ((continuous_const.mul Ω.ψ.continuous).div_const _)),
      integral_div,integral_div,vac,integral_const_mul]
    change (t * Ω.ψ x)/(t * Ω.ψ x) - b*Z/Z = _
    field_simp [ht.ne',hZ.ne',(Ω.positive x).ne']
  have moment (x) : ∫ y, D x y * g y ∂μ = r*g x - b*(∫ y, f y ∂μ)/Z := by
    have eqn (y) : D x y * g y = (K x y * f y)/(t*Ω.ψ x) - (b*f y)/Z := by
      unfold D; rw [← gf]; ring
    simp_rw [eqn]
    rw [integral_sub (f := fun y => K x y * f y / (t*Ω.ψ x))
      (g := fun y => b * f y / Z) (intg (((kc x).mul f.continuous).div_const _))
      (intg ((continuous_const.mul f.continuous).div_const _)),
      integral_div,integral_div,exc,integral_const_mul]
    rw [← gf x]; field_simp [ht.ne',(Ω.positive x).ne',hZ.ne']
  have low : (1-b)*g lo ≤ r*g lo - b*(∫ y, f y ∂μ)/Z := by
    rw [← moment, ← total lo, ← integral_mul_const]
    exact integral_mono (intg ((Dc lo).mul continuous_const)) (intg ((Dc lo).mul g.continuous))
      (fun y => mul_le_mul_of_nonneg_left (hlo (Set.mem_univ y)) (Dpos lo y))
  have high : r*g hi - b*(∫ y, f y ∂μ)/Z ≤ (1-b)*g hi := by
    rw [← moment, ← total hi, ← integral_mul_const]
    exact integral_mono (intg ((Dc hi).mul g.continuous)) (intg ((Dc hi).mul continuous_const))
      (fun y => mul_le_mul_of_nonneg_left (hhi (Set.mem_univ y)) (Dpos hi y))
  change r ≤ 1-b
  apply le_of_mul_le_mul_right (a := g hi-g lo) _ (sub_pos.mpr range)
  linarith

/-- The explicit lower edge at fixed lattice spacing tends to zero when the
total action bound grows. This estimate alone cannot give a uniform mass. -/
theorem volume_loss_of_minorization (spacing : ℝ) :
    Filter.Tendsto (fun action : ℝ => -Real.log (1 - Real.exp (-action)) / spacing)
      Filter.atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have e : Filter.Tendsto (fun x : ℝ => 1 - Real.exp (-x)) Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_apply,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  simpa only [Function.comp_apply,Real.log_one,neg_zero,zero_div] using
    (((Real.continuousAt_log one_ne_zero).tendsto.comp e).neg.div_const spacing)

/-- An explicit strictly positive physical lower edge for every nonzero positive
excited multiplier at finite volume. -/
theorem finite_volume_physical_edge (β spacing : ℝ) (hβ : 0 < β) (ha : 0 < spacing)
    (Ω : WilsonVacuum L β) (v : SliceHilbert L) (hv : v ∈ excitedSpace Ω)
    (hne : v ≠ 0) (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    let upper := 1 - Real.exp (-β * (12 * Fintype.card (Space L)))
    0 < -Real.log upper / spacing ∧ -Real.log upper / spacing ≤ -Real.log r / spacing := by
  dsimp only
  have h := finite_volume_excited_multiplier β hβ Ω v hv hne r hr eig
  have hpos := hr.trans_le h
  have hlt : 1 - Real.exp (-β * (12 * Fintype.card (Space L))) < 1 := by
    linarith [Real.exp_pos (-β * (12 * Fintype.card (Space L)))]
  exact ⟨div_pos (neg_pos.mpr (Real.log_neg hpos hlt)) ha,
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hr h)) ha.le⟩

/-- A minorization weight that vanishes faster than a fine time step gives a
vanishing mass certificate, including when the spacing also goes to zero. -/
theorem physical_minorization_loss {α : Type*} {l : Filter α} {w a : α → ℝ}
    (ha : ∀ᶠ n in l, 0 < a n) (hw : ∀ᶠ n in l, 0 ≤ w n ∧ w n ≤ 1/2)
    (loss : Filter.Tendsto (fun n => w n / a n) l (𝓝 0)) :
    Filter.Tendsto (fun n => -Real.log (1 - w n) / a n) l (𝓝 0) := by
  have bounded : ∀ᶠ n in l, 0 ≤ -Real.log (1 - w n) / a n ∧
      -Real.log (1 - w n) / a n ≤ 2 * (w n / a n) := by
    filter_upwards [ha,hw] with n hn h
    have ht : 0 < 1-w n := by linarith [h.2]
    have logupper := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at logupper
    have haux : (1-w n)⁻¹ - 1 ≤ 2 * w n := by
      rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ ht]
      nlinarith [mul_nonneg h.1 (show 0 ≤ 1 - 2*w n by linarith [h.2])]
    exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.le (by linarith [h.1]))) hn.le,
      by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (logupper.trans haux) hn.le⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (bounded.mono fun _ h => h.1)
    (bounded.mono fun _ h => h.2)
  simpa using loss.const_mul 2

/-- Refine a box of fixed physical side R. For V=x³ and a=R/x the certified
physical edge tends to zero, even with any running coupling bounded below
away from zero. Composing with integer side lengths gives the lattice sequence. -/
theorem fixed_box_refinement_loss (R β₀ : ℝ) (hR : 0 < R) (hβ₀ : 0 < β₀)
    (β : ℝ → ℝ) (running : ∀ᶠ x in Filter.atTop, β₀ ≤ β x) :
    Filter.Tendsto (fun x : ℝ => -Real.log (1 - Real.exp (-(12 * β x * x^3))) / (R/x))
      Filter.atTop (𝓝 0) := by
  let c := 12 * β₀
  have hc : 0 < c := by dsimp [c]; positivity
  have upper : ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-(12 * β x * x^3)) ≤ Real.exp (-c*x) := by
    filter_upwards [running,Filter.eventually_ge_atTop (1 : ℝ)] with x hβ hx
    apply Real.exp_le_exp.mpr
    have hx₀ : 0 ≤ x := by linarith
    have cube : x ≤ x^3 := by
      nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x*(x+1) by positivity)]
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_right hβ (pow_nonneg hx₀ 3),
      mul_le_mul_of_nonneg_left cube hβ₀.le]
  have small : Filter.Tendsto (fun x : ℝ => Real.exp (-c*x)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  apply physical_minorization_loss
  · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with x hx using div_pos hR hx
  · filter_upwards [upper,small.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with x h₁ h₂
    exact ⟨(Real.exp_pos _).le,h₁.trans h₂.le⟩
  · have fast : Filter.Tendsto (fun x : ℝ => x * Real.exp (-c*x) / R) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).div_const R
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds fast
    · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with x hx
      exact div_nonneg (Real.exp_pos _).le (div_pos hR hx).le
    · filter_upwards [upper,Filter.eventually_gt_atTop (0:ℝ)] with x hu hx
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu hx.le) hR.le

#print axioms fixed_box_refinement_loss
#print axioms finite_volume_physical_edge
#print axioms physical_minorization_loss
#print axioms volume_loss_of_minorization
#print axioms wilson_kernel_minorization
#print axioms finite_volume_excited_multiplier
end
end YangMills.PlaquetteTransfer
