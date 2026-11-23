-- SPDX-License-Identifier: Apache-2.0
import WilsonPlaquetteTransfer
import Mathlib.Analysis.Quaternion

/-! Simultaneous SU(2) conjugacy from fundamental traces. Average left-right
quaternion multiplication over the closure of the paired holonomy group. -/
namespace YangMills.PlaquetteTransfer
open MeasureTheory FundamentalSU2
open scoped Quaternion Topology Matrix.Norms.Frobenius ComplexConjugate
noncomputable section

private def unpack : M →ₗ[ℝ] Quaternion ℝ where
  toFun A := ⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩
  map_add' _ _ := rfl
  map_smul' r A := by ext <;> simp [Matrix.smul_apply]

private theorem quat_cont : Continuous linkQuaternion :=
  unpack.toContinuousLinearMap.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

private theorem quat_inj : Function.Injective linkQuaternion := by
  intro u v h
  have h₁ := congrArg QuaternionAlgebra.re h
  have h₂ := congrArg QuaternionAlgebra.imI h
  have h₃ := congrArg QuaternionAlgebra.imJ h
  have h₄ := congrArg QuaternionAlgebra.imK h
  have ha : u.val.val 0 0 = v.val.val 0 0 := Complex.ext h₁ h₂
  have hb : u.val.val 0 1 = v.val.val 0 1 := Complex.ext h₃ h₄
  obtain ⟨hu,hu'⟩ := u.property
  obtain ⟨hv,hv'⟩ := v.property
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hu'.trans ((congrArg (fun z : ℂ => -conj z) hb).trans hv'.symm)
  · exact hu.trans ((congrArg (conj : ℂ → ℂ) ha).trans hv.symm)

private theorem quat_polar (q : Quaternion ℝ) (hq : q ≠ 0) :
    ∃ (k : G) (r : ℝ), r ≠ 0 ∧ q = r • linkQuaternion k := by
  let z : ℂ := ⟨q.re,q.imI⟩
  let w : ℂ := ⟨q.imJ,q.imK⟩
  let A : M := !![z,w; -conj w,conj z]
  have hA : A ∈ quaternionAlgebra := ⟨rfl,rfl⟩
  obtain ⟨k,hk⟩ := polar hA
  have he : q = length A • linkQuaternion k := by
    have h := congrArg unpack hk
    exact h.trans (unpack.map_smul (length A) k.val.val)
  exact ⟨k,length A,fun hz => hq (by simpa [hz] using he),he⟩

private def baseQuat (i : Fin 4) : Quaternion ℝ :=
  ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩] i

private def coord (i : Fin 4) : Quaternion ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ![q.re,q.imI,q.imJ,q.imK] i
      map_add' := by intro x y; fin_cases i <;> rfl
      map_smul' := by intro r x; fin_cases i <;> rfl }

private def act (a b : G) : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  ((ContinuousLinearMap.mul ℝ (Quaternion ℝ)).flip (linkQuaternion b⁻¹)).comp
    (ContinuousLinearMap.mul ℝ _ (linkQuaternion a))

private theorem four_coords (a b : G) :
    ∑ i, coord i (act a b (baseQuat i)) = 4 * normalizedTrace a * normalizedTrace b := by
  change (∑ i : Fin 4, ![QuaternionAlgebra.re,QuaternionAlgebra.imI,QuaternionAlgebra.imJ,QuaternionAlgebra.imK] i
    (linkQuaternion a * baseQuat i * linkQuaternion b⁻¹)) = _
  rw [linkQuaternion_inv, normalizedTrace_scalar, normalizedTrace_scalar]
  change _ = 4 * (linkQuaternion a).re * (linkQuaternion b).re
  simp [Fin.sum_univ_four, baseQuat, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- Every pair in a subgroup has the same fundamental trace. One and the
same unit quaternion then intertwines *all* pairs, including noncommuting ones. -/
theorem paired_trace_conjugacy (H : Subgroup (G × G))
    (same : ∀ h : H, normalizedTrace h.val.1 = normalizedTrace h.val.2) :
    ∃ k : G, ∀ h : H, h.val.1 * k = k * h.val.2 := by
  let K := H.topologicalClosure
  letI : CompactSpace K := isCompact_iff_compactSpace.mp H.isClosed_topologicalClosure.isCompact
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  have trCont : Continuous normalizedTrace := by
    exact (funext normalizedTrace_scalar) ▸ Quaternion.continuous_re.comp quat_cont
  have hclosed : IsClosed {h : G × G | normalizedTrace h.1 = normalizedTrace h.2} :=
    isClosed_eq (trCont.comp continuous_fst) (trCont.comp continuous_snd)
  have sameK (h : K) : normalizedTrace h.val.1 = normalizedTrace h.val.2 :=
    closure_minimal (fun x hx => same ⟨x,hx⟩) hclosed h.property
  let f (i : Fin 4) (h : K) := act h.val.1 h.val.2 (baseQuat i)
  have cont (i) : Continuous (f i) :=
    ((quat_cont.comp (continuous_fst.comp continuous_subtype_val)).mul continuous_const).mul
      (quat_cont.comp ((continuous_snd.comp continuous_subtype_val).inv))
  have integ (i) : Integrable (f i) μ := (cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let z (i) := ∫ h, f i h ∂μ
  have nonzero : ∃ i, z i ≠ 0 := by
    by_contra! hz
    have he : ∫ h, (∑ i, coord i (f i h)) ∂μ = 0 := by
      rw [integral_finsetSum (f := fun i h => coord i (f i h)) _ (fun i _ => ((coord i).continuous.comp (cont i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      simp only [(coord _).integral_comp_comm (integ _)]
      change ∑ i, coord i (z i) = 0
      simp [hz]
    have eqn (h : K) : ∑ i, coord i (f i h) = 4 * normalizedTrace h.val.1 ^ 2 := by
      rw [four_coords, ← sameK h]; ring
    simp_rw [eqn] at he
    have pos := (continuous_const.mul ((trCont.comp (continuous_fst.comp (continuous_subtype_val (p := (· ∈ K))))).pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (μ := μ) (HasCompactSupport.of_compactSpace _) (fun h : K => show 0 ≤ 4 * normalizedTrace h.val.1 ^ 2 by positivity)
      (x := (1 : K)) (by norm_num [normalizedTrace_scalar])
    exact pos.ne' he
  obtain ⟨i,hi⟩ := nonzero
  obtain ⟨k,r,hr,hk⟩ := quat_polar _ hi
  refine ⟨k,fun h => ?_⟩
  let g : K := ⟨h.val,H.le_topologicalClosure h.property⟩
  have eqn (j : K) : act g.val.1 g.val.2 (f i j) = f i (g*j) := by
    change _ * (_ * _ * _) * _ = linkQuaternion (g.val.1 * j.val.1) * _ * linkQuaternion (g.val.2 * j.val.2)⁻¹
    rw [mul_inv_rev, linkQuaternion_mul,linkQuaternion_mul]; simp only [mul_assoc]
  have fix : act g.val.1 g.val.2 (z i) = z i := by
    rw [show act g.val.1 g.val.2 (z i) = ∫ j, act g.val.1 g.val.2 (f i j) ∂μ from
      ((act _ _).integral_comp_comm (integ i)).symm]
    simp_rw [eqn]
    exact integral_mul_left_eq_self _ _
  rw [hk,map_smul] at fix
  have he := (smul_right_injective _ hr) fix
  apply quat_inj
  rw [linkQuaternion_mul,linkQuaternion_mul]
  change linkQuaternion h.val.1 * linkQuaternion k * linkQuaternion h.val.2⁻¹ = linkQuaternion k at he
  have t := congrArg (· * linkQuaternion h.val.2) he
  simpa only [mul_assoc, ← linkQuaternion_mul,inv_mul_cancel,mul_one] using t

#print axioms paired_trace_conjugacy
end
end YangMills.PlaquetteTransfer
