-- SPDX-License-Identifier: Apache-2.0
import WilsonLoopDensity

/-! Reduction of the physical rate problem to even-time autocorrelation bounds
on individual located loop products. Prefactors may depend on the product. -/
namespace YangMills.PlaquetteTransfer
open Filter MeasureTheory
open scoped Topology InnerProductSpace RealInnerProductSpace
noncomputable section
variable {L : ℕ+}

/-- If all even-time autocorrelations of z are bounded by C q^(2n), its
overlap with any eigenstate at a strictly larger positive multiplier vanishes. -/
private theorem invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hs : S.IsSymmetric) (v z : H) (r q C : ℝ)
    (hq : 0 < q) (hr : q < r) (eigen : S v = r • v)
    (decay : ∀ n : ℕ, ⟪z,(S^(n+n)) z⟫_ℝ ≤ C * q^(n+n)) : ⟪v,z⟫_ℝ = 0 := by
  have hr₀ := hq.trans hr
  have eigpow (n : ℕ) : (S^n) v = r^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,eigen,smul_smul,pow_succ]
  have sym (n : ℕ) : (S^n).IsSymmetric := by
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      calc
        ⟪(S^(n+1)) x,y⟫_ℝ = ⟪S ((S^n) x),y⟫_ℝ := by rw [pow_succ',mul_apply_eq_comp]
        _ = ⟪(S^n) x,S y⟫_ℝ := hs _ _
        _ = ⟪x,(S^n) (S y)⟫_ℝ := ih _ _
        _ = _ := by rw [pow_succ]; rfl
  have small (n : ℕ) : ⟪v,z⟫_ℝ^2 ≤ (‖v‖^2*C) * ((q/r)^2)^n := by
    have h := norm_inner_le_norm (𝕜 := ℝ) v ((S^n) z)
    have overlap : ⟪v,(S^n) z⟫_ℝ = r^n * ⟪v,z⟫_ℝ := calc
      _ = ⟪(S^n) v,z⟫_ℝ := (sym n v z).symm
      _ = _ := by rw [eigpow,real_inner_smul_left]
    rw [overlap,Real.norm_eq_abs] at h
    have hsq := mul_self_le_mul_self (abs_nonneg _) h
    have autocorr : ‖(S^n) z‖^2 = ⟪z,(S^(n+n)) z⟫_ℝ := calc
      _ = ⟪(S^n) z,(S^n) z⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪z,(S^n) ((S^n) z)⟫_ℝ := sym n _ _
      _ = _ := by rw [pow_add]; rfl
    rw [← sq, ← sq, sq_abs, mul_pow, mul_pow, autocorr] at hsq
    have upper := mul_le_mul_of_nonneg_left (decay n) (sq_nonneg ‖v‖)
    have ht := hsq.trans upper
    rw [pow_add, ← sq] at ht
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, div_pow, div_pow, ← mul_div_assoc,
      le_div_iff₀ (sq_pos_of_pos (pow_pos hr₀ n))]
    nlinarith only [ht]
  have ratio : (q/r)^2 < 1 := by
    have h₁ := (div_lt_one hr₀).mpr hr
    nlinarith [div_pos hq hr₀, mul_pos (sub_pos.mpr h₁) (show 0 < 1+q/r by positivity)]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ratio).const_mul (‖v‖^2*C)
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds lim small
  simpa using (show ⟪v,z⟫_ℝ = 0 by nlinarith [sq_nonneg ⟪v,z⟫_ℝ])

set_option maxHeartbeats 1200000 in
/-- One common rate in physical units on the located products excludes excited
eigenstates below it. The lattice time spacing and all quantifiers are explicit.
This implication can be instantiated at each blocking, refinement and volume. -/
theorem physical_energy_of_loop_decay (Ω : WilsonVacuum L β) (spacing mass : ℝ)
    (spacing_pos : 0 < spacing) (mass_pos : 0 < mass)
    (decay : ∀ a ∈ loopProducts L, ∃ C : ℝ, ∀ n : ℕ,
      let z := centeredSliceVector a Ω
      ⟪z,(normalizedHilbert L β ^ (n+n)) z⟫_ℝ ≤ C * Real.exp (-mass * (spacing * (n+n : ℕ))))
    (v : SliceHilbert L) (hv : v ∈ excitedSpace Ω) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log r / spacing ∧ mass ≤ -Real.log r / spacing := by
  suffices h : mass ≤ -Real.log r / spacing from ⟨mass_pos.trans_le h,h⟩
  by_contra! hbad
  let q := Real.exp (-mass*spacing)
  have above : q < r := by
    rw [show r = Real.exp (Real.log r) from (Real.exp_log hr).symm, Real.exp_lt_exp]
    have := (div_lt_iff₀ spacing_pos).mp hbad
    linarith
  let S := normalizedHilbert L β
  have sym : S.IsSymmetric := by
    intro x y
    change ⟪‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β x,y⟫_ℝ = ⟪x,‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]
    exact congrArg (‖hilbertTransfer L β‖⁻¹ * ·) (hilbertTransfer_symmetric β x y)
  have zero (a) (ha : a ∈ loopProducts L) : ⟪v,centeredSliceVector a Ω⟫_ℝ = 0 := by
    obtain ⟨C,hC⟩ := decay a ha
    apply invisible_above_rate S sym v _ r q C (Real.exp_pos _) above eig
    intro n
    have e : q^(n+n) = Real.exp (-mass * (spacing * (n+n : ℕ))) := by
      change Real.exp (-mass*spacing) ^ (n+n) = _
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [e]; exact hC n
  have total : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact zero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (total hv))

#print axioms physical_energy_of_loop_decay
end
end YangMills.PlaquetteTransfer
