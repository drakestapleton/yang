-- SPDX-License-Identifier: Apache-2.0
import WilsonLocatedLoops

/-! Located loop products generate the excited physical Hilbert space at
finite volume after insertion against the positive vacuum and centering. -/
namespace YangMills.PlaquetteTransfer
open MeasureTheory
open scoped Topology InnerProductSpace RealInnerProductSpace
noncomputable section
variable {L : ℕ+}

abbrev loopAlgebra (L : ℕ+) := Algebra.adjoin ℝ (Set.range (@loopObservable L))
abbrev loopProducts (L : ℕ+) := Submonoid.closure (Set.range (@loopObservable L))

/-- Apply real Stone-Weierstrass on the compact quotient determined by all
located traces, then pull the uniform approximation back to the slice. -/
theorem located_loops_uniformly_dense (f : V (Slice L)) (hf : f ∈ physicalSlices L) :
    f ∈ (loopAlgebra L).topologicalClosure := by
  let s := Setoid.ker (fun U : Slice L => fun p : LocatedLoop L => loopObservable p U)
  let Q := Quotient s
  let π : C(Slice L,Q) := ⟨Quotient.mk s, continuous_quot_mk⟩
  let pull := ContinuousMap.compRightAlgHom ℝ ℝ π
  let test (p : LocatedLoop L) : C(Q,ℝ) :=
    ⟨Quotient.lift (loopObservable p) (fun _ _ h => congrFun h p),
      continuous_coinduced_dom.mpr (loopObservable p).continuous⟩
  let A := Algebra.adjoin ℝ (Set.range test)
  have sep : A.SeparatesPoints := by
    rintro ⟨x⟩ ⟨y⟩ h
    have different : ∃ p, loopObservable p x ≠ loopObservable p y := by
      by_contra! eqn
      exact h (Quotient.sound (funext eqn))
    obtain ⟨p,hp⟩ := different
    exact ⟨_,⟨test p,Algebra.subset_adjoin (Set.mem_range_self p),rfl⟩,hp⟩
  have hfiber (x y : Slice L) (h : s.r x y) : f x = f y := by
    obtain ⟨g,rfl⟩ := located_loops_separate x y (congrFun h)
    exact (hf g x).symm
  let F : C(Q,ℝ) := ⟨Quotient.lift f hfiber, continuous_coinduced_dom.mpr f.continuous⟩
  have maps : A ≤ (loopAlgebra L).comap pull := by
    apply Algebra.adjoin_le
    rintro _ ⟨p,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self p)
  exact map_mem_closure (ContinuousMap.compRightAlgHom_continuous ℝ ℝ π)
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A sep F) maps

private theorem product_physical {a : V (Slice L)} (h : a ∈ loopProducts L) :
    a ∈ physicalSlices L := by
  induction h using Submonoid.closure_induction with
  | mem f h => obtain ⟨p,rfl⟩ := h; exact loop_physical p
  | one => intro g U; rfl
  | mul _ _ _ _ ih jh => exact mul_physical ih jh

def excitedSpace (Ω : WilsonVacuum L β) : Submodule ℝ (SliceHilbert L) :=
  physicalHilbert L ⊓ LinearMap.ker (innerSL ℝ (embedSlice L Ω.ψ)).toLinearMap

private def removeVacuum (Ω : WilsonVacuum L β) : SliceHilbert L →L[ℝ] SliceHilbert L :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (embedSlice L Ω.ψ)).smulRight (embedSlice L Ω.ψ)

/-- The closed real linear span includes all orthogonal physical excitations.
The constant in a product is allowed, so its centered vector is zero. -/
theorem centered_located_loops_dense (Ω : WilsonVacuum L β) :
    (Submodule.span ℝ ((fun a => centeredSliceVector (L := L) a Ω) '' (loopProducts L : Set (V (Slice L))))).topologicalClosure =
      excitedSpace Ω := by
  let J := embedSlice L
  let p := J Ω.ψ
  let P := removeVacuum Ω
  let B := (P.comp J).comp (ContinuousLinearMap.mul ℝ _ Ω.ψ)
  let V₀ := Submodule.span ℝ ((fun a => centeredSliceVector (L := L) a Ω) '' (loopProducts L : Set (V (Slice L))))
  have eqB (a : V (Slice L)) : B a = centeredSliceVector a Ω := by
    change P (J (Ω.ψ * a)) = P (J (a * Ω.ψ))
    rw [mul_comm]
  have hp : ⟪p,p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖p‖ = 1 from Ω.normalized, one_pow]
  have lift (f : V (Slice L)) (hf : f ∈ physicalSlices L) : J f ∈ physicalHilbert L :=
    ((physicalSlices L).map J.toLinearMap).le_topologicalClosure ⟨f,hf,rfl⟩
  have Pphy (v : SliceHilbert L) (hv : v ∈ physicalHilbert L) : P v ∈ excitedSpace Ω := by
    change v - ⟪p,v⟫_ℝ • p ∈ excitedSpace Ω
    constructor
    · exact (physicalHilbert L).sub_mem hv ((physicalHilbert L).smul_mem _ (lift Ω.ψ Ω.physical))
    · change ⟪p,v-⟪p,v⟫_ℝ • p⟫_ℝ = 0
      rw [inner_sub_right,real_inner_smul_right,hp,mul_one,sub_self]
  apply le_antisymm
  · apply V₀.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact Pphy _ (lift (a * Ω.ψ) (mul_physical (product_physical ha) Ω.physical))
    · exact (Submodule.isClosed_topologicalClosure _).inter (innerSL ℝ p).isClosed_ker
  · intro v hv
    have map_words : (loopAlgebra L).toSubmodule ≤ V₀.comap B.toLinearMap := by
      rw [show (loopAlgebra L).toSubmodule = _ from Algebra.adjoin_eq_span ℝ (Set.range (@loopObservable L)),
        Submodule.span_le]
      intro a ha
      change B a ∈ V₀
      rw [eqB]
      exact Submodule.subset_span ⟨a,ha,rfl⟩
    have fromObs (a : V (Slice L)) (ha : a ∈ physicalSlices L) : B a ∈ V₀.topologicalClosure :=
      map_mem_closure B.continuous (located_loops_uniformly_dense a ha) map_words
    have covered (f : V (Slice L)) (hf : f ∈ physicalSlices L) : P (J f) ∈ V₀.topologicalClosure := by
      let a : V (Slice L) := ⟨fun x => f x / Ω.ψ x, f.continuous.div Ω.ψ.continuous (fun x => (Ω.positive x).ne')⟩
      have ha : a ∈ physicalSlices L := fun h x => by
        change f (changeGauge h x) / Ω.ψ (changeGauge h x) = f x / Ω.ψ x
        rw [hf h x,Ω.physical h x]
      have cancel : Ω.ψ * a = f := ContinuousMap.ext fun x => by
        change Ω.ψ x * (f x / Ω.ψ x) = f x; field_simp [(Ω.positive x).ne']
      have e := fromObs a ha
      change P (J (Ω.ψ * a)) ∈ _ at e
      rwa [cancel] at e
    have live : P v ∈ V₀.topologicalClosure :=
      closure_minimal (s := (((physicalSlices L).map J.toLinearMap) : Set _))
        (t := P ⁻¹' (V₀.topologicalClosure : Set _))
        (by rintro _ ⟨f,hf,rfl⟩; exact covered f hf)
        (V₀.isClosed_topologicalClosure.preimage P.continuous) hv.1
    change v - ⟪p,v⟫_ℝ • p ∈ _ at live
    simpa only [show ⟪p,v⟫_ℝ = 0 from hv.2,zero_smul,sub_zero] using live

#print axioms located_loops_uniformly_dense
#print axioms centered_located_loops_dense
end
end YangMills.PlaquetteTransfer
