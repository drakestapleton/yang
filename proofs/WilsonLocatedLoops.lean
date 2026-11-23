-- SPDX-License-Identifier: Apache-2.0
import WilsonLoopConjugacy
import WilsonPlaquetteVacuum

/-! Located spatial loops on the periodic graph. Paths retain their endpoints,
may traverse a link backwards, and may wind around the torus. -/
namespace YangMills.PlaquetteTransfer
open MeasureTheory
open scoped Topology InnerProductSpace RealInnerProductSpace
noncomputable section
variable {L : ℕ+}

/-- Finite paths in the spatial slice with its actual periodic endpoints. -/
inductive SlicePath (L : ℕ+) : Space L → Space L → Type
  | stay (x) : SlicePath L x x
  | edge (x i) : SlicePath L x (shift x i)
  | rev {x y} : SlicePath L x y → SlicePath L y x
  | join {x y z} : SlicePath L x y → SlicePath L y z → SlicePath L x z

def SlicePath.hol {x y} (p : SlicePath L x y) (U : Slice L) : G :=
  match p with
  | .stay _ => 1
  | .edge z i => U (z,i)
  | .rev p => (p.hol U)⁻¹
  | .join p q => p.hol U * q.hol U

theorem SlicePath.continuous_hol {x y} (p : SlicePath L x y) : Continuous p.hol := by
  induction p with
  | stay => exact continuous_const
  | edge x i => exact continuous_apply (x,i)
  | rev _ ih => exact ih.inv
  | join _ _ ih jh => exact ih.mul jh

theorem SlicePath.gauge {x y} (p : SlicePath L x y) (h : Vertical L) (U : Slice L) :
    p.hol (changeGauge h U) = h x * p.hol U * (h y)⁻¹ := by
  induction p with
  | stay => simp [hol]
  | edge => rfl
  | rev p ih => rw [hol, ih]; simp [hol, mul_assoc]
  | join p q ih jh => rw [hol, ih, jh]; simp [hol, mul_assoc]

abbrev LocatedLoop (L : ℕ+) := Σ x : Space L, SlicePath L x x

def loopObservable (p : LocatedLoop L) : V (Slice L) :=
  ⟨fun U => normalizedTrace (p.2.hol U), by
    simp_rw [normalizedTrace_scalar]
    exact Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply _).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp p.2.continuous_hol))))⟩

theorem loop_physical (p : LocatedLoop L) : loopObservable p ∈ physicalSlices L := by
  intro h U
  change normalizedTrace (p.2.hol (changeGauge h U)) = _
  rw [p.2.gauge]
  change ((_ * _ * _ : FundamentalSU2.M).trace.re / 2) = _
  rw [Matrix.trace_mul_comm]
  change (((h p.1)⁻¹ * (h p.1 * p.2.hol U)).val.val.trace.re / 2) = _
  simp [← mul_assoc]; rfl

private theorem root_path (x : Space L) : Nonempty (SlicePath L 0 x) := by
  have walk (s : Space L) (i : Fin 3) (n : ℕ) :
      Nonempty (SlicePath L s (s + n • Pi.single i 1)) := by
    induction n with
    | zero => simpa using Nonempty.intro (SlicePath.stay (L := L) s)
    | succ n ih =>
      obtain ⟨p⟩ := ih
      simpa only [shift, succ_nsmul, add_assoc] using
        Nonempty.intro (p.join (.edge _ i))
  have move (s : Space L) (i : Fin 3) (a : ZMod L.val) : Nonempty (SlicePath L s (s + Pi.single i a)) := by
    convert walk s i a.val using 2
    ext j
    by_cases h : i = j
    · subst j
      change s i + (Pi.single i a : Space L) i = s i + a.val • ((Pi.single i 1 : Space L) i)
      simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  obtain ⟨p⟩ := move 0 0 (x 0)
  obtain ⟨q⟩ := move _ 1 (x 1)
  obtain ⟨r⟩ := move _ 2 (x 2)
  convert Nonempty.intro ((p.join q).join r) using 2
  ext i; fin_cases i <;> simp

private def basedPairs (U W : Slice L) : Subgroup (G × G) where
  carrier := {h | ∃ p : SlicePath L 0 0, (p.hol U, p.hol W) = h}
  one_mem' := ⟨.stay 0,rfl⟩
  mul_mem' := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨p.join q,rfl⟩
  inv_mem' := by rintro _ ⟨p,rfl⟩; exact ⟨p.rev,rfl⟩

/-- Fundamental traces of closed walks separate gauge orbits, at every side
length, including self-links when L=1. -/
theorem located_loops_separate (U W : Slice L)
    (same : ∀ p : LocatedLoop L, loopObservable p U = loopObservable p W) :
    ∃ h : Vertical L, W = changeGauge h U := by
  let H := basedPairs U W
  have tr (h : H) : normalizedTrace h.val.1 = normalizedTrace h.val.2 := by
    obtain ⟨p,hp⟩ := h.property
    rw [← hp]
    exact same ⟨0,p⟩
  obtain ⟨k,hk⟩ := paired_trace_conjugacy H tr
  let path (x : Space L) := Classical.choice (root_path x)
  let h (x : Space L) := ((path x).hol W)⁻¹ * k⁻¹ * (path x).hol U
  refine ⟨h,?_⟩
  funext e
  obtain ⟨x,i⟩ := e
  let y := shift x i
  let p := ((path x).join (.edge x i)).join (path y).rev
  have he := hk ⟨(p.hol U,p.hol W),p,rfl⟩
  change ((path x).hol U * U (x,i) * ((path y).hol U)⁻¹) * k =
    k * ((path x).hol W * W (x,i) * ((path y).hol W)⁻¹) at he
  change W (x,i) = _ * U (x,i) * _
  dsimp [h,changeGauge]
  have e := congrArg (fun a => ((path x).hol W)⁻¹ * k⁻¹ * a * (path y).hol W) he
  simpa [mul_assoc, y] using e.symm

#print axioms located_loops_separate
end
end YangMills.PlaquetteTransfer
