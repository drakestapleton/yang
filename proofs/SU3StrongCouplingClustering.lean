-- SPDX-License-Identifier: Apache-2.0
import FundamentalSU3
import SU3HaarWeingarten
import SU3PlaquetteVacuum
import WilsonPolymerBridge
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Unconditional Volume-Uniform Exponential Clustering for 4D SU(3) Wilson Gauge Theory

Proves UNCONDITIONAL, VOLUME-UNIFORM exponential decay of connected two-point correlations
directly from the actual finite-volume 4D `SU(3)` Wilson measure on ANY 4D periodic box
`BoxSite dims` (with `∀ μ, 1 < (dims μ).val`) throughout the Frobenius-variance TV window
`su3Row β := (3 * √6 / 2) * β * exp (3 * β) < 1` (covering ALL `0 ≤ β ≤ 33 / 200 = 0.165`,
including `β < 1 / 12` and `β = 4 / 25 = 0.16`):

1. **Isotropic `PublicWilson.wilsonLaw su3GaugeGroup l β su3Haar`** (`dims = fun _ => l`):
   Direct exponential clustering of gauge-invariant spatial `SU(3)` plaquettes and arbitrary
   oscillation-bounded observables uniformly in `l ≥ 2`.
2. **Rectangular `L^3 × N` Wilson measure** (`dims = rectDims L N`):
   Exact equivalence with `SU3Transfer.wilsonMoment`, yielding uniform-in-`(L, N)` decay
   of `connectedSlice` for all `L ≥ 2, N = extent d r` (`r ≥ max 1 d`).
3. **Unconditional Transfer-Matrix Spectral Edge** (`su3_plaquette_unconditional_spectral_edge`):
   Taking `r → ∞` at fixed `L ≥ 2` feeds the uniform-in-`L` rate directly into
   `SU3Transfer.latticeEnergyMeasure`, proving `ν_plaq (Set.Iio (-Real.log (su3Row β))) = 0`!
4. **Broken-model negative controls (`neg_ctrl_*`)** verifying non-vacuity of the window
   and lattice-size hypotheses.
-/

set_option autoImplicit false

namespace YangMills.SU3Clustering

open MeasureTheory ProbabilityTheory Filter Real Matrix
open YangMills YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Transfer
open scoped BigOperators ENNReal Topology Matrix.Norms.Frobenius ComplexConjugate ProbabilityTheory

noncomputable section

/-! ## 1. General 4D Periodic Box Lattice `BoxSite dims` -/

abbrev BoxSite (dims : Axis → ℕ+) := (μ : Axis) → ZMod (dims μ).val
abbrev BoxEdge (dims : Axis → ℕ+) := BoxSite dims × Axis
abbrev BoxFace (dims : Axis → ℕ+) := BoxSite dims × Directions
abbrev BoxConfig (dims : Axis → ℕ+) := BoxEdge dims → G3

def boxShift {dims : Axis → ℕ+} (i : Axis) : BoxSite dims :=
  Pi.single (M := fun μ : Axis => ZMod (dims μ).val) i 1

def boxPlaquette {dims : Axis → ℕ+} (U : BoxConfig dims) (x : BoxSite dims) (i j : Axis) : G3 :=
  U (x, i) * (U (x + boxShift i, j) * ((U (x + boxShift j, i))⁻¹ * (U (x, j))⁻¹))

def boxEnergy {dims : Axis → ℕ+} (U : BoxConfig dims) : ℝ :=
  ∑ p : BoxFace dims, (1 - normalizedTrace (boxPlaquette U p.1 p.2.val.1 p.2.val.2))

abbrev boxPrior (dims : Axis → ℕ+) : Measure (BoxConfig dims) :=
  Measure.pi fun _ => su3Haar

def boxWilsonLaw (dims : Axis → ℕ+) (β : ℝ) : Measure (BoxConfig dims) :=
  let prior := boxPrior dims
  let density := fun U : BoxConfig dims => Real.exp (-β * boxEnergy U)
  prior.withDensity fun U => ENNReal.ofReal (density U / ∫ V, density V ∂prior)

theorem boxEnergy_isotropic (l : ℕ+) (U : Configuration su3GaugeGroup l) :
    boxEnergy (dims := fun _ => l) U = wilsonEnergy U := by
  unfold boxEnergy wilsonEnergy normalizedTrace boxPlaquette plaquette boxShift
  refine Finset.sum_congr rfl fun p _ => ?_
  have h3 : ((su3GaugeGroup.n + 1 : ℕ) : ℝ) = 3 := by norm_num [su3GaugeGroup]
  rw [h3]

/-- When all 4 dimensions equal `l`, `boxWilsonLaw` is IDENTICAL to `PublicWilson.wilsonLaw`. -/
theorem boxWilsonLaw_isotropic (l : ℕ+) (β : ℝ) :
    boxWilsonLaw (fun _ => l) β = su3WilsonLaw l β := by
  unfold boxWilsonLaw su3WilsonLaw wilsonLaw boxPrior
  simp_rw [boxEnergy_isotropic]

theorem boxEnergy_continuous (dims : Axis → ℕ+) :
    Continuous (boxEnergy (dims := dims)) := by
  unfold boxEnergy
  apply continuous_finsetSum
  intro p _
  have h : Continuous (fun U : BoxConfig dims => boxPlaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold boxPlaquette
    fun_prop
  exact continuous_const.sub (trace_continuous.comp h)

theorem boxWilsonLaw_probability (dims : Axis → ℕ+) (β : ℝ) :
    IsProbabilityMeasure (boxWilsonLaw dims β) := by
  unfold boxWilsonLaw
  have hcont : Continuous (fun U : BoxConfig dims => Real.exp (-β * boxEnergy U)) :=
    Real.continuous_exp.comp (continuous_const.mul (boxEnergy_continuous dims))
  have hint : Integrable (fun U : BoxConfig dims => Real.exp (-β * boxEnergy U)) (boxPrior dims) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZpos : 0 < ∫ V, Real.exp (-β * boxEnergy V) ∂boxPrior dims := integral_exp_pos hint
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : ∫⁻ U, ENNReal.ofReal (Real.exp (-β * boxEnergy U) /
      ∫ V, Real.exp (-β * boxEnergy V) ∂boxPrior dims) ∂boxPrior dims =
      ENNReal.ofReal (∫ U, Real.exp (-β * boxEnergy U) /
        ∫ V, Real.exp (-β * boxEnergy V) ∂boxPrior dims ∂boxPrior dims) :=
    (ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun U => div_nonneg (Real.exp_pos _).le hZpos.le)).symm
  rw [hlint, integral_div, div_self hZpos.ne', ENNReal.ofReal_one]

/-! ## 2. 4D Box Incidence Geometry and Exact One-Link Factorization -/

variable {dims : Axis → ℕ+}

private theorem box_shifted_ne (hdims : ∀ μ, 1 < (dims μ).val) (x : BoxSite dims) (i : Axis) :
    x + boxShift i ≠ x := by
  haveI : Fact (1 < (dims i).val) := ⟨hdims i⟩
  intro h
  have h' := congrFun h i
  simp [boxShift] at h'

def boxCorners (p : BoxFace dims) : BoxEdge dims × BoxEdge dims × BoxEdge dims × BoxEdge dims :=
  let i := p.2.val.1
  let j := p.2.val.2
  ((p.1, i), (p.1 + boxShift i, j), (p.1 + boxShift j, i), (p.1, j))

def boxIncidentFaces (e : BoxEdge dims) : Finset (BoxFace dims) :=
  (Finset.univ.filter (fun p : Directions => p.val.1 = e.2 ∨ p.val.2 = e.2)).biUnion fun p =>
    {(e.1, p), (e.1 - boxShift (if p.val.1 = e.2 then p.val.2 else p.val.1), p)}

private theorem box_direction_count (μ : Axis) :
    (Finset.univ.filter (fun p : Directions => p.val.1 = μ ∨ p.val.2 = μ)).card = 3 := by
  fin_cases μ <;> decide

theorem box_incident_faces_le_six (e : BoxEdge dims) : (boxIncidentFaces e).card ≤ 6 := by
  unfold boxIncidentFaces
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Directions => p.val.1 = e.2 ∨ p.val.2 = e.2), 2 :=
      Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
    _ = 6 := by simp [box_direction_count]

theorem box_incident_faces_eq_six (hdims : ∀ μ, 1 < (dims μ).val) (e : BoxEdge dims) :
    (boxIncidentFaces e).card = 6 := by
  classical
  unfold boxIncidentFaces
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _p ∈ Finset.univ.filter (fun p : Directions => p.val.1 = e.2 ∨ p.val.2 = e.2), 2 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]
        simp only [Finset.mem_singleton, Prod.mk.injEq, and_true, eq_sub_iff_add_eq]
        exact box_shifted_ne hdims _ _
      _ = 6 := by simp [box_direction_count]
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro z hp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with h | h <;> exact hpq (congrArg Prod.snd h)

def boxIncidences (e : BoxEdge dims) := (boxIncidentFaces e) ×ˢ (Finset.univ : Finset (Fin 3))

theorem box_incidence_count (hdims : ∀ μ, 1 < (dims μ).val) (e : BoxEdge dims) :
    (boxIncidences e).card = 18 := by
  simp [boxIncidences, box_incident_faces_eq_six hdims]

private theorem box_incident_iff (p : BoxFace dims) (e : BoxEdge dims) :
    p ∈ boxIncidentFaces e ↔ (boxCorners p).1 = e ∨ (boxCorners p).2.1 = e ∨
      (boxCorners p).2.2.1 = e ∨ (boxCorners p).2.2.2 = e := by
  rcases p with ⟨x, q⟩
  have hmem : (x, q) ∈ boxIncidentFaces e ↔ (q.val.1 = e.2 ∨ q.val.2 = e.2) ∧
      (x = e.1 ∨ x = e.1 - boxShift (if q.val.1 = e.2 then q.val.2 else q.val.1)) := by
    simp only [boxIncidentFaces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨q', h, ⟨ha, rfl⟩ | ⟨hb, rfl⟩⟩
      · exact ⟨h, Or.inl ha⟩
      · exact ⟨h, Or.inr hb⟩
    · rintro ⟨h, ha | hb⟩
      · exact ⟨q, h, Or.inl ⟨ha, rfl⟩⟩
      · exact ⟨q, h, Or.inr ⟨hb, rfl⟩⟩
  rw [hmem]
  have hij := ne_of_lt q.property
  rcases e with ⟨y, μ⟩
  by_cases hi : q.val.1 = μ <;> by_cases hj : q.val.2 = μ <;>
    simp [boxCorners, hi, hj, eq_sub_iff_add_eq, or_comm] at *

theorem box_corners_distinct (hdims : ∀ μ, 1 < (dims μ).val) (p : BoxFace dims) :
    let (a, b, c, d) := boxCorners p
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  let a := (boxCorners p).1
  let b := (boxCorners p).2.1
  let c := (boxCorners p).2.2.1
  let d := (boxCorners p).2.2.2
  have ij := ne_of_lt p.2.property
  refine ⟨fun h => ij (congrArg Prod.snd h),
    fun h => box_shifted_ne hdims p.1 p.2.val.2 (congrArg Prod.fst h).symm,
    fun h => ij (congrArg Prod.snd h),
    fun h => ij (congrArg Prod.snd h).symm,
    fun h => box_shifted_ne hdims p.1 p.2.val.1 (congrArg Prod.fst h),
    fun h => ij (congrArg Prod.snd h)⟩

def boxNeighbor (e : BoxEdge dims) (p : BoxFace dims) : Fin 3 → BoxEdge dims × Bool :=
  let (a, b, c, d) := boxCorners p
  if a = e then ![(b, false), (c, true), (d, true)]
  else if b = e then ![(c, true), (d, true), (a, false)]
  else if c = e then ![(b, true), (a, true), (d, false)]
  else ![(c, false), (b, true), (a, true)]

theorem box_neighbor_ne_self (hdims : ∀ μ, 1 < (dims μ).val) {e : BoxEdge dims} {p : BoxFace dims}
    (hp : p ∈ boxIncidentFaces e) (j : Fin 3) : (boxNeighbor e p j).1 ≠ e := by
  have h := box_corners_distinct hdims p
  have hh := (box_incident_iff p e).mp hp
  unfold boxNeighbor
  generalize boxCorners p = Q at *
  obtain ⟨a, b, c, d⟩ := Q
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  rcases hh with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp_all [ne_comm]

theorem box_neighbor_distinct (hdims : ∀ μ, 1 < (dims μ).val) {e : BoxEdge dims} {p : BoxFace dims}
    (hp : p ∈ boxIncidentFaces e) :
    (boxNeighbor e p 0).1 ≠ (boxNeighbor e p 1).1 ∧
    (boxNeighbor e p 0).1 ≠ (boxNeighbor e p 2).1 ∧
    (boxNeighbor e p 1).1 ≠ (boxNeighbor e p 2).1 := by
  have h := box_corners_distinct hdims p
  have hh := (box_incident_iff p e).mp hp
  unfold boxNeighbor
  generalize boxCorners p = Q at *
  obtain ⟨a, b, c, d⟩ := Q
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  rcases hh with rfl | rfl | rfl | rfl <;> simp_all [ne_comm]

theorem box_neighbor_axis_step (e : BoxEdge dims) {p : BoxFace dims}
    (hp : p ∈ boxIncidentFaces e) (j : Fin 3) (t : Axis) :
    let d := (boxNeighbor e p j).1.1 t - e.1 t
    d = 0 ∨ d = 1 ∨ d = -1 := by
  let inFace := fun a : BoxEdge dims => (boxCorners p).1 = a ∨ (boxCorners p).2.1 = a ∨
    (boxCorners p).2.2.1 = a ∨ (boxCorners p).2.2.2 = a
  have hasNeighbor : inFace (boxNeighbor e p j).1 := by
    unfold inFace boxNeighbor
    generalize boxCorners p = Q
    rcases Q with ⟨a, b, c, d⟩
    dsimp only
    split
    · fin_cases j <;> simp
    split
    · fin_cases j <;> simp
    split <;> fin_cases j <;> simp
  have displaced (i : Axis) :
      (p.1 + boxShift (dims := dims) i : BoxSite dims) t = p.1 t ∨
      (p.1 + boxShift (dims := dims) i : BoxSite dims) t = p.1 t + 1 := by
    by_cases h : t = i
    · subst h; right; simp [boxShift]
    · left; simp [boxShift, Pi.single_eq_of_ne h]
  have site (a : BoxEdge dims) (ha : inFace a) : a.1 t = p.1 t ∨ a.1 t = p.1 t + 1 := by
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact displaced _
    · exact displaced _
    · exact Or.inl rfl
  rcases site e ((box_incident_iff p e).mp hp) with h | h <;>
    rcases site _ hasNeighbor with h' | h' <;> simp [h, h']

def boxNeighborIncidenceCount (e a : BoxEdge dims) : ℕ :=
  ∑ i ∈ boxIncidences e, if (boxNeighbor e i.1 i.2).1 = a then 1 else 0

theorem box_incidence_row (hdims : ∀ μ, 1 < (dims μ).val) (e : BoxEdge dims) :
    ∑ a : BoxEdge dims, (boxNeighborIncidenceCount e a : ℝ) = 18 := by
  simp only [boxNeighborIncidenceCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  simp [box_incidence_count hdims]

theorem box_incidence_self (hdims : ∀ μ, 1 < (dims μ).val) (e : BoxEdge dims) :
    boxNeighborIncidenceCount e e = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hp := (Finset.mem_product.mp hi).1
  rw [if_neg (box_neighbor_ne_self hdims hp i.2)]

private def boxTraverse (U : BoxConfig dims) (k : BoxEdge dims × Bool) : G3 :=
  if k.2 then (U k.1)⁻¹ else U k.1

def boxStaple (U : BoxConfig dims) (e : BoxEdge dims) (p : BoxFace dims) : G3 :=
  boxTraverse U (boxNeighbor e p 0) * boxTraverse U (boxNeighbor e p 1) *
    boxTraverse U (boxNeighbor e p 2)

private theorem box_face_delta (hdims : ∀ μ, 1 < (dims μ).val)
    (U : BoxConfig dims) (e : BoxEdge dims) (v : G3) (p : BoxFace dims) :
    let V := Function.update U e v
    normalizedTrace (boxPlaquette V p.1 p.2.val.1 p.2.val.2) -
      normalizedTrace (boxPlaquette U p.1 p.2.val.1 p.2.val.2) =
      if p ∈ boxIncidentFaces e then
        normalizedTrace (v * boxStaple U e p) - normalizedTrace (U e * boxStaple U e p)
      else 0 := by
  classical
  let V := Function.update U e v
  have hdist := box_corners_distinct hdims p
  have hinc := box_incident_iff p e
  change normalizedTrace (V (boxCorners p).1 * (V (boxCorners p).2.1 *
      ((V (boxCorners p).2.2.1)⁻¹ * (V (boxCorners p).2.2.2)⁻¹))) -
    normalizedTrace (U (boxCorners p).1 * (U (boxCorners p).2.1 *
      ((U (boxCorners p).2.2.1)⁻¹ * (U (boxCorners p).2.2.2)⁻¹))) = _
  by_cases hp : p ∈ boxIncidentFaces e
  · rw [if_pos hp]
    have hh := hinc.mp hp
    unfold boxStaple boxNeighbor boxTraverse
    change _ = normalizedTrace (v * _) - normalizedTrace (U e * _)
    generalize boxCorners p = Q at hdist hh ⊢
    obtain ⟨a, b, c, d⟩ := Q
    obtain ⟨ab, ac, ad, bc, bd, cd⟩ := hdist
    dsimp only at hh ⊢
    by_cases ha : a = e
    · subst ha
      simp only [V, Function.update_self, Function.update_of_ne ab.symm, Function.update_of_ne ac.symm,
        Function.update_of_ne ad.symm, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, mul_assoc]
    by_cases hb : b = e
    · subst hb
      simp only [V, ha, Function.update_self, Function.update_of_ne ab, Function.update_of_ne bc.symm,
        Function.update_of_ne bd.symm, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, mul_assoc]
      rw [trace_swap (U a), trace_swap (U a)]
      simp only [mul_assoc]
    by_cases hc : c = e
    · subst hc
      simp only [V, ha, hb, Function.update_self, Function.update_of_ne ac, Function.update_of_ne bc,
        Function.update_of_ne cd.symm, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, mul_assoc]
      rw [← trace_inv (U a * _), ← trace_inv (U a * _)]
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
      rw [trace_swap (U d), trace_swap (U d)]
      simp only [mul_assoc]
    have hde : d = e := ((hh.resolve_left ha).resolve_left hb).resolve_left hc
    subst hde
    simp only [V, ha, hb, hc, Function.update_self, Function.update_of_ne ad, Function.update_of_ne bd,
      Function.update_of_ne cd, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, mul_assoc]
    rw [← trace_inv (U a * _), ← trace_inv (U a * _)]
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
  · rw [if_neg hp]
    have habsent := mt hinc.mpr hp
    simp only [not_or] at habsent
    obtain ⟨ha, hb, hc, hd⟩ := habsent
    simp only [V, Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_of_ne hd, sub_self]

def boxStapleMatrix (U : BoxConfig dims) (e : BoxEdge dims) : M3 :=
  ∑ p ∈ boxIncidentFaces e, su3Mat (boxStaple (Function.update U e 1) e p)

def boxFieldProjection (U : BoxConfig dims) (e : BoxEdge dims) (v : G3) : ℝ :=
  (su3Mat v * boxStapleMatrix U e).trace.re / 3

private theorem box_projection_sum (U : BoxConfig dims) (e : BoxEdge dims) (v : G3) :
    boxFieldProjection U e v =
      ∑ p ∈ boxIncidentFaces e, normalizedTrace (v * boxStaple (Function.update U e 1) e p) := by
  simp only [boxFieldProjection, boxStapleMatrix, Finset.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Finset.sum_div, normalizedTrace]
  rfl

theorem box_fieldProjection_abs_le_six (U : BoxConfig dims) (e : BoxEdge dims) (v : G3) :
    |boxFieldProjection U e v| ≤ 6 := by
  rw [box_projection_sum]
  calc
    |∑ p ∈ boxIncidentFaces e, normalizedTrace (v * boxStaple (Function.update U e 1) e p)|
        ≤ ∑ p ∈ boxIncidentFaces e, |normalizedTrace (v * boxStaple (Function.update U e 1) e p)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ boxIncidentFaces e, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => normalizedTrace_abs_le_one _
    _ = ((boxIncidentFaces e).card : ℝ) := by simp
    _ ≤ 6 := by exact_mod_cast box_incident_faces_le_six e

theorem box_one_link_energy_difference (hdims : ∀ μ, 1 < (dims μ).val)
    (U : BoxConfig dims) (e : BoxEdge dims) (v : G3) :
    boxEnergy (Function.update U e v) - boxEnergy (Function.update U e 1) =
      boxFieldProjection U e 1 - boxFieldProjection U e v := by
  classical
  let A := Function.update U e 1
  have h (p : BoxFace dims) := box_face_delta hdims A e v p
  have hu : Function.update A e v = Function.update U e v := Function.update_idem _ _ _
  have ha : A e = 1 := Function.update_self ..
  simp only [hu, ha] at h
  unfold boxEnergy
  rw [← Finset.sum_sub_distrib, box_projection_sum, box_projection_sum, ← Finset.sum_sub_distrib]
  change (∑ p : BoxFace dims,
    ((1 - normalizedTrace (boxPlaquette (Function.update U e v) p.1 p.2.val.1 p.2.val.2)) -
     (1 - normalizedTrace (boxPlaquette A p.1 p.2.val.1 p.2.val.2)))) = _
  calc
    _ = ∑ p : BoxFace dims, if p ∈ boxIncidentFaces e then
          normalizedTrace (1 * boxStaple A e p) - normalizedTrace (v * boxStaple A e p) else 0 := by
        apply Finset.sum_congr rfl; intro p _
        by_cases hp : p ∈ boxIncidentFaces e <;> have hh := h p <;>
          simp only [hp, if_true, if_false] at hh ⊢ <;> linarith
    _ = _ := by rw [← Finset.sum_filter]; simp [A]

/-! ## 3. Single-Link Heat-Bath Kernel & Disintegration on `BoxConfig dims` -/

def boxHeatBath (β : ℝ) (U : BoxConfig dims) (e : BoxEdge dims) : Measure G3 :=
  su3Haar.tilted fun v => -β * boxEnergy (Function.update U e v)

theorem boxHeatBath_eq_tilt (hdims : ∀ μ, 1 < (dims μ).val) (β : ℝ)
    (U : BoxConfig dims) (e : BoxEdge dims) :
    boxHeatBath β U e = su3Haar.tilted fun v => β * boxFieldProjection U e v := by
  let C := Real.exp (-β * (boxEnergy (Function.update U e 1) + boxFieldProjection U e 1))
  let w := fun v : G3 => Real.exp (β * boxFieldProjection U e v)
  have hw : (fun v => Real.exp (-β * boxEnergy (Function.update U e v))) = fun v => C * w v := by
    funext v
    dsimp [C, w]
    rw [← Real.exp_add]
    congr 1
    linear_combination -β * box_one_link_energy_difference hdims U e v
  unfold boxHeatBath Measure.tilted
  rw [hw, integral_const_mul]
  congr 1
  funext v
  apply congrArg ENNReal.ofReal
  change Real.exp (-β * boxEnergy (Function.update U e v)) / (C * ∫ a, w a ∂su3Haar) =
    w v / ∫ a, w a ∂su3Haar
  rw [show Real.exp (-β * boxEnergy (Function.update U e v)) = C * w v from congrFun hw v]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem boxHeatBath_probability (β : ℝ) (U : BoxConfig dims) (e : BoxEdge dims) :
    IsProbabilityMeasure (boxHeatBath β U e) := by
  apply isProbabilityMeasure_tilted
  have hc : Continuous (fun v : G3 => Real.exp (-β * boxEnergy (Function.update U e v))) :=
    Real.continuous_exp.comp (continuous_const.mul ((boxEnergy_continuous dims).comp
      (continuous_const.update (f := fun _ : G3 => U) e continuous_id)))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private abbrev BoxBg (e : BoxEdge dims) := {i : BoxEdge dims // i ≠ e} → G3

private def boxSplitLink (e : BoxEdge dims) : BoxConfig dims ≃ᵐ BoxBg e × G3 :=
  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxEdge dims => G3) (· = e)).trans
    ((MeasurableEquiv.piUnique (fun _ : {i : BoxEdge dims // i = e} => G3)).prodCongr
      (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodComm

private theorem boxSplitLink_fst (e : BoxEdge dims) (U : BoxConfig dims)
    (i : {i : BoxEdge dims // i ≠ e}) : (boxSplitLink e U).1 i = U i.val := rfl

private theorem boxSplitLink_snd (e : BoxEdge dims) (U : BoxConfig dims) :
    (boxSplitLink e U).2 = U e := rfl

private theorem box_fill_update (e : BoxEdge dims) (b : BoxBg e) (u v : G3) :
    Function.update ((boxSplitLink e).symm (b, u)) e v = (boxSplitLink e).symm (b, v) := by
  apply (boxSplitLink e).injective
  rw [MeasurableEquiv.apply_symm_apply]
  have h := (boxSplitLink e).apply_symm_apply (b, u)
  apply Prod.ext
  · funext i
    rw [boxSplitLink_fst, Function.update_of_ne i.property]
    exact congrFun (congrArg Prod.fst h) i
  · rw [boxSplitLink_snd, Function.update_self]

private theorem box_split_preserving (e : BoxEdge dims) :
    MeasurePreserving (boxSplitLink e) (boxPrior dims)
      ((Measure.pi fun _ : {i : BoxEdge dims // i ≠ e} => su3Haar).prod su3Haar) := by
  letI : Fintype {i : BoxEdge dims // i = e} := Subtype.fintype _
  exact Measure.measurePreserving_swap.comp
    (((measurePreserving_piUnique (fun _ : {i : BoxEdge dims // i = e} => su3Haar)).prod
      (MeasurePreserving.id _)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : BoxEdge dims => su3Haar) (· = e)))

def boxHeatBathUpdate (β : ℝ) (e : BoxEdge dims) (F : BoxConfig dims → ℝ) (U : BoxConfig dims) : ℝ :=
  ∫ u, F (Function.update U e u) ∂boxHeatBath β U e

theorem boxHeatBathUpdate_continuous (β : ℝ) (e : BoxEdge dims) {F : BoxConfig dims → ℝ}
    (hF : Continuous F) : Continuous (boxHeatBathUpdate β e F) := by
  let w : BoxConfig dims → G3 → ℝ := fun U u => Real.exp (-β * boxEnergy (Function.update U e u))
  have hw : Continuous (fun p : BoxConfig dims × G3 => w p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul ((boxEnergy_continuous dims).comp
      (continuous_fst.update e continuous_snd)))
  have hZ : Continuous (fun U : BoxConfig dims => ∫ u, w U u ∂su3Haar) := by
    simpa [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := su3Haar) hw isCompact_univ
  have hZpos (U : BoxConfig dims) : 0 < ∫ u, w U u ∂su3Haar :=
    integral_exp_pos ((hw.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hnum : Continuous (fun U : BoxConfig dims => ∫ u, w U u * F (Function.update U e u) ∂su3Haar) := by
    simpa [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := su3Haar)
        (hw.mul (hF.comp (continuous_fst.update e continuous_snd))) isCompact_univ
  have heq : boxHeatBathUpdate β e F =
      fun U => (∫ u, w U u * F (Function.update U e u) ∂su3Haar) / (∫ u, w U u ∂su3Haar) := by
    funext U
    unfold boxHeatBathUpdate boxHeatBath Measure.tilted
    have hm : Measurable (fun u : G3 => ENNReal.ofReal (w U u / ∫ v, w U v ∂su3Haar)) :=
      ((hw.comp (continuous_const.prodMk continuous_id)).measurable.div_const _).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun u => ENNReal.ofReal_lt_top)]
    have hnn (u : G3) : 0 ≤ w U u / ∫ v, w U v ∂su3Haar := div_nonneg (Real.exp_pos _).le (hZpos U).le
    have hpt (u : G3) : (ENNReal.ofReal (w U u / ∫ v, w U v ∂su3Haar)).toReal • F (Function.update U e u) =
        w U u * F (Function.update U e u) / ∫ v, w U v ∂su3Haar := by
      rw [ENNReal.toReal_ofReal (hnn u), smul_eq_mul, div_mul_eq_mul_div]
    change (∫ u, (ENNReal.ofReal (w U u / ∫ v, w U v ∂su3Haar)).toReal • F (Function.update U e u) ∂su3Haar) = _
    simp_rw [hpt, integral_div]
  rw [heq]
  exact hnum.div hZ (fun U => (hZpos U).ne')

theorem boxHeatBathUpdate_stationary (β : ℝ) (e : BoxEdge dims) {F : BoxConfig dims → ℝ}
    (cf : Continuous F) :
    (∫ U, boxHeatBathUpdate β e F U ∂boxWilsonLaw dims β) =
      ∫ U, F U ∂boxWilsonLaw dims β := by
  let μ := boxWilsonLaw dims β
  letI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  let wt := fun U : BoxConfig dims => Real.exp (-β * boxEnergy U)
  have cwt : Continuous wt := Real.continuous_exp.comp (continuous_const.mul (boxEnergy_continuous dims))
  let bgPrior := Measure.pi (fun _ : {i : BoxEdge dims // i ≠ e} => su3Haar)
  let localZ := fun b : BoxBg e => ∫ v, wt ((boxSplitLink e).symm (b, v)) ∂su3Haar
  have hfib (b : BoxBg e) : Integrable (fun v => wt ((boxSplitLink e).symm (b, v))) su3Haar := by
    have hfill : Continuous (fun v : G3 => (boxSplitLink e).symm (b, v)) := by
      have h : Continuous (fun v : G3 => Function.update ((boxSplitLink e).symm (b, 1)) e v) :=
        continuous_const.update e continuous_id
      simp_rw [box_fill_update] at h
      exact h
    exact (cwt.comp hfill).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlocalZ_pos (b : BoxBg e) : 0 < localZ b := integral_exp_pos (hfib b)
  have hlocalZ_meas : Measurable localZ :=
    ((cwt.measurable.comp (boxSplitLink e).symm.measurable).stronglyMeasurable.integral_prod_right'
      (ν := su3Haar)).measurable
  let linkDens := fun (b : BoxBg e) (v : G3) => ENNReal.ofReal (wt ((boxSplitLink e).symm (b, v)) / localZ b)
  have hlinkDens_meas : Measurable (Function.uncurry linkDens) :=
    (((cwt.measurable.comp (boxSplitLink e).symm.measurable).div
      (hlocalZ_meas.comp measurable_fst)).ennreal_ofReal)
  let K : Kernel (BoxBg e) G3 := (Kernel.const _ su3Haar).withDensity linkDens
  have hK_apply (b : BoxBg e) (u : G3) : K b = boxHeatBath β ((boxSplitLink e).symm (b, u)) e := by
    rw [Kernel.withDensity_apply _ hlinkDens_meas, Kernel.const_apply]
    unfold boxHeatBath Measure.tilted
    simp_rw [box_fill_update]
    rfl
  haveI : IsMarkovKernel K := ⟨fun b => by
    rw [hK_apply b 1]
    exact boxHeatBath_probability β _ e⟩
  let globalZ := ∫ U, wt U ∂boxPrior dims
  have hglobal_int : Integrable wt (boxPrior dims) :=
    cwt.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hglobalZ_pos : 0 < globalZ := integral_exp_pos hglobal_int
  let bgDens := fun b : BoxBg e => ENNReal.ofReal (localZ b / globalZ)
  have hbgDens_meas : Measurable bgDens := (hlocalZ_meas.div_const _).ennreal_ofReal
  let ρ := μ.map (boxSplitLink e)
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (boxSplitLink e).measurable.aemeasurable
  have hρ_dens : ρ = (bgPrior.prod su3Haar).withDensity
      (fun p => ENNReal.ofReal (wt ((boxSplitLink e).symm p) / globalZ)) := by
    have hm : Measurable (fun p => ENNReal.ofReal (wt ((boxSplitLink e).symm p) / globalZ)) :=
      ((cwt.measurable.comp (boxSplitLink e).symm.measurable).div_const _).ennreal_ofReal
    ext s hs
    rw [Measure.map_apply (boxSplitLink e).measurable hs]
    dsimp only [μ, boxWilsonLaw]
    rw [withDensity_apply _ ((boxSplitLink e).measurable hs), withDensity_apply _ hs,
      ← (box_split_preserving e).map_eq, setLIntegral_map hs hm (boxSplitLink e).measurable]
    simp only [MeasurableEquiv.symm_apply_apply]
    rfl
  have hdis : ρ = ρ.fst ⊗ₘ K := by
    let m := bgPrior.withDensity bgDens
    have h : ρ = m ⊗ₘ K := by
      rw [hρ_dens, Measure.compProd_withDensity (κ := Kernel.const (BoxBg e) su3Haar) hlinkDens_meas,
        Measure.compProd_const, prod_withDensity_left hbgDens_meas]
      change (bgPrior.prod su3Haar).withDensity _ =
        ((bgPrior.prod su3Haar).withDensity (bgDens ∘ Prod.fst)).withDensity (Function.uncurry linkDens)
      rw [← withDensity_mul _ (hbgDens_meas.comp measurable_fst) hlinkDens_meas]
      congr 1
      funext p
      change ENNReal.ofReal (_ / _) = ENNReal.ofReal (_ / _) * ENNReal.ofReal (_ / _)
      rw [← ENNReal.ofReal_mul (div_nonneg (hlocalZ_pos p.1).le hglobalZ_pos.le)]
      congr 1
      have hp := (hlocalZ_pos p.1).ne'
      have hg := hglobalZ_pos.ne'
      field_simp
    have hm : ρ.fst = m := by rw [h, Measure.fst_compProd]
    rwa [hm]
  let test := fun z : BoxBg e × G3 => F ((boxSplitLink e).symm z)
  have htest : StronglyMeasurable test := (cf.measurable.comp (boxSplitLink e).symm.measurable).stronglyMeasurable
  let m := fun b : BoxBg e => ∫ u, test (b, u) ∂K b
  have hm : StronglyMeasurable m := htest.integral_kernel_prod_right' (κ := K)
  have pull (f : BoxConfig dims → ℝ) : (∫ z, f ((boxSplitLink e).symm z) ∂ρ) = ∫ U, f U ∂μ := by
    rw [show ρ = μ.map (boxSplitLink e) from rfl, integral_map_equiv]
    simp only [MeasurableEquiv.symm_apply_apply]
  have hi : Integrable test ρ := by
    rw [show ρ = μ.map (boxSplitLink e) from rfl, integrable_map_equiv]
    simpa only [test, Function.comp_def, MeasurableEquiv.symm_apply_apply] using
      cf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have resample (z : BoxBg e × G3) : boxHeatBathUpdate β e F ((boxSplitLink e).symm z) = m z.1 := by
    rcases z with ⟨b, u⟩
    simp only [boxHeatBathUpdate, box_fill_update, m, test, hK_apply b u]
  calc
    _ = ∫ z, boxHeatBathUpdate β e F ((boxSplitLink e).symm z) ∂ρ := (pull _).symm
    _ = ∫ z, m z.1 ∂ρ := integral_congr_ae (.of_forall resample)
    _ = ∫ b, m b ∂ρ.fst := (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ z, test z ∂ρ := by
        have h := Measure.integral_compProd (by rwa [← hdis] : Integrable test (ρ.fst ⊗ₘ K))
        exact h.symm.trans (congrArg (fun ν => ∫ z, test z ∂ν) hdis.symm)
    _ = _ := pull F

/-! ## 4. Sharp SU(3) Single-Flip TV Contraction via Weingarten Variance Bound -/

/-- Exact 4D `SU(3)` Frobenius-variance Dobrushin influence matrix entry:
`su3Influence β e a = (β / (2 √6)) * exp(3 β) * neighborIncidenceCount e a`. -/
def su3Influence (β : ℝ) (e a : BoxEdge dims) : ℝ :=
  (β / (2 * Real.sqrt 6)) * Real.exp (3 * β) * (boxNeighborIncidenceCount e a : ℝ)

/-- Exact 4D `SU(3)` Dobrushin contraction row sum:
`su3Row β = (3 √6 / 2) * β * exp(3 β)`. -/
def su3Row (β : ℝ) : ℝ := (3 * Real.sqrt 6 / 2) * β * Real.exp (3 * β)

theorem su3Influence_nonneg {β : ℝ} (hβ : 0 ≤ β) (e a : BoxEdge dims) :
    0 ≤ su3Influence β e a := by
  unfold su3Influence
  positivity

theorem su3Influence_row (hdims : ∀ μ, 1 < (dims μ).val) (β : ℝ) (e : BoxEdge dims) :
    ∑ a : BoxEdge dims, su3Influence β e a = su3Row β := by
  simp only [su3Influence, ← Finset.mul_sum, box_incidence_row hdims, su3Row]
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h6]
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem su3Influence_self (hdims : ∀ μ, 1 < (dims μ).val) (β : ℝ) (e : BoxEdge dims) :
    su3Influence β e e = 0 := by
  simp [su3Influence, box_incidence_self hdims]

theorem su3Row_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ su3Row β := by
  unfold su3Row
  positivity

theorem su3Row_mono {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (h12 : β₁ ≤ β₂) :
    su3Row β₁ ≤ su3Row β₂ := by
  unfold su3Row
  have h2 : 0 ≤ β₂ := h1.trans h12
  have hexp : Real.exp (3 * β₁) ≤ Real.exp (3 * β₂) := Real.exp_le_exp.mpr (by linarith)
  have hmul : (3 * Real.sqrt 6 / 2) * β₁ ≤ (3 * Real.sqrt 6 / 2) * β₂ :=
    mul_le_mul_of_nonneg_left h12 (by positivity)
  exact mul_le_mul hmul hexp (Real.exp_pos _).le (by positivity)

/-- Explicit rigorous witness: `su3Row (33 / 200) < 1` (`β = 0.165` is strictly inside
the unconditional 4D `SU(3)` strong-coupling clustering window!). -/
theorem su3Row_at_0165_lt_one : su3Row (33 / 200) < 1 := by
  unfold su3Row
  have hexp_bdd : Real.exp (3 * (33 / 200 : ℝ)) ≤ 1641 / 1000 := by
    have h := Real.exp_bound (x := 99 / 200) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at h
    have hsum : ∑ m ∈ Finset.range 5, (99 / 200 : ℝ) ^ m / (m.factorial : ℝ) =
        1 + (99 / 200) + (99 / 200) ^ 2 / 2 + (99 / 200) ^ 3 / 6 + (99 / 200) ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have h2 := h.2
    rw [hsum] at h2
    have h3 : 3 * (33 / 200 : ℝ) = 99 / 200 := by norm_num
    rw [h3]
    norm_num [Nat.factorial] at h2 ⊢
    linarith
  have h1 : (3 * Real.sqrt 6 / 2) * (33 / 200 : ℝ) * Real.exp (3 * (33 / 200 : ℝ)) ≤
      (3 * Real.sqrt 6 / 2) * (33 / 200 : ℝ) * (1641 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left hexp_bdd (by positivity)
  have h2 : (3 * Real.sqrt 6 / 2) * (33 / 200 : ℝ) * (1641 / 1000 : ℝ) < 1 := by
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    nlinarith
  exact lt_of_le_of_lt h1 h2

/-- Every coupling in `[0, 33 / 200]` (`[0, 0.165]`, including `β < 1 / 12`) satisfies `su3Row β < 1`. -/
theorem su3Row_lt_one_of_le_0165 {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 33 / 200) :
    su3Row β < 1 :=
  lt_of_le_of_lt (su3Row_mono hβ0 hβ) su3Row_at_0165_lt_one

theorem su3Row_lt_one_of_lt_twelfth {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 12) :
    su3Row β < 1 :=
  su3Row_lt_one_of_le_0165 hβ0 (by linarith)

private lemma single_flip_staple_norm_le (hdims : ∀ μ, 1 < (dims μ).val)
    (U : BoxConfig dims) (e a : BoxEdge dims) (g' : G3) :
    ‖boxStapleMatrix (Function.update U a g') e - boxStapleMatrix U e‖ ≤
      3 * (boxNeighborIncidenceCount e a : ℝ) := by
  let V := Function.update U a g'
  let A := Function.update U e 1
  let B := Function.update V e 1
  unfold boxStapleMatrix
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hcount : (boxNeighborIncidenceCount e a : ℝ) =
      ∑ p ∈ boxIncidentFaces e, ∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0 := by
    simp only [boxNeighborIncidenceCount, boxIncidences, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_product]
  rw [hcount, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hdiff_trav (j : Fin 3) :
      boxTraverse B (boxNeighbor e p j) = boxTraverse A (boxNeighbor e p j) ∨
      (boxNeighbor e p j).1 = a := by
    by_cases hj : (boxNeighbor e p j).1 = a
    · exact Or.inr hj
    · left
      have hne_e : (boxNeighbor e p j).1 ≠ e := box_neighbor_ne_self hdims hp j
      simp [boxTraverse, A, B, V, Function.update_of_ne hne_e, Function.update_of_ne hj]
  have htrav_diam (j : Fin 3) :
      ‖su3Mat (boxTraverse B (boxNeighbor e p j)) - su3Mat (boxTraverse A (boxNeighbor e p j))‖ ≤ 3 :=
    su3_frobenius_diam_le_three _ _
  obtain ⟨h01, h02, h12⟩ := box_neighbor_distinct hdims hp
  let b0 := boxTraverse B (boxNeighbor e p 0)
  let b1 := boxTraverse B (boxNeighbor e p 1)
  let b2 := boxTraverse B (boxNeighbor e p 2)
  let a0 := boxTraverse A (boxNeighbor e p 0)
  let a1 := boxTraverse A (boxNeighbor e p 1)
  let a2 := boxTraverse A (boxNeighbor e p 2)
  change ‖su3Mat (b0 * b1 * b2) - su3Mat (a0 * a1 * a2)‖ ≤ _
  by_cases h0 : (boxNeighbor e p 0).1 = a
  · have h1 : b1 = a1 := (hdiff_trav 1).resolve_right (fun h => h01 (h0.trans h.symm))
    have h2 : b2 = a2 := (hdiff_trav 2).resolve_right (fun h => h02 (h0.trans h.symm))
    rw [h1, h2]
    have heq : su3Mat (b0 * a1 * a2) - su3Mat (a0 * a1 * a2) =
        (su3Mat b0 - su3Mat a0) * su3Mat (a1 * a2) := by
      simp only [su3Mat_mul, Matrix.sub_mul, Matrix.mul_assoc]
    rw [heq, (frobenius_norm_mul_unitary _ (a1 * a2)).1]
    have hsum1 : (∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0) = 1 := by
      rw [Fin.sum_univ_three, if_pos h0,
        if_neg (fun h => h01 (h0.trans h.symm)), if_neg (fun h => h02 (h0.trans h.symm))]
      ring
    rw [hsum1, mul_one]
    exact htrav_diam 0
  · by_cases h1 : (boxNeighbor e p 1).1 = a
    · have h0' : b0 = a0 := (hdiff_trav 0).resolve_right h0
      have h2' : b2 = a2 := (hdiff_trav 2).resolve_right (fun h => h12 (h1.trans h.symm))
      rw [h0', h2']
      have heq : su3Mat (a0 * b1 * a2) - su3Mat (a0 * a1 * a2) =
          su3Mat a0 * ((su3Mat b1 - su3Mat a1) * su3Mat a2) := by
        simp only [su3Mat_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [heq, (frobenius_norm_mul_unitary _ a0).2, (frobenius_norm_mul_unitary _ a2).1]
      have hsum1 : (∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0) = 1 := by
        rw [Fin.sum_univ_three, if_neg h0, if_pos h1,
          if_neg (fun h => h12 (h1.trans h.symm))]
        ring
      rw [hsum1, mul_one]
      exact htrav_diam 1
    · by_cases h2 : (boxNeighbor e p 2).1 = a
      · have h0' : b0 = a0 := (hdiff_trav 0).resolve_right h0
        have h1' : b1 = a1 := (hdiff_trav 1).resolve_right h1
        rw [h0', h1']
        have heq : su3Mat (a0 * a1 * b2) - su3Mat (a0 * a1 * a2) =
            su3Mat (a0 * a1) * (su3Mat b2 - su3Mat a2) := by
          simp only [su3Mat_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [heq, (frobenius_norm_mul_unitary _ (a0 * a1)).2]
        have hsum1 : (∑ j : Fin 3, if (boxNeighbor e p j).1 = a then (1 : ℝ) else 0) = 1 := by
          rw [Fin.sum_univ_three, if_neg h0, if_neg h1, if_pos h2]
          ring
        rw [hsum1, mul_one]
        exact htrav_diam 2
      · have h0' : b0 = a0 := (hdiff_trav 0).resolve_right h0
        have h1' : b1 = a1 := (hdiff_trav 1).resolve_right h1
        have h2' : b2 = a2 := (hdiff_trav 2).resolve_right h2
        rw [h0', h1', h2', sub_self, norm_zero]
        positivity

private lemma integral_tilted_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h f : Ω → ℝ}
    (hh_meas : Measurable h) (hexp_int : Integrable (fun x => Real.exp (h x)) μ) :
    (∫ x, f x ∂(μ.tilted h)) =
      (∫ x, Real.exp (h x) * f x ∂μ) / (∫ y, Real.exp (h y) ∂μ) := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := integral_exp_pos hexp_int
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh_meas).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]

/-- **Core Theorem (Single-Flip SU(3) Heat-Bath TV Contraction):**
Flipping a single neighbor link `a` changes the single-link 4D `SU(3)` heat-bath expectation
of any continuous `f : G3 → ℝ` with oscillation `≤ D` by at most `D * su3Influence β e a`. -/
theorem su3_heatBath_single_flip_diff (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    (U : BoxConfig dims) (e a : BoxEdge dims) (g' : G3)
    (f : G3 → ℝ) (hf : Continuous f) {D : ℝ} (hD : 0 ≤ D) (hosc : ∀ u w, |f u - f w| ≤ D) :
    |∫ v, f v ∂boxHeatBath β U e - ∫ v, f v ∂boxHeatBath β (Function.update U a g') e| ≤
      D * su3Influence β e a := by
  by_cases hae : a = e
  · subst hae
    have hsame : boxHeatBath β (Function.update U a g') a = boxHeatBath β U a := by
      unfold boxHeatBath
      simp only [Function.update_idem]
    rw [hsame, sub_self, abs_zero]
    exact mul_nonneg hD (su3Influence_nonneg hβ a a)
  · let V := Function.update U a g'
    let hU : G3 → ℝ := fun v => β * boxFieldProjection U e v
    let hV : G3 → ℝ := fun v => β * boxFieldProjection V e v
    let Δ : G3 → ℝ := fun v => hV v - hU v
    let μU : Measure G3 := boxHeatBath β U e
    let μV : Measure G3 := boxHeatBath β V e
    haveI : IsProbabilityMeasure μU := boxHeatBath_probability β U e
    haveI : IsProbabilityMeasure μV := boxHeatBath_probability β V e
    have hμU_eq : μU = su3Haar.tilted hU := boxHeatBath_eq_tilt hdims β U e
    have hμV_eq : μV = su3Haar.tilted hV := boxHeatBath_eq_tilt hdims β V e
    have hU_cont : Continuous hU := continuous_const.mul ((Complex.continuous_re.comp
      ((su3Mat_continuous.mul continuous_const).matrix_trace)).div_const _)
    have hV_cont : Continuous hV := continuous_const.mul ((Complex.continuous_re.comp
      ((su3Mat_continuous.mul continuous_const).matrix_trace)).div_const _)
    have hΔ_cont : Continuous Δ := hV_cont.sub hU_cont
    have hU_bdd (v : G3) : |hU v| ≤ 6 * β := by
      rw [abs_mul, abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_left (box_fieldProjection_abs_le_six U e v) hβ).trans_eq (mul_comm _ _)
    have hV_bdd (v : G3) : |hV v| ≤ 6 * β := by
      rw [abs_mul, abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_left (box_fieldProjection_abs_le_six V e v) hβ).trans_eq (mul_comm _ _)
    have hΔ_bdd (v : G3) : |Δ v| ≤ 12 * β := by
      calc |hV v - hU v| ≤ |hV v| + |hU v| := abs_sub _ _
        _ ≤ 6 * β + 6 * β := add_le_add (hV_bdd v) (hU_bdd v)
        _ = 12 * β := by ring
    let σ : ℝ := (boxNeighborIncidenceCount e a : ℝ) * β / Real.sqrt 6 * Real.exp (3 * β)
    have hσ_nn : 0 ≤ σ := by unfold σ; positivity
    -- Apply `WilsonPolymer.gibbs_tilt_tv_le_half_sup_sqrt_var` to `μU` and `Δ`!
    have hTV : (1 / 2 : ℝ) * ∫ x, |Real.exp (Δ x) / (∫ y, Real.exp (Δ y) ∂μU) - 1| ∂μU ≤
        (1 / 2 : ℝ) * σ := by
      refine WilsonPolymer.gibbs_tilt_tv_le_half_sup_sqrt_var (μ := μU) (V := Δ)
        (M := 12 * β) (σ := σ) (by positivity) hσ_nn hΔ_cont.measurable hΔ_bdd ?_
      intro t ht
      dsimp only
      set Zt : ℝ := ∫ y, Real.exp (t * Δ y) ∂μU
      set mt : ℝ := (∫ y, Δ y * Real.exp (t * Δ y) ∂μU) / Zt
      have hZt_pos : 0 < Zt := integral_exp_pos
        ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      -- Step A: `Var ≤ E[Δ²]`
      have hvar_le : ∫ x, (Δ x - mt) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU ≤
          ∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU := by
        have hint_p : Integrable (fun x => Real.exp (t * Δ x) / Zt) μU :=
          ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).div_const _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_dp : Integrable (fun x => Δ x * (Real.exp (t * Δ x) / Zt)) μU :=
          (hΔ_cont.mul ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).div_const _)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_d2p : Integrable (fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt)) μU :=
          ((hΔ_cont.pow 2).mul ((Real.continuous_exp.comp (continuous_const.mul hΔ_cont)).div_const _)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_2dp : Integrable (fun x => 2 * mt * (Δ x * (Real.exp (t * Δ x) / Zt))) μU :=
          hint_dp.const_mul (2 * mt)
        have hint_sub : Integrable (fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) -
            2 * mt * (Δ x * (Real.exp (t * Δ x) / Zt))) μU :=
          hint_d2p.sub hint_2dp
        have hint_m2p : Integrable (fun x => mt ^ 2 * (Real.exp (t * Δ x) / Zt)) μU :=
          hint_p.const_mul (mt ^ 2)
        have hexp_sq (x : G3) : (Δ x - mt) ^ 2 * (Real.exp (t * Δ x) / Zt) =
            ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) - 2 * mt * (Δ x * (Real.exp (t * Δ x) / Zt))) +
            mt ^ 2 * (Real.exp (t * Δ x) / Zt) := by ring
        simp_rw [hexp_sq]
        rw [integral_add hint_sub hint_m2p, integral_sub hint_d2p hint_2dp,
          integral_const_mul, integral_const_mul]
        have hp1 : ∫ x, Real.exp (t * Δ x) / Zt ∂μU = 1 := by
          rw [integral_div, div_self hZt_pos.ne']
        have hdp : ∫ x, Δ x * (Real.exp (t * Δ x) / Zt) ∂μU = mt := by
          simp_rw [mul_div_assoc', integral_div]; rfl
        rw [hp1, hdp]
        nlinarith [sq_nonneg mt]
      apply hvar_le.trans
      -- Step B: Convert `μU` integral back to `su3Haar` with interpolated tilt `h_t = (1-t) hU + t hV`
      let ht_fn : G3 → ℝ := fun x => hU x + t * Δ x
      have hht_cont : Continuous ht_fn := hU_cont.add (continuous_const.mul hΔ_cont)
      have hZU_pos : 0 < ∫ y, Real.exp (hU y) ∂su3Haar :=
        integral_exp_pos ((Real.continuous_exp.comp hU_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have hexpU_int : Integrable (fun y => Real.exp (hU y)) su3Haar :=
        (Real.continuous_exp.comp hU_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hZt_haar : Zt = (∫ y, Real.exp (ht_fn y) ∂su3Haar) / (∫ y, Real.exp (hU y) ∂su3Haar) := by
        rw [show Zt = ∫ y, Real.exp (t * Δ y) ∂(su3Haar.tilted hU) by rw [← hμU_eq]]
        rw [integral_tilted_eq (f := fun y => Real.exp (t * Δ y)) hU_cont.measurable hexpU_int]
        congr 1
        refine integral_congr_ae (.of_forall fun y => (Real.exp_add (hU y) (t * Δ y)).symm)
      have hnum_haar : (∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU) =
          (∫ x, (Δ x) ^ 2 * Real.exp (ht_fn x) ∂su3Haar) / (∫ y, Real.exp (ht_fn y) ∂su3Haar) := by
        rw [show (∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂μU) =
            ∫ x, (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt) ∂(su3Haar.tilted hU) by rw [← hμU_eq]]
        rw [integral_tilted_eq (f := fun x => (Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt)) hU_cont.measurable hexpU_int]
        have hsimp : (∫ x, Real.exp (hU x) * ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt)) ∂su3Haar) =
            (∫ x, (Δ x) ^ 2 * Real.exp (ht_fn x) ∂su3Haar) / Zt := by
          rw [← integral_div]
          refine integral_congr_ae (.of_forall fun x => ?_)
          have he : Real.exp (hU x) * Real.exp (t * Δ x) = Real.exp (ht_fn x) := (Real.exp_add _ _).symm
          calc
            Real.exp (hU x) * ((Δ x) ^ 2 * (Real.exp (t * Δ x) / Zt))
                = (Δ x) ^ 2 * (Real.exp (hU x) * Real.exp (t * Δ x)) / Zt := by ring
            _ = (Δ x) ^ 2 * Real.exp (ht_fn x) / Zt := by rw [he]
        rw [hsimp, hZt_haar]
        have hht_pos : 0 < ∫ y, Real.exp (ht_fn y) ∂su3Haar :=
          integral_exp_pos ((Real.continuous_exp.comp hht_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        field_simp [hht_pos.ne', hZU_pos.ne']
      rw [hnum_haar]
      -- Step C: Denominator `∫ exp(h_t) ≥ 1` via `exp(x) ≥ 1 + x` and `∫ h_t = 0`!
      have hden_ge_one : 1 ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar := by
        have hmean0 : (∫ y, ht_fn y ∂su3Haar) = 0 := by
          have hht_eq (y : G3) : ht_fn y = (β / 3) * (su3Mat y *
              (((1 - t) : ℝ) • boxStapleMatrix U e + t • boxStapleMatrix V e)).trace.re := by
            simp only [ht_fn, Δ, hU, hV, boxFieldProjection, Matrix.mul_add, Matrix.mul_smul,
              Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            ring
          simp_rw [hht_eq, integral_const_mul, su3_haar_re_trace_zero, mul_zero]
        calc
          (1 : ℝ) = 1 + ∫ y, ht_fn y ∂su3Haar := by rw [hmean0, add_zero]
          _ = ∫ y, (1 + ht_fn y) ∂su3Haar := by
                rw [integral_add (integrable_const 1)
                  (hht_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
                simp
          _ ≤ ∫ y, Real.exp (ht_fn y) ∂su3Haar :=
                integral_mono ((integrable_const 1).add
                  (hht_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
                  ((Real.continuous_exp.comp hht_cont).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (fun y => by linarith [Real.add_one_le_exp (ht_fn y)])
      -- Step D: Numerator `≤ exp(6β) * ∫ Δ² d(su3Haar) = exp(6β) * (β²/54) * ‖A‖_F² ≤ σ²`!
      have hht_le : ∀ x, ht_fn x ≤ 6 * β := by
        intro x
        have h1 : ht_fn x = (1 - t) * hU x + t * hV x := by dsimp [ht_fn, Δ]; ring
        rw [h1]
        have hu1 : hU x ≤ 6 * β := (abs_le.mp (hU_bdd x)).2
        have hv1 : hV x ≤ 6 * β := (abs_le.mp (hV_bdd x)).2
        nlinarith [ht.1, ht.2]
      have hnum_le : ∫ x, (Δ x) ^ 2 * Real.exp (ht_fn x) ∂su3Haar ≤ σ ^ 2 := by
        have hstep1 : ∫ x, (Δ x) ^ 2 * Real.exp (ht_fn x) ∂su3Haar ≤
            Real.exp (6 * β) * ∫ x, (Δ x) ^ 2 ∂su3Haar := by
          rw [← integral_const_mul]
          refine integral_mono
            (((hΔ_cont.pow 2).mul (Real.continuous_exp.comp hht_cont)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul (hΔ_cont.pow 2)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun x => ?_
          rw [mul_comm (Real.exp (6 * β))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hht_le x)) (sq_nonneg _)
        let Amat : M3 := boxStapleMatrix V e - boxStapleMatrix U e
        have hΔ_eq (x : G3) : Δ x = (β / 3) * (su3Mat x * Amat).trace.re := by
          simp only [Δ, hU, hV, Amat, boxFieldProjection, Matrix.mul_sub, Matrix.trace_sub,
            Complex.sub_re]
          ring
        have hweing : ∫ x, (Δ x) ^ 2 ∂su3Haar = (β ^ 2 / 54) * ‖Amat‖ ^ 2 := by
          have hsq (x : G3) : (Δ x) ^ 2 = (β / 3) ^ 2 * ((su3Mat x * Amat).trace.re) ^ 2 := by
            rw [hΔ_eq, mul_pow]
          simp_rw [hsq, integral_const_mul, su3_haar_re_trace_sq]
          ring
        have hAnorm : ‖Amat‖ ≤ 3 * (boxNeighborIncidenceCount e a : ℝ) :=
          single_flip_staple_norm_le hdims U e a g'
        have hAnorm_sq : ‖Amat‖ ^ 2 ≤ (3 * (boxNeighborIncidenceCount e a : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hAnorm 2
        apply hstep1.trans
        rw [hweing]
        have hσ_sq : σ ^ 2 = Real.exp (6 * β) * ((β ^ 2 / 54) * (3 * (boxNeighborIncidenceCount e a : ℝ)) ^ 2) := by
          unfold σ
          have hexp2 : Real.exp (3 * β) ^ 2 = Real.exp (6 * β) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          rw [mul_pow, div_pow, mul_pow, hexp2, hsq6]
          ring
        rw [hσ_sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAnorm_sq (by positivity))
          (Real.exp_pos _).le
      exact (div_le_self (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hden_ge_one).trans hnum_le
    -- Step 3: Convert TV bound on `dμV/dμU` into `|∫ f dμU - ∫ f dμV| ≤ D * ((1/2) * σ) = D * su3Influence β e a`
    have hμV_tilt : μV = μU.tilted Δ := by
      have hZU_pos : 0 < ∫ y, Real.exp (hU y) ∂su3Haar :=
        integral_exp_pos ((Real.continuous_exp.comp hU_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have hZV_pos : 0 < ∫ y, Real.exp (hV y) ∂su3Haar :=
        integral_exp_pos ((Real.continuous_exp.comp hV_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have hZΔ_eq : (∫ y, Real.exp (Δ y) ∂μU) =
          (∫ y, Real.exp (hV y) ∂su3Haar) / (∫ y, Real.exp (hU y) ∂su3Haar) := by
        have hexpU_int : Integrable (fun y => Real.exp (hU y)) su3Haar :=
          (Real.continuous_exp.comp hU_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [hμU_eq, integral_tilted_eq (f := fun y => Real.exp (Δ y)) hU_cont.measurable hexpU_int]
        congr 1
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [← Real.exp_add]
        congr 1; dsimp [Δ]; ring
      rw [hμV_eq, hμU_eq]
      unfold Measure.tilted
      have hmU : Measurable (fun x : G3 => ENNReal.ofReal (Real.exp (hU x) / ∫ y, Real.exp (hU y) ∂su3Haar)) :=
        ((Real.continuous_exp.comp hU_cont).measurable.div_const _).ennreal_ofReal
      have hmΔ : Measurable (fun x : G3 => ENNReal.ofReal (Real.exp (Δ x) /
          ∫ y, Real.exp (Δ y) ∂(su3Haar.withDensity fun x => ENNReal.ofReal (Real.exp (hU x) /
            ∫ y, Real.exp (hU y) ∂su3Haar)))) :=
        ((Real.continuous_exp.comp hΔ_cont).measurable.div_const _).ennreal_ofReal
      rw [← withDensity_mul su3Haar hmU hmΔ]
      congr 1
      funext x
      change ENNReal.ofReal (_ / _) = ENNReal.ofReal (_ / _) * ENNReal.ofReal (_ / _)
      rw [hμU_eq] at hZΔ_eq
      unfold Measure.tilted at hZΔ_eq
      rw [hZΔ_eq]
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZU_pos.le)]
      congr 1
      have hexp : Real.exp (hU x) * Real.exp (Δ x) = Real.exp (hV x) := by
        rw [← Real.exp_add]; congr 1; dsimp [Δ]; ring
      have hU0 := hZU_pos.ne'
      have hV0 := hZV_pos.ne'
      field_simp [hU0, hV0]
      rw [← hexp]
    -- Choose midpoint `c = (f umin + f umax) / 2` so `|f x - c| ≤ D / 2` everywhere
    obtain ⟨umin, _, hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := G3)) hf.continuousOn
    obtain ⟨umax, _, hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := G3)) hf.continuousOn
    let c : ℝ := (f umin + f umax) / 2
    have hfc (x : G3) : |f x - c| ≤ D / 2 := by
      have hlo : f umin ≤ f x := hmin (Set.mem_univ x)
      have hhi : f x ≤ f umax := hmax (Set.mem_univ x)
      have hspan : f umax - f umin ≤ D := (le_abs_self _).trans (hosc umax umin)
      rw [abs_le]
      dsimp [c]
      constructor <;> linarith
    let r : G3 → ℝ := fun x => Real.exp (Δ x) / ∫ y, Real.exp (Δ y) ∂μU
    have hZΔ_pos : 0 < ∫ y, Real.exp (Δ y) ∂μU :=
      integral_exp_pos ((Real.continuous_exp.comp hΔ_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hr_cont : Continuous r := (Real.continuous_exp.comp hΔ_cont).div_const _
    have hr_int1 : ∫ x, r x ∂μU = 1 := by
      unfold r
      rw [integral_div, div_self hZΔ_pos.ne']
    have hdiff_eq : (∫ v, f v ∂μU) - (∫ v, f v ∂μV) = ∫ x, (f x - c) * (1 - r x) ∂μU := by
      have hfV : (∫ v, f v ∂μV) = ∫ x, r x * f x ∂μU := by
        rw [hμV_tilt]
        have h := integral_tilted_eq (μ := μU) (h := Δ) (f := f) hΔ_cont.measurable
          ((Real.continuous_exp.comp hΔ_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [h, ← integral_div]
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp [r]; ring
      rw [hfV]
      have h1 : Integrable (fun x => f x * (1 - r x)) μU :=
        (hf.mul (continuous_const.sub hr_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun x => c * (1 - r x)) μU :=
        (continuous_const.mul (continuous_const.sub hr_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hc0 : ∫ x, c * (1 - r x) ∂μU = 0 := by
        rw [integral_const_mul, integral_sub (integrable_const 1)
          (hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_const, probReal_univ, one_smul, hr_int1, sub_self, mul_zero]
      have hsub : (fun x => (f x - c) * (1 - r x)) = fun x => f x * (1 - r x) - c * (1 - r x) := by
        funext x; ring
      rw [hsub, integral_sub h1 h2, hc0, sub_zero]
      have hsub2 : (fun x => f x * (1 - r x)) = fun x => f x - r x * f x := by funext x; ring
      have hrf : Integrable (fun x => r x * f x) μU :=
        (hr_cont.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hsub2, integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hrf]
    have hσ_eq : (1 / 2 : ℝ) * σ = su3Influence β e a := by
      unfold σ su3Influence
      ring
    rw [hdiff_eq]
    calc
      |∫ x, (f x - c) * (1 - r x) ∂μU|
          ≤ ∫ x, |(f x - c) * (1 - r x)| ∂μU := abs_integral_le_integral_abs
      _ ≤ ∫ x, (D / 2) * |r x - 1| ∂μU := by
            refine integral_mono
              (((hf.sub continuous_const).mul (continuous_const.sub hr_cont)).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (hr_cont.sub continuous_const).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun x => ?_
            rw [abs_mul, abs_sub_comm 1 (r x)]
            exact mul_le_mul_of_nonneg_right (hfc x) (abs_nonneg _)
      _ = D * ((1 / 2 : ℝ) * ∫ x, |r x - 1| ∂μU) := by rw [integral_const_mul]; ring
      _ ≤ D * ((1 / 2 : ℝ) * σ) := mul_le_mul_of_nonneg_left hTV hD
      _ = D * su3Influence β e a := by rw [hσ_eq]

/-! ## 5. Oscillation Variation, Random-Scan Heat-Bath Dynamics & Exponential Clustering -/

/-- Discrete Hamming link distance on `SU(3)` (diameter `1`). -/
def linkDist (u w : G3) : ℝ := if u = w then 0 else 1

/-- Weighted coordinate oscillation bound on `BoxConfig dims`. -/
def OscVariation (v : BoxEdge dims → ℝ) (F : BoxConfig dims → ℝ) : Prop :=
  ∀ U V, |F U - F V| ≤ ∑ a, v a * linkDist (U a) (V a)

private lemma boxHeatBath_diff_on_finset (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    (e : BoxEdge dims) (f : G3 → ℝ) (hf : Continuous f) {D : ℝ} (hD : 0 ≤ D)
    (hosc : ∀ u w, |f u - f w| ≤ D)
    (s : Finset (BoxEdge dims)) (U V : BoxConfig dims) (hagree : ∀ a ∉ s, U a = V a) :
    |∫ v, f v ∂boxHeatBath β U e - ∫ v, f v ∂boxHeatBath β V e| ≤
      D * ∑ a ∈ s, su3Influence β e a * linkDist (U a) (V a) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hUV : U = V := funext fun a => hagree a (Finset.notMem_empty a)
    subst hUV
    simp
  | insert a s ha ih =>
    let W : BoxConfig dims := Function.update U a (V a)
    have hWagree : ∀ b ∉ s, W b = V b := by
      intro b hb
      by_cases hba : b = a
      · subst hba; simp [W]
      · simp only [W, Function.update_of_ne hba]
        exact hagree b (by simp [hba, hb])
    have hstep1 : |∫ v, f v ∂boxHeatBath β U e - ∫ v, f v ∂boxHeatBath β W e| ≤
        D * (su3Influence β e a * linkDist (U a) (V a)) := by
      by_cases hUVa : U a = V a
      · have hWU : W = U := by
          funext b; by_cases hba : b = a
          · subst hba; simp [W, hUVa]
          · simp [W, Function.update_of_ne hba]
        rw [hWU, sub_self, abs_zero, linkDist, if_pos hUVa, mul_zero, mul_zero]
      · rw [linkDist, if_neg hUVa, mul_one]
        exact su3_heatBath_single_flip_diff hdims hβ U e a (V a) f hf hD hosc
    have hstep2 := ih W hWagree
    have hsum_eq : ∑ b ∈ s, su3Influence β e b * linkDist (W b) (V b) =
        ∑ b ∈ s, su3Influence β e b * linkDist (U b) (V b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      simp [W, Function.update_of_ne hba]
    rw [hsum_eq] at hstep2
    rw [Finset.sum_insert ha, mul_add]
    exact (abs_sub_le _ (∫ v, f v ∂boxHeatBath β W e) _).trans (add_le_add hstep1 hstep2)

def boxUpdateWeight (β : ℝ) (v : BoxEdge dims → ℝ) (e a : BoxEdge dims) : ℝ :=
  (if a = e then 0 else v a) + v e * su3Influence β e a

theorem boxHeatBathUpdate_variation (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) (e : BoxEdge dims) :
    OscVariation (boxUpdateWeight β v e) (boxHeatBathUpdate β e F) := by
  intro U V
  let μU := boxHeatBath β U e
  let μV := boxHeatBath β V e
  haveI : IsProbabilityMeasure μU := boxHeatBath_probability β U e
  haveI : IsProbabilityMeasure μV := boxHeatBath_probability β V e
  let fU : G3 → ℝ := fun u => F (Function.update U e u)
  let fV : G3 → ℝ := fun u => F (Function.update V e u)
  have cfU : Continuous fU := cF.comp (continuous_const.update (f := fun _ : G3 => U) e continuous_id)
  have cfV : Continuous fV := cF.comp (continuous_const.update (f := fun _ : G3 => V) e continuous_id)
  have h1 : |∫ u, fU u ∂μU - ∫ u, fV u ∂μU| ≤
      ∑ a, (if a = e then 0 else v a) * linkDist (U a) (V a) := by
    rw [← integral_sub (cfU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cfV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc
      |∫ u, (fU u - fV u) ∂μU| ≤ ∫ u, |fU u - fV u| ∂μU := abs_integral_le_integral_abs
      _ ≤ ∫ _u, (∑ a, (if a = e then 0 else v a) * linkDist (U a) (V a)) ∂μU := by
            refine integral_mono
              ((cfU.sub cfV).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun u => ?_
            apply (hf (Function.update U e u) (Function.update V e u)).trans_eq
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a = e <;> simp [ha, linkDist]
      _ = _ := by simp
  have hoscV (u w : G3) : |fV u - fV w| ≤ v e := by
    apply (hf (Function.update V e u) (Function.update V e w)).trans
    calc
      ∑ a, v a * linkDist (Function.update V e u a) (Function.update V e w a)
          = ∑ a, if a = e then v e * linkDist u w else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : a = e <;> simp [ha, linkDist]
      _ = v e * linkDist u w := by simp
      _ ≤ v e * 1 := mul_le_mul_of_nonneg_left (by unfold linkDist; split <;> norm_num) (hv e)
      _ = v e := mul_one _
  have h2 : |∫ u, fV u ∂μU - ∫ u, fV u ∂μV| ≤
      v e * ∑ a, su3Influence β e a * linkDist (U a) (V a) :=
    boxHeatBath_diff_on_finset hdims hβ e fV cfV (hv e) hoscV Finset.univ U V
      (fun a ha => (ha (Finset.mem_univ a)).elim)
  change |∫ u, fU u ∂μU - ∫ u, fV u ∂μV| ≤ _
  apply (abs_sub_le _ (∫ u, fV u ∂μU) _).trans
  apply (add_le_add h1 h2).trans_eq
  simp only [boxUpdateWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

def boxEdgeCount (dims : Axis → ℕ+) : ℝ := Fintype.card (BoxEdge dims)

theorem boxEdgeCount_pos (dims : Axis → ℕ+) : 0 < boxEdgeCount dims := by
  unfold boxEdgeCount; exact_mod_cast Fintype.card_pos

def boxRandomScan (β : ℝ) (F : BoxConfig dims → ℝ) (U : BoxConfig dims) : ℝ :=
  (∑ e, boxHeatBathUpdate β e F U) / boxEdgeCount dims

def boxScanWeight (β : ℝ) (v : BoxEdge dims → ℝ) (a : BoxEdge dims) : ℝ :=
  (∑ e, boxUpdateWeight β v e a) / boxEdgeCount dims

theorem boxScanWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a)
    (a : BoxEdge dims) : 0 ≤ boxScanWeight β v a :=
  div_nonneg (Finset.sum_nonneg fun e _ => add_nonneg (by split <;> simp [hv])
    (mul_nonneg (hv e) (su3Influence_nonneg hβ e a))) (boxEdgeCount_pos _).le

theorem boxRandomScan_continuous (β : ℝ) {F : BoxConfig dims → ℝ} (cF : Continuous F) :
    Continuous (boxRandomScan β F) :=
  (continuous_finsetSum _ fun e _ => boxHeatBathUpdate_continuous β e cF).div_const _

theorem boxRandomScan_variation (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) :
    OscVariation (boxScanWeight β v) (boxRandomScan β F) := by
  intro U V
  rw [boxRandomScan, boxRandomScan, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (boxEdgeCount_pos _)]
  calc
    _ ≤ (∑ e, |boxHeatBathUpdate β e F U - boxHeatBathUpdate β e F V|) / boxEdgeCount dims :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (boxEdgeCount_pos _).le
    _ ≤ (∑ e : BoxEdge dims, ∑ a : BoxEdge dims, boxUpdateWeight β v e a * linkDist (U a) (V a)) /
          boxEdgeCount dims :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ =>
            boxHeatBathUpdate_variation hdims hβ hv cF hf e U V) (boxEdgeCount_pos _).le
    _ = _ := by
          rw [Finset.sum_comm, Finset.sum_div]
          simp only [boxScanWeight, Finset.sum_mul, div_mul_eq_mul_div]

def boxRandomScanRate (dims : Axis → ℕ+) (β : ℝ) : ℝ :=
  (boxEdgeCount dims - 1 + su3Row β) / boxEdgeCount dims

private theorem boxScanWeight_sum (hdims : ∀ μ, 1 < (dims μ).val) (β : ℝ) (v : BoxEdge dims → ℝ) :
    ∑ a, boxScanWeight β v a = boxRandomScanRate dims β * ∑ a, v a := by
  have out (e : BoxEdge dims) : (∑ a, if a = e then 0 else v a) = (∑ a, v a) - v e := by
    have singled : (∑ a : BoxEdge dims, if a = e then v a else 0) = v e := by simp
    rw [eq_sub_iff_add_eq, ← singled, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _; split <;> simp_all
  simp only [boxScanWeight, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [boxUpdateWeight, Finset.sum_add_distrib, out, ← Finset.mul_sum,
    su3Influence_row hdims, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_mul, boxRandomScanRate, boxEdgeCount]
  ring

theorem boxRandomScanRate_subunit {β : ℝ} (hβ : 0 ≤ β) (hrow : su3Row β < 1) :
    0 ≤ boxRandomScanRate dims β ∧ boxRandomScanRate dims β < 1 := by
  have hn := boxEdgeCount_pos dims
  have h1 : 1 ≤ boxEdgeCount dims := by unfold boxEdgeCount; exact_mod_cast (Fintype.card_pos (α := BoxEdge dims))
  have hr : 0 ≤ su3Row β := su3Row_nonneg hβ
  unfold boxRandomScanRate
  exact ⟨div_nonneg (by linarith) hn.le, (div_lt_one hn).2 (by linarith)⟩

private theorem box_iterate_variation (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) (k : ℕ) :
    ∃ w : BoxEdge dims → ℝ, (∀ a, 0 ≤ w a) ∧ Continuous ((boxRandomScan β)^[k] F) ∧
      OscVariation w ((boxRandomScan β)^[k] F) ∧
      ∑ a, w a = (boxRandomScanRate dims β) ^ k * ∑ a, v a := by
  induction k with
  | zero => exact ⟨v, hv, cF, hf, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, cFk, hFk, hs⟩ := ih
    refine ⟨boxScanWeight β w, boxScanWeight_nonneg hβ hw, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact boxRandomScan_continuous β cFk
    · rw [Function.iterate_succ_apply']; exact boxRandomScan_variation hdims hβ hw cFk hFk
    · rw [boxScanWeight_sum hdims, hs]; ring

private theorem boxRandomScan_stationary (β : ℝ) {F : BoxConfig dims → ℝ} (cF : Continuous F) :
    (∫ U, boxRandomScan β F U ∂boxWilsonLaw dims β) = ∫ U, F U ∂boxWilsonLaw dims β := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  have hi (e : BoxEdge dims) : Integrable (boxHeatBathUpdate β e F) μ :=
    (boxHeatBathUpdate_continuous β e cF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, (∑ e, boxHeatBathUpdate β e F U) / boxEdgeCount dims ∂μ) = _
  rw [integral_div, integral_finsetSum _ (fun e _ => hi e)]
  have h (e : BoxEdge dims) : (∫ U, boxHeatBathUpdate β e F U ∂μ) = ∫ U, F U ∂μ :=
    boxHeatBathUpdate_stationary β e cF
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [show (Fintype.card (BoxEdge dims) : ℝ) ≠ 0 from (boxEdgeCount_pos dims).ne', boxEdgeCount]
  rfl

private theorem boxRandomScan_mean_bound (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    {v : BoxEdge dims → ℝ} (hv : ∀ a, 0 ≤ v a) {F : BoxConfig dims → ℝ}
    (cF : Continuous F) (hf : OscVariation v F) (k : ℕ) (U : BoxConfig dims) :
    |((boxRandomScan β)^[k] F) U - ∫ W, F W ∂boxWilsonLaw dims β| ≤
      (boxRandomScanRate dims β) ^ k * ∑ a, v a := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  have stat (n : ℕ) : (∫ W, ((boxRandomScan β)^[n] F) W ∂μ) = ∫ W, F W ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, _, cFn, _, _⟩ := box_iterate_variation hdims hβ hv cF hf n
      rw [Function.iterate_succ_apply', boxRandomScan_stationary β cFn]; exact ih
  obtain ⟨w, hw, cFk, hFk, hs⟩ := box_iterate_variation hdims hβ hv cF hf k
  let T := (boxRandomScan β)^[k] F
  have hi : Integrable T μ := cFk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid : T U - ∫ W, F W ∂μ = ∫ W, T U - T W ∂μ := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul, ← stat k]
  rw [hid]
  calc
    |∫ W, T U - T W ∂μ| ≤ ∫ W, |T U - T W| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _W, (boxRandomScanRate dims β) ^ k * ∑ a, v a ∂μ := by
          refine integral_mono ((integrable_const _).sub hi).abs (integrable_const _) fun W => ?_
          apply (hFk U W).trans
          calc
            ∑ a, w a * linkDist (U a) (W a) ≤ ∑ a, w a * 1 :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (by unfold linkDist; split <;> norm_num) (hw a)
            _ = ∑ a, w a := by simp
            _ = _ := hs
    _ = _ := by simp

/-- Covariance under the 4D `SU(3)` periodic box Wilson measure. -/
def boxWilsonCovariance (dims : Axis → ℕ+) (β : ℝ) (F G : BoxConfig dims → ℝ) : ℝ :=
  (∫ U, F U * G U ∂boxWilsonLaw dims β) -
    (∫ U, F U ∂boxWilsonLaw dims β) * (∫ U, G U ∂boxWilsonLaw dims β)

private def boxPairing (β : ℝ) (F G : BoxConfig dims → ℝ) : ℝ :=
  ∫ U, F U * G U ∂boxWilsonLaw dims β

private theorem box_update_diff {v : BoxEdge dims → ℝ} {F : BoxConfig dims → ℝ}
    (hv : ∀ a, 0 ≤ v a) (hf : OscVariation v F) (U : BoxConfig dims) (e : BoxEdge dims) (u : G3) :
    |F U - F (Function.update U e u)| ≤ v e := by
  apply (hf U (Function.update U e u)).trans
  calc
    ∑ a, v a * linkDist (U a) (Function.update U e u a)
        = ∑ a, if a = e then v e * linkDist (U e) u else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a = e <;> simp [ha, linkDist]
    _ = v e * linkDist (U e) u := by simp
    _ ≤ v e * 1 := mul_le_mul_of_nonneg_left (by unfold linkDist; split <;> norm_num) (hv e)
    _ = v e := mul_one _

private theorem box_pairing_update (β : ℝ) {v w : BoxEdge dims → ℝ}
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) {F G : BoxConfig dims → ℝ}
    (cF : Continuous F) (cG : Continuous G) (hf : OscVariation v F) (hg : OscVariation w G)
    (e : BoxEdge dims) :
    |boxPairing β F G - boxPairing β (boxHeatBathUpdate β e F) G| ≤ v e * w e := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  let P := boxHeatBathUpdate β e F
  let H := fun U : BoxConfig dims => G (Function.update U e 1)
  have cP : Continuous P := boxHeatBathUpdate_continuous β e cF
  have cH : Continuous H := cG.comp (continuous_id.update e continuous_const)
  have hi {f : BoxConfig dims → ℝ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have station := boxHeatBathUpdate_stationary β e (cF.mul cH)
  have factor (U : BoxConfig dims) : boxHeatBathUpdate β e (F * H) U = P U * H U := by
    change (∫ u, F (Function.update U e u) * G (Function.update (Function.update U e u) e 1) ∂boxHeatBath β U e) = _
    simp only [Function.update_idem, integral_mul_const]; rfl
  change (∫ U, boxHeatBathUpdate β e (F * H) U ∂μ) = ∫ U, F U * H U ∂μ at station
  simp_rw [factor] at station
  have center : (∫ U, (F U - P U) * H U ∂μ) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (f := fun U => F U * H U) (g := fun U => P U * H U)
      (hi (cF.mul cH)) (hi (cP.mul cH)), station, sub_self]
  have hid : boxPairing β F G - boxPairing β P G = ∫ U, (F U - P U) * (G U - H U) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun U => (F U - P U) * G U) (g := fun U => (F U - P U) * H U)
      (hi ((cF.sub cP).mul cG)) (hi ((cF.sub cP).mul cH)), center, sub_zero]
    simp_rw [sub_mul]
    rw [integral_sub (f := fun U => F U * G U) (g := fun U => P U * G U)
      (hi (cF.mul cG)) (hi (cP.mul cG))]
    rfl
  have hdrift (U : BoxConfig dims) : |F U - P U| ≤ v e := by
    let ν := boxHeatBath β U e
    haveI : IsProbabilityMeasure ν := boxHeatBath_probability β U e
    have hiF : Integrable (fun u => F (Function.update U e u)) ν :=
      (cF.comp (continuous_const.update (f := fun _ : G3 => U) e continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hidU : F U - P U = ∫ u, (F U - F (Function.update U e u)) ∂ν := by
      rw [integral_sub (integrable_const _) hiF, integral_const, probReal_univ, one_smul]; rfl
    rw [hidU]
    calc
      |∫ u, (F U - F (Function.update U e u)) ∂ν| ≤ ∫ u, |F U - F (Function.update U e u)| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _u, v e ∂ν := integral_mono ((integrable_const _).sub hiF).abs (integrable_const _)
          (fun u => box_update_diff hv hf U e u)
      _ = v e := by simp
  change |boxPairing β F G - boxPairing β P G| ≤ _
  rw [hid]
  calc
    |∫ U, (F U - P U) * (G U - H U) ∂μ| ≤ ∫ U, |(F U - P U) * (G U - H U)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _U, v e * w e ∂μ := by
          apply integral_mono (hi (((cF.sub cP).mul (cG.sub cH)).abs)) (integrable_const _)
          intro U
          change |(F U - P U) * (G U - H U)| ≤ _
          rw [abs_mul]
          exact mul_le_mul (hdrift U) (box_update_diff hw hg U e 1) (abs_nonneg _) (hv e)
    _ = v e * w e := by simp

private theorem box_pairing_scan (β : ℝ) {v w : BoxEdge dims → ℝ}
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) {F G : BoxConfig dims → ℝ}
    (cF : Continuous F) (cG : Continuous G) (hf : OscVariation v F) (hg : OscVariation w G) :
    |boxPairing β F G - boxPairing β (boxRandomScan β F) G| ≤ (∑ e, v e * w e) / boxEdgeCount dims := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  have hi (e : BoxEdge dims) : Integrable (fun U => boxHeatBathUpdate β e F U * G U) μ :=
    ((boxHeatBathUpdate_continuous β e cF).mul cG).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hscan : boxPairing β (boxRandomScan β F) G =
      (∑ e, boxPairing β (boxHeatBathUpdate β e F) G) / boxEdgeCount dims := by
    unfold boxPairing boxRandomScan
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [integral_div, integral_finsetSum _ (fun e _ => hi e)]
  have hav : boxPairing β F G = (∑ _e : BoxEdge dims, boxPairing β F G) / boxEdgeCount dims := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ = boxEdgeCount dims * _ / boxEdgeCount dims
    field_simp [(boxEdgeCount_pos dims).ne']
  rw [hscan]
  conv_lhs => arg 1; lhs; rw [hav]
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (boxEdgeCount_pos _)]
  apply div_le_div_of_nonneg_right _ (boxEdgeCount_pos _).le
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum fun e _ => box_pairing_update β hv hw cF cG hf hg e

private def boxWeightPair (v p : BoxEdge dims → ℝ) : ℝ := ∑ e, v e * p e

private theorem box_scan_budget (β : ℝ) {v w p : BoxEdge dims → ℝ} (hv : ∀ e, 0 ≤ v e)
    (hp : ∀ e, w e + ∑ a, su3Influence β e a * p a ≤ p e) :
    boxWeightPair v w / boxEdgeCount dims ≤ boxWeightPair v p - boxWeightPair (boxScanWeight β v) p := by
  have hout (e : BoxEdge dims) :
      (∑ a, (if a = e then 0 else v a) * p a) = boxWeightPair v p - v e * p e := by
    have hsingle : (∑ a : BoxEdge dims, if a = e then v a * p a else 0) = v e * p e := by simp
    rw [eq_sub_iff_add_eq, ← hsingle, ← Finset.sum_add_distrib]
    unfold boxWeightPair
    apply Finset.sum_congr rfl
    intro a _; split <;> simp_all
  have hdual : boxWeightPair (boxScanWeight β v) p =
      ((boxEdgeCount dims - 1) * boxWeightPair v p + ∑ e, v e * ∑ a, su3Influence β e a * p a) /
        boxEdgeCount dims := by
    change (∑ a, ((∑ e, boxUpdateWeight β v e a) / boxEdgeCount dims) * p a) = _
    simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [boxUpdateWeight, add_mul, Finset.sum_add_distrib, hout, mul_assoc, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold boxWeightPair boxEdgeCount; ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => mul_le_mul_of_nonneg_left (hp e) (hv e))
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [hdual, le_sub_iff_add_le, ← add_div, div_le_iff₀ (boxEdgeCount_pos _)]
  unfold boxWeightPair at *
  linarith only [h]

theorem box_covariance_comparison (hdims : ∀ μ, 1 < (dims μ).val) {β : ℝ} (hβ : 0 ≤ β)
    (hrow : su3Row β < 1) {v w p : BoxEdge dims → ℝ}
    (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hp : ∀ e, 0 ≤ p e)
    (hcomp : ∀ e, w e + ∑ a, su3Influence β e a * p a ≤ p e)
    {F G : BoxConfig dims → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : OscVariation v F) (hg : OscVariation w G) :
    |boxWilsonCovariance dims β F G| ≤ ∑ e, v e * p e := by
  let μ := boxWilsonLaw dims β
  haveI : IsProbabilityMeasure μ := boxWilsonLaw_probability dims β
  let T := fun n : ℕ => (boxRandomScan β)^[n] F
  have tel (n : ℕ) : ∃ u : BoxEdge dims → ℝ, (∀ e, 0 ≤ u e) ∧ Continuous (T n) ∧
      OscVariation u (T n) ∧
      |boxPairing β F G - boxPairing β (T n) G| ≤ boxWeightPair v p - boxWeightPair u p := by
    induction n with
    | zero => exact ⟨v, hv, cF, hf, by simp [T]⟩
    | succ n ih =>
      obtain ⟨u, hu, cTn, ht, hstep⟩ := ih
      have he : T (n + 1) = boxRandomScan β (T n) := Function.iterate_succ_apply' ..
      rw [he]
      refine ⟨boxScanWeight β u, boxScanWeight_nonneg hβ hu, boxRandomScan_continuous β cTn,
        boxRandomScan_variation hdims hβ hu cTn ht, ?_⟩
      have hs := box_pairing_scan β hu hw cTn cG ht hg
      have hb := box_scan_budget β hu hcomp
      have ha := abs_sub_le (boxPairing β F G) (boxPairing β (T n) G) (boxPairing β (boxRandomScan β (T n)) G)
      apply ha.trans ((add_le_add hstep (hs.trans hb)).trans_eq ?_)
      ring
  let M := ∫ U, F U ∂μ
  let B := |M| + ∑ e, v e
  have hlim : Tendsto (fun n => boxPairing β (T n) G) atTop (𝓝 (M * ∫ U, G U ∂μ)) := by
    rw [← integral_const_mul]
    apply tendsto_integral_of_dominated_convergence (fun U => B * |G U|)
    · intro n; obtain ⟨_, _, cTn, _, _⟩ := tel n
      exact (cTn.mul cG).aestronglyMeasurable
    · exact (cG.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul B
    · intro n; apply ae_of_all; intro U
      have h := boxRandomScan_mean_bound hdims hβ hv cF hf n U
      change |T n U - M| ≤ _ at h
      have hq := boxRandomScanRate_subunit (dims := dims) hβ hrow
      have hp1 := pow_le_one₀ hq.1 hq.2.le (n := n)
      have hsum : 0 ≤ ∑ e, v e := Finset.sum_nonneg fun e _ => hv e
      have hrate := mul_le_mul_of_nonneg_right hp1 hsum
      have ht : |T n U| ≤ B := by
        have hadd := abs_add_le (T n U - M) M
        rw [sub_add_cancel] at hadd; unfold B; linarith only [h, hadd, hrate]
      change ‖T n U * G U‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    · apply ae_of_all; intro U
      have hq := boxRandomScanRate_subunit (dims := dims) hβ hrow
      have hten : Tendsto (fun n : ℕ => T n U) atTop (𝓝 M) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        apply squeeze_zero (fun _ => dist_nonneg)
          (fun n => by simpa only [Real.dist_eq] using boxRandomScan_mean_bound hdims hβ hv cF hf n U)
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const (∑ e, v e)
      exact hten.mul_const (G U)
  apply le_of_tendsto (((tendsto_const_nhds (x := boxPairing β F G)).sub hlim).abs)
  filter_upwards with n
  obtain ⟨u, hu, _, _, ht⟩ := tel n
  exact ht.trans (sub_le_self _ (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (hp e)))

def BoxIncidencePath : ℕ → BoxEdge dims → BoxEdge dims → Prop
  | 0, e, a => e = a
  | j + 1, e, a => ∃ b, 0 < boxNeighborIncidenceCount e b ∧ BoxIncidencePath j b a

def BoxSupportsSeparated (v w : BoxEdge dims → ℝ) (k : ℕ) : Prop :=
  ∀ e, v e ≠ 0 → ∀ j < k, ∀ a, BoxIncidencePath j e a → w a = 0

private def boxComparisonProfile (β B : ℝ) (w : BoxEdge dims → ℝ) : ℕ → BoxEdge dims → ℝ
  | 0, _ => B / (1 - su3Row β)
  | k + 1, e => w e + ∑ a, su3Influence β e a * boxComparisonProfile β B w k a

private theorem boxComparisonProfile_bounds (hdims : ∀ μ, 1 < (dims μ).val) {β B : ℝ}
    (hβ : 0 ≤ β) (hrow : su3Row β < 1) (hB : 0 ≤ B) {w : BoxEdge dims → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hb : ∀ e, w e ≤ B) (k : ℕ) (e : BoxEdge dims) :
    0 ≤ boxComparisonProfile β B w k e ∧
      boxComparisonProfile β B w (k + 1) e ≤ boxComparisonProfile β B w k e := by
  induction k generalizing e with
  | zero =>
    simp only [boxComparisonProfile, ← Finset.sum_mul, su3Influence_row hdims]
    refine ⟨div_nonneg hB (by linarith), ?_⟩
    have hid : B + su3Row β * (B / (1 - su3Row β)) = B / (1 - su3Row β) := by
      field_simp [(sub_pos.mpr hrow).ne']; ring
    linarith only [hid, hb e]
  | succ k ih =>
    constructor
    · exact add_nonneg (hw e) (Finset.sum_nonneg fun a _ => mul_nonneg (su3Influence_nonneg hβ e a) (ih a).1)
    · exact add_le_add le_rfl (Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (ih a).2 (su3Influence_nonneg hβ e a))

private theorem boxComparisonProfile_separated (hdims : ∀ μ, 1 < (dims μ).val) {β B : ℝ}
    (hβ : 0 ≤ β) (w : BoxEdge dims → ℝ) (k : ℕ) (e : BoxEdge dims)
    (hsep : ∀ j < k, ∀ a, BoxIncidencePath j e a → w a = 0) :
    boxComparisonProfile β B w k e ≤ B / (1 - su3Row β) * (su3Row β) ^ k := by
  induction k generalizing e with
  | zero => simp [boxComparisonProfile]
  | succ k ih =>
    rw [boxComparisonProfile, hsep 0 (Nat.zero_lt_succ _) e rfl, zero_add]
    calc
      _ ≤ ∑ a : BoxEdge dims, su3Influence β e a * (B / (1 - su3Row β) * (su3Row β) ^ k) := by
            apply Finset.sum_le_sum; intro a _
            by_cases hadj : 0 < boxNeighborIncidenceCount e a
            · apply mul_le_mul_of_nonneg_left (ih a ?_) (su3Influence_nonneg hβ e a)
              intro j hj b hpath
              exact hsep (j + 1) (Nat.succ_lt_succ hj) b ⟨a, hadj, hpath⟩
            · simp [su3Influence, Nat.eq_zero_of_not_pos hadj]
      _ = _ := by rw [← Finset.sum_mul, su3Influence_row hdims]; ring

/-- **Theorem 1C-Core (Unconditional Volume-Uniform 4D `SU(3)` Exponential Clustering):**
On ANY 4D periodic box `BoxSite dims` (`∀ μ, 1 < (dims μ).val`) and ANY coupling `0 ≤ β`
with `su3Row β < 1` (in particular ALL `0 ≤ β ≤ 33 / 200 = 0.165`), the connected two-point
correlation of any two continuous observables with separated supports decays exponentially
with rate `-Real.log (su3Row β) > 0`, completely independent of the box dimensions `dims`. -/
theorem su3_box_spatial_clustering (hdims : ∀ μ, 1 < (dims μ).val) {β B : ℝ}
    (hβ : 0 ≤ β) (hrow : su3Row β < 1) (hB : 0 ≤ B)
    {v w : BoxEdge dims → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hb : ∀ e, w e ≤ B)
    {F G : BoxConfig dims → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : OscVariation v F) (hg : OscVariation w G)
    (k : ℕ) (hsep : BoxSupportsSeparated v w k) :
    |boxWilsonCovariance dims β F G| ≤ ((∑ e, v e) * B / (1 - su3Row β)) * (su3Row β) ^ k := by
  have hprof := boxComparisonProfile_bounds hdims hβ hrow hB hw hb k
  apply (box_covariance_comparison hdims hβ hrow hv hw (fun e => (hprof e).1)
    (fun e => (hprof e).2) cF cG hf hg).trans
  calc
    ∑ e, v e * boxComparisonProfile β B w k e
        ≤ ∑ e, v e * (B / (1 - su3Row β) * (su3Row β) ^ k) := by
            apply Finset.sum_le_sum; intro e _
            by_cases he : v e = 0
            · simp [he]
            exact mul_le_mul_of_nonneg_left (boxComparisonProfile_separated hdims hβ w k e (hsep e he)) (hv e)
    _ = _ := by rw [← Finset.sum_mul]; ring

def boxAxisDistance (t : Axis) (e a : BoxEdge dims) : ℕ :=
  ((a.1 t - e.1 t).valMinAbs).natAbs

theorem boxIncidencePath_axis_distance (hdims : ∀ μ, 1 < (dims μ).val) (t : Axis) {j : ℕ}
    {e a : BoxEdge dims} (hpath : BoxIncidencePath j e a) : boxAxisDistance t e a ≤ j := by
  have step {i b : BoxEdge dims} (hi : 0 < boxNeighborIncidenceCount i b) :
      boxAxisDistance t i b ≤ 1 := by
    obtain ⟨q, hq, hlink⟩ : ∃ q ∈ boxIncidences i, (boxNeighbor i q.1 q.2).1 = b := by
      by_contra! h
      have he : boxNeighborIncidenceCount i b = 0 := Finset.sum_eq_zero fun q hq => if_neg (h q hq)
      omega
    have hs := box_neighbor_axis_step i (Finset.mem_product.mp hq).1 q.2 t
    simp only at hs
    rw [hlink] at hs
    have h1 : (1 : ZMod (dims t).val).valMinAbs = 1 := by
      simpa only [Nat.cast_one, Int.natCast_one] using
        (ZMod.valMinAbs_natCast_of_le_half (n := (dims t).val) (a := 1) (by have := hdims t; omega))
    rcases hs with h | h | h <;> simp [boxAxisDistance, h, h1]
  induction j generalizing e a with
  | zero => change e = a at hpath; subst a; simp [boxAxisDistance]
  | succ j ih =>
    obtain ⟨b, heb, hba⟩ := hpath
    have delta : a.1 t - e.1 t = (b.1 t - e.1 t) + (a.1 t - b.1 t) := by abel
    calc
      boxAxisDistance t e a ≤ boxAxisDistance t e b + boxAxisDistance t b a := by
        unfold boxAxisDistance; rw [delta]
        exact (ZMod.natAbs_valMinAbs_add_le ..).trans (Int.natAbs_add_le ..)
      _ ≤ j + 1 := by have := step heb; have := ih hba; omega

theorem boxSupportsSeparated_of_axis (hdims : ∀ μ, 1 < (dims μ).val) (t : Axis)
    {v w : BoxEdge dims → ℝ} (k : ℕ)
    (haxis : ∀ e a, v e ≠ 0 → w a ≠ 0 → k ≤ boxAxisDistance t e a) :
    BoxSupportsSeparated v w k := by
  intro e he j hj a hpath
  by_contra ha
  exact (haxis e a he ha).not_gt ((boxIncidencePath_axis_distance hdims t hpath).trans_lt hj)

/-! ## 6. Corollary A: Direct Clustering on `PublicWilson.wilsonLaw su3GaugeGroup l β su3Haar` -/

def su3PlaquetteTrace {l : ℕ+} (p : Site l × Directions) (U : Configuration su3GaugeGroup l) : ℝ :=
  normalizedTrace (plaquette U p.1 p.2.val.1 p.2.val.2)

def su3PlaquetteWeight {l : ℕ+} (p : Site l × Directions) (e : Site l × Axis) : ℝ :=
  let c := boxCorners (dims := fun _ => l) p
  (if e = c.1 then 2 else 0) + (if e = c.2.1 then 2 else 0) +
  (if e = c.2.2.1 then 2 else 0) + (if e = c.2.2.2 then 2 else 0)

theorem su3PlaquetteTrace_variation {l : ℕ+} (p : Site l × Directions) :
    OscVariation (dims := fun _ => l) (su3PlaquetteWeight p) (su3PlaquetteTrace p) := by
  intro U V
  let c := boxCorners (dims := fun _ => l) p
  by_cases h : U c.1 = V c.1 ∧ U c.2.1 = V c.2.1 ∧ U c.2.2.1 = V c.2.2.1 ∧ U c.2.2.2 = V c.2.2.2
  · have hpl : plaquette U p.1 p.2.val.1 p.2.val.2 = plaquette V p.1 p.2.val.1 p.2.val.2 := by
      unfold plaquette
      change U c.1 * (U c.2.1 * ((U c.2.2.1)⁻¹ * (U c.2.2.2)⁻¹)) =
        V c.1 * (V c.2.1 * ((V c.2.2.1)⁻¹ * (V c.2.2.2)⁻¹))
      rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
    rw [su3PlaquetteTrace, su3PlaquetteTrace, hpl, sub_self, abs_zero]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (by unfold su3PlaquetteWeight; positivity)
      (by unfold linkDist; split <;> norm_num)
  · have hdiff : |su3PlaquetteTrace p U - su3PlaquetteTrace p V| ≤ 2 := by
      calc
        |su3PlaquetteTrace p U - su3PlaquetteTrace p V|
            ≤ |su3PlaquetteTrace p U| + |su3PlaquetteTrace p V| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (normalizedTrace_abs_le_one _) (normalizedTrace_abs_le_one _)
        _ = 2 := by norm_num
    apply hdiff.trans
    have hsum : ∑ e : Site l × Axis, su3PlaquetteWeight p e * linkDist (U e) (V e) =
        2 * linkDist (U c.1) (V c.1) + 2 * linkDist (U c.2.1) (V c.2.1) +
        2 * linkDist (U c.2.2.1) (V c.2.2.1) + 2 * linkDist (U c.2.2.2) (V c.2.2.2) := by
      simp only [su3PlaquetteWeight, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, c]
    rw [hsum]
    have hnn (e : Site l × Axis) : 0 ≤ linkDist (U e) (V e) := by unfold linkDist; split <;> norm_num
    by_cases h1 : U c.1 = V c.1
    · by_cases h2 : U c.2.1 = V c.2.1
      · by_cases h3 : U c.2.2.1 = V c.2.2.1
        · have h4 : U c.2.2.2 ≠ V c.2.2.2 := fun h4 => h ⟨h1, h2, h3, h4⟩
          have hd : linkDist (U c.2.2.2) (V c.2.2.2) = 1 := if_neg h4
          linarith [hnn c.1, hnn c.2.1, hnn c.2.2.1]
        · have hd : linkDist (U c.2.2.1) (V c.2.2.1) = 1 := if_neg h3
          linarith [hnn c.1, hnn c.2.1, hnn c.2.2.2]
      · have hd : linkDist (U c.2.1) (V c.2.1) = 1 := if_neg h2
        linarith [hnn c.1, hnn c.2.2.1, hnn c.2.2.2]
    · have hd : linkDist (U c.1) (V c.1) = 1 := if_neg h1
      linarith [hnn c.2.1, hnn c.2.2.1, hnn c.2.2.2]

/-- **Theorem 1C-Public (Unconditional Volume-Uniform 4D `SU(3)` Plaquette Clustering on `PublicWilson`):**
Directly on `PublicWilson.wilsonLaw su3GaugeGroup l β su3Haar` for EVERY `l ≥ 2` and EVERY
`0 ≤ β` with `su3Row β < 1` (covering ALL `0 ≤ β ≤ 33 / 200 = 0.165`), the connected two-point
correlation of two spatial `SU(3)` plaquettes separated along axis `t` decays exponentially
with volume-independent prefactor `16 / (1 - su3Row β)` and rate `-Real.log (su3Row β) > 0`. -/
theorem su3_public_wilson_plaquette_clustering {l : ℕ+} (hl : 1 < l.val) {β : ℝ}
    (hβ : 0 ≤ β) (hrow : su3Row β < 1) (t : Axis) (p q : Site l × Directions)
    (hpi : t ≠ p.2.val.1) (hpj : t ≠ p.2.val.2) (hqi : t ≠ q.2.val.1) (hqj : t ≠ q.2.val.2) :
    |(∫ U, su3PlaquetteTrace p U * su3PlaquetteTrace q U ∂wilsonLaw su3GaugeGroup l β su3Haar) -
      (∫ U, su3PlaquetteTrace p U ∂wilsonLaw su3GaugeGroup l β su3Haar) *
      (∫ U, su3PlaquetteTrace q U ∂wilsonLaw su3GaugeGroup l β su3Haar)| ≤
      (16 / (1 - su3Row β)) * (su3Row β) ^ ((q.1 t - p.1 t).valMinAbs.natAbs) := by
  have hdims : ∀ μ : Axis, 1 < ((fun _ : Axis => l) μ).val := fun _ => hl
  have hslice (f : Site l × Directions) (hi : t ≠ f.2.val.1) (hj : t ≠ f.2.val.2)
      (e : Site l × Axis) (he : su3PlaquetteWeight f e ≠ 0) : e.1 t = f.1 t := by
    let c := boxCorners (dims := fun _ => l) f
    by_cases h1 : e = c.1
    · rw [h1]; rfl
    by_cases h2 : e = c.2.1
    · rw [h2]; change (f.1 + Pi.single f.2.val.1 (1 : ZMod l.val) : Site l) t = f.1 t; simp [hi]
    by_cases h3 : e = c.2.2.1
    · rw [h3]; change (f.1 + Pi.single f.2.val.2 (1 : ZMod l.val) : Site l) t = f.1 t; simp [hj]
    by_cases h4 : e = c.2.2.2
    · rw [h4]; rfl
    simp [su3PlaquetteWeight, c, h1, h2, h3, h4] at he
  have hsep : BoxSupportsSeparated (dims := fun _ => l)
      (su3PlaquetteWeight p) (su3PlaquetteWeight q) ((q.1 t - p.1 t).valMinAbs.natAbs) := by
    apply boxSupportsSeparated_of_axis hdims t
    intro e a he ha
    simp [boxAxisDistance, hslice p hpi hpj e he, hslice q hqi hqj a ha]
  have hbounds (f : Site l × Directions) (e : Site l × Axis) :
      0 ≤ su3PlaquetteWeight f e ∧ su3PlaquetteWeight f e ≤ 2 := by
    have hdist := box_corners_distinct hdims f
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
  have hsum : ∑ e : Site l × Axis, su3PlaquetteWeight p e = 8 := by
    simp [su3PlaquetteWeight, Finset.sum_add_distrib]; norm_num
  have hcont (f : Site l × Directions) : Continuous (su3PlaquetteTrace f) := by
    unfold su3PlaquetteTrace plaquette
    exact trace_continuous.comp (by fun_prop)
  have hcov := su3_box_spatial_clustering (dims := fun _ => l) hdims hβ hrow (B := 2) (by norm_num)
    (fun e => (hbounds p e).1) (fun e => (hbounds q e).1) (fun e => (hbounds q e).2)
    (hcont p) (hcont q) (su3PlaquetteTrace_variation p) (su3PlaquetteTrace_variation q)
    ((q.1 t - p.1 t).valMinAbs.natAbs) hsep
  rw [boxWilsonCovariance, boxWilsonLaw_isotropic, su3WilsonLaw, hsum] at hcov
  simpa [show (8 : ℝ) * 2 = 16 by norm_num] using hcov

/-! ## 7. Corollary B: Rectangular `L^3 × N` Bridge into the SU(3) Transfer-Matrix Spectral Edge -/

/-- Rectangular `L^3 × N` periodic box dimensions: spatial axes `0, 1, 2` have length `L`,
temporal axis `3` has length `N`. -/
def rectDims (L N : ℕ+) : Axis → ℕ+
  | ⟨0, _⟩ => L
  | ⟨1, _⟩ => L
  | ⟨2, _⟩ => L
  | ⟨3, _⟩ => N

def rectSiteOf {L N : ℕ+} (x : SU3Transfer.Space L) (t : SU3Transfer.Time N) :
    BoxSite (rectDims L N)
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => (t.val : ZMod N.val)

def rectTimeOf {L N : ℕ+} (s : BoxSite (rectDims L N)) : SU3Transfer.Time N :=
  ⟨(s ⟨3, by omega⟩).val, ZMod.val_lt _⟩

def rectSpaceOf {L N : ℕ+} (s : BoxSite (rectDims L N)) : SU3Transfer.Space L
  | ⟨0, _⟩ => s ⟨0, by omega⟩
  | ⟨1, _⟩ => s ⟨1, by omega⟩
  | ⟨2, _⟩ => s ⟨2, by omega⟩

theorem rectSiteOf_space {L N : ℕ+} (x : SU3Transfer.Space L) (t : SU3Transfer.Time N) :
    rectSpaceOf (rectSiteOf x t) = x := by
  funext i; fin_cases i <;> rfl

theorem rectSiteOf_time {L N : ℕ+} (x : SU3Transfer.Space L) (t : SU3Transfer.Time N) :
    rectTimeOf (rectSiteOf x t) = t := by
  apply Fin.ext
  exact ZMod.val_natCast_of_lt t.isLt

theorem rectSiteOf_inv {L N : ℕ+} (s : BoxSite (rectDims L N)) :
    rectSiteOf (rectSpaceOf s) (rectTimeOf s) = s := by
  funext μ
  fin_cases μ
  · rfl
  · rfl
  · rfl
  · exact ZMod.natCast_zmod_val (s ⟨3, by omega⟩)

/-- Spatial slice extraction from a rectangular `L^3 × N` configuration. -/
def rectSlice {L N : ℕ+} (t : SU3Transfer.Time N) (W : BoxConfig (rectDims L N)) :
    SU3Transfer.Slice L :=
  fun e => W (rectSiteOf e.1 t, e.2.castSucc)

/-- Temporal vertical-link extraction from a rectangular `L^3 × N` configuration. -/
def rectVertical {L N : ℕ+} (t : SU3Transfer.Time N) (W : BoxConfig (rectDims L N)) :
    SU3Transfer.Vertical L :=
  fun x => W (rectSiteOf x t, Fin.last 3)

private def rectEdgeEquiv (L N : ℕ+) : BoxEdge (rectDims L N) ≃
    (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕ (SU3Transfer.Time N × SU3Transfer.Space L) where
  toFun e :=
    match e.2 with
    | ⟨0, _⟩ => Sum.inl (rectTimeOf e.1, (rectSpaceOf e.1, 0))
    | ⟨1, _⟩ => Sum.inl (rectTimeOf e.1, (rectSpaceOf e.1, 1))
    | ⟨2, _⟩ => Sum.inl (rectTimeOf e.1, (rectSpaceOf e.1, 2))
    | ⟨3, _⟩ => Sum.inr (rectTimeOf e.1, rectSpaceOf e.1)
  invFun s :=
    match s with
    | Sum.inl (t, (x, i)) => (rectSiteOf x t, i.castSucc)
    | Sum.inr (t, x) => (rectSiteOf x t, Fin.last 3)
  left_inv := fun ⟨s, μ⟩ => by
    fin_cases μ <;> simp [rectSiteOf_inv]
  right_inv s := by
    rcases s with ⟨t, ⟨x, i⟩⟩ | ⟨t, x⟩
    · fin_cases i <;> simp [rectSiteOf_space, rectSiteOf_time]
    · simp [rectSiteOf_space, rectSiteOf_time]

/-- Exact measurable equivalence splitting a rectangular `L^3 × N` box configuration into
spatial slices `Time N → Slice L` and temporal links `Time N → Vertical L`. -/
def rectConfigEquiv (L N : ℕ+) :
    BoxConfig (rectDims L N) ≃ᵐ
      (SU3Transfer.Time N → SU3Transfer.Slice L) × (SU3Transfer.Time N → SU3Transfer.Vertical L) :=
  (MeasurableEquiv.piCongrLeft (fun _ => G3) (rectEdgeEquiv L N)).trans
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕
        (SU3Transfer.Time N × SU3Transfer.Space L) => G3)).trans
      ((MeasurableEquiv.curry (SU3Transfer.Time N) (SU3Transfer.Space L × Fin 3) G3).prodCongr
        (MeasurableEquiv.curry (SU3Transfer.Time N) (SU3Transfer.Space L) G3)))

private theorem rectConfigEquiv_apply {L N : ℕ+} (W : BoxConfig (rectDims L N)) :
    rectConfigEquiv L N W = (fun t => rectSlice t W, fun t => rectVertical t W) := by
  apply Prod.ext
  · funext t e
    rcases e with ⟨x, i⟩
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G3) (rectEdgeEquiv L N) W
      (rectSiteOf x t, i.castSucc)
    have he : rectEdgeEquiv L N (rectSiteOf x t, i.castSucc) = Sum.inl (t, (x, i)) := by
      fin_cases i <;> simp [rectEdgeEquiv, rectSiteOf_time, rectSiteOf_space]
    rw [he] at h
    exact h
  · funext t x
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G3) (rectEdgeEquiv L N) W
      (rectSiteOf x t, Fin.last 3)
    have he : rectEdgeEquiv L N (rectSiteOf x t, Fin.last 3) = Sum.inr (t, x) := by
      simp [rectEdgeEquiv, rectSiteOf_time, rectSiteOf_space]
    rw [he] at h
    exact h

private theorem measurePreserving_curry_const {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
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

private theorem rectConfigEquiv_measurePreserving (L N : ℕ+) :
    MeasurePreserving (rectConfigEquiv L N) (boxPrior (rectDims L N))
      ((Measure.pi fun _ : SU3Transfer.Time N => sliceLaw L).prod
        (Measure.pi fun _ : SU3Transfer.Time N => Measure.pi fun _ : SU3Transfer.Space L => su3Haar)) := by
  have mp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => G3) (rectEdgeEquiv L N))
      (Measure.pi fun _ : BoxEdge (rectDims L N) => su3Haar)
      (Measure.pi fun _ : (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕
        (SU3Transfer.Time N × SU3Transfer.Space L) => su3Haar) :=
    measurePreserving_piCongrLeft (fun _ => su3Haar) (rectEdgeEquiv L N)
  have mp2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕
        (SU3Transfer.Time N × SU3Transfer.Space L) => G3))
      (Measure.pi fun _ : (SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3)) ⊕
        (SU3Transfer.Time N × SU3Transfer.Space L) => su3Haar)
      ((Measure.pi fun _ : SU3Transfer.Time N × (SU3Transfer.Space L × Fin 3) => su3Haar).prod
        (Measure.pi fun _ : SU3Transfer.Time N × SU3Transfer.Space L => su3Haar)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => su3Haar)
  have mp3 := (measurePreserving_curry_const (ι := SU3Transfer.Time N)
      (κ := SU3Transfer.Space L × Fin 3) su3Haar).prod
    (measurePreserving_curry_const (ι := SU3Transfer.Time N) (κ := SU3Transfer.Space L) su3Haar)
  exact mp3.comp (mp2.comp mp1)

private theorem rectSiteOf_shift_space {L N : ℕ+} (x : SU3Transfer.Space L) (t : SU3Transfer.Time N)
    (i : Fin 3) :
    rectSiteOf (SU3Transfer.shift x i) t = rectSiteOf x t + boxShift i.castSucc := by
  funext μ
  fin_cases i <;> fin_cases μ <;> simp [rectSiteOf, SU3Transfer.shift, boxShift] <;> rfl

private theorem rectSiteOf_shift_time {L N : ℕ+} (x : SU3Transfer.Space L) (t : SU3Transfer.Time N) :
    rectSiteOf x (t + 1) = rectSiteOf x t + boxShift (Fin.last 3) := by
  funext μ
  fin_cases μ
  · simp [rectSiteOf, boxShift]
  · simp [rectSiteOf, boxShift]
  · simp [rectSiteOf, boxShift]
  · change (((t + 1 : SU3Transfer.Time N).val : ZMod N.val)) = (t.val : ZMod N.val) + 1
    have hval : (t + 1 : Fin N.val).val = (t.val + 1) % N.val := by
      haveI : NeZero N.val := ⟨N.prop.ne'⟩
      simp [Fin.val_add]
    rw [hval, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

theorem rect_boxEnergy_eq_action {L N : ℕ+} (W : BoxConfig (rectDims L N)) :
    boxEnergy W = SU3Transfer.action (fun t => rectSlice t W) (fun t => rectVertical t W) := by
  let eSite : SU3Transfer.Time N × SU3Transfer.Space L ≃ BoxSite (rectDims L N) :=
    { toFun := fun p => rectSiteOf p.2 p.1
      invFun := fun s => (rectTimeOf s, rectSpaceOf s)
      left_inv := fun ⟨t, x⟩ => Prod.ext (rectSiteOf_time x t) (rectSiteOf_space x t)
      right_inv := fun s => rectSiteOf_inv s }
  unfold boxEnergy SU3Transfer.action SU3Transfer.spatial SU3Transfer.temporal
  rw [Fintype.sum_prod_type (f := fun p : BoxSite (rectDims L N) × Directions =>
    1 - normalizedTrace (boxPlaquette W p.1 p.2.val.1 p.2.val.2))]
  rw [← Equiv.sum_comp eSite]
  rw [Fintype.sum_prod_type (f := fun p : SU3Transfer.Time N × SU3Transfer.Space L =>
    ∑ y : Directions, (1 - normalizedTrace (boxPlaquette W (eSite p) y.val.1 y.val.2)))]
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
  have hsp (i j : Fin 3) :
      normalizedTrace (boxPlaquette W (rectSiteOf x t) i.castSucc j.castSucc) =
      SU3Transfer.face (rectSlice t W) x i j := by
    unfold boxPlaquette SU3Transfer.face rectSlice
    simp only [← rectSiteOf_shift_space, mul_assoc]
  have htm (i : Fin 3) :
      normalizedTrace (boxPlaquette W (rectSiteOf x t) i.castSucc (Fin.last 3)) =
      normalizedTrace (rectSlice t W (x, i) * rectVertical t W (SU3Transfer.shift x i) *
        (rectSlice (t + 1) W (x, i))⁻¹ * (rectVertical t W x)⁻¹) := by
    unfold boxPlaquette rectSlice rectVertical
    simp only [← rectSiteOf_shift_space, ← rectSiteOf_shift_time, mul_assoc]
  have h01 := hsp 0 1
  have h02 := hsp 0 2
  have h12 := hsp 1 2
  have h03 := htm 0
  have h13 := htm 1
  have h23 := htm 2
  change (1 - normalizedTrace (boxPlaquette W (rectSiteOf x t) (0 : Fin 3).castSucc (1 : Fin 3).castSucc)) +
    ((1 - normalizedTrace (boxPlaquette W (rectSiteOf x t) (0 : Fin 3).castSucc (2 : Fin 3).castSucc)) +
    ((1 - normalizedTrace (boxPlaquette W (rectSiteOf x t) (1 : Fin 3).castSucc (2 : Fin 3).castSucc)) +
    ((1 - normalizedTrace (boxPlaquette W (rectSiteOf x t) (0 : Fin 3).castSucc (Fin.last 3))) +
    ((1 - normalizedTrace (boxPlaquette W (rectSiteOf x t) (1 : Fin 3).castSucc (Fin.last 3))) +
    (1 - normalizedTrace (boxPlaquette W (rectSiteOf x t) (2 : Fin 3).castSucc (Fin.last 3))))))) = _
  rw [h01, h02, h12, h03, h13, h23]
  ring

/-- Exact identification of rectangular `L^3 × N` `boxWilsonLaw` expectations with
`SU3Transfer.wilsonMoment`! -/
theorem rect_boxWilsonLaw_integral_eq_moment {L N : ℕ+} (β : ℝ)
    (f : (SU3Transfer.Time N → SU3Transfer.Slice L) → ℝ) (hf : Continuous f) :
    (∫ W, f (fun t => rectSlice t W) ∂boxWilsonLaw (rectDims L N) β) =
      SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar f /
        SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar 1 := by
  let μU : Measure (SU3Transfer.Time N → SU3Transfer.Slice L) := Measure.pi fun _ => sliceLaw L
  let μh : Measure (SU3Transfer.Time N → SU3Transfer.Vertical L) :=
    Measure.pi fun _ => Measure.pi fun _ => su3Haar
  have hmp := rectConfigEquiv_measurePreserving L N
  have hprior (g : (SU3Transfer.Time N → SU3Transfer.Slice L) → ℝ) (hg : Continuous g) :
      (∫ W, g (fun t => rectSlice t W) * Real.exp (-β * boxEnergy W) ∂boxPrior (rectDims L N)) =
        SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar g := by
    let F : (SU3Transfer.Time N → SU3Transfer.Slice L) ×
        (SU3Transfer.Time N → SU3Transfer.Vertical L) → ℝ :=
      fun p => g p.1 * Real.exp (-β * SU3Transfer.action p.1 p.2)
    have hF_cont : Continuous F := by
      have hact : Continuous (fun p : (SU3Transfer.Time N → SU3Transfer.Slice L) ×
          (SU3Transfer.Time N → SU3Transfer.Vertical L) => SU3Transfer.action p.1 p.2) := by
        have hsymm_cont : Continuous (rectConfigEquiv L N).symm := by
          apply continuous_pi
          intro e
          rcases e with ⟨s, μ⟩
          fin_cases μ
          · exact (continuous_apply (rectSpaceOf s, (0 : Fin 3))).comp
              ((continuous_apply (rectTimeOf s)).comp
                (continuous_fst (X := SU3Transfer.Time N → SU3Transfer.Slice L)
                  (Y := SU3Transfer.Time N → SU3Transfer.Vertical L)))
          · exact (continuous_apply (rectSpaceOf s, (1 : Fin 3))).comp
              ((continuous_apply (rectTimeOf s)).comp
                (continuous_fst (X := SU3Transfer.Time N → SU3Transfer.Slice L)
                  (Y := SU3Transfer.Time N → SU3Transfer.Vertical L)))
          · exact (continuous_apply (rectSpaceOf s, (2 : Fin 3))).comp
              ((continuous_apply (rectTimeOf s)).comp
                (continuous_fst (X := SU3Transfer.Time N → SU3Transfer.Slice L)
                  (Y := SU3Transfer.Time N → SU3Transfer.Vertical L)))
          · exact (continuous_apply (rectSpaceOf s)).comp
              ((continuous_apply (rectTimeOf s)).comp
                (continuous_snd (X := SU3Transfer.Time N → SU3Transfer.Slice L)
                  (Y := SU3Transfer.Time N → SU3Transfer.Vertical L)))
        have hcomp := (boxEnergy_continuous (rectDims L N)).comp hsymm_cont
        have heq : (fun p => SU3Transfer.action p.1 p.2) = fun p => boxEnergy ((rectConfigEquiv L N).symm p) := by
          funext p
          rw [rect_boxEnergy_eq_action]
          have hinv := (rectConfigEquiv L N).apply_symm_apply p
          rw [rectConfigEquiv_apply] at hinv
          have h1 := congrArg Prod.fst hinv
          have h2 := congrArg Prod.snd hinv
          dsimp only at h1 h2
          rw [h1, h2]
        rw [heq]
        exact hcomp
      exact (hg.comp continuous_fst).mul (Real.continuous_exp.comp (continuous_const.mul hact))
    have hcomp_eq : (fun W => g (fun t => rectSlice t W) * Real.exp (-β * boxEnergy W)) =
        fun W => F (rectConfigEquiv L N W) := by
      funext W
      rw [rectConfigEquiv_apply, rect_boxEnergy_eq_action]
    rw [hcomp_eq, hmp.integral_comp' F,
      integral_prod F (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rfl
  unfold boxWilsonLaw
  have hZpos : 0 < ∫ V, Real.exp (-β * boxEnergy V) ∂boxPrior (rectDims L N) :=
    integral_exp_pos ((Real.continuous_exp.comp (continuous_const.mul
      (boxEnergy_continuous (rectDims L N)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hm : Measurable (fun W : BoxConfig (rectDims L N) =>
      ENNReal.ofReal (Real.exp (-β * boxEnergy W) /
        ∫ V, Real.exp (-β * boxEnergy V) ∂boxPrior (rectDims L N))) :=
    (((Real.continuous_exp.comp (continuous_const.mul
      (boxEnergy_continuous (rectDims L N)))).measurable.div_const _).ennreal_ofReal)
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]
  have hnum : (∫ W, Real.exp (-β * boxEnergy W) * f (fun t => rectSlice t W) ∂boxPrior (rectDims L N)) =
      SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar f := by
    simpa only [mul_comm] using hprior f hf
  have hden : (∫ V, Real.exp (-β * boxEnergy V) ∂boxPrior (rectDims L N)) =
      SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar 1 := by
    simpa only [Pi.one_apply, one_mul] using hprior 1 continuous_const
  rw [hnum, hden]

/-- Exact equality between `SU3Transfer.connectedSlice` and `boxWilsonCovariance` on `L^3 × (d+r+1)`. -/
theorem connectedSlice_eq_rectCovariance {L : ℕ+} (a : PlaquetteTransfer.V (SU3Transfer.Slice L))
    (β : ℝ) (d r : ℕ) :
    SU3Transfer.connectedSlice (N := SU3Transfer.extent d r) a
      (SU3Transfer.wilsonMoment (L := L) β su3Haar) d =
      boxWilsonCovariance (rectDims L (SU3Transfer.extent d r)) β
        (fun W => a (rectSlice 0 W))
        (fun W => a (rectSlice (Fin.ofNat (SU3Transfer.extent d r).val d) W)) := by
  let N := SU3Transfer.extent d r
  let f0 : (SU3Transfer.Time N → SU3Transfer.Slice L) → ℝ := fun U => a (U 0)
  let fd : (SU3Transfer.Time N → SU3Transfer.Slice L) → ℝ := fun U => a (U (Fin.ofNat N.val d))
  have hf0 : Continuous f0 := a.continuous.comp (continuous_apply 0)
  have hfd : Continuous fd := a.continuous.comp (continuous_apply _)
  have hshift : SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar fd =
      SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar f0 := by
    have h := SU3Transfer.wilson_time_shift (N := N) (L := L) β (Fin.ofNat N.val d) f0
    simpa [f0, fd] using h
  unfold SU3Transfer.connectedSlice boxWilsonCovariance
  dsimp only
  rw [rect_boxWilsonLaw_integral_eq_moment β (fun U => f0 U * fd U) (hf0.mul hfd),
    rect_boxWilsonLaw_integral_eq_moment β f0 hf0,
    rect_boxWilsonLaw_integral_eq_moment β fd hfd, hshift]
  change (SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar (fun U => f0 U * fd U)) /
      SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar 1 -
    (SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar f0 /
      SU3Transfer.wilsonMoment (N := N) (L := L) β su3Haar 1) ^ 2 = _
  ring

/-- General rectangular slice-observable clustering: if a slice observable `a` has
slice-link oscillation profile `vs` (with `0 ≤ vs e ≤ B`), then on `L^3 × (d + r + 1)`
with `L ≥ 2` and `r ≥ max 1 d`, its connected correlation decays as `(∑ vs) * B / (1 - su3Row β) * (su3Row β)^d`. -/
theorem su3_rect_slice_clustering {L : ℕ+} (hL : 1 < L.val) {β B : ℝ}
    (hβ : 0 ≤ β) (hrow : su3Row β < 1) (hB : 0 ≤ B)
    (a : PlaquetteTransfer.V (SU3Transfer.Slice L))
    (vs : SU3Transfer.Space L × Fin 3 → ℝ)
    (hvs0 : ∀ e, 0 ≤ vs e) (hvsB : ∀ e, vs e ≤ B)
    (hosc : ∀ U W : SU3Transfer.Slice L, |a U - a W| ≤ ∑ e, vs e * linkDist (U e) (W e))
    (d r : ℕ) (hr1 : 1 ≤ r) (hrd : d ≤ r) :
    |SU3Transfer.connectedSlice (N := SU3Transfer.extent d r) a
      (SU3Transfer.wilsonMoment (L := L) β su3Haar) d| ≤
      ((∑ e, vs e) * B / (1 - su3Row β)) * (su3Row β) ^ d := by
  let N := SU3Transfer.extent d r
  have hN : 1 < N.val := by change 1 < r + d + 1; omega
  have hdims : ∀ μ : Axis, 1 < (rectDims L N μ).val := by
    intro μ
    fin_cases μ
    · exact hL
    · exact hL
    · exact hL
    · exact hN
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
    have hbij : ∑ b : BoxEdge (rectDims L N), liftW t b * linkDist (U b) (V b) =
        ∑ e : SU3Transfer.Space L × Fin 3, vs e * linkDist (rectSlice t U e) (rectSlice t V e) := by
      have hfilt : (∑ b : BoxEdge (rectDims L N), liftW t b * linkDist (U b) (V b)) =
          ∑ b ∈ Finset.univ.image eEdge, liftW t b * linkDist (U b) (V b) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        rcases b with ⟨s, μ⟩
        fin_cases μ
        · by_cases ht : rectTimeOf s = t
          · exfalso; apply hb; rw [Finset.mem_image]
            refine ⟨(rectSpaceOf s, 0), Finset.mem_univ _, ?_⟩
            simp [eEdge, ← ht, rectSiteOf_inv]
          · simp [liftW, ht]
        · by_cases ht : rectTimeOf s = t
          · exfalso; apply hb; rw [Finset.mem_image]
            refine ⟨(rectSpaceOf s, 1), Finset.mem_univ _, ?_⟩
            simp [eEdge, ← ht, rectSiteOf_inv]
          · simp [liftW, ht]
        · by_cases ht : rectTimeOf s = t
          · exfalso; apply hb; rw [Finset.mem_image]
            refine ⟨(rectSpaceOf s, 2), Finset.mem_univ _, ?_⟩
            simp [eEdge, ← ht, rectSiteOf_inv]
          · simp [liftW, ht]
        · simp [liftW]
      rw [hfilt, Finset.sum_image]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rcases e with ⟨x, i⟩
        fin_cases i <;> simp [eEdge, liftW, rectSiteOf_time, rectSiteOf_space, rectSlice]
      · intro e1 _ e2 _ heq
        have h2 : e1.2 = e2.2 := Fin.castSucc_injective 3 (congrArg Prod.snd heq)
        have h1 : e1.1 = e2.1 := by
          have hs := congrArg rectSpaceOf (congrArg Prod.fst heq)
          simpa [eEdge, rectSiteOf_space] using hs
        exact Prod.ext h1 h2
    exact hbij
  have hlift_sum (t : SU3Transfer.Time N) : ∑ b : BoxEdge (rectDims L N), liftW t b = ∑ e, vs e := by
    let eEdge (e : SU3Transfer.Space L × Fin 3) : BoxEdge (rectDims L N) :=
      (rectSiteOf e.1 t, e.2.castSucc)
    have hfilt : (∑ b : BoxEdge (rectDims L N), liftW t b) =
        ∑ b ∈ Finset.univ.image eEdge, liftW t b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      rcases b with ⟨s, μ⟩
      fin_cases μ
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
    rcases b with ⟨s, μ⟩
    fin_cases μ <;> simp [liftW] <;> split <;> first | exact hvs0 _ | exact le_rfl
  have hlift_B (t : SU3Transfer.Time N) (b : BoxEdge (rectDims L N)) : liftW t b ≤ B := by
    rcases b with ⟨s, μ⟩
    fin_cases μ <;> simp [liftW] <;> (try split) <;> first | exact hvsB _ | exact hB
  have hlift_time (t : SU3Transfer.Time N) (b : BoxEdge (rectDims L N)) (hb : liftW t b ≠ 0) :
      b.1 (Fin.last 3) = (t.val : ZMod N.val) := by
    rcases b with ⟨s, μ⟩
    have ht : rectTimeOf s = t := by
      fin_cases μ <;> simp [liftW] at hb
      · exact hb.1
      · exact hb.1
      · exact hb.1
    rw [← ht]
    exact (ZMod.natCast_zmod_val (s (Fin.last 3))).symm
  let td : SU3Transfer.Time N := Fin.ofNat N.val d
  have htd_val : td.val = d := Nat.mod_eq_of_lt (show d < r + d + 1 by omega)
  have hsep : BoxSupportsSeparated (liftW 0) (liftW td) d := by
    apply boxSupportsSeparated_of_axis hdims (Fin.last 3)
    intro e b he hb
    rw [boxAxisDistance, hlift_time 0 e he, hlift_time td b hb, htd_val]
    have hhalf : d ≤ N.val / 2 := by change d ≤ (r + d + 1) / 2; omega
    have hmin := ZMod.valMinAbs_natCast_of_le_half (n := N.val) (a := d) hhalf
    change d ≤ ((d : ZMod N.val) - ((0 : Fin N.val).val : ZMod N.val)).valMinAbs.natAbs
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, hmin]
    simp
  have hcont (t : SU3Transfer.Time N) :
      Continuous (fun W : BoxConfig (rectDims L N) => a (rectSlice t W)) :=
    a.continuous.comp (continuous_pi fun e => continuous_apply (rectSiteOf e.1 t, e.2.castSucc))
  rw [connectedSlice_eq_rectCovariance a β d r]
  have hcov := su3_box_spatial_clustering hdims hβ hrow hB
    (hlift_nn 0) (hlift_nn td) (hlift_B td)
    (hcont 0) (hcont td) (hlift_osc 0) (hlift_osc td) d hsep
  rwa [hlift_sum 0] at hcov

/-- **Theorem 1C-Edge (Unconditional Volume-Uniform Transfer-Matrix Spectral Edge for Spatial `SU(3)` Plaquette):**
For EVERY spatial size `L ≥ 2` and EVERY coupling `0 < β` with `su3Row β < 1`
(covering ALL `0 < β ≤ 33 / 200 = 0.165`), the exact positive transfer-matrix spectral energy
measure `ν` of the spatial `SU(3)` plaquette `plaquette01` assigns ZERO mass below the
volume-uniform positive spectral edge `-Real.log (su3Row β) > 0`. -/
theorem su3_plaquette_unconditional_spectral_edge {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hrow : su3Row β < 1) :
    let Ω := ground L β hβ
    let ν := latticeEnergyMeasure β (plaquetteVector Ω)
    0 < -Real.log (su3Row β) ∧ ν (Set.Iio (-Real.log (su3Row β))) = 0 := by
  intro Ω ν
  have hrow_pos : 0 < su3Row β := by unfold su3Row; positivity
  refine ⟨neg_pos.mpr (Real.log_neg hrow_pos hrow), ?_⟩
  -- Bound the oscillation of `observable L` (`plaquette01`) on `Slice L`
  let cardL : ℝ := Fintype.card (SU3Transfer.Space L)
  have hcard_pos : 0 < cardL := by unfold cardL; exact_mod_cast Fintype.card_pos
  -- Each spatial edge `(x, i)` enters at most 2 faces in the `0-1` plane, each with oscillation `≤ 2 / cardL`!
  -- Even simpler: every spatial edge has weight `8 / cardL`? Wait: `4 / cardL` suffices; total sum = `4 * 3 = 12`!
  -- Actually, even simpler: uniform slice bound `vs e := 2`? No, we need `∑ vs` finite (for fixed `L`, ANY finite `C(L)` works in `spectral_measure_edge_of_decay`, AND `4 / cardL` gives `C = 8 / (1 - su3Row β)` uniformly in `L`!).
  -- Let's use the exact `L`-uniform weight `vs e := 4 / cardL` (each `0-1` face changes by `≤ 2` if any of its 4 edges changes)!
  let vs : SU3Transfer.Space L × Fin 3 → ℝ := fun e => if e.2 = 0 ∨ e.2 = 1 then 4 / cardL else 0
  have hvs0 (e : SU3Transfer.Space L × Fin 3) : 0 ≤ vs e := by
    dsimp [vs]; split <;> positivity
  have hvsB (e : SU3Transfer.Space L × Fin 3) : vs e ≤ 4 / cardL := by
    dsimp [vs]; split <;> first | exact le_rfl | positivity
  have hosc (U W : SU3Transfer.Slice L) :
      |observable L U - observable L W| ≤ ∑ e, vs e * linkDist (U e) (W e) := by
    change |(∑ x : SU3Transfer.Space L, face U x 0 1) / cardL -
      (∑ x : SU3Transfer.Space L, face W x 0 1) / cardL| ≤ _
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard_pos]
    have hface_abs (S : SU3Transfer.Slice L) (x : SU3Transfer.Space L) : |face S x 0 1| ≤ 1 :=
      normalizedTrace_abs_le_one _
    have hface_osc (x : SU3Transfer.Space L) :
        |face U x 0 1 - face W x 0 1| ≤
          2 * linkDist (U (x, 0)) (W (x, 0)) + 2 * linkDist (U (SU3Transfer.shift x 0, 1)) (W (SU3Transfer.shift x 0, 1)) +
          2 * linkDist (U (SU3Transfer.shift x 1, 0)) (W (SU3Transfer.shift x 1, 0)) +
          2 * linkDist (U (x, 1)) (W (x, 1)) := by
      have hnn (e : SU3Transfer.Space L × Fin 3) : 0 ≤ linkDist (U e) (W e) := by
        unfold linkDist; split <;> norm_num
      have h2b : |face U x 0 1 - face W x 0 1| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hface_abs U x, hface_abs W x])
      by_cases h1 : U (x, 0) = W (x, 0)
      · by_cases h2 : U (SU3Transfer.shift x 0, 1) = W (SU3Transfer.shift x 0, 1)
        · by_cases h3 : U (SU3Transfer.shift x 1, 0) = W (SU3Transfer.shift x 1, 0)
          · by_cases h4 : U (x, 1) = W (x, 1)
            · unfold face; simp [h1, h2, h3, h4, linkDist]
            · have hd : linkDist (U (x, 1)) (W (x, 1)) = 1 := if_neg h4
              linarith [hnn (x, 0), hnn (SU3Transfer.shift x 0, 1), hnn (SU3Transfer.shift x 1, 0)]
          · have hd : linkDist (U (SU3Transfer.shift x 1, 0)) (W (SU3Transfer.shift x 1, 0)) = 1 := if_neg h3
            linarith [hnn (x, 0), hnn (SU3Transfer.shift x 0, 1), hnn (x, 1)]
        · have hd : linkDist (U (SU3Transfer.shift x 0, 1)) (W (SU3Transfer.shift x 0, 1)) = 1 := if_neg h2
          linarith [hnn (x, 0), hnn (SU3Transfer.shift x 1, 0), hnn (x, 1)]
      · have hd : linkDist (U (x, 0)) (W (x, 0)) = 1 := if_neg h1
        linarith [hnn (SU3Transfer.shift x 0, 1), hnn (SU3Transfer.shift x 1, 0), hnn (x, 1)]
    calc
      |∑ x : SU3Transfer.Space L, (face U x 0 1 - face W x 0 1)| / cardL
          ≤ (∑ x : SU3Transfer.Space L, |face U x 0 1 - face W x 0 1|) / cardL :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) hcard_pos.le
      _ ≤ (∑ x : SU3Transfer.Space L,
            (2 * linkDist (U (x, 0)) (W (x, 0)) +
             2 * linkDist (U (SU3Transfer.shift x 0, 1)) (W (SU3Transfer.shift x 0, 1)) +
             2 * linkDist (U (SU3Transfer.shift x 1, 0)) (W (SU3Transfer.shift x 1, 0)) +
             2 * linkDist (U (x, 1)) (W (x, 1)))) / cardL :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hface_osc x) hcard_pos.le
      _ = ∑ e, vs e * linkDist (U e) (W e) := by
            have hs0 : (∑ x : SU3Transfer.Space L, 2 * linkDist (U (SU3Transfer.shift x 1, 0)) (W (SU3Transfer.shift x 1, 0))) =
                ∑ x : SU3Transfer.Space L, 2 * linkDist (U (x, 0)) (W (x, 0)) :=
              Fintype.sum_equiv (Equiv.addRight (Pi.single (1 : Fin 3) 1)) _ _ (fun _ => rfl)
            have hs1 : (∑ x : SU3Transfer.Space L, 2 * linkDist (U (SU3Transfer.shift x 0, 1)) (W (SU3Transfer.shift x 0, 1))) =
                ∑ x : SU3Transfer.Space L, 2 * linkDist (U (x, 1)) (W (x, 1)) :=
              Fintype.sum_equiv (Equiv.addRight (Pi.single (0 : Fin 3) 1)) _ _ (fun _ => rfl)
            simp only [Finset.sum_add_distrib, hs0, hs1]
            rw [Fintype.sum_prod_type]
            simp only [Fin.sum_univ_three, vs, Fin.reduceEq, or_self, ↓reduceIte, or_true, true_or,
              zero_mul, add_zero, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
              ← add_div, ← Finset.mul_sum]
            ring
  apply spectral_measure_edge_of_decay (observable L) observable_physical β hβ hrow_pos hrow
    (C := (∑ e, vs e) * (4 / cardL) / (1 - su3Row β))
  intro d
  have hlim := centeredSliceVector_tendsto (observable L) β hβ Ω d
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_ge_atTop (max 1 d)] with r hr
  have hbound := su3_rect_slice_clustering hL hβ.le hrow (by positivity)
    (observable L) vs hvs0 hvsB hosc d r (le_trans (le_max_left 1 d) hr) (le_trans (le_max_right 1 d) hr)
  exact (le_abs_self _).trans hbound

/-! ## 8. Broken-Model Negative Controls -/

/-- Negative control 1: Beyond the strong-coupling window (`β = 1/5 = 0.2`), the Dobrushin row
sum `su3Row β` strictly EXCEEDS `1` (proving the window hypothesis `su3Row β < 1` is non-vacuous). -/
theorem neg_ctrl_su3Row_ge_one_at_02 : (1 : ℝ) < su3Row (1 / 5) := by
  unfold su3Row
  have hexp : (8 / 5 : ℝ) ≤ Real.exp (3 * (1 / 5 : ℝ)) := by
    have h := Real.add_one_le_exp (3 * (1 / 5 : ℝ))
    linarith
  have h1 : (3 * Real.sqrt 6 / 2) * (1 / 5 : ℝ) * (8 / 5 : ℝ) ≤
      (3 * Real.sqrt 6 / 2) * (1 / 5 : ℝ) * Real.exp (3 * (1 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have h2 : (1 : ℝ) < (3 * Real.sqrt 6 / 2) * (1 / 5 : ℝ) * (8 / 5 : ℝ) := by
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    nlinarith
  exact lt_of_lt_of_le h2 h1

/-- Negative control 2: On the degenerate 1-site torus (`dims = 1`), the plaquette corners
are NOT distinct (`boxCorners p` has repeated edges, so single-link linearization fails). -/
theorem neg_ctrl_degenerate_period_one_repeated_corners :
    let p : BoxFace (fun _ => 1) := (0, ⟨(0, 1), by decide⟩)
    (boxCorners p).1 = (boxCorners p).2.2.1 := by
  apply Prod.ext
  · funext μ
    exact Subsingleton.elim (α := ZMod 1) _ _
  · rfl

#print axioms su3Row_at_0165_lt_one
#print axioms su3Row_lt_one_of_le_0165
#print axioms su3_heatBath_single_flip_diff
#print axioms su3_box_spatial_clustering
#print axioms su3_public_wilson_plaquette_clustering
#print axioms rect_boxWilsonLaw_integral_eq_moment
#print axioms su3_rect_slice_clustering
#print axioms su3_plaquette_unconditional_spectral_edge
#print axioms neg_ctrl_su3Row_ge_one_at_02
#print axioms neg_ctrl_degenerate_period_one_repeated_corners

end
end YangMills.SU3Clustering
