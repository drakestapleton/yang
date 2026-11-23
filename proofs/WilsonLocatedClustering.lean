-- SPDX-License-Identifier: Apache-2.0
import WilsonLoopDensity
import WilsonBlocking

/-! Finite-volume connected correlations of products of the same located loop
traces as in the density theorem, on isotropic periodic SU(2) lattices inside
the established strong-coupling comparison window. -/
namespace YangMills.PlaquetteTransfer
open FundamentalSU2 PeriodicWilson WilsonPolymer Real
noncomputable section
variable {L : ℕ+}
private abbrev Config (L : ℕ+) := Configuration gaugeGroup L

private def sliceEdge (s : ZMod L.val) (x : Space L) (i : Fin 3) : Edge L :=
  (Fin.snoc x s, i.castSucc)

private def atSlice (s : ZMod L.val) (U : Config L) : Slice L :=
  fun e => U (sliceEdge s e.1 e.2)

private theorem timeSlice_shift (s : ZMod L.val) (x : Space L) (i : Fin 3) :
    (Fin.snoc (shift x i) s : Site L) = Fin.snoc x s + Pi.single i.castSucc 1 := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (Fin.snoc (shift x i) s : Site L) (Fin.last 3) =
      (Fin.snoc x s : Site L) (Fin.last 3) + (Pi.single i.castSucc 1 : Site L) (Fin.last 3)
    rw [Fin.snoc_last (α := fun _ : Fin 4 => ZMod L.val),
      Fin.snoc_last (α := fun _ : Fin 4 => ZMod L.val),Pi.single_eq_of_ne (Ne.symm i.castSucc_ne_last),add_zero]
  · by_cases h : k=i
    · subst k; simp [shift,Fin.snoc_castSucc]
    · have hh := Fin.castSucc_injective 3 |>.ne h
      simp [shift,Fin.snoc_castSucc,h,hh]

private theorem atSlice_gauge (s : ZMod L.val) (h : Site L → G) (U : Config L) :
    atSlice s (gaugeAct h U) = changeGauge (fun x => h (Fin.snoc x s)) (atSlice s U) := by
  funext e
  obtain ⟨x,i⟩ := e
  simp only [atSlice,gaugeAct,changeGauge,sliceEdge,timeSlice_shift]

/-- Each traversal contributes once, including a repeated or reversed edge. -/
private def pathLinks (s : ZMod L.val) {x y} (p : SlicePath L x y) : List (Edge L) :=
  match p with
  | .stay _ => []
  | .edge z i => [sliceEdge s z i]
  | .rev p => pathLinks s p
  | .join p q => pathLinks s p ++ pathLinks s q

/-- Length counts all link traversals, independent of orientation or time slice. -/
def SlicePath.traversals {x y} (p : SlicePath L x y) : ℕ :=
  match p with
  | .stay _ => 0
  | .edge _ _ => 1
  | .rev p => p.traversals
  | .join p q => p.traversals + q.traversals

def loopWordLength (ps : List (LocatedLoop L)) : ℕ := (ps.map (fun p => p.2.traversals)).sum

private theorem path_length (s : ZMod L.val) {x y} (p : SlicePath L x y) :
    (pathLinks s p).length = p.traversals := by
  induction p <;> simp_all [pathLinks,SlicePath.traversals]

private def weight : List (Edge L) → Edge L → ℝ
  | [], _ => 0
  | a :: as, e => (if a = e then 1 else 0) + weight as e

private theorem weight_append (as bs : List (Edge L)) (e : Edge L) :
    weight (as++bs) e = weight as e + weight bs e := by
  induction as with
  | nil => simp [weight]
  | cons a as ih => simp [weight, ih, add_assoc]

private theorem weight_sum (as : List (Edge L)) : ∑ e, weight as e = as.length := by
  induction as with
  | nil => simp [weight]
  | cons a as ih => simp [weight,Finset.sum_add_distrib,ih,add_comm]

private theorem weight_bounds (as : List (Edge L)) (e : Edge L) :
    0 ≤ weight as e ∧ weight as e ≤ as.length := by
  induction as with
  | nil => simp [weight]
  | cons a as ih =>
    by_cases h : a=e <;> simp [weight,h] <;> constructor <;> linarith [ih.1,ih.2]

private theorem weight_member (as : List (Edge L)) (e : Edge L) (h : weight as e ≠ 0) :
    e ∈ as := by
  induction as with
  | nil => exact (h rfl).elim
  | cons a as ih =>
    by_cases ha : a=e
    · exact List.mem_cons.mpr (.inl ha.symm)
    · exact List.mem_cons_of_mem _ (ih (by simpa [weight,ha] using h))

private theorem located_path_support (s : ZMod L.val) {x y} (p : SlicePath L x y) (e : Edge L)
    (he : e ∈ pathLinks s p) : e.1 (Fin.last 3) = s ∧ Fin.last 3 ≠ e.2 := by
  induction p with
  | stay => simp [pathLinks] at he
  | edge z i =>
    have h : e = sliceEdge s z i := by simpa [pathLinks] using he
    subst e
    exact ⟨Fin.snoc_last (α := fun _ : Fin 4 => ZMod L.val) s z,Ne.symm i.castSucc_ne_last⟩
  | rev _ ih => exact ih he
  | join _ _ ih jh => exact (List.mem_append.mp he).elim ih jh

private theorem hol_distance (s : ZMod L.val) (U W : Config L) {x y} (p : SlicePath L x y) :
    linkGeodesic (p.hol (atSlice s U)) (p.hol (atSlice s W)) ≤
      ∑ e, weight (pathLinks s p) e * linkGeodesic (U e) (W e) := by
  induction p with
  | stay =>
    simp only [SlicePath.hol,pathLinks,weight,zero_mul,Finset.sum_const_zero]
    rw [linkGeodesic_eq_angle, InnerProductGeometry.angle_self]
    exact norm_ne_zero_iff.mp (by rw [coordinates_norm]; norm_num)
  | edge z i => simp [SlicePath.hol,pathLinks,weight,atSlice,ite_mul]
  | rev _ ih => simpa only [SlicePath.hol,pole_inverse_distance,pathLinks] using ih
  | join p q ih jh =>
    simp only [SlicePath.hol,pathLinks,weight_append,add_mul,Finset.sum_add_distrib]
    exact (linkGeodesic_product_le ..).trans (add_le_add ih jh)

private theorem trace_cos (u : G) : normalizedTrace u = cos (polarAngle u) := by
  rw [normalizedTrace_scalar,cos_polarAngle]
  rfl

private theorem trace_distance (u v : G) :
    |normalizedTrace u - normalizedTrace v| ≤ linkGeodesic u v := by
  rw [trace_cos,trace_cos]
  apply (abs_cos_sub_cos_le ..).trans
  have angle (p : G) : polarAngle p = linkGeodesic p 1 := by simp [linkGeodesic]
  rw [angle,angle,abs_le]
  have symm : linkGeodesic v u = linkGeodesic u v := by
    simp only [linkGeodesic_eq_angle]; exact InnerProductGeometry.angle_comm ..
  have h := geo_triangle v u 1
  rw [symm] at h
  constructor <;> linarith [geo_triangle u v 1]

/-- The listed Wilson factors are evaluated on a single, specified time slice. -/
def locatedProduct (s : ZMod L.val) : List (LocatedLoop L) → Config L → ℝ
  | [], _ => 1
  | p::ps, U => loopObservable p (atSlice s U) * locatedProduct s ps U

theorem locatedProduct_gauge (s : ZMod L.val) (ps : List (LocatedLoop L)) (h : Site L → G) (U : Config L) :
    locatedProduct s ps (gaugeAct h U) = locatedProduct s ps U := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [locatedProduct,locatedProduct,ih,atSlice_gauge,loop_physical p]

theorem blocked_locatedProduct_gauge (b : ℕ+) (hL : 1 < L.val) (s : ZMod L.val)
    (ps : List (LocatedLoop L)) (h : Site (b*L) → G) (U : Config (b*L)) :
    locatedProduct s ps (blockLinks b (gaugeAct h U)) = locatedProduct s ps (blockLinks b U) := by
  rw [blockLinks_gauge b hL,locatedProduct_gauge]

/-- An explicit word in the monoid used in the finite-volume density theorem. -/
def sliceLoopProduct (ps : List (LocatedLoop L)) : V (Slice L) := (ps.map loopObservable).prod

theorem loopProducts_iff_list (a : V (Slice L)) :
    a ∈ loopProducts L ↔ ∃ ps : List (LocatedLoop L), sliceLoopProduct ps = a := by
  constructor
  · intro ha
    induction ha using Submonoid.closure_induction with
    | mem f hf => obtain ⟨p,rfl⟩ := hf; exact ⟨[p],by simp [sliceLoopProduct]⟩
    | one => exact ⟨[],rfl⟩
    | mul f g _ _ hf hg =>
      obtain ⟨ps,rfl⟩ := hf
      obtain ⟨qs,rfl⟩ := hg
      exact ⟨ps++qs, by simp [sliceLoopProduct]⟩
  · rintro ⟨ps,rfl⟩
    induction ps with
    | nil => exact (loopProducts L).one_mem
    | cons p ps ih =>
      exact (loopProducts L).mul_mem (Submonoid.subset_closure ⟨p,rfl⟩) ih

theorem locatedProduct_eq (s : ZMod L.val) (ps : List (LocatedLoop L)) (U : Config L) :
    locatedProduct s ps U = sliceLoopProduct ps (atSlice s U) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (loopObservable p (atSlice s U) * ·) ih

private def productLinks (s : ZMod L.val) (ps : List (LocatedLoop L)) :=
  ps.flatMap (fun p => pathLinks s p.2)

private theorem links_length (s : ZMod L.val) (ps : List (LocatedLoop L)) :
    (productLinks s ps).length = loopWordLength ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simpa only [productLinks,List.flatMap_cons,List.length_append,path_length,loopWordLength,
      List.map_cons,List.sum_cons] using congrArg (p.2.traversals + ·) ih

private theorem product_abs (s : ZMod L.val) (ps : List (LocatedLoop L)) (U : Config L) :
    |locatedProduct s ps U| ≤ 1 := by
  induction ps with
  | nil => simp [locatedProduct]
  | cons p ps ih =>
    rw [locatedProduct,abs_mul]
    have h : |loopObservable p (atSlice s U)| ≤ 1 := by
      change |normalizedTrace _| ≤ 1
      rw [trace_cos]; exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    exact (mul_le_mul h ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem product_variation (s : ZMod L.val) (ps : List (LocatedLoop L)) :
    LinkVariation (weight (productLinks s ps)) (locatedProduct s ps) := by
  induction ps with
  | nil => intro U W; simp [locatedProduct,productLinks,weight]
  | cons p ps ih =>
    intro U W
    let f := fun Z : Config L => loopObservable p (atSlice s Z)
    have h (Z) : |f Z| ≤ 1 := by
      change |normalizedTrace _| ≤ 1
      rw [trace_cos]; exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    have hd := (trace_distance (p.2.hol (atSlice s U)) (p.2.hol (atSlice s W))).trans
      (hol_distance s U W p.2)
    change |f U * locatedProduct s ps U - f W * locatedProduct s ps W| ≤ _
    calc
      _ = |(f U-f W)*locatedProduct s ps U + f W*(locatedProduct s ps U-locatedProduct s ps W)| := by congr 1; ring
      _ ≤ _ := abs_add_le ..
      _ ≤ |f U-f W| + |locatedProduct s ps U-locatedProduct s ps W| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (product_abs s ps U))
          (mul_le_of_le_one_left (abs_nonneg _) (h W))
      _ ≤ _ := by
        simp only [productLinks,List.flatMap_cons,weight_append,add_mul,Finset.sum_add_distrib]
        exact add_le_add hd (ih U W)

private theorem fine_support (b : ℕ+) (s : ZMod L.val) (ps : List (LocatedLoop L)) (j : Edge (b*L))
    (hj : blockProfile b (weight (productLinks s ps)) j ≠ 0) :
    j.1 (Fin.last 3) = blockCoordinate b L s := by
  apply blockProfile_slice b (Fin.last 3) s _ j hj
  intro e he
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp (weight_member _ _ he)
  exact located_path_support s p.2 e hp

/-- Exponential decay for every product of spatial Wilson loops after straight
blocking. The prefactor counts traversals in the two words, and the exponential
rate and constants are independent of the side of the lattice. -/
theorem blocked_located_loop_clustering (b : ℕ+) (hL : 1 < L.val) {β : ℝ}
    (hβ : 0 ≤ β) (hwin : β < sqrt 3/18) (s t : ZMod L.val)
    (ps qs : List (LocatedLoop L)) :
    |blockedCovariance b β (locatedProduct s ps) (locatedProduct t qs)| ≤
      (π^2 * (b.val * (loopWordLength ps : ℝ)) * loopWordLength qs /
        (1-straightRow β)) * (straightRow β ^ b.val)^((t-s).valMinAbs.natAbs) := by
  let v := weight (productLinks s ps)
  let w := weight (productLinks t qs)
  let m : ℝ := (productLinks t qs).length
  have hfine : 1 < (b*L).val := hL.trans_le (Nat.le_mul_of_pos_left L.val b.prop)
  have sep : SupportsSeparated (blockProfile b v) (blockProfile b w) (b.val*(t-s).valMinAbs.natAbs) := by
    apply supportsSeparated_of_axis hfine (Fin.last 3)
    intro e a he ha
    rw [periodicAxisDistance,fine_support b s ps e he,fine_support b t qs a ha,blockCoordinate_distance]
  have positive (z : ZMod L.val) (ls : List (LocatedLoop L)) e :=
    (weight_bounds (productLinks z ls) e).1
  have bound (z : ZMod L.val) (ls : List (LocatedLoop L)) j :=
    blockProfile_bounds b (Nat.cast_nonneg (productLinks z ls).length) (weight_bounds (productLinks z ls)) j
  rw [blockedCovariance_eq b β (product_variation s ps).continuous (product_variation t qs).continuous]
  have H := wilson_spatial_clustering hfine hβ hwin (B:=m) (Nat.cast_nonneg _)
    (fun j => (bound s ps j).1) (fun j => (bound t qs j).1) (fun j => (bound t qs j).2)
    ((product_variation s ps).blockLinks b (positive s ps))
    ((product_variation t qs).blockLinks b (positive t qs)) _ sep
  simpa only [blockProfile_sum,weight_sum,pow_mul,m,links_length] using H

/-- The proven strong-coupling window supplies one positive rate in physical
units for the whole family of shapes, blocking factors and fine spacings
a ≤ amax. This statement explicitly bounds the bare coupling from above. -/
theorem located_strong_coupling_physical_rate (b : ℕ+) (β βmax a amax : ℝ)
    (hβ : 0 < β) (hβmax : β ≤ βmax) (hwindow : βmax < sqrt 3 / 18)
    (ha : 0 < a) (hamax : a ≤ amax) :
    0 < -log (straightRow βmax)/amax ∧
      -log (straightRow βmax)/amax ≤ -log ((straightRow β)^b.val)/(b.val*a) := by
  have pos : 0 < straightRow β := div_pos (mul_pos (by norm_num) hβ) (sqrt_pos.mpr (by norm_num))
  have le : straightRow β ≤ straightRow βmax :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβmax (by norm_num)) (sqrt_nonneg _)
  have numerator := neg_pos.mpr (log_neg (pos.trans_le le) (straightRow_subunit.mpr hwindow))
  rw [block_physical_rate b _ _ ha]
  exact ⟨div_pos numerator (ha.trans_le hamax),
    (div_le_div_of_nonneg_left numerator.le ha hamax).trans
      (div_le_div_of_nonneg_right (neg_le_neg (log_le_log pos le)) ha.le)⟩

#print axioms located_strong_coupling_physical_rate
#print axioms blocked_locatedProduct_gauge
#print axioms loopProducts_iff_list
#print axioms blocked_located_loop_clustering
end
end YangMills.PlaquetteTransfer
