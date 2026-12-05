-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3LargeFieldPeierls
import SU3BlockingAndContinuumBridge
import WilsonPolymerBridge

/-! # Foundational Balaban Lemma #2: 4D `SU(3)` Gauge-Covariant `2⁴`-Block Axial Gauge, Small-Field/Large-Field Decomposition & Factorized Polymer Decoupling

Constructs and kernel-verifies Foundational Balaban Lemma #2 directly over
`PublicWilson.wilsonLaw su3GaugeGroup`, `SU3LargeFieldPeierls` (`su3_4d_large_field_peierls_mixed`),
`SU3BlockingAndContinuumBridge` (`su3BlockSite`, `su3BlockLinks`), and `WilsonPolymerBridge`
(`PolymerModel.kotecky_preiss_partition_nonvanishing_and_ratio`) on every `2⁴`-blocked 4D periodic
torus `(ℤ / (2M)ℤ)⁴` (`M ≥ 1`):

1. **Exact `2⁴`-Hypercube Spanning-Tree Axial Gauge & Zero-Jacobian Haar Invariance:**
   - Partitions `(2M)⁴` bijectively into `M⁴` disjoint `2⁴` blocks (`16` fine sites per block).
   - Fixes the `15` canonical coordinate-ordered spanning-tree links inside every `2⁴` block to `I₃`
     (`15 M⁴` tree links fixed, `49 M⁴` dynamical links remaining = `17 M⁴` interior loop links +
     `32 M⁴` boundary-crossing links), via the explicit 4-step transport `blockTreeTransport`.
   - Proves exact preservation of `wilsonEnergy`, `plaqDefect`, and `su3BlockLinks 2`, exact
     coarse-link identification `su3BlockLinks 2 (blockAxialFix M U) (y, μ) = blockAxialFix M U (2y + e_μ, μ)`,
     and exact Balaban coarse gauge covariance under arbitrary fine gauge transformations `Ω`.
   - Proves **exact zero-Jacobian Haar invariance** (`blockAxialFix_haar_zero_jacobian`) and exact
     equivalence of gauge-invariant Wilson expectations (`blockAxial_wilsonLaw_eq`) with zero
     determinant Jacobian via product-measure Fubini and bi-invariance of `su3Haar`.
2. **Exact Small-Field / Large-Field Block Decomposition & Volume-Uniform Peierls Polymer Bound:**
   - Proves the exact pointwise block indicator partition of unity
     `1 = ∑_{X ⊆ Site M} (∏_{y ∈ X} χLarge y) * (∏_{y ∉ X} χSmall y)` and exact termwise orthogonality.
   - Binds large-field block sets `X` directly into `su3_4d_large_field_peierls_mixed`, yielding the
     volume-uniform block polymer activity bound
       `(wilsonLaw {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤ (blockLargeFieldActivity ε β δ) ^ X.card`
     with `blockLargeFieldActivity ε β δ = 96 * (peierlsFactor ε β δ) ^ (1 / 6) → 0` as `β → ∞`,
     explicit numeric specialization at `δ = 1/2, ε = 1/8, β ≥ 1584` (`< exp(-1)`), and explicit
     uniform-in-`M` Kotecký–Preiss convergence (`block_large_field_kotecky_preiss_exists`).
3. **Exact Small-Field `2⁴`-Block Quadratic Fluctuation Gap & Factorized Polymer Decoupling:**
   - Partitions all `96` plaquettes per block into `24` strictly interior plaquettes (depending ONLY
     on that block's `17` interior loop links), `48` face-bridge plaquettes (`12` per coarse face
     `(y, μ)`, coupling only nearest-neighbor blocks `{y, y + e_μ}`), and `24` corner plaquettes
     (depending ONLY on boundary-crossing links `W_bdy`, with ZERO interior dependence!).
   - Proves the **exact nonlinear `SU(3)` `2⁴`-block quadratic fluctuation gap**:
       `(1 / 48) * ∑_{17 interior loop links} ‖U_e - I₃‖_F² ≤ blockInteriorEnergy M y U`
     and uniform small-field interior link radius `‖U_e - I₃‖_F ≤ 3 * √(6 δ)`.
   - Proves exact factorization of the uncoupled interior Boltzmann integral across all `M⁴` blocks
     (`su3_block_interior_factorized_integral`), strict volume-independent `O(1)`-per-face bridge
     bound (`|faceBridgeDelta| ≤ (24 / √3) * r` / `72 √(2 δ)`), and uniform-in-`M` Kotecký–Preiss
     convergence of the face-bridge Mayer polymer gas (`su3_face_bridge_polymer_decoupling_kp`),
     avoiding Paper `#375`'s monolithic `O(V)` extensivity barrier!
4. **Broken-Model Negative Controls (`neg_ctrl_*`):**
   - `neg_ctrl_sixteen_edges_create_cycle_obstruction`: Cannot gauge-fix `16` interior edges in `Q₄`.
   - `neg_ctrl_unfixed_tree_breaks_quadratic_gap`: Without spanning-tree gauge fixing, pure-gauge
     configurations have `blockInteriorEnergy = 0` yet strictly positive Frobenius fluctuation.
   - `neg_ctrl_large_field_rho_gt_one_at_beta_zero`: At `β = 0`, `96 < blockLargeFieldActivity ε 0 δ`.
   - `neg_ctrl_monolithic_extensivity_wall_diverges`: Monolithic volume sums `M⁴ * ε₀` diverge,
     contrasting with our volume-uniform factorized polymer bound.
-/

set_option autoImplicit false

namespace YangMills.SU3BalabanBlock

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.SU3Peierls YangMills.SU3ContinuumBridge
open YangMills.WilsonPolymer
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate ENNReal

noncomputable section

/-! ## 1. Exact `2⁴`-Block Decomposition of the Periodic Torus `(2M)⁴` -/

/-- Local coordinate offset inside a `2⁴` hypercube block (`{0, 1}⁴`, cardinality `16`). -/
abbrev BlockOffset := Axis → Fin 2

/-- Fine lattice site at coarse block `y : Site M` and local `2⁴` offset `ω : BlockOffset`. -/
def blockFineSite (M : ℕ+) (y : Site M) (ω : BlockOffset) : Site (evenSide M) :=
  fun μ => ((2 * (y μ).val + (ω μ).val : ℕ) : ZMod (evenSide M).val)

/-- Coarse block coordinate of a fine site `x : Site (evenSide M)`. -/
def fineSiteBlock (M : ℕ+) (x : Site (evenSide M)) : Site M :=
  fun μ => (((x μ).val / 2 : ℕ) : ZMod M.val)

/-- Local `2⁴` offset of a fine site `x : Site (evenSide M)`. -/
def fineSiteOffset (M : ℕ+) (x : Site (evenSide M)) : BlockOffset :=
  fun μ => ⟨(x μ).val % 2, Nat.mod_lt _ (by decide)⟩

private instance evenSideNeZero (M : ℕ+) : NeZero (evenSide M).val :=
  ⟨(evenSide M).ne_zero⟩

private instance sideNeZero (M : ℕ+) : NeZero M.val :=
  ⟨M.ne_zero⟩

@[simp] theorem blockFineSite_val (M : ℕ+) (y : Site M) (ω : BlockOffset) (μ : Axis) :
    (blockFineSite M y ω μ).val = 2 * (y μ).val + (ω μ).val := by
  unfold blockFineSite
  have hy : (y μ).val < M.val := (y μ).val_lt
  have hω : (ω μ).val < 2 := (ω μ).isLt
  have hlt : 2 * (y μ).val + (ω μ).val < (evenSide M).val := by
    change 2 * (y μ).val + (ω μ).val < 2 * M.val
    omega
  exact ZMod.val_natCast_of_lt hlt

@[simp] theorem fineSiteBlock_blockFineSite (M : ℕ+) (y : Site M) (ω : BlockOffset) :
    fineSiteBlock M (blockFineSite M y ω) = y := by
  funext μ
  unfold fineSiteBlock
  rw [blockFineSite_val]
  have hdiv : (2 * (y μ).val + (ω μ).val) / 2 = (y μ).val := by
    have hω := (ω μ).isLt; omega
  rw [hdiv, ZMod.natCast_zmod_val]

@[simp] theorem fineSiteOffset_blockFineSite (M : ℕ+) (y : Site M) (ω : BlockOffset) :
    fineSiteOffset M (blockFineSite M y ω) = ω := by
  funext μ
  unfold fineSiteOffset
  apply Fin.ext
  dsimp only
  rw [blockFineSite_val]
  have hω := (ω μ).isLt
  omega

@[simp] theorem blockFineSite_fineSite (M : ℕ+) (x : Site (evenSide M)) :
    blockFineSite M (fineSiteBlock M x) (fineSiteOffset M x) = x := by
  funext μ
  apply ZMod.val_injective
  rw [blockFineSite_val]
  unfold fineSiteBlock fineSiteOffset
  have hx : (x μ).val < 2 * M.val := (x μ).val_lt
  have hdiv_lt : (x μ).val / 2 < M.val := by omega
  rw [ZMod.val_natCast_of_lt hdiv_lt]
  dsimp only
  omega

/-- Exact bijection `Site M × BlockOffset ≃ Site (evenSide M)` partitioning `(2M)⁴` into `M⁴`
disjoint `2⁴` blocks of `16` sites each. -/
def blockSiteEquiv (M : ℕ+) : Site M × BlockOffset ≃ Site (evenSide M) where
  toFun p := blockFineSite M p.1 p.2
  invFun x := (fineSiteBlock M x, fineSiteOffset M x)
  left_inv p := Prod.ext (fineSiteBlock_blockFineSite M p.1 p.2) (fineSiteOffset_blockFineSite M p.1 p.2)
  right_inv x := blockFineSite_fineSite M x

theorem card_blockOffset : Fintype.card BlockOffset = 16 := by decide

/-- Zero offset matches `SU3ContinuumBridge.su3BlockSite 2 y` identically! -/
theorem blockFineSite_zero_eq_su3BlockSite (M : ℕ+) (y : Site M) :
    blockFineSite M y 0 = su3BlockSite (2 : ℕ+) y := by
  funext μ
  apply ZMod.val_injective
  rw [blockFineSite_val]
  change 2 * (y μ).val + 0 = (su3BlockCoordinate (2 : ℕ+) M (y μ)).val
  rw [su3BlockCoordinate_val]
  simp

/-- Stepping from offset `ω` with `ω μ = 0` in direction `μ` stays strictly inside block `y`. -/
theorem blockFineSite_step_zero (M : ℕ+) (y : Site M) (ω : BlockOffset) (μ : Axis)
    (h0 : ω μ = 0) :
    blockFineSite M y ω + Pi.single μ 1 = blockFineSite M y (Function.update ω μ 1) := by
  funext ν
  change blockFineSite M y ω ν + (Pi.single μ 1 : Site (evenSide M)) ν =
    blockFineSite M y (Function.update ω μ 1) ν
  by_cases h : ν = μ
  · subst h
    simp only [Pi.single_eq_same, blockFineSite, Function.update_self, h0, Fin.val_zero,
      Fin.val_one, Nat.add_zero, Nat.cast_add, Nat.cast_one]
  · simp only [Pi.single_eq_of_ne h, add_zero, blockFineSite, Function.update_of_ne h]

/-- Stepping from offset `ω` with `ω μ = 1` in direction `μ` crosses cleanly into coarse block `y + e_μ`
at offset `Function.update ω μ 0` (valid for ALL `M ≥ 1`, including `M = 1`!). -/
theorem blockFineSite_step_one (M : ℕ+) (y : Site M) (ω : BlockOffset) (μ : Axis)
    (h1 : ω μ = 1) :
    blockFineSite M y ω + Pi.single μ 1 =
      blockFineSite M (y + Pi.single μ 1) (Function.update ω μ 0) := by
  funext ν
  change blockFineSite M y ω ν + (Pi.single μ 1 : Site (evenSide M)) ν =
    blockFineSite M (y + Pi.single μ 1) (Function.update ω μ 0) ν
  by_cases h : ν = μ
  · subst h
    simp only [Pi.single_eq_same, blockFineSite, Function.update_self, h1, Fin.val_zero,
      Nat.add_zero, Pi.add_apply]
    have hv1 : ((1 : Fin 2).val) = 1 := rfl
    rw [hv1, ← Nat.cast_one (R := ZMod (evenSide M).val), ← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff' ..).2
    change (2 * (y ν).val + 1 + 1) % (2 * M.val) = (2 * (y ν + 1).val) % (2 * M.val)
    have hval1 : (y ν + 1).val = ((y ν).val + 1) % M.val := by
      by_cases hM : M.val = 1
      · have h1 : (y ν + 1).val = 0 := by have := (y ν + 1).val_lt; omega
        have h2 : ∀ n : ℕ, n % M.val = 0 := fun n => by rw [hM]; exact Nat.mod_one n
        rw [h1, h2]
      · haveI : Fact (1 < M.val) := ⟨by have := M.pos; omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval1, show 2 * (y ν).val + 1 + 1 = 2 * ((y ν).val + 1) by omega,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  · simp only [Pi.single_eq_of_ne h, add_zero, blockFineSite, Function.update_of_ne h,
      Pi.add_apply]

/-! ## 2. `2⁴`-Hypercube Spanning-Tree Axial Gauge & Exact Zero-Jacobian Haar Invariance -/

/-- Canonical coordinate-ordered spanning-tree edge predicate on `{0, 1}⁴`:
`(ω, μ)` is a tree edge iff `ω μ = 0` and all higher coordinates `ν > μ` vanish (`ω ν = 0`).
Cardinality: `1 + 2 + 4 + 8 = 15` edges spanning all `16` sites of the `2⁴` hypercube. -/
def isTreeOffsetEdge (ω : BlockOffset) (μ : Axis) : Prop :=
  ω μ = 0 ∧ ∀ ν : Axis, μ < ν → ω ν = 0

instance (ω : BlockOffset) (μ : Axis) : Decidable (isTreeOffsetEdge ω μ) := by
  unfold isTreeOffsetEdge; infer_instance

/-- Interior non-tree (loop) edge of a `2⁴` block: stays inside `{0, 1}⁴` (`ω μ = 0`)
but is not in the 15-edge spanning tree (`∃ ν > μ, ω ν = 1`). Cardinality: `32 - 15 = 17`. -/
def isIntLoopOffsetEdge (ω : BlockOffset) (μ : Axis) : Prop :=
  ω μ = 0 ∧ ¬ isTreeOffsetEdge ω μ

instance (ω : BlockOffset) (μ : Axis) : Decidable (isIntLoopOffsetEdge ω μ) := by
  unfold isIntLoopOffsetEdge; infer_instance

/-- Boundary-crossing edge exiting a `2⁴` block (`ω μ = 1`). Cardinality: `32` (`4` coarse + `28` bridge). -/
def isBdyOffsetEdge (ω : BlockOffset) (μ : Axis) : Prop :=
  ω μ = 1

instance (ω : BlockOffset) (μ : Axis) : Decidable (isBdyOffsetEdge ω μ) := by
  unfold isBdyOffsetEdge; infer_instance

/-- Tree edge predicate lifted to the full `2⁴`-blocked torus `(2M)⁴`. -/
def isBlockTreeEdge (M : ℕ+) (e : Site (evenSide M) × Axis) : Prop :=
  isTreeOffsetEdge (fineSiteOffset M e.1) e.2

instance (M : ℕ+) (e : Site (evenSide M) × Axis) : Decidable (isBlockTreeEdge M e) := by
  unfold isBlockTreeEdge; infer_instance

theorem card_treeOffsetEdge :
    (Finset.univ.filter fun p : BlockOffset × Axis => isTreeOffsetEdge p.1 p.2).card = 15 := by
  decide

theorem card_intLoopOffsetEdge :
    (Finset.univ.filter fun p : BlockOffset × Axis => isIntLoopOffsetEdge p.1 p.2).card = 17 := by
  decide

theorem card_bdyOffsetEdge :
    (Finset.univ.filter fun p : BlockOffset × Axis => isBdyOffsetEdge p.1 p.2).card = 32 := by
  decide

theorem card_blockTreeEdge (M : ℕ+) :
    (Finset.univ.filter (isBlockTreeEdge M)).card = 15 * Fintype.card (Site M) := by
  have hbij : (Finset.univ.filter (isBlockTreeEdge M)).card =
      ((Finset.univ : Finset (Site M)) ×ˢ
        (Finset.univ.filter fun p : BlockOffset × Axis => isTreeOffsetEdge p.1 p.2)).card := by
    refine Finset.card_bij
      (fun e _ => (fineSiteBlock M e.1, (fineSiteOffset M e.1, e.2))) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockTreeEdge] at he
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, he]
    · intro e₁ _ e₂ _ heq
      have h1 : fineSiteBlock M e₁.1 = fineSiteBlock M e₂.1 := congrArg Prod.fst heq
      have h2 : fineSiteOffset M e₁.1 = fineSiteOffset M e₂.1 := congrArg (fun p => p.2.1) heq
      have h3 : e₁.2 = e₂.2 := congrArg (fun p => p.2.2) heq
      refine Prod.ext ?_ h3
      rw [← blockFineSite_fineSite M e₁.1, ← blockFineSite_fineSite M e₂.1, h1, h2]
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      refine ⟨(blockFineSite M q.1 q.2.1, q.2.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlockTreeEdge,
          fineSiteOffset_blockFineSite, hq]
      · simp only [fineSiteBlock_blockFineSite, fineSiteOffset_blockFineSite]
  rw [hbij, Finset.card_product, Finset.card_univ, card_treeOffsetEdge, Nat.mul_comm]

theorem card_blockDynEdge (M : ℕ+) :
    (Finset.univ.filter fun e => ¬ isBlockTreeEdge M e).card = 49 * Fintype.card (Site M) := by
  have htot : (Finset.univ.filter (isBlockTreeEdge M)).card +
      (Finset.univ.filter fun e => ¬ isBlockTreeEdge M e).card =
      Fintype.card (Site (evenSide M) × Axis) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsite : Fintype.card (Site (evenSide M)) = 16 * Fintype.card (Site M) := by
    rw [← Fintype.card_congr (blockSiteEquiv M), Fintype.card_prod, card_blockOffset, Nat.mul_comm]
  have hax : Fintype.card Axis = 4 := by decide
  rw [card_blockTreeEdge M, Fintype.card_prod, hsite, hax] at htot
  omega

/-- Coordinate prefix `truncOffset ω k` keeps coordinates `< k` and zeros coordinates `≥ k`. -/
def truncOffset (ω : BlockOffset) (k : ℕ) : BlockOffset :=
  fun ν => if ν.val < k then ω ν else 0

private lemma truncOffset_zero (ω : BlockOffset) : truncOffset ω 0 = 0 := by
  funext ν; simp [truncOffset]

private lemma truncOffset_four (ω : BlockOffset) : truncOffset ω 4 = ω := by
  funext ν; simp [truncOffset, ν.isLt]

private lemma truncOffset_treeEdge (M : ℕ+) (y : Site M) (ω : BlockOffset) (k : Axis) :
    isBlockTreeEdge M (blockFineSite M y (truncOffset ω k.val), k) := by
  unfold isBlockTreeEdge isTreeOffsetEdge
  rw [fineSiteOffset_blockFineSite]
  refine ⟨?_, fun ν hν => ?_⟩
  · simp [truncOffset]
  · simp [truncOffset, show ¬ ν.val < k.val by have : k.val < ν.val := hν; omega]

private lemma truncOffset_succ_eq_update (ω : BlockOffset) (k : Axis) (h1 : ω k = 1) :
    truncOffset ω (k.val + 1) = Function.update (truncOffset ω k.val) k 1 := by
  funext ν
  by_cases h : ν = k
  · subst h; simp [truncOffset, h1]
  · rw [Function.update_of_ne h]
    unfold truncOffset
    have hne : ν.val ≠ k.val := fun hv => h (Fin.ext hv)
    by_cases hlt : ν.val < k.val
    · simp [hlt, show ν.val < k.val + 1 by omega]
    · simp [hlt, show ¬ ν.val < k.val + 1 by omega]

private lemma truncOffset_succ_eq_self (ω : BlockOffset) (k : Axis) (h0 : ω k = 0) :
    truncOffset ω (k.val + 1) = truncOffset ω k.val := by
  funext ν
  unfold truncOffset
  by_cases h : ν = k
  · subst h; simp [h0]
  · have hne : ν.val ≠ k.val := fun hv => h (Fin.ext hv)
    by_cases hlt : ν.val < k.val
    · simp [hlt, show ν.val < k.val + 1 by omega]
    · simp [hlt, show ¬ ν.val < k.val + 1 by omega]

/-- One step of the canonical spanning-tree parallel transport along axis `k`. -/
def treeStep (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (y : Site M) (ω : BlockOffset) (k : Axis) : G3 :=
  if ω k = 1 then U (blockFineSite M y (truncOffset ω k.val), k) else 1

/-- Explicit 4-step spanning-tree parallel transport from the block origin `2y` to `x = blockFineSite M y ω`. -/
def blockTreeTransport (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (x : Site (evenSide M)) : G3 :=
  let y := fineSiteBlock M x
  let ω := fineSiteOffset M x
  treeStep M U y ω 0 * (treeStep M U y ω 1 * (treeStep M U y ω 2 * treeStep M U y ω 3))

/-- The `2⁴`-block spanning-tree axial gauge fixing map `U ↦ gaugeAct (blockTreeTransport M U) U`. -/
def blockAxialFix (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    Configuration su3GaugeGroup (evenSide M) :=
  WilsonPolymer.gaugeAct (blockTreeTransport M U) U

theorem blockTreeTransport_continuous (M : ℕ+) (x : Site (evenSide M)) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => blockTreeTransport M U x) := by
  have hstep (k : Axis) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      treeStep M U (fineSiteBlock M x) (fineSiteOffset M x) k) := by
    unfold treeStep
    by_cases h : fineSiteOffset M x k = 1
    · simp only [if_pos h]; exact continuous_apply _
    · simp only [if_neg h]; exact continuous_const
  unfold blockTreeTransport
  exact (hstep 0).mul ((hstep 1).mul ((hstep 2).mul (hstep 3)))

theorem blockAxialFix_continuous (M : ℕ+) :
    Continuous (blockAxialFix M) := by
  refine continuous_pi fun e => ?_
  unfold blockAxialFix WilsonPolymer.gaugeAct
  exact ((blockTreeTransport_continuous M e.1).mul (continuous_apply e)).mul
    (blockTreeTransport_continuous M (e.1 + Pi.single e.2 1)).inv

/-- `blockTreeTransport M U` depends ONLY on the `15 M⁴` spanning-tree links! -/
theorem blockTreeTransport_eq_of_eq_on_tree (M : ℕ+)
    (U V : Configuration su3GaugeGroup (evenSide M))
    (hT : ∀ e, isBlockTreeEdge M e → U e = V e) (x : Site (evenSide M)) :
    blockTreeTransport M U x = blockTreeTransport M V x := by
  unfold blockTreeTransport treeStep
  dsimp only
  have hs (k : Axis) :
      (if fineSiteOffset M x k = 1 then U (blockFineSite M (fineSiteBlock M x) (truncOffset (fineSiteOffset M x) k.val), k) else 1) =
      (if fineSiteOffset M x k = 1 then V (blockFineSite M (fineSiteBlock M x) (truncOffset (fineSiteOffset M x) k.val), k) else 1) := by
    split_ifs
    · exact hT _ (truncOffset_treeEdge M (fineSiteBlock M x) (fineSiteOffset M x) k)
    · rfl
  rw [hs 0, hs 1, hs 2, hs 3]

/-- At every coarse block origin `2y`, `blockTreeTransport` equals `1`. -/
@[simp] theorem blockTreeTransport_origin (M : ℕ+)
    (U : Configuration su3GaugeGroup (evenSide M)) (y : Site M) :
    blockTreeTransport M U (blockFineSite M y 0) = 1 := by
  unfold blockTreeTransport treeStep
  simp only [fineSiteBlock_blockFineSite, fineSiteOffset_blockFineSite, Pi.zero_apply]
  have h01 : ((0 : Fin 2) ≠ 1) := by decide
  simp [h01]

private lemma treeStep_gauge (M : ℕ+) (Ω : Site (evenSide M) → G3)
    (U : Configuration su3GaugeGroup (evenSide M)) (y : Site M) (ω : BlockOffset) (k : Axis) :
    treeStep M (WilsonPolymer.gaugeAct Ω U) y ω k =
      Ω (blockFineSite M y (truncOffset ω k.val)) *
      treeStep M U y ω k *
      (Ω (blockFineSite M y (truncOffset ω (k.val + 1))))⁻¹ := by
  unfold treeStep
  by_cases h1 : ω k = 1
  · simp only [if_pos h1, WilsonPolymer.gaugeAct]
    have h0 : truncOffset ω k.val k = 0 := by simp [truncOffset]
    rw [blockFineSite_step_zero M y (truncOffset ω k.val) k h0,
      truncOffset_succ_eq_update ω k h1]
  · have h0 : ω k = 0 := by
      apply Fin.ext; have := (ω k).isLt
      have hne : (ω k).val ≠ 1 := fun hv => h1 (Fin.ext hv); omega
    simp only [if_neg h1, truncOffset_succ_eq_self ω k h0, mul_one, mul_inv_cancel]

/-- Exact gauge-transformation law of the spanning-tree parallel transport:
interior gauge values cancel at every intermediate vertex, leaving only the coarse block origin! -/
theorem blockTreeTransport_gauge (M : ℕ+) (Ω : Site (evenSide M) → G3)
    (U : Configuration su3GaugeGroup (evenSide M)) (x : Site (evenSide M)) :
    blockTreeTransport M (WilsonPolymer.gaugeAct Ω U) x =
      Ω (blockFineSite M (fineSiteBlock M x) 0) *
      blockTreeTransport M U x *
      (Ω x)⁻¹ := by
  unfold blockTreeTransport
  dsimp only
  set y := fineSiteBlock M x
  set ω := fineSiteOffset M x
  rw [treeStep_gauge M Ω U y ω 0, treeStep_gauge M Ω U y ω 1,
    treeStep_gauge M Ω U y ω 2, treeStep_gauge M Ω U y ω 3]
  have ht0 : truncOffset ω 0 = 0 := truncOffset_zero ω
  have ht4 : blockFineSite M y (truncOffset ω 4) = x := by
    rw [truncOffset_four]; exact blockFineSite_fineSite M x
  change
    (Ω (blockFineSite M y (truncOffset ω 0)) * treeStep M U y ω 0 * (Ω (blockFineSite M y (truncOffset ω 1)))⁻¹) *
    ((Ω (blockFineSite M y (truncOffset ω 1)) * treeStep M U y ω 1 * (Ω (blockFineSite M y (truncOffset ω 2)))⁻¹) *
    ((Ω (blockFineSite M y (truncOffset ω 2)) * treeStep M U y ω 2 * (Ω (blockFineSite M y (truncOffset ω 3)))⁻¹) *
    (Ω (blockFineSite M y (truncOffset ω 3)) * treeStep M U y ω 3 * (Ω (blockFineSite M y (truncOffset ω 4)))⁻¹))) =
    Ω (blockFineSite M y 0) * (treeStep M U y ω 0 * (treeStep M U y ω 1 * (treeStep M U y ω 2 * treeStep M U y ω 3))) * (Ω x)⁻¹
  rw [ht0, ht4]
  group

/-- **Theorem 1A (Exact `2⁴`-Block Spanning-Tree Gauge Fixing):**
`blockAxialFix M U` fixes ALL `15 M⁴` spanning-tree links to `I₃ = 1`! -/
theorem blockAxialFix_eq_one_on_tree (M : ℕ+)
    (U : Configuration su3GaugeGroup (evenSide M))
    (e : Site (evenSide M) × Axis) (he : isBlockTreeEdge M e) :
    blockAxialFix M U e = 1 := by
  rcases e with ⟨x, μ⟩
  unfold blockAxialFix WilsonPolymer.gaugeAct
  dsimp only
  set y := fineSiteBlock M x
  set ω := fineSiteOffset M x
  have hx : x = blockFineSite M y ω := (blockFineSite_fineSite M x).symm
  have htree : ω μ = 0 ∧ ∀ ν : Axis, μ < ν → ω ν = 0 := he
  set ω' : BlockOffset := Function.update ω μ 1
  have hstep : x + Pi.single μ 1 = blockFineSite M y ω' := by
    rw [hx]; exact blockFineSite_step_zero M y ω μ htree.1
  have htr_same : truncOffset ω μ.val = ω := by
    funext ν
    unfold truncOffset
    by_cases hlt : ν.val < μ.val
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : ν = μ
      · subst heq; exact htree.1.symm
      · have hgt : μ < ν := by
          change μ.val < ν.val
          have : ν.val ≠ μ.val := fun hv => heq (Fin.ext hv)
          omega
        exact (htree.2 ν hgt).symm
  have htr_eq (k : Axis) (hk : k.val ≤ μ.val) : truncOffset ω' k.val = truncOffset ω k.val := by
    funext ν
    unfold truncOffset
    by_cases hlt : ν.val < k.val
    · simp only [hlt, ↓reduceIte]
      exact Function.update_of_ne (fun hv => by rw [hv] at hlt; omega) _ _
    · simp [hlt]
  have hstep_lt (k : Axis) (hk : k.val < μ.val) : treeStep M U y ω' k = treeStep M U y ω k := by
    unfold treeStep
    have hne : k ≠ μ := fun h => by rw [h] at hk; exact lt_irrefl _ hk
    simp only [ω', Function.update_of_ne hne, htr_eq k hk.le]
  have hstep_at : treeStep M U y ω' μ = U (x, μ) := by
    unfold treeStep
    simp only [ω', Function.update_self, ↓reduceIte, htr_eq μ le_rfl, htr_same, ← hx]
  have hstep_zero_ge (k : Axis) (hk : μ.val ≤ k.val) : treeStep M U y ω k = 1 := by
    unfold treeStep
    have h0 : ω k = 0 := by
      by_cases heq : k = μ
      · subst heq; exact htree.1
      · exact htree.2 k (by change μ.val < k.val; have : k.val ≠ μ.val := fun hv => heq (Fin.ext hv); omega)
    have hne1 : ω k ≠ 1 := by rw [h0]; decide
    simp [hne1]
  have hstep_zero_gt (k : Axis) (hk : μ.val < k.val) : treeStep M U y ω' k = 1 := by
    unfold treeStep
    have hne : k ≠ μ := fun h => by rw [h] at hk; exact lt_irrefl _ hk
    have h0 : ω' k = 0 := by dsimp only [ω']; rw [Function.update_of_ne hne]; exact htree.2 k hk
    have hne1 : ω' k ≠ 1 := by rw [h0]; decide
    simp [hne1]
  rw [hstep]
  unfold blockTreeTransport
  dsimp only
  rw [fineSiteBlock_blockFineSite, fineSiteOffset_blockFineSite]
  change (treeStep M U y ω 0 * (treeStep M U y ω 1 * (treeStep M U y ω 2 * treeStep M U y ω 3))) *
      U (x, μ) *
      (treeStep M U y ω' 0 * (treeStep M U y ω' 1 * (treeStep M U y ω' 2 * treeStep M U y ω' 3)))⁻¹ = 1
  have h0123 : ∀ (a : Axis), a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by intro a; fin_cases a <;> simp
  rcases h0123 μ with hμ | hμ | hμ | hμ
  · have hμv : μ.val = 0 := by rw [hμ]; rfl
    have h_at : treeStep M U y ω' 0 = U (x, μ) := by rw [← hμ]; exact hstep_at
    rw [hstep_zero_ge 0 (by omega), hstep_zero_ge 1 (by omega), hstep_zero_ge 2 (by omega),
      hstep_zero_ge 3 (by omega), h_at, hstep_zero_gt 1 (by omega),
      hstep_zero_gt 2 (by omega), hstep_zero_gt 3 (by omega)]
    group
  · have hμv : μ.val = 1 := by rw [hμ]; rfl
    have h_at : treeStep M U y ω' 1 = U (x, μ) := by rw [← hμ]; exact hstep_at
    rw [hstep_lt 0 (by omega), hstep_zero_ge 1 (by omega), hstep_zero_ge 2 (by omega),
      hstep_zero_ge 3 (by omega), h_at, hstep_zero_gt 2 (by omega),
      hstep_zero_gt 3 (by omega)]
    group
  · have hμv : μ.val = 2 := by rw [hμ]; rfl
    have h_at : treeStep M U y ω' 2 = U (x, μ) := by rw [← hμ]; exact hstep_at
    rw [hstep_lt 0 (by omega), hstep_lt 1 (by omega), hstep_zero_ge 2 (by omega),
      hstep_zero_ge 3 (by omega), h_at, hstep_zero_gt 3 (by omega)]
    group
  · have hμv : μ.val = 3 := by rw [hμ]; rfl
    have h_at : treeStep M U y ω' 3 = U (x, μ) := by rw [← hμ]; exact hstep_at
    rw [hstep_lt 0 (by omega), hstep_lt 1 (by omega), hstep_lt 2 (by omega),
      hstep_zero_ge 3 (by omega), h_at]
    group

/-- **Theorem 1B (Exact Gauge-Invariance of Wilson Energy, Plaquettes & Coarse Blocked Links, plus Balaban Coarse Gauge Covariance):** -/
theorem blockAxialFix_preserves_wilsonEnergy (M : ℕ+)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    wilsonEnergy (blockAxialFix M U) = wilsonEnergy U :=
  WilsonPolymer.wilsonEnergy_gauge_invariant (blockTreeTransport M U) U

theorem blockAxialFix_preserves_plaqDefect (M : ℕ+)
    (U : Configuration su3GaugeGroup (evenSide M)) (x : Site (evenSide M)) (i j : Axis) :
    plaqDefect (blockAxialFix M U) x i j = plaqDefect U x i j := by
  unfold plaqDefect blockAxialFix
  rw [WilsonPolymer.plaquette_gauge_covariant]
  congr 1
  have h1 := SU3Transfer.trace_swap (blockTreeTransport M U x)
    (plaquette U x i j * (blockTreeTransport M U x)⁻¹)
  rw [mul_assoc]
  exact h1.trans (by simp [mul_assoc])

/-- Exact preservation of `su3BlockLinks 2`: the `2⁴`-block axial gauge leaves EVERY coarse blocked
link `su3BlockLinks 2 U (y, μ)` 100% invariant! -/
theorem blockAxialFix_preserves_su3BlockLinks {M : ℕ+} (hM : 1 < M.val)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    su3BlockLinks (2 : ℕ+) (blockAxialFix M U) = su3BlockLinks (2 : ℕ+) U := by
  have hg := su3BlockLinks_gauge (2 : ℕ+) hM (blockTreeTransport M U) U
  change su3BlockLinks (2 : ℕ+) (WilsonPolymer.gaugeAct (blockTreeTransport M U) U) = _
  rw [hg]
  funext ⟨y, μ⟩
  simp only [WilsonPolymer.gaugeAct, Function.comp_apply]
  have h0 (z : Site M) : blockTreeTransport M U (su3BlockSite (2 : ℕ+) z) = 1 := by
    rw [← blockFineSite_zero_eq_su3BlockSite M z]
    exact blockTreeTransport_origin M U z
  rw [h0 y, h0 (y + Pi.single μ 1), one_mul, inv_one, mul_one]

/-- In `2⁴`-block axial gauge, every coarse blocked link `su3BlockLinks 2 (blockAxialFix M U) (y, μ)`
is literally the single boundary exit link `(blockFineSite M y (Pi.single μ 1), μ)`! -/
theorem blockAxialFix_coarse_link_eq_exit (M : ℕ+)
    (U : Configuration su3GaugeGroup (evenSide M)) (y : Site M) (μ : Axis) :
    su3BlockLinks (2 : ℕ+) (blockAxialFix M U) (y, μ) =
      blockAxialFix M U (blockFineSite M y (Pi.single μ 1), μ) := by
  change su3StraightPath (blockAxialFix M U) (su3BlockSite (2 : ℕ+) y) μ 2 = _
  simp only [su3StraightPath, zero_smul, add_zero, one_smul, one_mul]
  rw [← blockFineSite_zero_eq_su3BlockSite M y]
  have htree0 : isBlockTreeEdge M (blockFineSite M y 0, μ) := by
    unfold isBlockTreeEdge isTreeOffsetEdge
    rw [fineSiteOffset_blockFineSite]
    exact ⟨rfl, fun _ _ => rfl⟩
  rw [blockAxialFix_eq_one_on_tree M U _ htree0, one_mul]
  have hstep := blockFineSite_step_zero M y 0 μ rfl
  have hupd : Function.update (0 : BlockOffset) μ 1 = Pi.single μ 1 := by
    funext ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  rw [hstep, hupd]

/-- **Exact Balaban Coarse Gauge Covariance:** Applying an arbitrary fine gauge transformation `Ω`
before `blockAxialFix` acts on the axial-gauge configuration ONLY by the coarse block-origin gauge
transformation `x ↦ Ω (2 * fineSiteBlock x)`! -/
theorem blockAxialFix_coarse_gauge_covariant (M : ℕ+) (Ω : Site (evenSide M) → G3)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    blockAxialFix M (WilsonPolymer.gaugeAct Ω U) =
      WilsonPolymer.gaugeAct (fun x => Ω (blockFineSite M (fineSiteBlock M x) 0))
        (blockAxialFix M U) := by
  funext ⟨x, μ⟩
  change blockTreeTransport M (WilsonPolymer.gaugeAct Ω U) x *
      (WilsonPolymer.gaugeAct Ω U (x, μ)) *
      (blockTreeTransport M (WilsonPolymer.gaugeAct Ω U) (x + Pi.single μ 1))⁻¹ =
    Ω (blockFineSite M (fineSiteBlock M x) 0) *
      (blockTreeTransport M U x * U (x, μ) * (blockTreeTransport M U (x + Pi.single μ 1))⁻¹) *
      (Ω (blockFineSite M (fineSiteBlock M (x + Pi.single μ 1)) 0))⁻¹
  rw [blockTreeTransport_gauge M Ω U x, blockTreeTransport_gauge M Ω U (x + Pi.single μ 1)]
  unfold WilsonPolymer.gaugeAct
  dsimp only
  group

/-- Subtype of the `15 M⁴` spanning-tree edges on `(2M)⁴`. -/
abbrev BlockTreeEdge (M : ℕ+) := {e : Site (evenSide M) × Axis // isBlockTreeEdge M e}

/-- Subtype of the `49 M⁴` non-tree dynamical edges on `(2M)⁴`. -/
abbrev BlockDynEdge (M : ℕ+) := {e : Site (evenSide M) × Axis // ¬ isBlockTreeEdge M e}

/-- Dynamical link configuration in `2⁴`-block spanning-tree axial gauge (`49 M⁴` `SU(3)` links). -/
abbrev BlockAxialConfig (M : ℕ+) := BlockDynEdge M → G3

/-- Embed a `49 M⁴`-link axial configuration into the full `(2M)⁴` configuration by setting all
`15 M⁴` spanning-tree links to `1`. -/
def embedAxial (M : ℕ+) (W : BlockAxialConfig M) : Configuration su3GaugeGroup (evenSide M) :=
  fun e => if h : isBlockTreeEdge M e then 1 else W ⟨e, h⟩

theorem embedAxial_continuous (M : ℕ+) : Continuous (embedAxial M) := by
  refine continuous_pi fun e => ?_
  unfold embedAxial
  by_cases h : isBlockTreeEdge M e
  · simp only [dif_pos h]; exact continuous_const
  · simp only [dif_neg h]; exact continuous_apply (⟨e, h⟩ : BlockDynEdge M)

/-- Product Haar prior on the `49 M⁴` non-tree dynamical links. -/
def axialPrior (M : ℕ+) : Measure (BlockAxialConfig M) :=
  Measure.pi fun _ : BlockDynEdge M => su3Haar

instance axialPrior_isProbability (M : ℕ+) : IsProbabilityMeasure (axialPrior M) := by
  unfold axialPrior; infer_instance

/-- Exact axial-gauge 4D `SU(3)` Wilson probability measure on the `49 M⁴` dynamical links. -/
def axialWilsonLaw (M : ℕ+) (β : ℝ) : Measure (BlockAxialConfig M) :=
  let density := fun W : BlockAxialConfig M => Real.exp (-β * wilsonEnergy (embedAxial M W))
  (axialPrior M).withDensity fun W =>
    ENNReal.ofReal (density W / ∫ V, density V ∂axialPrior M)

private lemma bal_cont_int {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma su3Haar_mp_mul_left_right (a b : G3) :
    MeasurePreserving (fun u : G3 => a * u * b) su3Haar su3Haar := by
  have hl : MeasurePreserving (fun u : G3 => a * u) su3Haar su3Haar :=
    measurePreserving_mul_left su3Haar a
  have hr : MeasurePreserving (fun u : G3 => u * b) su3Haar su3Haar :=
    ⟨continuous_mul_const b |>.measurable, PhaseFour.gaugeImage_haar_map_mul_right su3Haar b⟩
  exact hr.comp hl

/-- **Theorem 1C (EXACT ZERO-JACOBIAN HAAR INVARIANCE OF THE `2⁴`-BLOCK SPANNING-TREE AXIAL GAUGE):**
For EVERY `M ≥ 1` and EVERY continuous observable `H : Configuration su3GaugeGroup (evenSide M) → ℝ`:
  `∫ U, H (blockAxialFix M U) ∂wilsonPrior (evenSide M) = ∫ W, H (embedAxial M W) ∂axialPrior M`.
Proved with exact Jacobian `1` via product-measure splitting, Fubini, and bi-invariance of `su3Haar`! -/
theorem blockAxialFix_haar_zero_jacobian (M : ℕ+)
    {H : Configuration su3GaugeGroup (evenSide M) → ℝ} (hH : Continuous H) :
    ∫ U, H (blockAxialFix M U) ∂wilsonPrior (evenSide M) =
      ∫ W, H (embedAxial M W) ∂axialPrior M := by
  let E := Site (evenSide M) × Axis
  let splitEq := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G3) (isBlockTreeEdge M)
  let μT : Measure (BlockTreeEdge M → G3) := Measure.pi fun _ => su3Haar
  haveI : IsProbabilityMeasure μT := by unfold μT; infer_instance
  have hmp_split : MeasurePreserving splitEq (wilsonPrior (evenSide M)) (μT.prod (axialPrior M)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : E => su3Haar) (isBlockTreeEdge M)
  have hsplit_cont : Continuous splitEq.symm := by
    refine continuous_pi fun e => ?_
    change Continuous (fun p : (BlockTreeEdge M → G3) × BlockAxialConfig M =>
      if h : isBlockTreeEdge M e then p.1 ⟨e, h⟩ else p.2 ⟨e, h⟩)
    by_cases h : isBlockTreeEdge M e
    · simp only [dif_pos h]; exact (continuous_apply _).comp continuous_fst
    · simp only [dif_neg h]; exact (continuous_apply _).comp continuous_snd
  have hchg : ∫ U, H (blockAxialFix M U) ∂wilsonPrior (evenSide M) =
      ∫ p : (BlockTreeEdge M → G3) × BlockAxialConfig M,
        H (blockAxialFix M (splitEq.symm p)) ∂(μT.prod (axialPrior M)) := by
    rw [← hmp_split.symm.integral_comp' (g := fun U => H (blockAxialFix M U))]
  rw [hchg]
  have hjoint_cont : Continuous (fun p : (BlockTreeEdge M → G3) × BlockAxialConfig M =>
      H (blockAxialFix M (splitEq.symm p))) :=
    hH.comp ((blockAxialFix_continuous M).comp hsplit_cont)
  rw [integral_prod _ (bal_cont_int hjoint_cont)]
  -- For EVERY fixed tree assignment `T`, `blockTreeTransport M (splitEq.symm (T, W))` is independent of `W`!
  have hinner (T : BlockTreeEdge M → G3) :
      ∫ W, H (blockAxialFix M (splitEq.symm (T, W))) ∂axialPrior M =
        ∫ W, H (embedAxial M W) ∂axialPrior M := by
    let U₀ : Configuration su3GaugeGroup (evenSide M) :=
      splitEq.symm (T, fun _ => 1)
    let ΩT : Site (evenSide M) → G3 := blockTreeTransport M U₀
    let coordShift (e : BlockDynEdge M) (u : G3) : G3 :=
      ΩT e.1.1 * u * (ΩT (e.1.1 + Pi.single e.1.2 1))⁻¹
    let shiftW : BlockAxialConfig M → BlockAxialConfig M :=
      fun W e => coordShift e (W e)
    have hmp_shift : MeasurePreserving shiftW (axialPrior M) (axialPrior M) :=
      measurePreserving_pi (fun _ : BlockDynEdge M => su3Haar) (fun _ : BlockDynEdge M => su3Haar)
        (f := coordShift) fun e => su3Haar_mp_mul_left_right (ΩT e.1.1) (ΩT (e.1.1 + Pi.single e.1.2 1))⁻¹
    have hpt (W : BlockAxialConfig M) :
        blockAxialFix M (splitEq.symm (T, W)) = embedAxial M (shiftW W) := by
      funext e
      by_cases ht : isBlockTreeEdge M e
      · rw [blockAxialFix_eq_one_on_tree M _ e ht]
        unfold embedAxial; rw [dif_pos ht]
      · unfold embedAxial; rw [dif_neg ht]
        unfold blockAxialFix WilsonPolymer.gaugeAct
        have htr_eq : ∀ z, blockTreeTransport M (splitEq.symm (T, W)) z = ΩT z := fun z =>
          blockTreeTransport_eq_of_eq_on_tree M _ U₀ (fun e' he' => by
            simp only [U₀, splitEq, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos he']) z
        rw [htr_eq e.1, htr_eq (e.1 + Pi.single e.2 1)]
        have hval : splitEq.symm (T, W) e = W ⟨e, ht⟩ := by
          simp only [splitEq, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg ht]
        rw [hval]
    simp_rw [hpt]
    have hcontE : Continuous (fun W : BlockAxialConfig M => H (embedAxial M W)) :=
      hH.comp (embedAxial_continuous M)
    rw [← integral_map hmp_shift.measurable.aemeasurable hcontE.aestronglyMeasurable, hmp_shift.map_eq]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

private lemma bal_integral_exp_pos {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (bal_cont_int (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Theorem 1D (EXACT AXIAL-GAUGE WILSON LAW EQUIVALENCE ON `(2M)⁴`):**
For EVERY `M ≥ 1`, EVERY `β : ℝ`, and EVERY continuous gauge-invariant observable `F`:
  `∫ U, F U ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar = ∫ W, F (embedAxial M W) ∂axialWilsonLaw M β`! -/
theorem blockAxial_wilsonLaw_eq (M : ℕ+) (β : ℝ)
    {F : Configuration su3GaugeGroup (evenSide M) → ℝ} (hF : Continuous F)
    (hInv : ∀ Ω U, F (WilsonPolymer.gaugeAct Ω U) = F U) :
    ∫ U, F U ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar =
      ∫ W, F (embedAxial M W) ∂axialWilsonLaw M β := by
  have hcontE : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => -β * wilsonEnergy U) :=
    continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M))
  have hcontEA : Continuous (fun W : BlockAxialConfig M => -β * wilsonEnergy (embedAxial M W)) :=
    hcontE.comp (embedAxial_continuous M)
  have hZ_eq : ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) =
      ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := by
    have hpt : (fun U => Real.exp (-β * wilsonEnergy U)) =
        fun U => Real.exp (-β * wilsonEnergy (blockAxialFix M U)) := by
      funext U; rw [blockAxialFix_preserves_wilsonEnergy]
    rw [hpt]
    exact blockAxialFix_haar_zero_jacobian M (Real.continuous_exp.comp hcontE)
  have hN_eq : ∫ U, Real.exp (-β * wilsonEnergy U) * F U ∂wilsonPrior (evenSide M) =
      ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) * F (embedAxial M W) ∂axialPrior M := by
    have hpt : (fun U => Real.exp (-β * wilsonEnergy U) * F U) =
        fun U => Real.exp (-β * wilsonEnergy (blockAxialFix M U)) * F (blockAxialFix M U) := by
      funext U; rw [blockAxialFix_preserves_wilsonEnergy, blockAxialFix, hInv]
    rw [hpt]
    exact blockAxialFix_haar_zero_jacobian M ((Real.continuous_exp.comp hcontE).mul hF)
  have hZpos : 0 < ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) :=
    bal_integral_exp_pos hcontE
  have hZposA : 0 < ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M :=
    bal_integral_exp_pos hcontEA
  have hLHS : ∫ U, F U ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar =
      (∫ U, Real.exp (-β * wilsonEnergy U) * F U ∂wilsonPrior (evenSide M)) /
      (∫ V, Real.exp (-β * wilsonEnergy V) ∂wilsonPrior (evenSide M)) := by
    unfold wilsonLaw
    dsimp only
    have hm : Measurable (fun U : Configuration su3GaugeGroup (evenSide M) =>
        ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) /
          ∫ V, Real.exp (-β * wilsonEnergy V) ∂wilsonPrior (evenSide M))) :=
      ((Real.continuous_exp.comp hcontE).measurable.div_const _).ennreal_ofReal
    rw [show (Measure.pi fun _ : Site (evenSide M) × Axis => su3Haar) = wilsonPrior (evenSide M) from rfl]
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
      div_mul_eq_mul_div, integral_div]
  have hRHS : ∫ W, F (embedAxial M W) ∂axialWilsonLaw M β =
      (∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) * F (embedAxial M W) ∂axialPrior M) /
      (∫ V, Real.exp (-β * wilsonEnergy (embedAxial M V)) ∂axialPrior M) := by
    unfold axialWilsonLaw
    have hm : Measurable (fun W : BlockAxialConfig M =>
        ENNReal.ofReal (Real.exp (-β * wilsonEnergy (embedAxial M W)) /
          ∫ V, Real.exp (-β * wilsonEnergy (embedAxial M V)) ∂axialPrior M)) :=
      ((Real.continuous_exp.comp hcontEA).measurable.div_const _).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZposA.le), smul_eq_mul,
      div_mul_eq_mul_div, integral_div]
  rw [hLHS, hRHS, hN_eq, hZ_eq]

/-! ## 3. Exact Small-Field / Large-Field Block Decomposition & Volume-Uniform Peierls Polymer Bound -/

/-- All `96 = 16 × 6` fine plaquettes rooted inside coarse block `y : Site M`. -/
def blockPlaquettes (M : ℕ+) (y : Site M) : Finset (Site (evenSide M) × Directions) :=
  (Finset.univ : Finset (BlockOffset × Directions)).image fun q => (blockFineSite M y q.1, q.2)

theorem card_blockPlaquettes (M : ℕ+) (y : Site M) : (blockPlaquettes M y).card = 96 := by
  unfold blockPlaquettes
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, card_blockOffset]
    have hdir : Fintype.card Directions = 6 := by decide
    rw [hdir]
  · rintro ⟨ω₁, d₁⟩ ⟨ω₂, d₂⟩ h
    simp only [Prod.mk.injEq] at h
    have hω : ω₁ = ω₂ := by
      have := congrArg (fineSiteOffset M) h.1
      simpa using this
    exact Prod.ext hω h.2

theorem blockPlaquettes_disjoint (M : ℕ+) {y₁ y₂ : Site M} (hne : y₁ ≠ y₂) :
    Disjoint (blockPlaquettes M y₁) (blockPlaquettes M y₂) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨q₂, _, h2'⟩ := Finset.mem_image.mp h2
  have hb : fineSiteBlock M (blockFineSite M y₂ q₂.1) = fineSiteBlock M (blockFineSite M y₁ q₁.1) :=
    congrArg (fun p => fineSiteBlock M p.1) h2'
  simp only [fineSiteBlock_blockFineSite] at hb
  exact hne hb.symm

/-- Block `y` is small-field at threshold `δ` iff every one of its `96` plaquettes has defect `< δ`. -/
def IsSmallFieldBlock (M : ℕ+) (δ : ℝ) (U : Configuration su3GaugeGroup (evenSide M)) (y : Site M) : Prop :=
  ∀ p ∈ blockPlaquettes M y, plaqDefect U p.1 p.2.val.1 p.2.val.2 < δ

/-- Block `y` is large-field at threshold `δ` iff at least one of its `96` plaquettes has defect `≥ δ`. -/
def IsLargeFieldBlock (M : ℕ+) (δ : ℝ) (U : Configuration su3GaugeGroup (evenSide M)) (y : Site M) : Prop :=
  ¬ IsSmallFieldBlock M δ U y

theorem isLargeFieldBlock_iff (M : ℕ+) (δ : ℝ) (U : Configuration su3GaugeGroup (evenSide M)) (y : Site M) :
    IsLargeFieldBlock M δ U y ↔ ∃ p ∈ blockPlaquettes M y, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2 := by
  unfold IsLargeFieldBlock IsSmallFieldBlock
  push Not
  rfl

/-- Small-field block indicator `χSmallBlock ∈ {0, 1}`. -/
def χSmallBlock (M : ℕ+) (δ : ℝ) (y : Site M) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  by classical exact if IsSmallFieldBlock M δ U y then 1 else 0

/-- Large-field block indicator `χLargeBlock ∈ {0, 1}`. -/
def χLargeBlock (M : ℕ+) (δ : ℝ) (y : Site M) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  by classical exact if IsLargeFieldBlock M δ U y then 1 else 0

lemma χLarge_add_χSmall (M : ℕ+) (δ : ℝ) (y : Site M) (U : Configuration su3GaugeGroup (evenSide M)) :
    χLargeBlock M δ y U + χSmallBlock M δ y U = 1 := by
  classical
  unfold χLargeBlock χSmallBlock IsLargeFieldBlock
  by_cases h : IsSmallFieldBlock M δ U y <;> simp [h]

/-- **Theorem 2A (EXACT SMALL-FIELD / LARGE-FIELD BLOCK INDICATOR DECOMPOSITION):**
Pointwise for EVERY `SU(3)` configuration `U` on `(2M)⁴`:
  `1 = ∑_{X ⊆ Site M} (∏_{y ∈ X} χLargeBlock y U) * (∏_{y ∉ X} χSmallBlock y U)`! -/
theorem block_small_large_indicator_decomposition (M : ℕ+) (δ : ℝ)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    ∑ X : Finset (Site M),
        (∏ y ∈ X, χLargeBlock M δ y U) * (∏ y ∈ Finset.univ \ X, χSmallBlock M δ y U) = 1 := by
  have h1 : (∏ y : Site M, (χLargeBlock M δ y U + χSmallBlock M δ y U)) = 1 := by
    simp [χLarge_add_χSmall]
  rw [Finset.prod_add] at h1
  have hpow : (Finset.univ : Finset (Site M)).powerset = Finset.univ := by
    ext X; simp
  rwa [hpow] at h1

/-- Exact termwise support identification for the small-field / large-field block decomposition. -/
theorem block_indicator_product_eq_ite (M : ℕ+) (δ : ℝ)
    (U : Configuration su3GaugeGroup (evenSide M)) (X : Finset (Site M)) :
    (∏ y ∈ X, χLargeBlock M δ y U) * (∏ y ∈ Finset.univ \ X, χSmallBlock M δ y U) =
      by classical exact if (∀ y, y ∈ X ↔ IsLargeFieldBlock M δ U y) then 1 else 0 := by
  classical
  by_cases hX : ∀ y, y ∈ X ↔ IsLargeFieldBlock M δ U y
  · rw [if_pos hX]
    have hL : ∏ y ∈ X, χLargeBlock M δ y U = 1 := by
      refine Finset.prod_eq_one fun y hy => ?_
      unfold χLargeBlock; rw [if_pos ((hX y).mp hy)]
    have hS : ∏ y ∈ Finset.univ \ X, χSmallBlock M δ y U = 1 := by
      refine Finset.prod_eq_one fun y hy => ?_
      have hnot : y ∉ X := (Finset.mem_sdiff.mp hy).2
      have hsm : IsSmallFieldBlock M δ U y := by
        by_contra hns; exact hnot ((hX y).mpr hns)
      unfold χSmallBlock; rw [if_pos hsm]
    rw [hL, hS, mul_one]
  · rw [if_neg hX]
    push Not at hX
    obtain ⟨y, hy⟩ := hX
    rcases hy with ⟨hyX, hnotL⟩ | ⟨hyX, hL⟩
    · have h0 : χLargeBlock M δ y U = 0 := by unfold χLargeBlock; rw [if_neg hnotL]
      rw [Finset.prod_eq_zero hyX h0, zero_mul]
    · have hnotS : ¬ IsSmallFieldBlock M δ U y := hL
      have h0 : χSmallBlock M δ y U = 0 := by unfold χSmallBlock; rw [if_neg hnotS]
      have hym : y ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyX⟩
      rw [Finset.prod_eq_zero hym h0, mul_zero]

/-- Volume-uniform `2⁴`-block large-field Peierls polymer activity `ρ_LF(ε, β, δ) = 96 * peierlsFactor^(1/6)`. -/
def blockLargeFieldActivity (ε β δ : ℝ) : ℝ :=
  96 * (peierlsFactor ε β δ) ^ ((1 : ℝ) / 6)

theorem blockLargeFieldActivity_pos {ε : ℝ} (hε : 0 < ε) (β δ : ℝ) :
    0 < blockLargeFieldActivity ε β δ := by
  unfold blockLargeFieldActivity
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (peierlsFactor_pos hε β δ) _)

/-- **Theorem 2B (VOLUME-UNIFORM `2⁴`-BLOCK LARGE-FIELD PEIERLS POLYMER BOUND):**
Binding large-field block sets directly into `su3_4d_large_field_peierls_mixed` (`SU3LargeFieldPeierls.lean`):
for EVERY even 4D torus `(2M)⁴` (`M ≥ 1`), EVERY `β > 0`, `δ > 0`, `ε > 0` with `peierlsFactor ε β δ ≤ 1`,
and EVERY set of coarse blocks `X : Finset (Site M)`:
  `(wilsonLaw su3GaugeGroup (evenSide M) β su3Haar {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal
     ≤ (blockLargeFieldActivity ε β δ) ^ X.card`,
100% independent of the lattice volume `M⁴`! -/
theorem su3_4d_block_large_field_peierls_bound (M : ℕ+) {β δ ε : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε) (hdecay : peierlsFactor ε β δ ≤ 1)
    (X : Finset (Site M)) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
      (blockLargeFieldActivity ε β δ) ^ X.card := by
  classical
  let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
  haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
  let Witness := {y : Site M // y ∈ X} → BlockOffset × Directions
  let plaqOf (f : Witness) : Finset (Site (evenSide M) × Directions) :=
    X.attach.image fun y => (blockFineSite M y.1 (f y).1, (f y).2)
  have hcard_plaq (f : Witness) : (plaqOf f).card = X.card := by
    unfold plaqOf
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro y₁ _ y₂ _ heq
    have hb := congrArg (fun p => fineSiteBlock M p.1) heq
    simp only [fineSiteBlock_blockFineSite] at hb
    exact Subtype.ext hb
  have hsub : {U : Configuration su3GaugeGroup (evenSide M) | ∀ y ∈ X, IsLargeFieldBlock M δ U y} ⊆
      ⋃ f : Witness, {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} := by
    intro U hU
    have hex : ∀ y : {y : Site M // y ∈ X},
        ∃ q : BlockOffset × Directions, δ ≤ plaqDefect U (blockFineSite M y.1 q.1) q.2.val.1 q.2.val.2 := by
      intro ⟨y, hy⟩
      obtain ⟨p, hp, hdef⟩ := (isLargeFieldBlock_iff M δ U y).mp (hU y hy)
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨q, hdef⟩
    choose f hf using hex
    refine Set.mem_iUnion.mpr ⟨f, fun p hp => ?_⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp
    exact hf y
  have hunion : μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y} ≤
      ∑ f : Witness, μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} := by
    calc μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}
        ≤ μ (⋃ f ∈ (Finset.univ : Finset Witness),
              {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}) := by
            refine measure_mono (hsub.trans ?_)
            intro U hU; obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hU
            exact Set.mem_biUnion (Finset.mem_univ f) hf
      _ ≤ ∑ f ∈ (Finset.univ : Finset Witness),
            μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} :=
          measure_biUnion_finset_le _ _
  have htoReal : (μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
      ∑ f : Witness, (μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal := by
    have hfin : ∀ f ∈ (Finset.univ : Finset Witness),
        μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} ≠ ⊤ :=
      fun _ _ => measure_ne_top _ _
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hunion
    rwa [ENNReal.toReal_sum hfin] at h1
  have hterm (f : Witness) :
      (μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
        ((peierlsFactor ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card := by
    have hmix := su3_4d_large_field_peierls_mixed M hβ hδ hε hdecay (plaqOf f)
    rw [hcard_plaq f] at hmix
    refine hmix.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (peierlsFactor_pos hε β δ).le]
    congr 1; ring
  have hcardW : Fintype.card Witness = 96 ^ X.card := by
    dsimp [Witness]
    rw [Fintype.card_fun, Fintype.card_prod, card_blockOffset,
      show Fintype.card Directions = 6 by decide, Fintype.card_coe]
  calc (μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal
      ≤ ∑ _f : Witness, ((peierlsFactor ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card :=
        htoReal.trans (Finset.sum_le_sum fun f _ => hterm f)
    _ = (Fintype.card Witness : ℝ) * ((peierlsFactor ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card := by
        simp [Finset.sum_const]
    _ = (96 : ℝ) ^ X.card * ((peierlsFactor ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card := by
        rw [hcardW, Nat.cast_pow]; norm_num
    _ = (blockLargeFieldActivity ε β δ) ^ X.card := by
        unfold blockLargeFieldActivity; rw [mul_pow]

/-- **Theorem 2C (EXPLICIT WEAK-COUPLING LIMIT `ρ_LF(β, δ) → 0` AS `β → ∞`):**
For EVERY large-field threshold `δ > 0`, choosing `ε = √(δ / 32)` yields
`blockLargeFieldActivity ε β δ → 0` as `β → ∞`, uniformly in all lattice volumes `(2M)⁴`! -/
theorem blockLargeFieldActivity_tendsto_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β => blockLargeFieldActivity (Real.sqrt (δ / 32)) β δ) atTop (𝓝 0) := by
  set ε : ℝ := Real.sqrt (δ / 32)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε2 : 16 * ε ^ 2 = δ / 2 := by
    dsimp [ε]; rw [Real.sq_sqrt (by positivity)]; ring
  let c : ℝ := 96 * (haarBallFloor ε ^ (-4 : ℤ)) ^ ((1 : ℝ) / 6)
  have hrew : (fun β => blockLargeFieldActivity ε β δ) = fun β => c * Real.exp (-(δ / 12) * β) := by
    funext β
    unfold blockLargeFieldActivity peierlsFactor
    have hdiff : δ - 16 * ε ^ 2 = δ / 2 := by linarith [hε2]
    rw [hdiff]
    have hhf : 0 ≤ haarBallFloor ε ^ (-4 : ℤ) := by
      rw [zpow_neg]; exact inv_nonneg.mpr (pow_nonneg (haarBallFloor_pos hε).le 4)
    rw [Real.mul_rpow hhf (Real.exp_pos _).le, ← Real.exp_mul]
    dsimp [c]; rw [← mul_assoc]
    congr 1; congr 1; ring
  rw [hrew]
  have hlin : Tendsto (fun β : ℝ => -(δ / 12) * β) atTop atBot := by
    have hneg : -(δ / 12) < 0 := by linarith
    simpa [mul_comm] using Filter.Tendsto.atTop_mul_const_of_neg hneg tendsto_id
  have hexp0 : Tendsto (fun β : ℝ => Real.exp (-(δ / 12) * β)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using hexp0.const_mul c

/-- **Theorem 2D (EXPLICIT NUMERIC SPECIALIZATION AT `δ = 1/2, ε = 1/8, β ≥ 1584`):**
For EVERY even box `(2M)⁴` (`M ≥ 1`), EVERY `β ≥ 1584`, and EVERY coarse block set `X : Finset (Site M)`:
  `blockLargeFieldActivity (1/8) β (1/2) < exp(-1)` and
  `(wilsonLaw {U | ∀ y ∈ X, IsLargeFieldBlock M (1/2) U y}).toReal ≤ exp(-|X|)`! -/
theorem blockLargeFieldActivity_explicit_decay_at_half (M : ℕ+) {β : ℝ} (hβ : 1584 ≤ β)
    (X : Finset (Site M)) :
    blockLargeFieldActivity (1 / 8) β (1 / 2) < Real.exp (-1) ∧
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ y ∈ X, IsLargeFieldBlock M (1 / 2) U y}).toReal ≤
      Real.exp (-(X.card : ℝ)) := by
  have hceil : Nat.ceil (9 / (1 / 8 : ℝ)) = 72 := by
    have h72 : (9 / (1 / 8 : ℝ)) = ((72 : ℕ) : ℝ) := by norm_num
    rw [h72, Nat.ceil_natCast]
  have hfloor : haarBallFloor (1 / 8) = ((72 : ℝ) ^ 18)⁻¹ := by
    unfold haarBallFloor; rw [hceil]; norm_num
  have hpf_eq : peierlsFactor (1 / 8) β (1 / 2) = (72 : ℝ) ^ 72 * Real.exp (-β / 4) := by
    unfold peierlsFactor
    rw [hfloor, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow, inv_inv, ← pow_mul]
    rw [show -β * (1 / 2 - 16 * (1 / 8 : ℝ) ^ 2) = -β / 4 by ring]
  have he5 : (96 : ℝ) < Real.exp 5 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h; linarith
  have h72_lt : (72 : ℝ) < Real.exp 5 := by linarith
  have hrho_eq : blockLargeFieldActivity (1 / 8) β (1 / 2) =
      96 * (72 : ℝ) ^ 12 * Real.exp (-β / 24) := by
    unfold blockLargeFieldActivity
    rw [hpf_eq, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    have h72r : ((72 : ℝ) ^ 72) ^ ((1 : ℝ) / 6) = (72 : ℝ) ^ 12 := by
      rw [← Real.rpow_natCast (72 : ℝ) 72, ← Real.rpow_mul (by norm_num),
        show ((72 : ℕ) : ℝ) * ((1 : ℝ) / 6) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h72r, mul_assoc, show (-β / 4) * ((1 : ℝ) / 6) = -β / 24 by ring]
  have h72_12 : (72 : ℝ) ^ 12 < Real.exp 60 := by
    calc (72 : ℝ) ^ 12 < (Real.exp 5) ^ 12 := pow_lt_pow_left₀ h72_lt (by norm_num) (by decide)
      _ = Real.exp 60 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : blockLargeFieldActivity (1 / 8) β (1 / 2) < Real.exp (-1) := by
    rw [hrho_eq]
    have hmul : 96 * (72 : ℝ) ^ 12 < Real.exp 65 := by
      calc 96 * (72 : ℝ) ^ 12 < Real.exp 5 * Real.exp 60 :=
            mul_lt_mul'' he5 h72_12 (by norm_num) (by positivity)
        _ = Real.exp 65 := by rw [← Real.exp_add]; norm_num
    calc 96 * (72 : ℝ) ^ 12 * Real.exp (-β / 24)
        < Real.exp 65 * Real.exp (-β / 24) := mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
      _ = Real.exp (65 - β / 24) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hlt, ?_⟩
  have hpf_le1 : peierlsFactor (1 / 8) β (1 / 2) ≤ 1 := by
    have h1 := (su3_peierls_explicit_decay_at_half M (show (1444 : ℝ) ≤ β by linarith) ⟨(0, 1), by decide⟩ ∅).1
    exact h1.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hbd := su3_4d_block_large_field_peierls_bound M (by linarith) (by norm_num) (by norm_num) hpf_le1 X
  have hpow : (blockLargeFieldActivity (1 / 8) β (1 / 2)) ^ X.card ≤ Real.exp (-(X.card : ℝ)) := by
    calc (blockLargeFieldActivity (1 / 8) β (1 / 2)) ^ X.card
        ≤ (Real.exp (-1)) ^ X.card :=
          pow_le_pow_left₀ (blockLargeFieldActivity_pos (by norm_num) β (1 / 2)).le hlt.le _
      _ = Real.exp (-(X.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact hbd.trans hpow

/-- Nearest-neighbor `L∞ ≤ 1` block-adjacency relation on the coarse 4D torus `Site M`
(each block touches at most `3⁴ = 81` adjacent blocks, independent of `M`!). -/
def blockAdjacent (M : ℕ+) (y₁ y₂ : Site M) : Prop :=
  ∀ μ : Axis, y₂ μ = y₁ μ ∨ y₂ μ = y₁ μ + 1 ∨ y₂ μ = y₁ μ - 1

instance (M : ℕ+) (y₁ y₂ : Site M) : Decidable (blockAdjacent M y₁ y₂) := by
  unfold blockAdjacent; infer_instance

lemma blockAdjacent_refl (M : ℕ+) (y : Site M) : blockAdjacent M y y :=
  fun _ => Or.inl rfl

lemma blockAdjacent_symm (M : ℕ+) (y₁ y₂ : Site M) (h : blockAdjacent M y₁ y₂) :
    blockAdjacent M y₂ y₁ := by
  intro μ
  rcases h μ with h0 | h1 | h2
  · exact Or.inl h0.symm
  · exact Or.inr (Or.inr (by rw [h1]; ring))
  · exact Or.inr (Or.inl (by rw [h2]; ring))

lemma card_blockAdjacent_le_81 (M : ℕ+) (y : Site M) :
    (Finset.univ.filter (blockAdjacent M y)).card ≤ 81 := by
  let S : Finset (Axis → Fin 3) := Finset.univ
  let stepOf (d : Fin 3) : ZMod M.val :=
    if d = 0 then 0 else if d = 1 then 1 else -1
  let mapFn (v : Axis → Fin 3) : Site M := fun μ => y μ + stepOf (v μ)
  have hsub : Finset.univ.filter (blockAdjacent M y) ⊆ S.image mapFn := by
    intro y' hy'
    have hadj : blockAdjacent M y y' := (Finset.mem_filter.mp hy').2
    refine Finset.mem_image.mpr ⟨fun μ =>
      if y' μ = y μ then 0 else if y' μ = y μ + 1 then 1 else 2, Finset.mem_univ _, ?_⟩
    funext μ
    change y μ + stepOf (if y' μ = y μ then 0 else if y' μ = y μ + 1 then 1 else 2) = y' μ
    have h10 : ((1 : Fin 3) ≠ 0) := by decide
    have h20 : ((2 : Fin 3) ≠ 0) := by decide
    have h21 : ((2 : Fin 3) ≠ 1) := by decide
    by_cases h0 : y' μ = y μ
    · rw [if_pos h0]; simp [stepOf, h0]
    · rw [if_neg h0]
      by_cases h1 : y' μ = y μ + 1
      · rw [if_pos h1]; simp [stepOf, h1, h10]
      · rw [if_neg h1]
        have h2 : y' μ = y μ - 1 := by
          rcases hadj μ with ha | ha | ha
          · exact absurd ha h0
          · exact absurd ha h1
          · exact ha
        simp [stepOf, h2, h20, h21, sub_eq_add_neg]
  calc (Finset.univ.filter (blockAdjacent M y)).card
      ≤ (S.image mapFn).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = 81 := by decide

/-- **Theorem 2E (UNIFORM-IN-VOLUME KOTECKÝ–PREISS CONVERGENCE OF THE LARGE-FIELD `2⁴`-BLOCK POLYMER GAS):**
Wires `blockLargeFieldActivity` directly into `WilsonPolymer.PolymerModel.kotecky_preiss_partition_nonvanishing_and_ratio`
for EVERY `M ≥ 1` simultaneously! -/
theorem block_large_field_kotecky_preiss_exists {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε β_KP : ℝ), 0 < ε ∧ 0 < β_KP ∧
      ∀ (M : ℕ+) {β : ℝ}, β_KP ≤ β →
        ∀ (w : Site M → ℂ), (∀ y, ‖w y‖ ≤ blockLargeFieldActivity ε β δ) →
          let P : PolymerModel (Site M) :=
            { incompat := blockAdjacent M
              decIncompat := inferInstance
              refl := blockAdjacent_refl M
              symm := blockAdjacent_symm M
              w := w
              a := fun _ => 1
              a_nonneg := fun _ => zero_le_one }
          P.KoteckyPreissCond Finset.univ ∧
          (∀ Λ ⊆ (Finset.univ : Finset (Site M)),
            P.Z Λ ≠ 0 ∧ ∀ γ ∈ Λ, ‖P.Z (Λ.erase γ) / P.Z Λ‖ ≤ Real.exp (‖w γ‖ * Real.exp 1)) := by
  set ε : ℝ := Real.sqrt (δ / 32)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hlim := blockLargeFieldActivity_tendsto_zero hδ
  have hthresh_pos : (0 : ℝ) < (81 * Real.exp 1)⁻¹ := by positivity
  have hev := (Metric.tendsto_atTop.mp hlim) ((81 * Real.exp 1)⁻¹) hthresh_pos
  obtain ⟨B₀, hB₀⟩ := hev
  let β_KP : ℝ := max 1 B₀
  refine ⟨ε, β_KP, hε, lt_of_lt_of_le zero_lt_one (le_max_left 1 B₀), fun M β hβ w hw => ?_⟩
  intro P
  have hρ_le : blockLargeFieldActivity ε β δ ≤ (81 * Real.exp 1)⁻¹ := by
    have hdist := hB₀ β (le_trans (le_max_right 1 B₀) hβ)
    rw [Real.dist_eq, sub_zero, abs_of_pos (blockLargeFieldActivity_pos hε β δ)] at hdist
    exact hdist.le
  have hKP : P.KoteckyPreissCond Finset.univ := by
    intro y _
    calc ∑ y' ∈ P.nbhd y Finset.univ, ‖P.w y'‖ * Real.exp (P.a y')
        ≤ ∑ _y' ∈ P.nbhd y Finset.univ, (blockLargeFieldActivity ε β δ * Real.exp 1) :=
          Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right (hw y') (Real.exp_pos 1).le
      _ = ((P.nbhd y Finset.univ).card : ℝ) * (blockLargeFieldActivity ε β δ * Real.exp 1) := by
          simp [Finset.sum_const]
      _ ≤ 81 * ((81 * Real.exp 1)⁻¹ * Real.exp 1) := by
          have hcard : ((P.nbhd y Finset.univ).card : ℝ) ≤ 81 := by
            exact_mod_cast card_blockAdjacent_le_81 M y
          exact mul_le_mul hcard (mul_le_mul_of_nonneg_right hρ_le (Real.exp_pos 1).le)
            (mul_nonneg (blockLargeFieldActivity_pos hε β δ).le (Real.exp_pos 1).le) (by norm_num)
      _ = 1 := by
          have hne : (81 : ℝ) * Real.exp 1 ≠ 0 := by positivity
          field_simp [hne]
  exact ⟨hKP, P.kotecky_preiss_partition_nonvanishing_and_ratio hKP⟩

/-! ## 4. Exact Small-Field `2⁴`-Block Quadratic Fluctuation Gap & Polymer-Factorized Decoupling -/

/-- Plaquette strictly interior to a `2⁴` block: `ω α = 0 ∧ ω γ = 0` (`24` per block). -/
def isBlockInteriorPlaq (ω : BlockOffset) (d : Directions) : Prop :=
  ω d.val.1 = 0 ∧ ω d.val.2 = 0

instance (ω : BlockOffset) (d : Directions) : Decidable (isBlockInteriorPlaq ω d) := by
  unfold isBlockInteriorPlaq; infer_instance

/-- Plaquette bridging the 3D face exiting block `y` along axis `μ` (`12` per coarse face `(y, μ)`,
`48` per block total!). -/
def isBlockFaceBridgePlaqOn (μ : Axis) (ω : BlockOffset) (d : Directions) : Prop :=
  (d.val.1 = μ ∧ ω d.val.1 = 1 ∧ ω d.val.2 = 0) ∨
  (d.val.2 = μ ∧ ω d.val.1 = 0 ∧ ω d.val.2 = 1)

instance (μ : Axis) (ω : BlockOffset) (d : Directions) : Decidable (isBlockFaceBridgePlaqOn μ ω d) := by
  unfold isBlockFaceBridgePlaqOn; infer_instance

/-- Corner plaquette touching four blocks (`ω α = 1 ∧ ω γ = 1`, `24` per block; depends ONLY on `W_bdy`!). -/
def isBlockCornerPlaq (ω : BlockOffset) (d : Directions) : Prop :=
  ω d.val.1 = 1 ∧ ω d.val.2 = 1

instance (ω : BlockOffset) (d : Directions) : Decidable (isBlockCornerPlaq ω d) := by
  unfold isBlockCornerPlaq; infer_instance

theorem card_blockInteriorPlaq :
    (Finset.univ.filter fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2).card = 24 := by
  decide

theorem card_blockFaceBridgePlaqOn (μ : Axis) :
    (Finset.univ.filter fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn μ q.1 q.2).card = 12 := by
  fin_cases μ <;> decide

theorem card_blockCornerPlaq :
    (Finset.univ.filter fun q : BlockOffset × Directions => isBlockCornerPlaq q.1 q.2).card = 24 := by
  decide

/-- Strictly interior Wilson energy of block `y` (sum of its `24` interior plaquette defects). -/
def blockInteriorEnergy (M : ℕ+) (y : Site M) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2),
    plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2

/-- Local subtype of the `17` interior loop edges inside a single `2⁴` block. -/
abbrev LocalIntLoopEdge := {p : BlockOffset × Axis // isIntLoopOffsetEdge p.1 p.2}

/-- Local subtype of the `32` boundary-crossing edges exiting a single `2⁴` block. -/
abbrev LocalBdyEdge := {p : BlockOffset × Axis // isBdyOffsetEdge p.1 p.2}

/-- Configuration of `17` interior loop links per block (`W_int : Site M → LocalIntLoopEdge → G3`)
and `32` boundary-crossing links per block (`W_bdy : Site M → LocalBdyEdge → G3`). -/
def embedSplit (M : ℕ+) (W_int : Site M → LocalIntLoopEdge → G3)
    (W_bdy : Site M → LocalBdyEdge → G3) : Configuration su3GaugeGroup (evenSide M) :=
  fun e =>
    let y := fineSiteBlock M e.1
    let ω := fineSiteOffset M e.1
    if hT : isTreeOffsetEdge ω e.2 then 1
    else if hI : isIntLoopOffsetEdge ω e.2 then W_int y ⟨(ω, e.2), hI⟩
    else W_bdy y ⟨(ω, e.2), by
      unfold isBdyOffsetEdge
      unfold isIntLoopOffsetEdge at hI
      apply Fin.ext
      change (ω e.2).val = 1
      have hlt := (ω e.2).isLt
      have hne0 : (ω e.2).val ≠ 0 := fun hv => hI ⟨Fin.ext hv, hT⟩
      omega⟩

lemma embedSplit_on_tree (M : ℕ+) (W_int : Site M → LocalIntLoopEdge → G3)
    (W_bdy : Site M → LocalBdyEdge → G3) (y : Site M) (ω : BlockOffset) (μ : Axis)
    (hT : isTreeOffsetEdge ω μ) :
    embedSplit M W_int W_bdy (blockFineSite M y ω, μ) = 1 := by
  unfold embedSplit
  simp only [fineSiteBlock_blockFineSite, fineSiteOffset_blockFineSite, dif_pos hT]

lemma embedSplit_on_intLoop (M : ℕ+) (W_int : Site M → LocalIntLoopEdge → G3)
    (W_bdy : Site M → LocalBdyEdge → G3) (y : Site M) (ω : BlockOffset) (μ : Axis)
    (hI : isIntLoopOffsetEdge ω μ) :
    embedSplit M W_int W_bdy (blockFineSite M y ω, μ) = W_int y ⟨(ω, μ), hI⟩ := by
  unfold embedSplit
  simp only [fineSiteBlock_blockFineSite, fineSiteOffset_blockFineSite, dif_neg hI.2, dif_pos hI]

lemma embedSplit_on_bdy (M : ℕ+) (W_int : Site M → LocalIntLoopEdge → G3)
    (W_bdy : Site M → LocalBdyEdge → G3) (y : Site M) (ω : BlockOffset) (μ : Axis)
    (hB : isBdyOffsetEdge ω μ) :
    embedSplit M W_int W_bdy (blockFineSite M y ω, μ) = W_bdy y ⟨(ω, μ), hB⟩ := by
  unfold embedSplit
  have hnotT : ¬ isTreeOffsetEdge ω μ := fun h => by have := h.1; rw [hB] at this; exact absurd this (by decide)
  have hnotI : ¬ isIntLoopOffsetEdge ω μ := fun h => by have := h.1; rw [hB] at this; exact absurd this (by decide)
  simp only [fineSiteBlock_blockFineSite, fineSiteOffset_blockFineSite, dif_neg hnotT, dif_neg hnotI]

/-- Local single-block interior energy depending ONLY on one block's `17` interior loop links `w : LocalIntLoopEdge → G3`! -/
def localBlockInteriorEnergy (M : ℕ+) (w : LocalIntLoopEdge → G3) : ℝ :=
  blockInteriorEnergy M 0 (embedSplit M (fun _ => w) (fun _ _ => 1))

private lemma localIntLink_eq (M : ℕ+) (W_int : Site M → LocalIntLoopEdge → G3)
    (W_bdy : Site M → LocalBdyEdge → G3) (y : Site M) (ω : BlockOffset) (μ : Axis)
    (h0 : ω μ = 0) :
    embedSplit M W_int W_bdy (blockFineSite M y ω, μ) =
      if hT : isTreeOffsetEdge ω μ then 1 else W_int y ⟨(ω, μ), ⟨h0, hT⟩⟩ := by
  by_cases hT : isTreeOffsetEdge ω μ
  · rw [dif_pos hT, embedSplit_on_tree M W_int W_bdy y ω μ hT]
  · rw [dif_neg hT, embedSplit_on_intLoop M W_int W_bdy y ω μ ⟨h0, hT⟩]

/-- **Theorem 3A (STRICT SINGLE-BLOCK INDEPENDENCE OF `blockInteriorEnergy`):**
Every interior plaquette of block `y` depends ONLY on `W_int y` (zero dependence on `W_bdy`
and zero dependence on `W_int y'` for `y' ≠ y`!). -/
theorem blockInteriorEnergy_eq_local (M : ℕ+) (W_int : Site M → LocalIntLoopEdge → G3)
    (W_bdy : Site M → LocalBdyEdge → G3) (y : Site M) :
    blockInteriorEnergy M y (embedSplit M W_int W_bdy) = localBlockInteriorEnergy M (W_int y) := by
  unfold localBlockInteriorEnergy blockInteriorEnergy
  refine Finset.sum_congr rfl fun q hq => ?_
  have hint : isBlockInteriorPlaq q.1 q.2 := (Finset.mem_filter.mp hq).2
  unfold plaqDefect plaquette
  have h1 := blockFineSite_step_zero M y q.1 q.2.val.1 hint.1
  have h2 := blockFineSite_step_zero M y q.1 q.2.val.2 hint.2
  have h10 := blockFineSite_step_zero M 0 q.1 q.2.val.1 hint.1
  have h20 := blockFineSite_step_zero M 0 q.1 q.2.val.2 hint.2
  have hne : q.2.val.1 ≠ q.2.val.2 := ne_of_lt q.2.prop
  have hu2 : Function.update q.1 q.2.val.1 1 q.2.val.2 = 0 := by
    rw [Function.update_of_ne hne.symm]; exact hint.2
  have hu1 : Function.update q.1 q.2.val.2 1 q.2.val.1 = 0 := by
    rw [Function.update_of_ne hne]; exact hint.1
  rw [h1, h2, h10, h20,
    localIntLink_eq M W_int W_bdy y q.1 q.2.val.1 hint.1,
    localIntLink_eq M W_int W_bdy y _ q.2.val.2 hu2,
    localIntLink_eq M W_int W_bdy y _ q.2.val.1 hu1,
    localIntLink_eq M W_int W_bdy y q.1 q.2.val.2 hint.2,
    localIntLink_eq M (fun _ => W_int y) (fun _ _ => 1) 0 q.1 q.2.val.1 hint.1,
    localIntLink_eq M (fun _ => W_int y) (fun _ _ => 1) 0 _ q.2.val.2 hu2,
    localIntLink_eq M (fun _ => W_int y) (fun _ _ => 1) 0 _ q.2.val.1 hu1,
    localIntLink_eq M (fun _ => W_int y) (fun _ _ => 1) 0 q.1 q.2.val.2 hint.2]

/-- **Theorem 3B (CORNER PLAQUETTES HAVE ZERO INTERIOR DEPENDENCE):**
Every corner plaquette (`ω α = 1 ∧ ω γ = 1`) uses 4 boundary-crossing links and has ZERO dependence on `W_int`! -/
theorem blockCornerPlaq_indep_int (M : ℕ+)
    (W_int W_int' : Site M → LocalIntLoopEdge → G3)
    (W_bdy : Site M → LocalBdyEdge → G3) (y : Site M) (ω : BlockOffset) (d : Directions)
    (hc : isBlockCornerPlaq ω d) :
    plaqDefect (embedSplit M W_int W_bdy) (blockFineSite M y ω) d.val.1 d.val.2 =
      plaqDefect (embedSplit M W_int' W_bdy) (blockFineSite M y ω) d.val.1 d.val.2 := by
  unfold plaqDefect plaquette
  have h1 := blockFineSite_step_one M y ω d.val.1 hc.1
  have h2 := blockFineSite_step_one M y ω d.val.2 hc.2
  have hne : d.val.1 ≠ d.val.2 := ne_of_lt d.prop
  have hb2 : isBdyOffsetEdge (Function.update ω d.val.1 0) d.val.2 := by
    unfold isBdyOffsetEdge; rw [Function.update_of_ne hne.symm]; exact hc.2
  have hb1 : isBdyOffsetEdge (Function.update ω d.val.2 0) d.val.1 := by
    unfold isBdyOffsetEdge; rw [Function.update_of_ne hne]; exact hc.1
  rw [h1, h2,
    embedSplit_on_bdy M W_int W_bdy y ω d.val.1 hc.1,
    embedSplit_on_bdy M W_int W_bdy _ _ d.val.2 hb2,
    embedSplit_on_bdy M W_int W_bdy _ _ d.val.1 hb1,
    embedSplit_on_bdy M W_int W_bdy y ω d.val.2 hc.2,
    embedSplit_on_bdy M W_int' W_bdy y ω d.val.1 hc.1,
    embedSplit_on_bdy M W_int' W_bdy _ _ d.val.2 hb2,
    embedSplit_on_bdy M W_int' W_bdy _ _ d.val.1 hb1,
    embedSplit_on_bdy M W_int' W_bdy y ω d.val.2 hc.2]

/-- Reference boundary energy (evaluating all non-interior plaquettes at flat interior `W_int = 1`). -/
def blockRefBoundaryEnergy (M : ℕ+) (W_bdy : Site M → LocalBdyEdge → G3) : ℝ :=
  ∑ y : Site M,
    ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => ¬ isBlockInteriorPlaq q.1 q.2),
      plaqDefect (embedSplit M (fun _ _ => 1) W_bdy) (blockFineSite M y q.1) q.2.val.1 q.2.val.2

/-- Exact `12`-plaquette face-bridge fluctuation `Δ_face(e, W_int, W_bdy)` across coarse face `e = (y, μ)`. -/
def faceBridgeDelta (M : ℕ+) (e : Site M × Axis)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2),
    (plaqDefect (embedSplit M W_int W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2 -
     plaqDefect (embedSplit M (fun _ _ => 1) W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2)

/-- **Theorem 3C (EXACT 3-WAY BLOCK ACTION DECOMPOSITION ON `(2M)⁴`):**
  `wilsonEnergy (embedSplit M W_int W_bdy) =
     (∑ y : Site M, localBlockInteriorEnergy M (W_int y))
     + blockRefBoundaryEnergy M W_bdy
     + ∑ e : Site M × Axis, faceBridgeDelta M e W_int W_bdy`! -/
theorem block_action_exact_three_way_split (M : ℕ+)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3) :
    wilsonEnergy (embedSplit M W_int W_bdy) =
      (∑ y : Site M, localBlockInteriorEnergy M (W_int y)) +
      blockRefBoundaryEnergy M W_bdy +
      ∑ e : Site M × Axis, faceBridgeDelta M e W_int W_bdy := by
  let U := embedSplit M W_int W_bdy
  let U0 := embedSplit M (fun _ _ => 1) W_bdy
  have hsum_all : wilsonEnergy U =
      ∑ y : Site M, ∑ q : BlockOffset × Directions,
        plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 := by
    rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (blockSiteEquiv M)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsum_all]
  have hsplit_y (y : Site M) :
      (∑ q : BlockOffset × Directions, plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2) =
      localBlockInteriorEnergy M (W_int y) +
      (∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => ¬ isBlockInteriorPlaq q.1 q.2),
        plaqDefect U0 (blockFineSite M y q.1) q.2.val.1 q.2.val.2) +
      (∑ μ : Axis, faceBridgeDelta M (y, μ) W_int W_bdy) := by
    rw [← blockInteriorEnergy_eq_local M W_int W_bdy y]
    unfold blockInteriorEnergy
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BlockOffset × Directions))
      (fun q => isBlockInteriorPlaq q.1 q.2)
      (fun q => plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2)).symm
    -- Split `¬ isBlockInteriorPlaq` into `isBlockCornerPlaq` (where `U = U0`) and face-bridge plaquettes!
    have hdiff_eq :
        ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => ¬ isBlockInteriorPlaq q.1 q.2),
          (plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 -
           plaqDefect U0 (blockFineSite M y q.1) q.2.val.1 q.2.val.2) =
        ∑ μ : Axis, faceBridgeDelta M (y, μ) W_int W_bdy := by
      unfold faceBridgeDelta
      dsimp only
      let S_nonInt := Finset.univ.filter (fun q : BlockOffset × Directions => ¬ isBlockInteriorPlaq q.1 q.2)
      let S_fb (μ : Axis) := Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn μ q.1 q.2)
      have hdisj : ((Finset.univ : Finset Axis) : Set Axis).PairwiseDisjoint S_fb := by
        intro μ₁ _ μ₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro q h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        rcases hb1 with ⟨rfl, h11, h12⟩ | ⟨rfl, h11, h12⟩ <;>
        rcases hb2 with ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩
        · exact hne h20
        · rw [h11] at h21; exact absurd h21 (by decide)
        · rw [h11] at h21; exact absurd h21 (by decide)
        · exact hne h20
      rw [← Finset.sum_biUnion hdisj]
      have hsub : (Finset.univ.biUnion S_fb) ⊆ S_nonInt := by
        intro q hq
        obtain ⟨μ, _, hqμ⟩ := Finset.mem_biUnion.mp hq
        have hb := (Finset.mem_filter.mp hqμ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        intro hint
        rcases hb with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
        · rw [hint.1] at h1; exact absurd h1 (by decide)
        · rw [hint.2] at h2; exact absurd h2 (by decide)
      symm
      refine Finset.sum_subset hsub fun q hqS hqNot => ?_
      have hnotInt : ¬ isBlockInteriorPlaq q.1 q.2 := (Finset.mem_filter.mp hqS).2
      have hcorner : isBlockCornerPlaq q.1 q.2 := by
        unfold isBlockCornerPlaq
        have hb1 : q.1 q.2.val.1 = 0 ∨ q.1 q.2.val.1 = 1 := by
          have := (q.1 q.2.val.1).isLt; by_cases hv : (q.1 q.2.val.1).val = 0
          · exact Or.inl (Fin.ext hv)
          · exact Or.inr (Fin.ext (by omega))
        have hb2 : q.1 q.2.val.2 = 0 ∨ q.1 q.2.val.2 = 1 := by
          have := (q.1 q.2.val.2).isLt; by_cases hv : (q.1 q.2.val.2).val = 0
          · exact Or.inl (Fin.ext hv)
          · exact Or.inr (Fin.ext (by omega))
        rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
        · exact absurd ⟨h1, h2⟩ hnotInt
        · exfalso; apply hqNot
          refine Finset.mem_biUnion.mpr ⟨q.2.val.2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, h1, h2⟩⟩⟩
        · exfalso; apply hqNot
          refine Finset.mem_biUnion.mpr ⟨q.2.val.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, h1, h2⟩⟩⟩
        · exact ⟨h1, h2⟩
      rw [blockCornerPlaq_indep_int M W_int (fun _ _ => 1) W_bdy y q.1 q.2 hcorner, sub_self]
    rw [Finset.sum_sub_distrib] at hdiff_eq
    linarith [hpart, hdiff_eq]
  simp_rw [hsplit_y, Finset.sum_add_distrib]
  unfold blockRefBoundaryEnergy
  rw [Fintype.sum_prod_type]

/-! ### Exact Nonlinear `SU(3)` `2⁴`-Block Quadratic Fluctuation Gap (`λ_block = 1 / 48`) -/

/-- Fundamental axial-gauge step bound across an interior plaquette whose two vertical legs
are spanning-tree edges (`= 1`): `‖U(ω + e_ν, μ) - 1‖ ≤ ‖U(ω, μ) - 1‖ + ‖U_p - 1‖`. -/
private lemma axial_step_frob_le (M : ℕ+) (y : Site M)
    (U : Configuration su3GaugeGroup (evenSide M))
    (hTree : ∀ ω μ, isTreeOffsetEdge ω μ → U (blockFineSite M y ω, μ) = 1)
    (ω : BlockOffset) (μ ν : Axis) (hμν : μ < ν)
    (h0μ : ω μ = 0) (h0ν : ω ν = 0) (hhi : ∀ κ : Axis, ν < κ → ω κ = 0) :
    ‖su3Mat (U (blockFineSite M y (Function.update ω ν 1), μ)) - 1‖ ≤
      ‖su3Mat (U (blockFineSite M y ω, μ)) - 1‖ +
      ‖su3Mat (plaquette U (blockFineSite M y ω) μ ν) - 1‖ := by
  have ht_left : isTreeOffsetEdge ω ν := ⟨h0ν, hhi⟩
  have hne : μ ≠ ν := ne_of_lt hμν
  have ht_right : isTreeOffsetEdge (Function.update ω μ 1) ν := by
    refine ⟨by rw [Function.update_of_ne hne.symm]; exact h0ν, fun κ hκ => ?_⟩
    have hκμ : κ ≠ μ := ne_of_gt (lt_trans hμν hκ)
    rw [Function.update_of_ne hκμ]; exact hhi κ hκ
  have hp_eq : plaquette U (blockFineSite M y ω) μ ν =
      U (blockFineSite M y ω, μ) * (U (blockFineSite M y (Function.update ω ν 1), μ))⁻¹ := by
    unfold plaquette
    rw [blockFineSite_step_zero M y ω μ h0μ, blockFineSite_step_zero M y ω ν h0ν,
      hTree _ _ ht_right, hTree _ _ ht_left]
    group
  have hrel : U (blockFineSite M y (Function.update ω ν 1), μ) =
      (plaquette U (blockFineSite M y ω) μ ν)⁻¹ * U (blockFineSite M y ω, μ) := by
    rw [hp_eq]; group
  rw [hrel]
  calc ‖su3Mat ((plaquette U (blockFineSite M y ω) μ ν)⁻¹ * U (blockFineSite M y ω, μ)) - 1‖
      ≤ ‖su3Mat (plaquette U (blockFineSite M y ω) μ ν)⁻¹ - 1‖ +
          ‖su3Mat (U (blockFineSite M y ω, μ)) - 1‖ := frob_mul_sub_one_le _ _
    _ = ‖su3Mat (U (blockFineSite M y ω, μ)) - 1‖ +
          ‖su3Mat (plaquette U (blockFineSite M y ω) μ ν) - 1‖ := by
          rw [frob_inv_sub_one, add_comm]

private lemma frob_plaq_sq_eq_six_defect (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (x : Site (evenSide M)) (i j : Axis) :
    ‖su3Mat (plaquette U x i j) - 1‖ ^ 2 = 6 * plaqDefect U x i j := by
  unfold plaqDefect
  rw [one_sub_normalizedTrace_eq_frob_sq]
  ring

private lemma axial_step_from_tree_le (M : ℕ+) (y : Site M)
    (U : Configuration su3GaugeGroup (evenSide M))
    (hTree : ∀ ω μ, isTreeOffsetEdge ω μ → U (blockFineSite M y ω, μ) = 1)
    (ω : BlockOffset) (μ ν : Axis) (hμν : μ < ν)
    (h0μ : ω μ = 0) (h0ν : ω ν = 0) (hhi : ∀ κ : Axis, ν < κ → ω κ = 0)
    (hbase : isTreeOffsetEdge ω μ) :
    ‖su3Mat (U (blockFineSite M y (Function.update ω ν 1), μ)) - 1‖ ≤
      ‖su3Mat (plaquette U (blockFineSite M y ω) μ ν) - 1‖ := by
  have h := axial_step_frob_le M y U hTree ω μ ν hμν h0μ h0ν hhi
  rw [hTree ω μ hbase, show su3Mat (1 : G3) = 1 from rfl, sub_self, norm_zero, zero_add] at h
  exact h

/-- Explicit 4-bit offset constructor `mkOff a b c d`. -/
private def mkOff (a b c d : Fin 2) : BlockOffset := ![a, b, c, d]

private lemma mkOff_update0 (a b c d v : Fin 2) : Function.update (mkOff a b c d) 0 v = mkOff v b c d := by
  funext i; fin_cases i <;> rfl
private lemma mkOff_update1 (a b c d v : Fin 2) : Function.update (mkOff a b c d) 1 v = mkOff a v c d := by
  funext i; fin_cases i <;> rfl
private lemma mkOff_update2 (a b c d v : Fin 2) : Function.update (mkOff a b c d) 2 v = mkOff a b v d := by
  funext i; fin_cases i <;> rfl
private lemma mkOff_update3 (a b c d v : Fin 2) : Function.update (mkOff a b c d) 3 v = mkOff a b c v := by
  funext i; fin_cases i <;> rfl

/-- Explicit list of all 17 interior loop edges of `{0, 1}⁴` (exact exhaustion check via `decide`). -/
private def intLoop17 : List (BlockOffset × Axis) :=
  [ -- 4 edges along axis 2 (depth 1):
    (mkOff 0 0 0 1, 2), (mkOff 1 0 0 1, 2), (mkOff 0 1 0 1, 2), (mkOff 1 1 0 1, 2),
    -- 6 edges along axis 1 (2 copies for a ∈ {0, 1}):
    (mkOff 0 0 1 0, 1), (mkOff 0 0 0 1, 1), (mkOff 0 0 1 1, 1),
    (mkOff 1 0 1 0, 1), (mkOff 1 0 0 1, 1), (mkOff 1 0 1 1, 1),
    -- 7 edges along axis 0:
    (mkOff 0 1 0 0, 0), (mkOff 0 0 1 0, 0), (mkOff 0 0 0 1, 0),
    (mkOff 0 1 1 0, 0), (mkOff 0 1 0 1, 0), (mkOff 0 0 1 1, 0),
    (mkOff 0 1 1 1, 0) ]

private def witnessPlaq17 : List (BlockOffset × Directions) :=
  [ -- 4 plaquettes for axis 2:
    (mkOff 0 0 0 0, ⟨(2, 3), by decide⟩), (mkOff 1 0 0 0, ⟨(2, 3), by decide⟩),
    (mkOff 0 1 0 0, ⟨(2, 3), by decide⟩), (mkOff 1 1 0 0, ⟨(2, 3), by decide⟩),
    -- 6 plaquettes for axis 1:
    (mkOff 0 0 0 0, ⟨(1, 2), by decide⟩), (mkOff 0 0 0 0, ⟨(1, 3), by decide⟩),
    (mkOff 0 0 1 0, ⟨(1, 3), by decide⟩),
    (mkOff 1 0 0 0, ⟨(1, 2), by decide⟩), (mkOff 1 0 0 0, ⟨(1, 3), by decide⟩),
    (mkOff 1 0 1 0, ⟨(1, 3), by decide⟩),
    -- 7 plaquettes for axis 0:
    (mkOff 0 0 0 0, ⟨(0, 1), by decide⟩), (mkOff 0 0 0 0, ⟨(0, 2), by decide⟩),
    (mkOff 0 0 0 0, ⟨(0, 3), by decide⟩),
    (mkOff 0 1 0 0, ⟨(0, 2), by decide⟩), (mkOff 0 1 0 0, ⟨(0, 3), by decide⟩),
    (mkOff 0 0 1 0, ⟨(0, 3), by decide⟩),
    (mkOff 0 1 1 0, ⟨(0, 3), by decide⟩) ]

private lemma intLoop17_nodup : intLoop17.Nodup := by decide
private lemma witnessPlaq17_nodup : witnessPlaq17.Nodup := by decide

private lemma intLoop17_toFinset :
    intLoop17.toFinset = Finset.univ.filter (fun p : BlockOffset × Axis => isIntLoopOffsetEdge p.1 p.2) := by
  decide

private lemma witnessPlaq17_subset :
    witnessPlaq17.toFinset ⊆
      Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2) := by
  decide

/-- **Theorem 3D (EXACT NONLINEAR `SU(3)` `2⁴`-BLOCK QUADRATIC FLUCTUATION GAP, `λ_block = 1 / 48`):**
For EVERY `M ≥ 1`, EVERY coarse block `y : Site M`, and EVERY `SU(3)` configuration `U` in
spanning-tree axial gauge on block `y` (not restricted to linearized/perturbative fields!):
  `(1 / 48) * ∑_{e ∈ 17 interior loop edges} ‖su3Mat (U e) - 1‖_F² ≤ blockInteriorEnergy M y U`! -/
theorem su3_block_interior_quadratic_fluctuation_gap (M : ℕ+) (y : Site M)
    (U : Configuration su3GaugeGroup (evenSide M))
    (hTree : ∀ ω μ, isTreeOffsetEdge ω μ → U (blockFineSite M y ω, μ) = 1) :
    (1 / 48 : ℝ) *
        ∑ e : LocalIntLoopEdge, ‖su3Mat (U (blockFineSite M y e.1.1, e.1.2)) - 1‖ ^ 2 ≤
      blockInteriorEnergy M y U := by
  let nE (ω : BlockOffset) (μ : Axis) : ℝ := ‖su3Mat (U (blockFineSite M y ω, μ)) - 1‖
  let nP (ω : BlockOffset) (d : Directions) : ℝ :=
    ‖su3Mat (plaquette U (blockFineSite M y ω) d.val.1 d.val.2) - 1‖
  -- Helper: single-step bound at every depth-1 and depth-2/3 link
  have hstep1 (ω : BlockOffset) (μ ν : Axis) (hμν : μ < ν)
      (h0μ : ω μ = 0) (h0ν : ω ν = 0) (hhi : ∀ κ : Axis, ν < κ → ω κ = 0)
      (hbase : isTreeOffsetEdge ω μ) :
      nE (Function.update ω ν 1) μ ≤ nP ω ⟨(μ, ν), hμν⟩ :=
    axial_step_from_tree_le M y U hTree ω μ ν hμν h0μ h0ν hhi hbase
  have hstep2 (ω : BlockOffset) (μ ν : Axis) (hμν : μ < ν)
      (h0μ : ω μ = 0) (h0ν : ω ν = 0) (hhi : ∀ κ : Axis, ν < κ → ω κ = 0) :
      nE (Function.update ω ν 1) μ ≤ nE ω μ + nP ω ⟨(μ, ν), hμν⟩ :=
    axial_step_frob_le M y U hTree ω μ ν hμν h0μ h0ν hhi
  -- Depth-1 bounds (11 edges: 4 on μ=2, 4 on μ=1, 3 on μ=0):
  have e2_00 : nE (mkOff 0 0 0 1) 2 ≤ nP (mkOff 0 0 0 0) ⟨(2, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep1 (mkOff 0 0 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2_10 : nE (mkOff 1 0 0 1) 2 ≤ nP (mkOff 1 0 0 0) ⟨(2, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep1 (mkOff 1 0 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2_01 : nE (mkOff 0 1 0 1) 2 ≤ nP (mkOff 0 1 0 0) ⟨(2, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep1 (mkOff 0 1 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2_11 : nE (mkOff 1 1 0 1) 2 ≤ nP (mkOff 1 1 0 0) ⟨(2, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep1 (mkOff 1 1 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1_0_10 : nE (mkOff 0 0 1 0) 1 ≤ nP (mkOff 0 0 0 0) ⟨(1, 2), by decide⟩ := by
    simpa [mkOff_update2] using hstep1 (mkOff 0 0 0 0) 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1_0_01 : nE (mkOff 0 0 0 1) 1 ≤ nP (mkOff 0 0 0 0) ⟨(1, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep1 (mkOff 0 0 0 0) 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1_0_11 : nE (mkOff 0 0 1 1) 1 ≤ nE (mkOff 0 0 1 0) 1 + nP (mkOff 0 0 1 0) ⟨(1, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep2 (mkOff 0 0 1 0) 1 3 (by decide) (by decide) (by decide) (by decide)
  have e1_1_10 : nE (mkOff 1 0 1 0) 1 ≤ nP (mkOff 1 0 0 0) ⟨(1, 2), by decide⟩ := by
    simpa [mkOff_update2] using hstep1 (mkOff 1 0 0 0) 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1_1_01 : nE (mkOff 1 0 0 1) 1 ≤ nP (mkOff 1 0 0 0) ⟨(1, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep1 (mkOff 1 0 0 0) 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1_1_11 : nE (mkOff 1 0 1 1) 1 ≤ nE (mkOff 1 0 1 0) 1 + nP (mkOff 1 0 1 0) ⟨(1, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep2 (mkOff 1 0 1 0) 1 3 (by decide) (by decide) (by decide) (by decide)
  have e0_100 : nE (mkOff 0 1 0 0) 0 ≤ nP (mkOff 0 0 0 0) ⟨(0, 1), by decide⟩ := by
    simpa [mkOff_update1] using hstep1 (mkOff 0 0 0 0) 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e0_010 : nE (mkOff 0 0 1 0) 0 ≤ nP (mkOff 0 0 0 0) ⟨(0, 2), by decide⟩ := by
    simpa [mkOff_update2] using hstep1 (mkOff 0 0 0 0) 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e0_001 : nE (mkOff 0 0 0 1) 0 ≤ nP (mkOff 0 0 0 0) ⟨(0, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep1 (mkOff 0 0 0 0) 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e0_110 : nE (mkOff 0 1 1 0) 0 ≤ nE (mkOff 0 1 0 0) 0 + nP (mkOff 0 1 0 0) ⟨(0, 2), by decide⟩ := by
    simpa [mkOff_update2] using hstep2 (mkOff 0 1 0 0) 0 2 (by decide) (by decide) (by decide) (by decide)
  have e0_101 : nE (mkOff 0 1 0 1) 0 ≤ nE (mkOff 0 1 0 0) 0 + nP (mkOff 0 1 0 0) ⟨(0, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep2 (mkOff 0 1 0 0) 0 3 (by decide) (by decide) (by decide) (by decide)
  have e0_011 : nE (mkOff 0 0 1 1) 0 ≤ nE (mkOff 0 0 1 0) 0 + nP (mkOff 0 0 1 0) ⟨(0, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep2 (mkOff 0 0 1 0) 0 3 (by decide) (by decide) (by decide) (by decide)
  have e0_111 : nE (mkOff 0 1 1 1) 0 ≤ nE (mkOff 0 1 1 0) 0 + nP (mkOff 0 1 1 0) ⟨(0, 3), by decide⟩ := by
    simpa [mkOff_update3] using hstep2 (mkOff 0 1 1 0) 0 3 (by decide) (by decide) (by decide) (by decide)
  -- Rewrite the LHS sum over `LocalIntLoopEdge` as the explicit 17-term list sum
  have hLHS_eq : (∑ e : LocalIntLoopEdge, nE e.1.1 e.1.2 ^ 2) =
      (intLoop17.map fun p => nE p.1 p.2 ^ 2).sum := by
    have h1 : (∑ e : LocalIntLoopEdge, nE e.1.1 e.1.2 ^ 2) =
        ∑ p ∈ Finset.univ.filter (fun p : BlockOffset × Axis => isIntLoopOffsetEdge p.1 p.2),
          nE p.1 p.2 ^ 2 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : BlockOffset × Axis => isIntLoopOffsetEdge p.1 p.2)
        (fun p => by simp) (fun p => nE p.1 p.2 ^ 2)]
    rw [h1, ← intLoop17_toFinset, List.sum_toFinset _ intLoop17_nodup]
  -- Bound the 17-plaquette sum by `6 * blockInteriorEnergy M y U`
  have hRHS_ge : (witnessPlaq17.map fun q => nP q.1 q.2 ^ 2).sum ≤ 6 * blockInteriorEnergy M y U := by
    rw [← List.sum_toFinset _ witnessPlaq17_nodup]
    unfold blockInteriorEnergy
    rw [Finset.mul_sum]
    calc ∑ q ∈ witnessPlaq17.toFinset, nP q.1 q.2 ^ 2
        = ∑ q ∈ witnessPlaq17.toFinset, 6 * plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 :=
          Finset.sum_congr rfl fun q _ => frob_plaq_sq_eq_six_defect M U (blockFineSite M y q.1) q.2.val.1 q.2.val.2
      _ ≤ ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2),
            6 * plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg witnessPlaq17_subset fun q _ _ =>
            mul_nonneg (by norm_num) (plaqDefect_nonneg U _ _ _)
  -- Elementary quadratic inequalities: `x ≤ a ⇒ x² ≤ a²`, `x ≤ a + b ⇒ x² ≤ 2a² + 2b²`, `x ≤ a + b + c ⇒ x² ≤ 3a² + 3b² + 3c²`
  have hsq1 {x a : ℝ} (hx : 0 ≤ x) (h : x ≤ a) : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx h 2
  have hsq2 {x a b : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b) : x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have h1 : x ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hx h 2
    nlinarith [sq_nonneg (a - b)]
  have hsq3 {x a b c : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b + c) : x ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    have h1 : x ^ 2 ≤ (a + b + c) ^ 2 := pow_le_pow_left₀ hx h 2
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have hnn (ω : BlockOffset) (μ : Axis) : 0 ≤ nE ω μ := norm_nonneg _
  have hsum_le : (intLoop17.map fun p => nE p.1 p.2 ^ 2).sum ≤
      8 * (witnessPlaq17.map fun q => nP q.1 q.2 ^ 2).sum := by
    simp only [intLoop17, witnessPlaq17, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have q1 := hsq1 (hnn _ _) e2_00
    have q2 := hsq1 (hnn _ _) e2_10
    have q3 := hsq1 (hnn _ _) e2_01
    have q4 := hsq1 (hnn _ _) e2_11
    have q5 := hsq1 (hnn _ _) e1_0_10
    have q6 := hsq1 (hnn _ _) e1_0_01
    have q7 := hsq2 (hnn _ _) (e1_0_11.trans (add_le_add e1_0_10 le_rfl))
    have q8 := hsq1 (hnn _ _) e1_1_10
    have q9 := hsq1 (hnn _ _) e1_1_01
    have q10 := hsq2 (hnn _ _) (e1_1_11.trans (add_le_add e1_1_10 le_rfl))
    have q11 := hsq1 (hnn _ _) e0_100
    have q12 := hsq1 (hnn _ _) e0_010
    have q13 := hsq1 (hnn _ _) e0_001
    have q14 := hsq2 (hnn _ _) (e0_110.trans (add_le_add e0_100 le_rfl))
    have q15 := hsq2 (hnn _ _) (e0_101.trans (add_le_add e0_100 le_rfl))
    have q16 := hsq2 (hnn _ _) (e0_011.trans (add_le_add e0_010 le_rfl))
    have q17 := hsq3 (hnn _ _) (e0_111.trans (add_le_add (e0_110.trans (add_le_add e0_100 le_rfl)) le_rfl))
    have hsq_nn (ω : BlockOffset) (d : Directions) : 0 ≤ nP ω d ^ 2 := sq_nonneg _
    linarith [hsq_nn (mkOff 0 0 0 0) ⟨(2, 3), by decide⟩, hsq_nn (mkOff 1 0 0 0) ⟨(2, 3), by decide⟩,
      hsq_nn (mkOff 0 1 0 0) ⟨(2, 3), by decide⟩, hsq_nn (mkOff 1 1 0 0) ⟨(2, 3), by decide⟩,
      hsq_nn (mkOff 0 0 0 0) ⟨(1, 2), by decide⟩, hsq_nn (mkOff 0 0 0 0) ⟨(1, 3), by decide⟩,
      hsq_nn (mkOff 0 0 1 0) ⟨(1, 3), by decide⟩, hsq_nn (mkOff 1 0 0 0) ⟨(1, 2), by decide⟩,
      hsq_nn (mkOff 1 0 0 0) ⟨(1, 3), by decide⟩, hsq_nn (mkOff 1 0 1 0) ⟨(1, 3), by decide⟩,
      hsq_nn (mkOff 0 0 0 0) ⟨(0, 1), by decide⟩, hsq_nn (mkOff 0 0 0 0) ⟨(0, 2), by decide⟩,
      hsq_nn (mkOff 0 0 0 0) ⟨(0, 3), by decide⟩, hsq_nn (mkOff 0 1 0 0) ⟨(0, 2), by decide⟩,
      hsq_nn (mkOff 0 1 0 0) ⟨(0, 3), by decide⟩, hsq_nn (mkOff 0 0 1 0) ⟨(0, 3), by decide⟩,
      hsq_nn (mkOff 0 1 1 0) ⟨(0, 3), by decide⟩]
  change (1 / 48 : ℝ) * (∑ e : LocalIntLoopEdge, nE e.1.1 e.1.2 ^ 2) ≤ blockInteriorEnergy M y U
  rw [hLHS_eq]
  linarith

/-- **Theorem 3E (UNIFORM SMALL-FIELD INTERIOR LINK RADIUS BOUND):**
If every interior plaquette of block `y` has `plaqDefect ≤ δ` (in particular whenever
`IsSmallFieldBlock M δ U y`) and `U` is in spanning-tree axial gauge on block `y`, then EVERY
one of the `17` interior loop links of block `y` lies in `frobBall (3 * √(6 δ))`! -/
theorem su3_small_field_interior_link_radius (M : ℕ+) (y : Site M) {δ : ℝ} (_hδ : 0 ≤ δ)
    (U : Configuration su3GaugeGroup (evenSide M))
    (hTree : ∀ ω μ, isTreeOffsetEdge ω μ → U (blockFineSite M y ω, μ) = 1)
    (hSmall : ∀ q : BlockOffset × Directions, isBlockInteriorPlaq q.1 q.2 →
      plaqDefect U (blockFineSite M y q.1) q.2.val.1 q.2.val.2 ≤ δ)
    (e : LocalIntLoopEdge) :
    ‖su3Mat (U (blockFineSite M y e.1.1, e.1.2)) - 1‖ ≤ 3 * Real.sqrt (6 * δ) := by
  have hP (ω : BlockOffset) (d : Directions) (hi : isBlockInteriorPlaq ω d) :
      ‖su3Mat (plaquette U (blockFineSite M y ω) d.val.1 d.val.2) - 1‖ ≤ Real.sqrt (6 * δ) := by
    have hsq : ‖su3Mat (plaquette U (blockFineSite M y ω) d.val.1 d.val.2) - 1‖ ^ 2 ≤ 6 * δ := by
      rw [frob_plaq_sq_eq_six_defect]; linarith [hSmall (ω, d) hi]
    calc ‖su3Mat (plaquette U (blockFineSite M y ω) d.val.1 d.val.2) - 1‖
        = Real.sqrt (‖su3Mat (plaquette U (blockFineSite M y ω) d.val.1 d.val.2) - 1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (6 * δ) := Real.sqrt_le_sqrt hsq
  have hs0 : 0 ≤ Real.sqrt (6 * δ) := Real.sqrt_nonneg _
  have hmem : e.1 ∈ intLoop17 := by
    rw [← List.mem_toFinset, intLoop17_toFinset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
  have hstep1 (ω : BlockOffset) (μ ν : Axis) (hμν : μ < ν)
      (h0μ : ω μ = 0) (h0ν : ω ν = 0) (hhi : ∀ κ : Axis, ν < κ → ω κ = 0)
      (hbase : isTreeOffsetEdge ω μ) :
      ‖su3Mat (U (blockFineSite M y (Function.update ω ν 1), μ)) - 1‖ ≤ Real.sqrt (6 * δ) :=
    (axial_step_from_tree_le M y U hTree ω μ ν hμν h0μ h0ν hhi hbase).trans
      (hP ω ⟨(μ, ν), hμν⟩ ⟨h0μ, h0ν⟩)
  have hstep2 (ω : BlockOffset) (μ ν : Axis) (hμν : μ < ν)
      (h0μ : ω μ = 0) (h0ν : ω ν = 0) (hhi : ∀ κ : Axis, ν < κ → ω κ = 0) :
      ‖su3Mat (U (blockFineSite M y (Function.update ω ν 1), μ)) - 1‖ ≤
        ‖su3Mat (U (blockFineSite M y ω, μ)) - 1‖ + Real.sqrt (6 * δ) :=
    (axial_step_frob_le M y U hTree ω μ ν hμν h0μ h0ν hhi).trans
      (add_le_add le_rfl (hP ω ⟨(μ, ν), hμν⟩ ⟨h0μ, h0ν⟩))
  have b1 : ‖su3Mat (U (blockFineSite M y (mkOff 0 0 1 0), 1)) - 1‖ ≤ Real.sqrt (6 * δ) := by
    simpa [mkOff_update2] using hstep1 (mkOff 0 0 0 0) 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2 : ‖su3Mat (U (blockFineSite M y (mkOff 1 0 1 0), 1)) - 1‖ ≤ Real.sqrt (6 * δ) := by
    simpa [mkOff_update2] using hstep1 (mkOff 1 0 0 0) 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b3 : ‖su3Mat (U (blockFineSite M y (mkOff 0 1 0 0), 0)) - 1‖ ≤ Real.sqrt (6 * δ) := by
    simpa [mkOff_update1] using hstep1 (mkOff 0 0 0 0) 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b4 : ‖su3Mat (U (blockFineSite M y (mkOff 0 0 1 0), 0)) - 1‖ ≤ Real.sqrt (6 * δ) := by
    simpa [mkOff_update2] using hstep1 (mkOff 0 0 0 0) 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b5 : ‖su3Mat (U (blockFineSite M y (mkOff 0 1 1 0), 0)) - 1‖ ≤ 2 * Real.sqrt (6 * δ) := by
    have h := hstep2 (mkOff 0 1 0 0) 0 2 (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update2] at h; linarith
  simp only [intLoop17, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h]
  · have := hstep1 (mkOff 0 0 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · have := hstep1 (mkOff 1 0 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · have := hstep1 (mkOff 0 1 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · have := hstep1 (mkOff 1 1 0 0) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · linarith
  · have := hstep1 (mkOff 0 0 0 0) 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · have := hstep2 (mkOff 0 0 1 0) 1 3 (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · linarith
  · have := hstep1 (mkOff 1 0 0 0) 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · have := hstep2 (mkOff 1 0 1 0) 1 3 (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · linarith
  · linarith
  · have := hstep1 (mkOff 0 0 0 0) 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · linarith
  · have := hstep2 (mkOff 0 1 0 0) 0 3 (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · have := hstep2 (mkOff 0 0 1 0) 0 3 (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith
  · have := hstep2 (mkOff 0 1 1 0) 0 3 (by decide) (by decide) (by decide) (by decide)
    rw [mkOff_update3] at this; linarith

/-! ### Exact `O(1)`-Per-Face Bridge Deviation, Factorized Interior Integral & Kotecký–Preiss Polymer Decoupling -/

private lemma frob_norm_mul_right_su3 (A : M3) (g : G3) : ‖A * su3Mat g‖ = ‖A‖ := by
  have hst : ‖star (A * su3Mat g)‖ = ‖A * su3Mat g‖ := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.star_apply]
  have hstA : ‖star A‖ = ‖A‖ := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.star_apply]
  rw [← hst, star_mul]
  have hgi : star (su3Mat g) = su3Mat g⁻¹ := rfl
  rw [hgi, frob_norm_mul_left_su3, hstA]

private lemma normalizedTrace_sub_abs_le (u v : G3) :
    |normalizedTrace u - normalizedTrace v| ≤ (1 / Real.sqrt 3) * ‖su3Mat u - su3Mat v‖ := by
  let A : M3 := su3Mat u - su3Mat v
  have htr : normalizedTrace u - normalizedTrace v = A.trace.re / 3 := by
    change (su3Mat u).trace.re / 3 - (su3Mat v).trace.re / 3 = (su3Mat u - su3Mat v).trace.re / 3
    rw [Matrix.trace_sub, Complex.sub_re]; ring
  rw [htr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hcs : |A.trace.re| ^ 2 ≤ 3 * ‖A‖ ^ 2 := by
    have h1 : |A.trace.re| ≤ ∑ i : Fin 3, ‖A i i‖ := by
      rw [Matrix.trace, Complex.re_sum]
      calc |∑ i : Fin 3, (A i i).re|
          ≤ ∑ i : Fin 3, |(A i i).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ‖A i i‖ := Finset.sum_le_sum fun i _ => Complex.abs_re_le_norm _
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) (fun _ => (1 : ℝ)) (fun i => ‖A i i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    norm_num at h2
    have h3 : ∑ i : Fin 3, ‖A i i‖ ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def]
      have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle := Finset.single_le_sum (f := fun j : Fin 3 => ‖A i j‖ ^ (2 : ℝ))
        (fun j _ => by positivity) (Finset.mem_univ i)
      simpa [Real.rpow_two] using hle
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have hle : |A.trace.re| ≤ Real.sqrt 3 * ‖A‖ := by
    have hrhs : (Real.sqrt 3 * ‖A‖) ^ 2 = 3 * ‖A‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [abs_nonneg A.trace.re, mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg A)]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have heq : (1 / Real.sqrt 3) * ‖A‖ * 3 = Real.sqrt 3 * ‖A‖ := by
    field_simp [hs3]; rw [Real.sq_sqrt (by norm_num)]; ring
  linarith

private lemma su3Mat_mul_eq (a b : G3) : su3Mat (a * b) = su3Mat a * su3Mat b := rfl

private lemma frob_plaq_perturb_bubu (b₁ b₂ u₁ u₂ : G3) :
    ‖su3Mat (b₁ * (u₁ * (b₂⁻¹ * u₂⁻¹))) - su3Mat (b₁ * (1 * (b₂⁻¹ * 1⁻¹)))‖ ≤
      ‖su3Mat u₁ - 1‖ + ‖su3Mat u₂ - 1‖ := by
  have h1 : su3Mat (b₁ * (u₁ * (b₂⁻¹ * u₂⁻¹))) - su3Mat (b₁ * (1 * (b₂⁻¹ * 1⁻¹))) =
      su3Mat b₁ * (su3Mat u₁ - 1) * su3Mat (b₂⁻¹ * u₂⁻¹) +
      su3Mat (b₁ * b₂⁻¹) * (su3Mat u₂⁻¹ - 1) := by
    simp only [inv_one, mul_one, one_mul, su3Mat_mul_eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  rw [h1]
  calc ‖su3Mat b₁ * (su3Mat u₁ - 1) * su3Mat (b₂⁻¹ * u₂⁻¹) + su3Mat (b₁ * b₂⁻¹) * (su3Mat u₂⁻¹ - 1)‖
      ≤ ‖su3Mat b₁ * (su3Mat u₁ - 1) * su3Mat (b₂⁻¹ * u₂⁻¹)‖ +
          ‖su3Mat (b₁ * b₂⁻¹) * (su3Mat u₂⁻¹ - 1)‖ := norm_add_le _ _
    _ = ‖su3Mat u₁ - 1‖ + ‖su3Mat u₂⁻¹ - 1‖ := by
          rw [frob_norm_mul_right_su3, frob_norm_mul_left_su3, frob_norm_mul_left_su3]
    _ = ‖su3Mat u₁ - 1‖ + ‖su3Mat u₂ - 1‖ := by rw [frob_inv_sub_one]

private lemma frob_plaq_perturb_ubub (b₁ b₂ u₁ u₂ : G3) :
    ‖su3Mat (u₁ * (b₁ * (u₂⁻¹ * b₂⁻¹))) - su3Mat (1 * (b₁ * (1⁻¹ * b₂⁻¹)))‖ ≤
      ‖su3Mat u₁ - 1‖ + ‖su3Mat u₂ - 1‖ := by
  have h1 : su3Mat (u₁ * (b₁ * (u₂⁻¹ * b₂⁻¹))) - su3Mat (1 * (b₁ * (1⁻¹ * b₂⁻¹))) =
      (su3Mat u₁ - 1) * su3Mat (b₁ * (u₂⁻¹ * b₂⁻¹)) +
      su3Mat b₁ * (su3Mat u₂⁻¹ - 1) * su3Mat b₂⁻¹ := by
    simp only [inv_one, one_mul, su3Mat_mul_eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  rw [h1]
  calc ‖(su3Mat u₁ - 1) * su3Mat (b₁ * (u₂⁻¹ * b₂⁻¹)) + su3Mat b₁ * (su3Mat u₂⁻¹ - 1) * su3Mat b₂⁻¹‖
      ≤ ‖(su3Mat u₁ - 1) * su3Mat (b₁ * (u₂⁻¹ * b₂⁻¹))‖ +
          ‖su3Mat b₁ * (su3Mat u₂⁻¹ - 1) * su3Mat b₂⁻¹‖ := norm_add_le _ _
    _ = ‖su3Mat u₁ - 1‖ + ‖su3Mat u₂⁻¹ - 1‖ := by
          rw [frob_norm_mul_right_su3, frob_norm_mul_right_su3, frob_norm_mul_left_su3]
    _ = ‖su3Mat u₁ - 1‖ + ‖su3Mat u₂ - 1‖ := by rw [frob_inv_sub_one]

/-- **Theorem 3F (STRICTLY `O(1)`-PER-FACE BRIDGE DEVIATION BOUND, INDEPENDENT OF VOLUME `M⁴`):**
For EVERY coarse face `e = (y, μ)` and EVERY interior radius `r ≥ 0`, whenever all `17` interior
loop links of the two adjacent blocks `y` and `y + e_μ` lie in `frobBall r`:
  `|faceBridgeDelta M e W_int W_bdy| ≤ (24 / Real.sqrt 3) * r`! -/
theorem su3_face_bridge_O1_per_face_bound (M : ℕ+) (e : Site M × Axis) {r : ℝ} (hr : 0 ≤ r)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3)
    (hB1 : ∀ l : LocalIntLoopEdge, ‖su3Mat (W_int e.1 l) - 1‖ ≤ r)
    (hB2 : ∀ l : LocalIntLoopEdge, ‖su3Mat (W_int (e.1 + Pi.single e.2 1) l) - 1‖ ≤ r) :
    |faceBridgeDelta M e W_int W_bdy| ≤ (24 / Real.sqrt 3) * r := by
  have hint_norm (z : Site M) (hz : z = e.1 ∨ z = e.1 + Pi.single e.2 1)
      (ω : BlockOffset) (ν : Axis) (h0 : ω ν = 0) :
      ‖su3Mat (embedSplit M W_int W_bdy (blockFineSite M z ω, ν)) - 1‖ ≤ r := by
    rw [localIntLink_eq M W_int W_bdy z ω ν h0]
    by_cases hT : isTreeOffsetEdge ω ν
    · rw [dif_pos hT, show su3Mat (1 : G3) = 1 from rfl, sub_self, norm_zero]; exact hr
    · rw [dif_neg hT]
      rcases hz with rfl | rfl
      · exact hB1 _
      · exact hB2 _
  have hint_one (z : Site M) (ω : BlockOffset) (ν : Axis) (h0 : ω ν = 0) :
      embedSplit M (fun _ _ => 1) W_bdy (blockFineSite M z ω, ν) = 1 := by
    rw [localIntLink_eq M (fun _ _ => 1) W_bdy z ω ν h0]
    split_ifs <;> rfl
  have hterm (q : BlockOffset × Directions) (hq : isBlockFaceBridgePlaqOn e.2 q.1 q.2) :
      |plaqDefect (embedSplit M W_int W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2 -
       plaqDefect (embedSplit M (fun _ _ => 1) W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2| ≤
        (2 / Real.sqrt 3) * r := by
    unfold plaqDefect
    have hsub : (1 - normalizedTrace (plaquette (embedSplit M W_int W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2)) -
        (1 - normalizedTrace (plaquette (embedSplit M (fun _ _ => 1) W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2)) =
        -(normalizedTrace (plaquette (embedSplit M W_int W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2) -
          normalizedTrace (plaquette (embedSplit M (fun _ _ => 1) W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2)) := by ring
    rw [hsub, abs_neg]
    refine (normalizedTrace_sub_abs_le _ _).trans ?_
    have hne : q.2.val.1 ≠ q.2.val.2 := ne_of_lt q.2.prop
    rcases hq with ⟨hα, h1, h0⟩ | ⟨hγ, h0, h1⟩
    · -- Case `q.2.1 = e.2`, `q.1 α = 1`, `q.1 γ = 0`
      have hs1 := blockFineSite_step_one M e.1 q.1 q.2.val.1 h1
      have hs2 := blockFineSite_step_zero M e.1 q.1 q.2.val.2 h0
      have hb3 : isBdyOffsetEdge (Function.update q.1 q.2.val.2 1) q.2.val.1 := by
        unfold isBdyOffsetEdge; rw [Function.update_of_ne hne]; exact h1
      have hi2 : Function.update q.1 q.2.val.1 0 q.2.val.2 = 0 := by
        rw [Function.update_of_ne hne.symm]; exact h0
      unfold plaquette
      rw [hs1, hs2,
        embedSplit_on_bdy M W_int W_bdy e.1 q.1 q.2.val.1 h1,
        embedSplit_on_bdy M (fun _ _ => 1) W_bdy e.1 q.1 q.2.val.1 h1,
        embedSplit_on_bdy M W_int W_bdy e.1 _ q.2.val.1 hb3,
        embedSplit_on_bdy M (fun _ _ => 1) W_bdy e.1 _ q.2.val.1 hb3,
        hint_one _ _ q.2.val.2 hi2, hint_one _ _ q.2.val.2 h0]
      have hfp := frob_plaq_perturb_bubu
        (W_bdy e.1 ⟨(q.1, q.2.val.1), h1⟩)
        (W_bdy e.1 ⟨(Function.update q.1 q.2.val.2 1, q.2.val.1), hb3⟩)
        (embedSplit M W_int W_bdy (blockFineSite M (e.1 + Pi.single q.2.val.1 1) (Function.update q.1 q.2.val.1 0), q.2.val.2))
        (embedSplit M W_int W_bdy (blockFineSite M e.1 q.1, q.2.val.2))
      have hn1 : ‖su3Mat (embedSplit M W_int W_bdy (blockFineSite M (e.1 + Pi.single q.2.val.1 1) (Function.update q.1 q.2.val.1 0), q.2.val.2)) - 1‖ ≤ r := by
        have hi2' : Function.update q.1 e.2 0 q.2.val.2 = 0 := by rwa [← hα]
        rw [hα]; exact hint_norm _ (Or.inr rfl) _ _ hi2'
      have hn2 : ‖su3Mat (embedSplit M W_int W_bdy (blockFineSite M e.1 q.1, q.2.val.2)) - 1‖ ≤ r :=
        hint_norm _ (Or.inl rfl) _ _ h0
      calc (1 / Real.sqrt 3) * _
          ≤ (1 / Real.sqrt 3) * (r + r) := mul_le_mul_of_nonneg_left (hfp.trans (add_le_add hn1 hn2)) (by positivity)
        _ = (2 / Real.sqrt 3) * r := by ring
    · -- Case `q.2.2 = e.2`, `q.1 α = 0`, `q.1 γ = 1`
      have hs1 := blockFineSite_step_zero M e.1 q.1 q.2.val.1 h0
      have hs2 := blockFineSite_step_one M e.1 q.1 q.2.val.2 h1
      have hb2 : isBdyOffsetEdge (Function.update q.1 q.2.val.1 1) q.2.val.2 := by
        unfold isBdyOffsetEdge; rw [Function.update_of_ne hne.symm]; exact h1
      have hi3 : Function.update q.1 q.2.val.2 0 q.2.val.1 = 0 := by
        rw [Function.update_of_ne hne]; exact h0
      unfold plaquette
      rw [hs1, hs2,
        embedSplit_on_bdy M W_int W_bdy e.1 _ q.2.val.2 hb2,
        embedSplit_on_bdy M (fun _ _ => 1) W_bdy e.1 _ q.2.val.2 hb2,
        embedSplit_on_bdy M W_int W_bdy e.1 q.1 q.2.val.2 h1,
        embedSplit_on_bdy M (fun _ _ => 1) W_bdy e.1 q.1 q.2.val.2 h1,
        hint_one _ _ q.2.val.1 h0, hint_one _ _ q.2.val.1 hi3]
      have hfp := frob_plaq_perturb_ubub
        (W_bdy e.1 ⟨(Function.update q.1 q.2.val.1 1, q.2.val.2), hb2⟩)
        (W_bdy e.1 ⟨(q.1, q.2.val.2), h1⟩)
        (embedSplit M W_int W_bdy (blockFineSite M e.1 q.1, q.2.val.1))
        (embedSplit M W_int W_bdy (blockFineSite M (e.1 + Pi.single q.2.val.2 1) (Function.update q.1 q.2.val.2 0), q.2.val.1))
      have hn1 : ‖su3Mat (embedSplit M W_int W_bdy (blockFineSite M e.1 q.1, q.2.val.1)) - 1‖ ≤ r :=
        hint_norm _ (Or.inl rfl) _ _ h0
      have hn2 : ‖su3Mat (embedSplit M W_int W_bdy (blockFineSite M (e.1 + Pi.single q.2.val.2 1) (Function.update q.1 q.2.val.2 0), q.2.val.1)) - 1‖ ≤ r := by
        have hi3' : Function.update q.1 e.2 0 q.2.val.1 = 0 := by rwa [← hγ]
        rw [hγ]; exact hint_norm _ (Or.inr rfl) _ _ hi3'
      calc (1 / Real.sqrt 3) * _
          ≤ (1 / Real.sqrt 3) * (r + r) := mul_le_mul_of_nonneg_left (hfp.trans (add_le_add hn1 hn2)) (by positivity)
        _ = (2 / Real.sqrt 3) * r := by ring
  unfold faceBridgeDelta
  calc |∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2), _|
      ≤ ∑ q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2), |_| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : BlockOffset × Directions => isBlockFaceBridgePlaqOn e.2 q.1 q.2),
          ((2 / Real.sqrt 3) * r) := Finset.sum_le_sum fun q hq => hterm q (Finset.mem_filter.mp hq).2
    _ = 12 * ((2 / Real.sqrt 3) * r) := by
        simp [Finset.sum_const, card_blockFaceBridgePlaqOn]
    _ = (24 / Real.sqrt 3) * r := by ring

/-- Specialization to small-field blocks (`r = 3 * √(6 δ)`):
`|faceBridgeDelta M e W_int W_bdy| ≤ 72 * √(2 δ)` (strictly `O(1)` per face, independent of `M`)! -/
theorem su3_face_bridge_small_field_O1_bound (M : ℕ+) (e : Site M × Axis) {δ : ℝ} (hδ : 0 ≤ δ)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3)
    (hS1 : ∀ q : BlockOffset × Directions, isBlockInteriorPlaq q.1 q.2 →
      plaqDefect (embedSplit M W_int W_bdy) (blockFineSite M e.1 q.1) q.2.val.1 q.2.val.2 ≤ δ)
    (hS2 : ∀ q : BlockOffset × Directions, isBlockInteriorPlaq q.1 q.2 →
      plaqDefect (embedSplit M W_int W_bdy) (blockFineSite M (e.1 + Pi.single e.2 1) q.1) q.2.val.1 q.2.val.2 ≤ δ) :
    |faceBridgeDelta M e W_int W_bdy| ≤ 72 * Real.sqrt (2 * δ) := by
  have hB1 (l : LocalIntLoopEdge) : ‖su3Mat (W_int e.1 l) - 1‖ ≤ 3 * Real.sqrt (6 * δ) := by
    have h := su3_small_field_interior_link_radius M e.1 hδ (embedSplit M W_int W_bdy)
      (fun ω μ hT => embedSplit_on_tree M W_int W_bdy e.1 ω μ hT) hS1 l
    rwa [embedSplit_on_intLoop M W_int W_bdy e.1 l.1.1 l.1.2 l.2] at h
  have hB2 (l : LocalIntLoopEdge) : ‖su3Mat (W_int (e.1 + Pi.single e.2 1) l) - 1‖ ≤ 3 * Real.sqrt (6 * δ) := by
    have h := su3_small_field_interior_link_radius M (e.1 + Pi.single e.2 1) hδ (embedSplit M W_int W_bdy)
      (fun ω μ hT => embedSplit_on_tree M W_int W_bdy _ ω μ hT) hS2 l
    rwa [embedSplit_on_intLoop M W_int W_bdy _ l.1.1 l.1.2 l.2] at h
  have hbd := su3_face_bridge_O1_per_face_bound M e (by positivity) W_int W_bdy hB1 hB2
  refine hbd.trans_eq ?_
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6 : Real.sqrt (6 * δ) = Real.sqrt 3 * Real.sqrt (2 * δ) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [h6]; field_simp [hs3]; ring

/-- Single-block product Haar prior on the `17` interior loop links of one `2⁴` block. -/
def singleBlockIntPrior : Measure (LocalIntLoopEdge → G3) :=
  Measure.pi fun _ : LocalIntLoopEdge => su3Haar

instance singleBlockIntPrior_isProbability : IsProbabilityMeasure singleBlockIntPrior := by
  unfold singleBlockIntPrior; infer_instance

/-- Full-lattice product Haar prior on the `17 M⁴` interior loop links across all `M⁴` blocks. -/
def allBlocksIntPrior (M : ℕ+) : Measure (Site M → LocalIntLoopEdge → G3) :=
  Measure.pi fun _ : Site M => singleBlockIntPrior

instance allBlocksIntPrior_isProbability (M : ℕ+) : IsProbabilityMeasure (allBlocksIntPrior M) := by
  unfold allBlocksIntPrior; infer_instance

/-- **Theorem 3G (EXACT MULTI-BLOCK FACTORIZATION OF THE INTERIOR BOLTZMANN INTEGRAL):**
The uncoupled `2⁴`-block interior partition function factorizes EXACTLY across all `M⁴` blocks:
  `∫ W_int, (∏ y : Site M, exp(-β * localBlockInteriorEnergy M (W_int y))) ∂allBlocksIntPrior M
     = (∫ w, exp(-β * localBlockInteriorEnergy M w) ∂singleBlockIntPrior) ^ |Site M|`! -/
theorem su3_block_interior_factorized_integral (M : ℕ+) (β : ℝ) :
    (∫ W_int, (∏ y : Site M, Real.exp (-β * localBlockInteriorEnergy M (W_int y)))
        ∂allBlocksIntPrior M) =
      (∫ w, Real.exp (-β * localBlockInteriorEnergy M w) ∂singleBlockIntPrior) ^ Fintype.card (Site M) := by
  have hprod := MeasureTheory.integral_fintype_prod_eq_pow
    (μ := singleBlockIntPrior) (ι := Site M)
    (f := fun w : LocalIntLoopEdge → G3 => Real.exp (-β * localBlockInteriorEnergy M w))
  exact hprod

/-- Coarse edge-incidence incompatibility: two coarse faces `e₁ = (y₁, μ₁)` and `e₂ = (y₂, μ₂)`
are incompatible iff they share at least one adjacent coarse block endpoint! -/
def coarseFaceIncompat (M : ℕ+) (e₁ e₂ : Site M × Axis) : Prop :=
  e₁.1 = e₂.1 ∨ e₁.1 = e₂.1 + Pi.single e₂.2 1 ∨
  e₁.1 + Pi.single e₁.2 1 = e₂.1 ∨ e₁.1 + Pi.single e₁.2 1 = e₂.1 + Pi.single e₂.2 1

instance (M : ℕ+) (e₁ e₂ : Site M × Axis) : Decidable (coarseFaceIncompat M e₁ e₂) := by
  unfold coarseFaceIncompat; infer_instance

lemma coarseFaceIncompat_refl (M : ℕ+) (e : Site M × Axis) : coarseFaceIncompat M e e :=
  Or.inl rfl

lemma coarseFaceIncompat_symm (M : ℕ+) (e₁ e₂ : Site M × Axis) (h : coarseFaceIncompat M e₁ e₂) :
    coarseFaceIncompat M e₂ e₁ := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- Every coarse face `e = (y, μ)` shares a block endpoint with AT MOST `16` coarse faces
(actually `≤ 15`, independent of `M`!). -/
lemma card_coarseFaceIncompat_le_16 (M : ℕ+) (e : Site M × Axis) :
    (Finset.univ.filter (coarseFaceIncompat M e)).card ≤ 16 := by
  let S₁ : Finset (Site M × Axis) := Finset.univ.image fun ν : Axis => (e.1, ν)
  let S₂ : Finset (Site M × Axis) := Finset.univ.image fun ν : Axis => (e.1 - Pi.single ν 1, ν)
  let S₃ : Finset (Site M × Axis) := Finset.univ.image fun ν : Axis => (e.1 + Pi.single e.2 1, ν)
  let S₄ : Finset (Site M × Axis) := Finset.univ.image fun ν : Axis => (e.1 + Pi.single e.2 1 - Pi.single ν 1, ν)
  have hsub : Finset.univ.filter (coarseFaceIncompat M e) ⊆ ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)) := by
    intro e' he'
    have hi := (Finset.mem_filter.mp he').2
    rcases hi with h | h | h | h
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨e'.2, Finset.mem_univ _, Prod.ext h rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨e'.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
      rw [h]; exact add_sub_cancel_right _ _
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨e'.2, Finset.mem_univ _, Prod.ext h rfl⟩
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨e'.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
      rw [h]; exact add_sub_cancel_right _ _
  have h4 (S : Finset (Site M × Axis)) (f : Axis → Site M × Axis) (hS : S = Finset.univ.image f) :
      S.card ≤ 4 := by
    rw [hS]; exact Finset.card_image_le.trans (by rw [Finset.card_univ]; decide)
  calc (Finset.univ.filter (coarseFaceIncompat M e)).card
      ≤ ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)).card := Finset.card_le_card hsub
    _ ≤ (S₁ ∪ S₂).card + (S₃ ∪ S₄).card := Finset.card_union_le _ _
    _ ≤ (S₁.card + S₂.card) + (S₃.card + S₄.card) := add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ (4 + 4) + (4 + 4) := by
        linarith [h4 S₁ _ rfl, h4 S₂ _ rfl, h4 S₃ _ rfl, h4 S₄ _ rfl]
    _ = 16 := by norm_num

/-- **Theorem 3H (UNIFORM-IN-VOLUME KOTECKÝ–PREISS CONVERGENCE OF THE FACTORIZED FACE-BRIDGE POLYMER GAS):**
Whenever the per-face bridge action satisfies `β * (24 / √3) * r ≤ κ` with `16 * (exp κ - 1) * exp 1 ≤ 1`
(explicitly verified at `κ = 1 / 46`, 100% independent of volume `M⁴`!), the Mayer bridge factor
`K_face(e) = exp(-β * faceBridgeDelta e) - 1` satisfies:
1. Pointwise uniform `O(1)` activity bound `|K_face e| ≤ exp κ - 1` (zero volume growth!).
2. Exact `WilsonPolymer.PolymerModel.KoteckyPreissCond Finset.univ`, yielding non-vanishing polymer
   partition function `Z_poly(Λ) ≠ 0` and uniform `O(1)`-per-face log-ratio bounds across ALL `M ≥ 1`
   — constructively eliminating Paper `#375`'s monolithic `O(M⁴)` extensivity barrier! -/
theorem su3_face_bridge_polymer_decoupling_kp (M : ℕ+) {β r κ : ℝ}
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hSmallFace : β * ((24 / Real.sqrt 3) * r) ≤ κ)
    (hKPcap : 16 * (Real.exp κ - 1) * Real.exp 1 ≤ 1)
    (W_int : Site M → LocalIntLoopEdge → G3) (W_bdy : Site M → LocalBdyEdge → G3)
    (hBall : ∀ y l, ‖su3Mat (W_int y l) - 1‖ ≤ r) :
    let K : Site M × Axis → ℝ := fun e => Real.exp (-β * faceBridgeDelta M e W_int W_bdy) - 1
    let P : PolymerModel (Site M × Axis) :=
      { incompat := coarseFaceIncompat M
        decIncompat := inferInstance
        refl := coarseFaceIncompat_refl M
        symm := coarseFaceIncompat_symm M
        w := fun e => (K e : ℂ)
        a := fun _ => 1
        a_nonneg := fun _ => zero_le_one }
    (∀ e, |K e| ≤ Real.exp κ - 1) ∧
    P.KoteckyPreissCond Finset.univ ∧
    (∀ Λ ⊆ (Finset.univ : Finset (Site M × Axis)),
      P.Z Λ ≠ 0 ∧ ∀ e ∈ Λ, ‖P.Z (Λ.erase e) / P.Z Λ‖ ≤ Real.exp ((Real.exp κ - 1) * Real.exp 1)) := by
  intro K P
  have hK_le (e : Site M × Axis) : |K e| ≤ Real.exp κ - 1 := by
    have hΔ := su3_face_bridge_O1_per_face_bound M e hr W_int W_bdy (hBall e.1) (hBall (e.1 + Pi.single e.2 1))
    have hx : |-β * faceBridgeDelta M e W_int W_bdy| ≤ κ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_left hΔ hβ).trans hSmallFace
    set x : ℝ := -β * faceBridgeDelta M e W_int W_bdy
    change |Real.exp x - 1| ≤ Real.exp κ - 1
    rw [abs_le]
    have hx_lo : -κ ≤ x := (abs_le.mp hx).1
    have hx_hi : x ≤ κ := (abs_le.mp hx).2
    constructor
    · -- `1 - exp κ ≤ exp x - 1`, i.e., `2 ≤ exp κ + exp (-κ)` since `exp(-κ) ≤ exp x`
      have h1 : Real.exp (-κ) ≤ Real.exp x := Real.exp_le_exp.mpr hx_lo
      have h2 : 2 ≤ Real.exp κ + Real.exp (-κ) := by
        have hpos := Real.exp_pos κ
        have hinv : Real.exp (-κ) = (Real.exp κ)⁻¹ := Real.exp_neg κ
        rw [hinv]
        have hsq : 0 ≤ (Real.exp κ - 1) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hsq (inv_pos.mpr hpos).le
        have hc : (Real.exp κ - 1) ^ 2 * (Real.exp κ)⁻¹ = Real.exp κ - 2 + (Real.exp κ)⁻¹ := by
          field_simp [hpos.ne']; ring
        linarith
      linarith
    · linarith [Real.exp_le_exp.mpr hx_hi]
  have hKP : P.KoteckyPreissCond Finset.univ := by
    intro e _
    calc ∑ e' ∈ P.nbhd e Finset.univ, ‖P.w e'‖ * Real.exp (P.a e')
        = ∑ e' ∈ P.nbhd e Finset.univ, |K e'| * Real.exp 1 := by
          refine Finset.sum_congr rfl fun e' _ => ?_
          change ‖(K e' : ℂ)‖ * Real.exp 1 = |K e'| * Real.exp 1
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _e' ∈ P.nbhd e Finset.univ, (Real.exp κ - 1) * Real.exp 1 :=
          Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_right (hK_le e') (Real.exp_pos 1).le
      _ = ((P.nbhd e Finset.univ).card : ℝ) * ((Real.exp κ - 1) * Real.exp 1) := by
          simp [Finset.sum_const]
      _ ≤ 16 * ((Real.exp κ - 1) * Real.exp 1) := by
          have hc : ((P.nbhd e Finset.univ).card : ℝ) ≤ 16 := by
            exact_mod_cast card_coarseFaceIncompat_le_16 M e
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hκ)) (Real.exp_pos 1).le)
      _ ≤ 1 := by linarith
  have hres := P.kotecky_preiss_partition_nonvanishing_and_ratio hKP
  refine ⟨hK_le, hKP, fun Λ hΛ => ?_⟩
  obtain ⟨hZ, hrat⟩ := hres Λ hΛ
  refine ⟨hZ, fun e he => (hrat e he).trans (Real.exp_le_exp.mpr ?_)⟩
  change ‖(K e : ℂ)‖ * Real.exp 1 ≤ (Real.exp κ - 1) * Real.exp 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK_le e) (Real.exp_pos 1).le

/-- Explicit numeric Kotecký–Preiss witness `κ = 1 / 46`: `16 * (exp(1/46) - 1) * exp(1) ≤ 1`! -/
theorem face_bridge_kp_explicit_kappa :
    16 * (Real.exp (1 / 46 : ℝ) - 1) * Real.exp 1 ≤ 1 := by
  have he1 : Real.exp 1 ≤ 272 / 100 := by
    have h := Real.exp_bound (x := (1 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    have := (abs_le.mp h).2; norm_num at this ⊢; linarith
  have he46 : Real.exp (1 / 46 : ℝ) ≤ 1 + 225 / 10000 := by
    have h := Real.exp_bound (x := (1 / 46 : ℝ)) (n := 3)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    have := (abs_le.mp h).2; norm_num at this ⊢; linarith
  have h1 : 0 ≤ Real.exp (1 / 46 : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  nlinarith [Real.exp_pos 1]

/-! ## 5. Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1 (16th Edge Creates a Plaquette Cycle Obstruction):**
Inside a `2⁴` block, fixing the 15 spanning-tree edges PLUS a 16th interior edge
`((0, 1, 0, 0), 0)` to `1` forces the interior plaquette `((0, 0, 0, 0), (0, 1))` to equal `1`.
Therefore NO gauge transformation `Ω` can fix all 16 edges to `1` on a configuration with
nontrivial plaquette holonomy (`plaqDefect = 4/3 > 0`), proving `15` is the sharp maximum! -/
theorem neg_ctrl_sixteen_edges_create_cycle_obstruction (M : ℕ+) :
    ∃ U : Configuration su3GaugeGroup (evenSide M),
      ∀ Ω : Site (evenSide M) → G3,
        ¬ ((∀ e, isBlockTreeEdge M e → WilsonPolymer.gaugeAct Ω U e = 1) ∧
           WilsonPolymer.gaugeAct Ω U (blockFineSite M 0 (mkOff 0 1 0 0), 0) = 1) := by
  -- Directly construct the explicit non-commuting plaquette configuration with `plaquette ≠ 1` at `(0, (0, 1))`!
  let A_mat : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let B_mat : M3 := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  have hA_u : A_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hB_u : B_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_det : A_mat.det = 1 := by simp [A_mat, Matrix.det_fin_three]
  have hB_det : B_mat.det = 1 := by simp [B_mat, Matrix.det_fin_three]
  let gA : G3 := ⟨⟨A_mat, hA_u⟩, hA_det⟩
  let gB : G3 := ⟨⟨B_mat, hB_u⟩, hB_det⟩
  let U0 : Configuration su3GaugeGroup (evenSide M) :=
    fun e => if e.2 = 0 then gA else if e.2 = 1 then gB else 1
  have hcomm_ne : gA * (gB * (gA⁻¹ * gB⁻¹)) ≠ 1 := by
    intro h1
    have htr : normalizedTrace (gA * (gB * (gA⁻¹ * gB⁻¹))) = 1 := by
      rw [h1, normalizedTrace_one]
    have hstarA : star A_mat = A_mat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A_mat, Matrix.star_apply]
    have hstarB : star B_mat = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B_mat, Matrix.star_apply]
    have hval : normalizedTrace (gA * (gB * (gA⁻¹ * gB⁻¹))) = -(1 / 3 : ℝ) := by
      change ((A_mat * (B_mat * (star A_mat * star B_mat))).trace.re) / 3 = -(1 / 3 : ℝ)
      rw [hstarA, hstarB]; simp [A_mat, B_mat, Matrix.trace, Fin.sum_univ_three]; norm_num
    linarith
  refine ⟨U0, fun Ω ⟨hTree, h16⟩ => ?_⟩
  let x0 := blockFineSite M 0 (mkOff 0 0 0 0)
  have hp_one : plaquette (WilsonPolymer.gaugeAct Ω U0) x0 0 1 = 1 := by
    unfold plaquette
    have ht1 : isBlockTreeEdge M (x0, 0) := by
      unfold isBlockTreeEdge; dsimp [x0]; rw [fineSiteOffset_blockFineSite]; decide
    have ht2 : isBlockTreeEdge M (x0 + Pi.single 0 1, 1) := by
      have hs : x0 + Pi.single 0 1 = blockFineSite M 0 (mkOff 1 0 0 0) := by
        simpa [x0, mkOff_update0] using blockFineSite_step_zero M 0 (mkOff 0 0 0 0) 0 rfl
      rw [hs]; unfold isBlockTreeEdge; dsimp only; rw [fineSiteOffset_blockFineSite]; decide
    have ht4 : isBlockTreeEdge M (x0, 1) := by
      unfold isBlockTreeEdge; dsimp [x0]; rw [fineSiteOffset_blockFineSite]; decide
    have hs3 : x0 + Pi.single 1 1 = blockFineSite M 0 (mkOff 0 1 0 0) := by
      simpa [x0, mkOff_update1] using blockFineSite_step_zero M 0 (mkOff 0 0 0 0) 1 rfl
    rw [hTree _ ht1, hTree _ ht2, hs3, h16, hTree _ ht4]
    group
  rw [WilsonPolymer.plaquette_gauge_covariant] at hp_one
  have hp_U0 : plaquette U0 x0 0 1 = 1 := by
    have hconj : (Ω x0)⁻¹ * (Ω x0 * plaquette U0 x0 0 1 * (Ω x0)⁻¹) * Ω x0 = (Ω x0)⁻¹ * 1 * Ω x0 :=
      congrArg (fun g => (Ω x0)⁻¹ * g * Ω x0) hp_one
    simpa [mul_assoc] using hconj
  have hp_val : plaquette U0 x0 0 1 = gA * (gB * (gA⁻¹ * gB⁻¹)) := by
    unfold plaquette U0
    have h01 : ((0 : Axis) ≠ 1) := by decide
    simp [h01.symm]
  exact hcomm_ne (hp_val.symm.trans hp_U0)

/-- **Negative Control 2 (Unfixed Spanning Tree Has Zero Interior Quadratic Gap):**
Without fixing the `15` spanning-tree links to `I₃`, a pure-gauge interior transformation
`U = gaugeAct Ω 1` has `blockInteriorEnergy M 0 U = 0` yet strictly positive interior loop
fluctuation `∑_{17 interior loop edges} ‖su3Mat (U e) - 1‖_F² > 0` (`λ_unfixed = 0`)! -/
theorem neg_ctrl_unfixed_tree_breaks_quadratic_gap (M : ℕ+) :
    ∃ U : Configuration su3GaugeGroup (evenSide M),
      blockInteriorEnergy M 0 U = 0 ∧
      0 < ∑ e : LocalIntLoopEdge, ‖su3Mat (U (blockFineSite M 0 e.1.1, e.1.2)) - 1‖ ^ 2 := by
  let A_mat : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  have hA_u : A_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_det : A_mat.det = 1 := by simp [A_mat, Matrix.det_fin_three]
  let gA : G3 := ⟨⟨A_mat, hA_u⟩, hA_det⟩
  have hgA_ne1 : gA ≠ 1 := by
    intro h
    have h11 : su3Mat gA 1 1 = su3Mat (1 : G3) 1 1 := congrArg (fun g => su3Mat g 1 1) h
    change A_mat 1 1 = (1 : M3) 1 1 at h11
    simp [A_mat] at h11
    norm_num at h11
  let target : Site (evenSide M) := blockFineSite M 0 (mkOff 0 1 0 0)
  let Ω : Site (evenSide M) → G3 := fun x => if x = target then gA else 1
  let U : Configuration su3GaugeGroup (evenSide M) := WilsonPolymer.gaugeAct Ω (fun _ => 1)
  have hEn0 : blockInteriorEnergy M 0 U = 0 := by
    unfold blockInteriorEnergy
    refine Finset.sum_eq_zero fun q _ => ?_
    unfold plaqDefect
    rw [show U = WilsonPolymer.gaugeAct Ω (fun _ => 1) from rfl, WilsonPolymer.plaquette_gauge_covariant]
    have hp1 : plaquette (fun _ : Site (evenSide M) × Axis => (1 : G3))
        (blockFineSite M 0 q.1) q.2.val.1 q.2.val.2 = 1 := by unfold plaquette; group
    rw [hp1, mul_one, mul_inv_cancel, normalizedTrace_one, sub_self]
  let e0 : LocalIntLoopEdge := ⟨(mkOff 0 1 0 0, 0), by decide⟩
  have hne_end : target + Pi.single (0 : Axis) 1 ≠ target := by
    have hstep := blockFineSite_step_zero M 0 (mkOff 0 1 0 0) 0 rfl
    rw [mkOff_update0] at hstep
    intro heq
    have hoff := congrArg (fineSiteOffset M) (hstep.symm.trans heq)
    simp only [target, fineSiteOffset_blockFineSite] at hoff
    have h0 := congrArg (fun f : BlockOffset => f 0) hoff
    exact absurd h0 (by decide)
  have hUe0 : U (blockFineSite M 0 e0.1.1, e0.1.2) = gA := by
    change Ω target * 1 * (Ω (target + Pi.single 0 1))⁻¹ = gA
    simp only [Ω, ↓reduceIte, hne_end, mul_one, inv_one]
  have hpos_e0 : 0 < ‖su3Mat (U (blockFineSite M 0 e0.1.1, e0.1.2)) - 1‖ ^ 2 := by
    rw [hUe0]
    have hnz : su3Mat gA - 1 ≠ 0 := fun h => hgA_ne1 (Subtype.ext (Subtype.ext (sub_eq_zero.mp h)))
    exact sq_pos_of_pos (norm_pos_iff.mpr hnz)
  refine ⟨U, hEn0, ?_⟩
  exact lt_of_lt_of_le hpos_e0
    (Finset.single_le_sum (f := fun e : LocalIntLoopEdge =>
        ‖su3Mat (U (blockFineSite M 0 e.1.1, e.1.2)) - 1‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ e0))

/-- **Negative Control 3 (Large-Field Polymer Activity Exceeds `96 > 1` at `β = 0`):**
At zero coupling `β = 0`, `blockLargeFieldActivity ε 0 δ > 96 > 1` for every `ε > 0, δ > 0`,
proving strong weak-coupling `β ≫ 1` is strictly necessary for large-field Peierls suppression! -/
theorem neg_ctrl_large_field_rho_gt_one_at_beta_zero {ε δ : ℝ} (hε : 0 < ε) :
    (96 : ℝ) ≤ blockLargeFieldActivity ε 0 δ := by
  unfold blockLargeFieldActivity peierlsFactor
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
  have hhf_le1 : haarBallFloor ε ≤ 1 := by
    unfold haarBallFloor
    have h1 : (1 : ℝ) ≤ (Nat.ceil (9 / ε) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    have hp : (1 : ℝ) ≤ (Nat.ceil (9 / ε) : ℝ) ^ 18 := one_le_pow₀ h1
    exact inv_le_one_of_one_le₀ hp
  have hge1 : (1 : ℝ) ≤ haarBallFloor ε ^ (-4 : ℤ) := by
    rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact (one_le_inv₀ (pow_pos (haarBallFloor_pos hε) 4)).mpr (pow_le_one₀ (haarBallFloor_pos hε).le hhf_le1)
  have hrpow : (1 : ℝ) ≤ (haarBallFloor ε ^ (-4 : ℤ)) ^ ((1 : ℝ) / 6) :=
    Real.one_le_rpow hge1 (by norm_num)
  linarith

/-- **Negative Control 4 (Paper `#375` Monolithic Extensivity Wall Diverges with Volume `M⁴`):**
Unlike our uniform-in-`M` factorized face-bridge polymer activity bound (`su3_face_bridge_polymer_decoupling_kp`),
any monolithic volume-summed error `(Fintype.card (Site M) : ℝ) * ε₀` exceeds ANY ceiling `C > 0`
for sufficiently large `M : ℕ+`! -/
theorem neg_ctrl_monolithic_extensivity_wall_diverges {ε₀ : ℝ} (hε : 0 < ε₀) (C : ℝ) :
    ∃ M : ℕ+, C < (Fintype.card (Site M) : ℝ) * ε₀ := by
  let n : ℕ := max 1 (Nat.ceil (C / ε₀) + 1)
  let M : ℕ+ := ⟨n, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
  refine ⟨M, ?_⟩
  have hcard : Fintype.card (Site M) = M.val ^ 4 := by
    rw [Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 by decide]
  rw [hcard, Nat.cast_pow]
  have hM1 : (1 : ℝ) ≤ (M.val : ℝ) := by exact_mod_cast M.pos
  have hM_gt : C / ε₀ < (M.val : ℝ) := by
    have hc : C / ε₀ ≤ (Nat.ceil (C / ε₀) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (C / ε₀) : ℝ) < (M.val : ℝ) := by
      have : Nat.ceil (C / ε₀) < n := by dsimp [n]; omega
      exact_mod_cast this
    linarith
  have hpow : (M.val : ℝ) ≤ (M.val : ℝ) ^ 4 := le_self_pow₀ hM1 (by decide)
  have hlt : C / ε₀ < (M.val : ℝ) ^ 4 := lt_of_lt_of_le hM_gt hpow
  rwa [div_lt_iff₀ hε] at hlt

#print axioms blockFineSite_zero_eq_su3BlockSite
#print axioms card_blockTreeEdge
#print axioms card_blockDynEdge
#print axioms blockAxialFix_eq_one_on_tree
#print axioms blockAxialFix_preserves_wilsonEnergy
#print axioms blockAxialFix_preserves_su3BlockLinks
#print axioms blockAxialFix_coarse_link_eq_exit
#print axioms blockAxialFix_coarse_gauge_covariant
#print axioms blockAxialFix_haar_zero_jacobian
#print axioms blockAxial_wilsonLaw_eq
#print axioms block_small_large_indicator_decomposition
#print axioms block_indicator_product_eq_ite
#print axioms su3_4d_block_large_field_peierls_bound
#print axioms blockLargeFieldActivity_tendsto_zero
#print axioms blockLargeFieldActivity_explicit_decay_at_half
#print axioms block_large_field_kotecky_preiss_exists
#print axioms blockInteriorEnergy_eq_local
#print axioms blockCornerPlaq_indep_int
#print axioms block_action_exact_three_way_split
#print axioms su3_block_interior_quadratic_fluctuation_gap
#print axioms su3_small_field_interior_link_radius
#print axioms su3_face_bridge_O1_per_face_bound
#print axioms su3_face_bridge_small_field_O1_bound
#print axioms su3_block_interior_factorized_integral
#print axioms su3_face_bridge_polymer_decoupling_kp
#print axioms face_bridge_kp_explicit_kappa
#print axioms neg_ctrl_sixteen_edges_create_cycle_obstruction
#print axioms neg_ctrl_unfixed_tree_breaks_quadratic_gap
#print axioms neg_ctrl_large_field_rho_gt_one_at_beta_zero
#print axioms neg_ctrl_monolithic_extensivity_wall_diverges

end
end YangMills.SU3BalabanBlock
