-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3BalabanBlockStep
import SU3BlockingAndContinuumBridge
import SU3MultiLoopOpenBall
import SU3PolymerOrW1Gap

/-! # Foundational Balaban Lemma #3: Multi-Step (`k`-Step) Iterated Balaban Blocking, Banach-Space Polymer Contraction & Continuum Mass-Gap Bridge

Constructs and kernel-verifies Foundational Balaban Lemma #3 directly over
`PublicWilson.wilsonLaw` (for arbitrary compact `GaugeGroup g`, completely center-free!),
`SU3BalabanBlockStep` (Foundational Balaban Lemma #2), `SU3BlockingAndContinuumBridge`,
`SU3MultiLoopOpenBall`, `SU3PolymerOrW1Gap` (`β ≤ 77 / 200 = 0.385`), `WilsonPolymerBridge`
(`PolymerModel.kotecky_preiss_partition_nonvanishing_and_ratio`), and `OpenAiYmBridge`:

1. **Recursive `k`-Step `2⁴`-Block Gauge-Covariant Blocking & Multi-Scale Zero-Jacobian Axial Gauge:**
   - Defines `iterSide k M = 2^k * M` and the exact `k`-times iterated straight-link blocking map
     `multiBlockLinks g k : Configuration g (iterSide k M) → Configuration g M` (with `SU(3)`
     specialization `su3MultiBlockLinks k`) for ANY compact `GaugeGroup g` (including centerless
     `G₂, F₄, E₈` and `SU(N)`).
   - Proves exact gauge covariance at every scale `k` (`multiBlockLinks_gauge`, `su3MultiBlockLinks_gauge`),
     exact semigroup composition law `T_{k₁ + k₂} = T_{k₁} ∘ T_{k₂}` (`multiBlockLinks_add`,
     `su3MultiBlockLinks_add`), direct identification with single-shot `2^k`-blocking
     (`multiBlockLinks_eq_blockLinks_pow2`, `su3MultiBlockLinks_eq_su3BlockLinks_pow2`), and
     exact coarse gauge invariance & semigroup law of the `k`-step pushed-forward Wilson law
     (`multiBlockedWilsonLaw_gauge_invariant`, `multiBlockedWilsonLaw_add`).
   - Constructs the exact `k`-scale `(2^k)⁴`-hypercube spanning-tree axial gauge `multiAxialFix g k M`
     fixing all `(16^k - 1) * M⁴` multi-scale tree links to `1` (`card_multiTreeEdge`), leaving
     `(3 * 16^k + 1) * M⁴` dynamical links (`card_multiDynEdge`), collapsing every `k`-step coarse
     blocked link to a single macro-block exit link (`multiAxialFix_coarse_link_eq_exit`),
     coinciding identically with Lemma #2's `blockAxialFix` at `k = 1` (`multiAxialFix_one_eq_blockAxialFix`),
     and obeying **exact zero-Jacobian Haar invariance** (`multiAxialFix_haar_zero_jacobian`) and
     exact Wilson-law expectation equivalence (`multiAxial_wilsonLaw_eq`) for ALL compact `GaugeGroup g`!
2. **Volume-Uniform Balaban Polymer Banach Norm & Multi-Step Inductive Contraction Theorem:**
   - Defines the volume-uniform weighted polymer-activity Banach space (`UniformPolymerActivity G`)
     and norm `balabanPolymerNorm G K` (independent of lattice volume `M⁴`!), proving all Banach-norm
     axioms (`≥ 0`, definiteness, absolute homogeneity, triangle inequality) and exact Kotecký–Preiss
     convergence (`balabanPolymerNorm_implies_kotecky_preiss`) for all `‖K‖ ≤ kappaKP G = coordBound⁻¹`,
     instantiated directly on Lemma #2's `blockLargeFieldGeometry` (`D = 81 e`) and
     `coarseFaceBridgeGeometry` (`D = 16 e`) (completely center-free!).
   - Formalizes the 1-step Balaban reblocking contraction operator `BalabanReblockOp G` mapping
     `(β, K) ↦ (β', K')` with coupling flow `β' ∈ [β - Δ₊(β), β - Δ₋(β)]` and volume-uniform
     Banach contractivity `‖K'‖ ≤ γ ‖K‖ + ε(β)` (`γ ∈ (0, 1)`) inside the inductive ball `‖K‖ ≤ ρ* < κ_KP`.
   - Proves the **Exact `k`-Step Balaban Inductive Stability Theorem** (`balaban_multistep_polymer_stability`),
     quantitative geometric decay (`balaban_multistep_polymer_geometric_bound`), coupling-flow telescoping
     (`balaban_multistep_beta_flow`), and finite-step canyon-crossing bound (`balaban_canyon_crossing_step_count`),
     plus an explicit `SU(3)` weak-coupling witness wired to Lemma #2 (`su3_weak_coupling_reblock_source_witness`).
3. **Exact Multi-Step Canyon-Crossing & Continuum Physical-Mass Bridge Theorem:**
   - Proves `gaugeGroup_multistep_balaban_to_relativistic_mass_gap` (arbitrary compact simple `GaugeGroup g`),
     `su3_multistep_balaban_to_physical_mass_gap` (wired directly to `SU3PolymerOrW1Gap` at `β ≤ 77 / 200 = 0.385`
     and `OpenAiYmBridge`), and `su3_multistep_balaban_to_fiveOp_open_ball_gap` (wired to `SU3MultiLoopOpenBall`),
     cleanly isolating the **exact single remaining analytic inequality**
     (`∀ j < k(β), ε(β_j) ≤ (1 - γ) ρ*` across the crossover band) as the modular input to `OpenAiYmBridge`!
4. **Five Broken-Model Negative Controls (`neg_ctrl_*`):**
   - `neg_ctrl_gamma_ge_one_polymer_blowup`: `γ ≥ 1` causes linear/exponential blowup exceeding any KP bound.
   - `neg_ctrl_eps_above_threshold_exits_kp_ball`: `ε = (1 - γ) ρ* + δ` exits `ρ*` (and `κ_KP`) in finite steps.
   - `neg_ctrl_missing_dyadic_scaling_collapses_physical_mass`: missing `2^{k(β)} a(β)` scaling collapses
     the physical mass gap to `0` (both over-blocking `2^k a → ∞` and fixed-`k` minorization collapse).
   - `neg_ctrl_wrong_order_composition_breaks_gauge_covariance`: reversing link order in 2-step `SU(3)`
     blocking breaks coarse gauge covariance on `(4M)⁴` for EVERY `M ≥ 1`.
   - `neg_ctrl_kp_fails_above_kappa_threshold`: constant unit polymer activity on `M = 3` strictly violates
     `KoteckyPreissCond Finset.univ` (`81 e > 1`), confirming non-vacuity of `ρ* < κ_KP`.
-/

set_option autoImplicit false

namespace YangMills.SU3BalabanMultiStep

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Transfer
open YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3Peierls YangMills.SU3ContinuumBridge YangMills.SU3BalabanBlock
open YangMills.SU3MultiLoop YangMills.SU3W1Gap YangMills.WilsonPolymer
open YangMills.PhaseTwo YangMills.PhaseFour YangMills.UfbiBridge
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate ENNReal

noncomputable section

/-! ## 1. Recursive `k`-Step `2⁴`-Block Gauge-Covariant Blocking (General `GaugeGroup g` & `SU(3)`) -/

/-- Exact dyadic power `2^k` as a positive natural number. -/
def pow2 (k : ℕ) : ℕ+ := ⟨2 ^ k, pow_pos (by decide) k⟩

/-- Recursively doubled lattice period `iterSide k M = 2^k * M` (`iterSide 0 M = M`,
`iterSide (k + 1) M = 2 * iterSide k M`). -/
def iterSide : ℕ → ℕ+ → ℕ+
  | 0, M => M
  | k + 1, M => (2 : ℕ+) * iterSide k M

@[simp] theorem iterSide_zero (M : ℕ+) : iterSide 0 M = M := rfl

@[simp] theorem iterSide_succ (k : ℕ) (M : ℕ+) : iterSide (k + 1) M = (2 : ℕ+) * iterSide k M := rfl

theorem iterSide_one_eq_evenSide (M : ℕ+) : iterSide 1 M = evenSide M := by
  apply Subtype.ext; rfl

theorem iterSide_val (k : ℕ) (M : ℕ+) : (iterSide k M).val = 2 ^ k * M.val := by
  induction k with
  | zero => simp [iterSide]
  | succ k ih =>
    change 2 * (iterSide k M).val = 2 ^ (k + 1) * M.val
    rw [ih, pow_succ']; ring

theorem iterSide_eq_pow2_mul (k : ℕ) (M : ℕ+) : iterSide k M = pow2 k * M := by
  apply Subtype.ext
  exact iterSide_val k M

theorem iterSide_add (k₁ k₂ : ℕ) (M : ℕ+) :
    iterSide (k₁ + k₂) M = iterSide k₂ (iterSide k₁ M) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    change (2 : ℕ+) * iterSide (k₁ + k₂) M = (2 : ℕ+) * iterSide k₂ (iterSide k₁ M)
    rw [ih]

theorem iterSide_pos_lt (k : ℕ) {M : ℕ+} (hM : 1 < M.val) : 1 < (iterSide k M).val := by
  rw [iterSide_val]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  calc 1 < M.val := hM
    _ = 1 * M.val := (Nat.one_mul _).symm
    _ ≤ 2 ^ k * M.val := Nat.mul_le_mul_right M.val hpow

/-- Canonical cast of a gauge configuration across equal positive lattice side lengths. -/
def configCast {g : GaugeGroup} {l₁ l₂ : ℕ+} (h : l₁ = l₂)
    (U : Configuration g l₁) : Configuration g l₂ :=
  h ▸ U

/-- Canonical cast of a site across equal positive lattice side lengths. -/
def siteCast {l₁ l₂ : ℕ+} (h : l₁ = l₂) (x : Site l₁) : Site l₂ :=
  h ▸ x

@[simp] theorem configCast_rfl {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) :
    configCast rfl U = U := rfl

theorem configCast_trans {g : GaugeGroup} {l₁ l₂ l₃ : ℕ+} (h₁ : l₁ = l₂) (h₂ : l₂ = l₃)
    (U : Configuration g l₁) :
    configCast h₂ (configCast h₁ U) = configCast (h₁.trans h₂) U := by
  subst h₁; subst h₂; rfl

theorem configCast_continuous {g : GaugeGroup} {l₁ l₂ : ℕ+} (h : l₁ = l₂) :
    Continuous (configCast (g := g) h) := by
  subst h; exact continuous_id

theorem configCast_gaugeAct {g : GaugeGroup} {l₁ l₂ : ℕ+} (h : l₁ = l₂)
    (Ω : Site l₁ → g.image) (U : Configuration g l₁) :
    configCast h (WilsonPolymer.gaugeAct Ω U) =
      WilsonPolymer.gaugeAct (fun x => Ω (siteCast h.symm x)) (configCast h U) := by
  subst h; rfl

theorem configCast_wilsonLaw {g : GaugeGroup} {l₁ l₂ : ℕ+} (h : l₁ = l₂)
    (β : ℝ) (haar : Measure g.image) :
    (wilsonLaw g l₁ β haar).map (configCast h) = wilsonLaw g l₂ β haar := by
  subst h; exact Measure.map_id

/-- Embed one coarse coordinate `x : ZMod l` at its block origin `b * x : ZMod (b * l)`. -/
def blockCoord (b l : ℕ+) : ZMod l.val →+ ZMod (b * l).val :=
  su3BlockCoordinate b l

/-- Embed a coarse lattice site `y : Site l` into the fine lattice `Site (b * l)`. -/
def blockSite (b : ℕ+) {l : ℕ+} (y : Site l) : Site (b * l) :=
  su3BlockSite b y

/-- Ordered product of `n` consecutive positive links along axis `i` for an arbitrary compact `GaugeGroup g`. -/
def straightPath {g : GaugeGroup} {l : ℕ+} (U : Configuration g l)
    (x : Site l) (i : Axis) : ℕ → g.image
  | 0 => 1
  | n + 1 => straightPath U x i n * U (x + n • Pi.single i 1, i)

theorem straightPath_add {g : GaugeGroup} {l : ℕ+} (U : Configuration g l)
    (x : Site l) (i : Axis) (m n : ℕ) :
    straightPath U x i (m + n) =
      straightPath U x i m * straightPath U (x + m • Pi.single i 1) i n := by
  induction n with
  | zero => simp [straightPath]
  | succ n ih =>
    rw [← Nat.add_assoc, straightPath, ih, straightPath, mul_assoc, add_assoc, ← add_nsmul]

theorem straightPath_gauge {g : GaugeGroup} {l : ℕ+} (Ω : Site l → g.image)
    (U : Configuration g l) (x : Site l) (i : Axis) (n : ℕ) :
    straightPath (WilsonPolymer.gaugeAct Ω U) x i n =
      Ω x * straightPath U x i n * (Ω (x + n • Pi.single i 1))⁻¹ := by
  induction n with
  | zero => simp [straightPath]
  | succ n ih =>
    rw [straightPath, ih, straightPath]
    simp only [WilsonPolymer.gaugeAct, succ_nsmul, ← add_assoc]
    group

theorem straightPath_continuous {g : GaugeGroup} {l : ℕ+} (x : Site l) (i : Axis) (n : ℕ) :
    Continuous (fun U : Configuration g l => straightPath U x i n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

/-- Exact 1-step straight-link blocking map for an arbitrary compact `GaugeGroup g`. -/
def blockLinks (g : GaugeGroup) (b : ℕ+) {l : ℕ+} (U : Configuration g (b * l)) :
    Configuration g l :=
  fun e => straightPath U (blockSite b e.1) e.2 b.val

theorem blockLinks_continuous (g : GaugeGroup) (b l : ℕ+) :
    Continuous (blockLinks g b : Configuration g (b * l) → Configuration g l) :=
  continuous_pi fun e => straightPath_continuous (blockSite b e.1) e.2 b.val

/-- For `g = su3GaugeGroup`, `blockLinks` coincides identically with `SU3BlockingAndContinuumBridge.su3BlockLinks`. -/
theorem blockLinks_su3_eq (b : ℕ+) {l : ℕ+} (U : Configuration su3GaugeGroup (b * l)) :
    blockLinks su3GaugeGroup b U = su3BlockLinks b U := by
  have hpath (x : Site (b * l)) (i : Axis) (n : ℕ) :
      straightPath U x i n = su3StraightPath U x i n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [straightPath, su3StraightPath, ih]
  funext e
  exact hpath (blockSite b e.1) e.2 b.val

private theorem blockSite_step (b : ℕ+) {l : ℕ+} (hl : 1 < l.val) (x : Site l) (i : Axis) :
    blockSite b (x + Pi.single i 1) = blockSite b x + b.val • Pi.single i 1 := by
  haveI : Fact (1 < l.val) := ⟨hl⟩
  funext t
  change su3BlockCoordinate b l (x t + (Pi.single i 1 : Site l) t) =
    su3BlockCoordinate b l (x t) + b.val • ((Pi.single i 1 : Site (b * l)) t)
  rw [map_add]
  by_cases h : t = i
  · subst t
    simp only [Pi.single_eq_same, add_right_inj]
    change ((b.val * (1 : ZMod l.val).val : ℕ) : ZMod (b * l).val) = _
    rw [ZMod.val_one l.val, Nat.mul_one]
    exact (nsmul_one _).symm
  · simp only [Pi.single_eq_of_ne h, map_zero, nsmul_zero]

/-- Exact 1-step gauge covariance of `blockLinks` for ANY compact `GaugeGroup g`. -/
theorem blockLinks_gauge (g : GaugeGroup) (b : ℕ+) {l : ℕ+} (hl : 1 < l.val)
    (Ω : Site (b * l) → g.image) (U : Configuration g (b * l)) :
    blockLinks g b (WilsonPolymer.gaugeAct Ω U) =
      WilsonPolymer.gaugeAct (Ω ∘ blockSite b) (blockLinks g b U) := by
  funext e
  simp only [blockLinks, straightPath_gauge, WilsonPolymer.gaugeAct, Function.comp_apply,
    blockSite_step b hl]

private theorem blockLinks_configCast {g : GaugeGroup} (b : ℕ+) {l₁ l₂ : ℕ+} (h : l₁ = l₂)
    (U : Configuration g (b * l₁)) :
    configCast h (blockLinks g b U) =
      blockLinks g b (configCast (congrArg (b * ·) h) U) := by
  subst h; rfl

private lemma siteCast_val {l₁ l₂ : ℕ+} (h : l₁ = l₂) (x : Site l₁) (t : Axis) :
    (siteCast h x t).val = (x t).val := by
  subst h; rfl

private lemma blockSite_mul_step_val (b₁ b₂ l : ℕ+) (y : Site l) (i : Axis)
    (s : ℕ) (hs : s < b₂.val) :
    blockSite b₁ (blockSite b₂ y + s • Pi.single i 1) =
      siteCast (mul_assoc b₁ b₂ l) (blockSite (b₁ * b₂) y + (b₁.val * s) • Pi.single i 1) := by
  have hstep_b2 (t : Axis) :
      (((blockSite b₂ y + s • Pi.single i 1 : Site (b₂ * l)) t)).val =
        b₂.val * (y t).val + (if t = i then s else 0) := by
    by_cases ht : t = i
    · subst ht
      rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, if_pos rfl]
      change (((b₂.val * (y t).val : ℕ) : ZMod (b₂ * l).val) + (s : ZMod (b₂ * l).val)).val = _
      rw [← Nat.cast_add]
      apply ZMod.val_natCast_of_lt
      change b₂.val * (y t).val + s < b₂.val * l.val
      have hy : (y t).val + 1 ≤ l.val := Nat.succ_le_of_lt (y t).val_lt
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ht, smul_zero, add_zero, if_neg ht]
      exact su3BlockCoordinate_val b₂ l (y t)
  funext t
  apply ZMod.val_injective
  rw [siteCast_val]
  change (su3BlockCoordinate b₁ (b₂ * l) (((blockSite b₂ y + s • Pi.single i 1 : Site (b₂ * l)) t))).val = _
  rw [su3BlockCoordinate_val, hstep_b2 t]
  by_cases ht : t = i
  · subst ht
    rw [if_pos rfl, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    change _ = ((((b₁.val * b₂.val) * (y t).val : ℕ) : ZMod ((b₁ * b₂) * l).val) +
        ((b₁.val * s : ℕ) : ZMod ((b₁ * b₂) * l).val)).val
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt]
    · ring
    · change (b₁.val * b₂.val) * (y t).val + b₁.val * s < (b₁.val * b₂.val) * l.val
      have hy : (y t).val + 1 ≤ l.val := Nat.succ_le_of_lt (y t).val_lt
      have hb1 : 0 < b₁.val := b₁.pos
      have hinner : b₂.val * (y t).val + s < b₂.val * l.val := by nlinarith
      calc (b₁.val * b₂.val) * (y t).val + b₁.val * s
          = b₁.val * (b₂.val * (y t).val + s) := by ring
        _ < b₁.val * (b₂.val * l.val) := Nat.mul_lt_mul_of_pos_left hinner hb1
        _ = (b₁.val * b₂.val) * l.val := by ring
  · simp only [if_neg ht, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ht,
      smul_zero, add_zero]
    change b₁.val * (b₂.val * (y t).val) = (su3BlockCoordinate (b₁ * b₂) l (y t)).val
    rw [su3BlockCoordinate_val]
    change b₁.val * (b₂.val * (y t).val) = (b₁.val * b₂.val) * (y t).val
    ring

/-- **Exact Straight-Link Semigroup Law (`blockLinks b₂ ∘ blockLinks b₁ = blockLinks (b₁ * b₂)`):**
Holds for EVERY compact `GaugeGroup g` and EVERY `b₁ b₂ l : ℕ+` (no lower bound on `l`!). -/
theorem blockLinks_mul_eq_comp (g : GaugeGroup) (b₁ b₂ : ℕ+) {l : ℕ+}
    (U : Configuration g (b₁ * (b₂ * l))) :
    blockLinks g b₂ (blockLinks g b₁ U) =
      blockLinks g (b₁ * b₂) (configCast (mul_assoc b₁ b₂ l).symm U) := by
  have hcast_path : ∀ {l₁ l₂ : ℕ+} (h : l₁ = l₂) (V : Configuration g l₁) (x : Site l₁) (i : Axis) (n : ℕ),
      straightPath (configCast h V) (siteCast h x) i n = straightPath V x i n := by
    intro l₁ l₂ h; subst h; intros; rfl
  have hgen (y : Site l) (i : Axis) (n : ℕ) (hn : n ≤ b₂.val) :
      straightPath (blockLinks g b₁ U) (blockSite b₂ y) i n =
        straightPath (configCast (mul_assoc b₁ b₂ l).symm U) (blockSite (b₁ * b₂) y) i (b₁.val * n) := by
    induction n with
    | zero => simp [straightPath]
    | succ n ih =>
      rw [straightPath, ih (Nat.le_of_succ_le hn), Nat.mul_succ, straightPath_add]
      congr 1
      change straightPath U (blockSite b₁ (blockSite b₂ y + n • Pi.single i 1)) i b₁.val = _
      rw [blockSite_mul_step_val b₁ b₂ l y i n (Nat.lt_of_succ_le hn)]
      have hback := hcast_path (mul_assoc b₁ b₂ l) (configCast (mul_assoc b₁ b₂ l).symm U)
        (blockSite (b₁ * b₂) y + (b₁.val * n) • Pi.single i 1) i b₁.val
      rw [configCast_trans, configCast_rfl] at hback
      exact hback
  funext ⟨y, i⟩
  change straightPath (blockLinks g b₁ U) (blockSite b₂ y) i b₂.val =
    straightPath (configCast (mul_assoc b₁ b₂ l).symm U) (blockSite (b₁ * b₂) y) i (b₁.val * b₂.val)
  exact hgen y i b₂.val le_rfl

/-- Iterated `k`-scale block-origin embedding `Site M → Site (iterSide k M)`. -/
def multiBlockSite : (k : ℕ) → {M : ℕ+} → Site M → Site (iterSide k M)
  | 0, _, y => y
  | k + 1, _, y => blockSite (2 : ℕ+) (multiBlockSite k y)

/-- **Exact `k`-Step Iterated `2⁴`-Block Gauge-Covariant Blocking Map `T_k`**
sending `Configuration g (iterSide k M)` to `Configuration g M` for ANY compact `GaugeGroup g`. -/
def multiBlockLinks (g : GaugeGroup) : (k : ℕ) → {M : ℕ+} →
    Configuration g (iterSide k M) → Configuration g M
  | 0, _, U => U
  | k + 1, _, U => multiBlockLinks g k (blockLinks g (2 : ℕ+) U)

/-- `SU(3)` specialization of the `k`-step iterated blocking map `T_k`. -/
abbrev su3MultiBlockLinks (k : ℕ) {M : ℕ+}
    (U : Configuration su3GaugeGroup (iterSide k M)) : Configuration su3GaugeGroup M :=
  multiBlockLinks su3GaugeGroup k U

theorem multiBlockLinks_continuous (g : GaugeGroup) (k : ℕ) (M : ℕ+) :
    Continuous (multiBlockLinks g k (M := M)) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact ih.comp (blockLinks_continuous g (2 : ℕ+) (iterSide k M))

/-- **Theorem 1A (Exact `k`-Step Gauge Covariance for Arbitrary Compact `GaugeGroup g`):**
For EVERY scale `k : ℕ`, EVERY coarse period `M` with `1 < M.val`, and EVERY fine gauge
transformation `Ω : Site (iterSide k M) → g.image`:
  `multiBlockLinks g k (gaugeAct Ω U) = gaugeAct (Ω ∘ multiBlockSite k) (multiBlockLinks g k U)`. -/
theorem multiBlockLinks_gauge (g : GaugeGroup) (k : ℕ) {M : ℕ+} (hM : 1 < M.val)
    (Ω : Site (iterSide k M) → g.image) (U : Configuration g (iterSide k M)) :
    multiBlockLinks g k (WilsonPolymer.gaugeAct Ω U) =
      WilsonPolymer.gaugeAct (Ω ∘ multiBlockSite k) (multiBlockLinks g k U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let Ω' : Site ((2 : ℕ+) * iterSide k M) → g.image := Ω
    let U' : Configuration g ((2 : ℕ+) * iterSide k M) := U
    change multiBlockLinks g k (blockLinks g (2 : ℕ+) (WilsonPolymer.gaugeAct Ω' U')) =
      WilsonPolymer.gaugeAct (Ω' ∘ blockSite (2 : ℕ+) ∘ multiBlockSite k)
        (multiBlockLinks g k (blockLinks g (2 : ℕ+) U'))
    rw [blockLinks_gauge g (2 : ℕ+) (iterSide_pos_lt k hM) Ω' U']
    exact ih (Ω' ∘ blockSite (2 : ℕ+)) (blockLinks g (2 : ℕ+) U')

/-- Exact `k`-step gauge covariance for `SU(3)` (`su3MultiBlockLinks`). -/
theorem su3MultiBlockLinks_gauge (k : ℕ) {M : ℕ+} (hM : 1 < M.val)
    (Ω : Site (iterSide k M) → G3) (U : Configuration su3GaugeGroup (iterSide k M)) :
    su3MultiBlockLinks k (WilsonPolymer.gaugeAct Ω U) =
      WilsonPolymer.gaugeAct (Ω ∘ multiBlockSite k) (su3MultiBlockLinks k U) :=
  multiBlockLinks_gauge su3GaugeGroup k hM Ω U

/-- Exact fine-lattice gauge invariance of `k`-step blocked `SU(3)` plaquettes. -/
theorem su3MultiBlockedPlaquette_gauge (k : ℕ) {M : ℕ+} (hM : 1 < M.val)
    (Ω : Site (iterSide k M) → G3) (p : Site M × Directions)
    (U : Configuration su3GaugeGroup (iterSide k M)) :
    su3PlaquetteTrace p (su3MultiBlockLinks k (WilsonPolymer.gaugeAct Ω U)) =
      su3PlaquetteTrace p (su3MultiBlockLinks k U) := by
  rw [su3MultiBlockLinks_gauge k hM, su3PlaquetteTrace_gauge_invariant]

/-- **Theorem 1B (Exact Multi-Scale Composition Law `T_{k₁ + k₂} = T_{k₁} ∘ T_{k₂}`):**
Blocking by `k₁ + k₂` steps equals blocking first by `k₂` steps from `(2^{k₁ + k₂} M)⁴`
to `(2^{k₁} M)⁴`, then by `k₁` steps to `M⁴`! -/
theorem multiBlockLinks_add (g : GaugeGroup) (k₁ k₂ : ℕ) {M : ℕ+}
    (U : Configuration g (iterSide (k₁ + k₂) M)) :
    multiBlockLinks g (k₁ + k₂) U =
      multiBlockLinks g k₁ (multiBlockLinks g k₂ (configCast (iterSide_add k₁ k₂ M) U)) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    change multiBlockLinks g (k₁ + k₂) (blockLinks g (2 : ℕ+) U) =
      multiBlockLinks g k₁ (multiBlockLinks g k₂ (blockLinks g (2 : ℕ+)
        (configCast (iterSide_add k₁ (k₂ + 1) M) U)))
    rw [ih (blockLinks g (2 : ℕ+) U)]
    congr 2
    exact blockLinks_configCast (2 : ℕ+) (iterSide_add k₁ k₂ M) U

/-- `SU(3)` specialization of the exact multi-scale composition law `T_{k₁ + k₂} = T_{k₁} ∘ T_{k₂}`. -/
theorem su3MultiBlockLinks_add (k₁ k₂ : ℕ) {M : ℕ+}
    (U : Configuration su3GaugeGroup (iterSide (k₁ + k₂) M)) :
    su3MultiBlockLinks (k₁ + k₂) U =
      su3MultiBlockLinks k₁ (su3MultiBlockLinks k₂ (configCast (iterSide_add k₁ k₂ M) U)) :=
  multiBlockLinks_add su3GaugeGroup k₁ k₂ U

/-- **Theorem 1C (Recursive `k`-Step Blocking Equals Direct `2^k`-Blocking):**
`multiBlockLinks g k U = blockLinks g (pow2 k) (configCast (iterSide_eq_pow2_mul k M) U)`. -/
theorem multiBlockLinks_eq_blockLinks_pow2 (g : GaugeGroup) (k : ℕ) {M : ℕ+}
    (U : Configuration g (iterSide k M)) :
    multiBlockLinks g k U = blockLinks g (pow2 k) (configCast (iterSide_eq_pow2_mul k M) U) := by
  induction k with
  | zero =>
    have hcast : ∀ {l₁ l₂ : ℕ+} (h : l₁ = l₂) (V : Configuration g l₁) (e : Site l₂ × Axis),
        configCast h V e = V (siteCast h.symm e.1, e.2) := by
      intro l₁ l₂ h; subst h; intros; rfl
    funext ⟨y, i⟩
    change U (y, i) = straightPath (configCast (iterSide_eq_pow2_mul 0 M) U) (blockSite (pow2 0) y) i 1
    simp only [straightPath, zero_smul, add_zero, one_mul]
    rw [hcast]
    congr 1
    refine Prod.ext ?_ rfl
    funext t
    apply ZMod.val_injective
    symm
    rw [siteCast_val]
    change (su3BlockCoordinate (pow2 0) M (y t)).val = (y t).val
    rw [su3BlockCoordinate_val]
    change 1 * (y t).val = (y t).val
    exact Nat.one_mul _
  | succ k ih =>
    change multiBlockLinks g k (blockLinks g (2 : ℕ+) U) = _
    rw [ih (blockLinks g (2 : ℕ+) U)]
    rw [blockLinks_configCast (2 : ℕ+) (iterSide_eq_pow2_mul k M) U]
    rw [blockLinks_mul_eq_comp g (2 : ℕ+) (pow2 k)]
    rw [configCast_trans]
    have hpow : (2 : ℕ+) * pow2 k = pow2 (k + 1) := by
      apply Subtype.ext; change 2 * 2 ^ k = 2 ^ (k + 1); rw [pow_succ']
    have hgen : ∀ (b₁ b₂ : ℕ+) (hb : b₁ = b₂) (h1 : iterSide (k + 1) M = b₁ * M)
        (h2 : iterSide (k + 1) M = b₂ * M),
        blockLinks g b₁ (configCast h1 U) = blockLinks g b₂ (configCast h2 U) := by
      intro b₁ b₂ hb; subst hb; intro h1 h2; rfl
    exact hgen ((2 : ℕ+) * pow2 k) (pow2 (k + 1)) hpow _ _

/-- `SU(3)` specialization: recursive `k`-step blocking equals `SU3BlockingAndContinuumBridge.su3BlockLinks (pow2 k)`. -/
theorem su3MultiBlockLinks_eq_su3BlockLinks_pow2 (k : ℕ) {M : ℕ+}
    (U : Configuration su3GaugeGroup (iterSide k M)) :
    su3MultiBlockLinks k U = su3BlockLinks (pow2 k) (configCast (iterSide_eq_pow2_mul k M) U) := by
  rw [su3MultiBlockLinks, multiBlockLinks_eq_blockLinks_pow2, blockLinks_su3_eq]

/-- The exact `k`-step RG-blocked Wilson probability measure on `Site M` for any compact `GaugeGroup g`. -/
def multiBlockedWilsonLaw (g : GaugeGroup) (k : ℕ) (M : ℕ+) (β : ℝ) (haar : Measure g.image) :
    Measure (Configuration g M) :=
  (wilsonLaw g (iterSide k M) β haar).map (multiBlockLinks g k)

/-- **Theorem 1D (Exact RG Semigroup Law on `k`-Step Blocked Measures):**
Pushing forward `wilsonLaw` by `k₁ + k₂` blocking steps equals pushing forward the `k₂`-step
blocked measure by `k₁` additional steps! -/
theorem multiBlockedWilsonLaw_add (g : GaugeGroup) (k₁ k₂ : ℕ) (M : ℕ+) (β : ℝ)
    (haar : Measure g.image) :
    multiBlockedWilsonLaw g (k₁ + k₂) M β haar =
      (multiBlockedWilsonLaw g k₂ (iterSide k₁ M) β haar).map (multiBlockLinks g k₁) := by
  unfold multiBlockedWilsonLaw
  rw [Measure.map_map (multiBlockLinks_continuous g k₁ M).measurable
      (multiBlockLinks_continuous g k₂ (iterSide k₁ M)).measurable]
  rw [← configCast_wilsonLaw (iterSide_add k₁ k₂ M) β haar]
  rw [Measure.map_map ((multiBlockLinks_continuous g k₁ M).comp (multiBlockLinks_continuous g k₂ (iterSide k₁ M))).measurable
      (configCast_continuous (iterSide_add k₁ k₂ M)).measurable]
  congr 1
  funext U
  exact multiBlockLinks_add g k₁ k₂ U

/-! ## 2. Exact Multi-Scale `(2^k)⁴` Spanning-Tree Axial Gauge & Zero-Jacobian Haar Invariance -/

/-- Local `k`-scale offset inside a `(2^k)⁴` macro-block (`{0, ..., 2^k - 1}⁴`, cardinality `16^k`). -/
abbrev MacroOffset (k : ℕ) := Axis → Fin (2 ^ k)

/-- Fine lattice site at macro-block `y : Site M` and `k`-scale local offset `ω : MacroOffset k`. -/
def macroFineSite (k : ℕ) (M : ℕ+) (y : Site M) (ω : MacroOffset k) : Site (iterSide k M) :=
  fun μ => ((2 ^ k * (y μ).val + (ω μ).val : ℕ) : ZMod (iterSide k M).val)

/-- Macro-block coordinate of a fine site `x : Site (iterSide k M)`. -/
def macroSiteBlock (k : ℕ) (M : ℕ+) (x : Site (iterSide k M)) : Site M :=
  fun μ => (((x μ).val / 2 ^ k : ℕ) : ZMod M.val)

/-- Local `(2^k)⁴` macro-block offset of a fine site `x : Site (iterSide k M)`. -/
def macroSiteOffset (k : ℕ) (M : ℕ+) (x : Site (iterSide k M)) : MacroOffset k :=
  fun μ => ⟨(x μ).val % 2 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩

private instance iterSideNeZero (k : ℕ) (M : ℕ+) : NeZero (iterSide k M).val :=
  ⟨(iterSide k M).ne_zero⟩

private instance posSideNeZero (M : ℕ+) : NeZero M.val :=
  ⟨M.ne_zero⟩

@[simp] theorem macroFineSite_val (k : ℕ) (M : ℕ+) (y : Site M) (ω : MacroOffset k) (μ : Axis) :
    (macroFineSite k M y ω μ).val = 2 ^ k * (y μ).val + (ω μ).val := by
  unfold macroFineSite
  apply ZMod.val_natCast_of_lt
  rw [iterSide_val]
  have hy : (y μ).val + 1 ≤ M.val := Nat.succ_le_of_lt (y μ).val_lt
  have hω : (ω μ).val < 2 ^ k := (ω μ).isLt
  nlinarith

@[simp] theorem macroSiteBlock_macroFineSite (k : ℕ) (M : ℕ+) (y : Site M) (ω : MacroOffset k) :
    macroSiteBlock k M (macroFineSite k M y ω) = y := by
  funext μ
  unfold macroSiteBlock
  rw [macroFineSite_val]
  have hdiv : (2 ^ k * (y μ).val + (ω μ).val) / 2 ^ k = (y μ).val := by
    rw [Nat.mul_add_div (pow_pos (by decide) k), Nat.div_eq_of_lt (ω μ).isLt, Nat.add_zero]
  rw [hdiv, ZMod.natCast_zmod_val]

@[simp] theorem macroSiteOffset_macroFineSite (k : ℕ) (M : ℕ+) (y : Site M) (ω : MacroOffset k) :
    macroSiteOffset k M (macroFineSite k M y ω) = ω := by
  funext μ
  unfold macroSiteOffset
  apply Fin.ext
  dsimp only
  rw [macroFineSite_val, Nat.mul_add_mod, Nat.mod_eq_of_lt (ω μ).isLt]

@[simp] theorem macroFineSite_macroSite (k : ℕ) (M : ℕ+) (x : Site (iterSide k M)) :
    macroFineSite k M (macroSiteBlock k M x) (macroSiteOffset k M x) = x := by
  funext μ
  apply ZMod.val_injective
  rw [macroFineSite_val]
  unfold macroSiteBlock macroSiteOffset
  have hx : (x μ).val < 2 ^ k * M.val := by rw [← iterSide_val]; exact (x μ).val_lt
  have hdiv_lt : (x μ).val / 2 ^ k < M.val := Nat.div_lt_of_lt_mul hx
  rw [ZMod.val_natCast_of_lt hdiv_lt]
  dsimp only
  exact Nat.div_add_mod (x μ).val (2 ^ k)

/-- Exact bijection `Site M × MacroOffset k ≃ Site (iterSide k M)` partitioning `(2^k M)⁴` into `M⁴`
disjoint `(2^k)⁴` macro-blocks of `16^k` sites each. -/
def macroSiteEquiv (k : ℕ) (M : ℕ+) : Site M × MacroOffset k ≃ Site (iterSide k M) where
  toFun p := macroFineSite k M p.1 p.2
  invFun x := (macroSiteBlock k M x, macroSiteOffset k M x)
  left_inv p := Prod.ext (macroSiteBlock_macroFineSite k M p.1 p.2) (macroSiteOffset_macroFineSite k M p.1 p.2)
  right_inv x := macroFineSite_macroSite k M x

theorem card_macroOffset (k : ℕ) : Fintype.card (MacroOffset k) = 16 ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Axis = 4 by decide, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Zero macro-offset matches the iterated block origin `multiBlockSite k y` identically! -/
theorem macroFineSite_zero_eq_multiBlockSite (k : ℕ) (M : ℕ+) (y : Site M) :
    macroFineSite k M y (fun _ => ⟨0, pow_pos (by decide) k⟩) = multiBlockSite k y := by
  have hval_mbs (m : ℕ) (μ : Axis) : (multiBlockSite m y μ).val = 2 ^ m * (y μ).val := by
    induction m with
    | zero => simp [multiBlockSite]
    | succ m ih =>
      change (su3BlockCoordinate (2 : ℕ+) (iterSide m M) (multiBlockSite m y μ)).val = _
      rw [su3BlockCoordinate_val, ih]
      change 2 * (2 ^ m * (y μ).val) = 2 ^ (m + 1) * (y μ).val
      rw [pow_succ']; ring
  funext μ
  apply ZMod.val_injective
  rw [macroFineSite_val, hval_mbs k μ]
  simp

/-- **Theorem 1E (Exact Coarse Gauge Invariance of the `k`-Step Blocked Wilson Law):**
For EVERY compact `GaugeGroup g`, EVERY `k : ℕ`, EVERY `M` with `1 < M.val`, EVERY `β : ℝ`,
EVERY Haar probability measure `haar`, and EVERY coarse gauge transformation `Ω_c : Site M → g.image`:
  `(multiBlockedWilsonLaw g k M β haar).map (gaugeAct Ω_c) = multiBlockedWilsonLaw g k M β haar`! -/
theorem multiBlockedWilsonLaw_gauge_invariant (g : GaugeGroup) (k : ℕ) {M : ℕ+} (hM : 1 < M.val)
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (Ω_c : Site M → g.image) :
    (multiBlockedWilsonLaw g k M β haar).map (WilsonPolymer.gaugeAct Ω_c) =
      multiBlockedWilsonLaw g k M β haar := by
  let Ω_f : Site (iterSide k M) → g.image := fun x => Ω_c (macroSiteBlock k M x)
  have hlift : Ω_f ∘ multiBlockSite k = Ω_c := by
    funext y
    change Ω_c (macroSiteBlock k M (multiBlockSite k y)) = Ω_c y
    rw [← macroFineSite_zero_eq_multiBlockSite k M y, macroSiteBlock_macroFineSite]
  have hgauge_cont : Continuous (WilsonPolymer.gaugeAct (g := g) Ω_c) := by
    refine continuous_pi fun e => ?_
    unfold WilsonPolymer.gaugeAct
    exact (continuous_const.mul (continuous_apply e)).mul continuous_const
  have hgauge_f_cont : Continuous (WilsonPolymer.gaugeAct (g := g) Ω_f) := by
    refine continuous_pi fun e => ?_
    unfold WilsonPolymer.gaugeAct
    exact (continuous_const.mul (continuous_apply e)).mul continuous_const
  unfold multiBlockedWilsonLaw
  rw [Measure.map_map hgauge_cont.measurable (multiBlockLinks_continuous g k M).measurable]
  have hcomp : WilsonPolymer.gaugeAct Ω_c ∘ multiBlockLinks g k =
      multiBlockLinks g k ∘ WilsonPolymer.gaugeAct Ω_f := by
    funext U
    change WilsonPolymer.gaugeAct Ω_c (multiBlockLinks g k U) =
      multiBlockLinks g k (WilsonPolymer.gaugeAct Ω_f U)
    rw [multiBlockLinks_gauge g k hM Ω_f U, hlift]
  rw [hcomp, ← Measure.map_map (multiBlockLinks_continuous g k M).measurable hgauge_f_cont.measurable,
    PhaseFour.wilsonLaw_map_gaugeAct β haar Ω_f]

/-- Stepping inside a `(2^k)⁴` macro-block by `r` units along axis `μ` whenever `(ω μ).val + r < 2^k`. -/
theorem macroFineSite_add_nsmul (k : ℕ) (M : ℕ+) (y : Site M) (ω : MacroOffset k) (μ : Axis)
    (r : ℕ) (hr : (ω μ).val + r < 2 ^ k) :
    macroFineSite k M y ω + r • Pi.single μ 1 =
      macroFineSite k M y (Function.update ω μ ⟨(ω μ).val + r, hr⟩) := by
  funext ν
  change macroFineSite k M y ω ν + r • ((Pi.single μ 1 : Site (iterSide k M)) ν) =
    macroFineSite k M y (Function.update ω μ ⟨(ω μ).val + r, hr⟩) ν
  by_cases h : ν = μ
  · subst h
    simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one, macroFineSite, Function.update_self]
    rw [← Nat.cast_add, Nat.add_assoc]
  · simp only [Pi.single_eq_of_ne h, smul_zero, add_zero, macroFineSite, Function.update_of_ne h]

/-- Canonical coordinate-ordered multi-scale spanning-tree edge predicate on `{0, ..., 2^k - 1}⁴`:
`(ω, μ)` is a macro-tree edge iff `(ω μ).val + 1 < 2^k` and all higher coordinates `ν > μ` vanish.
Cardinality: `(2^k - 1) * (1 + 2^k + 4^k + 8^k) = 16^k - 1` spanning all `16^k` sites! -/
def isMacroTreeOffsetEdge (k : ℕ) (ω : MacroOffset k) (μ : Axis) : Prop :=
  (ω μ).val + 1 < 2 ^ k ∧ ∀ ν : Axis, μ < ν → (ω ν).val = 0

instance (k : ℕ) (ω : MacroOffset k) (μ : Axis) : Decidable (isMacroTreeOffsetEdge k ω μ) := by
  unfold isMacroTreeOffsetEdge; infer_instance

/-- Multi-scale spanning-tree edge predicate lifted to the full `(2^k M)⁴` torus. -/
def isMultiTreeEdge (k : ℕ) (M : ℕ+) (e : Site (iterSide k M) × Axis) : Prop :=
  isMacroTreeOffsetEdge k (macroSiteOffset k M e.1) e.2

instance (k : ℕ) (M : ℕ+) (e : Site (iterSide k M) × Axis) : Decidable (isMultiTreeEdge k M e) := by
  unfold isMultiTreeEdge; infer_instance

/-- **Theorem 2A (Exact Multi-Scale Spanning-Tree Cardinality `16^k - 1` per Macro-Block):** -/
theorem card_macroTreeOffsetEdge (k : ℕ) :
    (Finset.univ.filter fun p : MacroOffset k × Axis => isMacroTreeOffsetEdge k p.1 p.2).card =
      16 ^ k - 1 := by
  set N : ℕ := 2 ^ k
  have hN : 1 ≤ N := Nat.one_le_pow k 2 (by decide)
  let S (μ : Axis) : Finset (MacroOffset k) :=
    Finset.univ.filter fun ω : MacroOffset k => isMacroTreeOffsetEdge k ω μ
  have hsplit : (Finset.univ.filter fun p : MacroOffset k × Axis => isMacroTreeOffsetEdge k p.1 p.2).card =
      ∑ μ : Axis, (S μ).card := by
    have heq : Finset.univ.filter (fun p : MacroOffset k × Axis => isMacroTreeOffsetEdge k p.1 p.2) =
        Finset.univ.biUnion (fun μ : Axis => (S μ).image fun ω => (ω, μ)) := by
      ext ⟨ω, μ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq, S]
      exact ⟨fun h => ⟨μ, ⟨ω, h, rfl, rfl⟩⟩, fun ⟨_, _, h, h1, h2⟩ => by subst h1; subst h2; exact h⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun μ _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    · intro μ₁ _ μ₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj h2').2.symm
  have haxis : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by intro i; fin_cases i <;> simp
  have hS0 : (S 0).card = N - 1 := by
    have hbij : (S 0).card = (Finset.univ : Finset (Fin (N - 1))).card := by
      refine Finset.card_bij (fun ω hω => ⟨(ω 0).val, by
          have h := (Finset.mem_filter.mp hω).2.1; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h1 ω₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2.2
        have h2' := (Finset.mem_filter.mp h2).2.2
        funext i; apply Fin.ext
        rcases haxis i with rfl | rfl | rfl | rfl
        · exact congrArg (fun x : Fin (N - 1) => x.val) heq
        · rw [h1' 1 (by decide), h2' 1 (by decide)]
        · rw [h1' 2 (by decide), h2' 2 (by decide)]
        · rw [h1' 3 (by decide), h2' 3 (by decide)]
      · intro a _
        let ω : MacroOffset k := ![⟨a.val, by have := a.isLt; omega⟩,
          ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
        refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · change a.val + 1 < N; have := a.isLt; omega
        · intro ν hν; rcases haxis ν with rfl | rfl | rfl | rfl <;> first | exact absurd hν (by decide) | rfl
        · apply Fin.ext; rfl
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hS1 : (S 1).card = N * (N - 1) := by
    have hbij : (S 1).card = (Finset.univ : Finset (Fin N × Fin (N - 1))).card := by
      refine Finset.card_bij (fun ω hω => (ω 0, ⟨(ω 1).val, by
          have h := (Finset.mem_filter.mp hω).2.1; omega⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h1 ω₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2.2
        have h2' := (Finset.mem_filter.mp h2).2.2
        funext i; apply Fin.ext
        rcases haxis i with rfl | rfl | rfl | rfl
        · exact congrArg (fun p => p.1.val) heq
        · exact congrArg (fun p => p.2.val) heq
        · rw [h1' 2 (by decide), h2' 2 (by decide)]
        · rw [h1' 3 (by decide), h2' 3 (by decide)]
      · rintro ⟨a0, a1⟩ _
        let ω : MacroOffset k := ![a0, ⟨a1.val, by have := a1.isLt; omega⟩,
          ⟨0, by omega⟩, ⟨0, by omega⟩]
        refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · change a1.val + 1 < N; have := a1.isLt; omega
        · intro ν hν; rcases haxis ν with rfl | rfl | rfl | rfl <;> first | exact absurd hν (by decide) | rfl
        · exact Prod.ext rfl (Fin.ext rfl)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hS2 : (S 2).card = N * N * (N - 1) := by
    have hbij : (S 2).card = (Finset.univ : Finset ((Fin N × Fin N) × Fin (N - 1))).card := by
      refine Finset.card_bij (fun ω hω => ((ω 0, ω 1), ⟨(ω 2).val, by
          have h := (Finset.mem_filter.mp hω).2.1; omega⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h1 ω₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2.2
        have h2' := (Finset.mem_filter.mp h2).2.2
        funext i; apply Fin.ext
        rcases haxis i with rfl | rfl | rfl | rfl
        · exact congrArg (fun p => p.1.1.val) heq
        · exact congrArg (fun p => p.1.2.val) heq
        · exact congrArg (fun p => p.2.val) heq
        · rw [h1' 3 (by decide), h2' 3 (by decide)]
      · rintro ⟨⟨a0, a1⟩, a2⟩ _
        let ω : MacroOffset k := ![a0, a1, ⟨a2.val, by have := a2.isLt; omega⟩, ⟨0, by omega⟩]
        refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · change a2.val + 1 < N; have := a2.isLt; omega
        · intro ν hν; rcases haxis ν with rfl | rfl | rfl | rfl <;> first | exact absurd hν (by decide) | rfl
        · exact Prod.ext (Prod.ext rfl rfl) (Fin.ext rfl)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hS3 : (S 3).card = N * N * N * (N - 1) := by
    have hbij : (S 3).card = (Finset.univ : Finset (((Fin N × Fin N) × Fin N) × Fin (N - 1))).card := by
      refine Finset.card_bij (fun ω hω => (((ω 0, ω 1), ω 2), ⟨(ω 3).val, by
          have h := (Finset.mem_filter.mp hω).2.1; omega⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ _ ω₂ _ heq
        funext i; apply Fin.ext
        rcases haxis i with rfl | rfl | rfl | rfl
        · exact congrArg (fun p => p.1.1.1.val) heq
        · exact congrArg (fun p => p.1.1.2.val) heq
        · exact congrArg (fun p => p.1.2.val) heq
        · exact congrArg (fun p => p.2.val) heq
      · rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ _
        let ω : MacroOffset k := ![a0, a1, a2, ⟨a3.val, by have := a3.isLt; omega⟩]
        refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · change a3.val + 1 < N; have := a3.isLt; omega
        · intro ν hν; rcases haxis ν with rfl | rfl | rfl | rfl <;> exact absurd hν (by decide)
        · exact Prod.ext (Prod.ext (Prod.ext rfl rfl) rfl) (Fin.ext rfl)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  rw [hsplit, Fin.sum_univ_four, hS0, hS1, hS2, hS3]
  have h16 : 16 ^ k = N * N * N * N := by
    dsimp [N]
    rw [show (16 : ℕ) = 2 * 2 * 2 * 2 by decide]
    simp only [mul_pow]
  rw [h16]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN
  rw [hm]
  have hsub1 : (1 + m) - 1 = m := by omega
  rw [hsub1]
  have halg : m + (1 + m) * m + (1 + m) * (1 + m) * m + (1 + m) * (1 + m) * (1 + m) * m + 1 =
      (1 + m) * (1 + m) * (1 + m) * (1 + m) := by ring
  omega

/-- Exact count of fixed multi-scale spanning-tree links on `(2^k M)⁴`: `(16^k - 1) * M⁴`. -/
theorem card_multiTreeEdge (k : ℕ) (M : ℕ+) :
    (Finset.univ.filter (isMultiTreeEdge k M)).card = (16 ^ k - 1) * Fintype.card (Site M) := by
  have hbij : (Finset.univ.filter (isMultiTreeEdge k M)).card =
      ((Finset.univ : Finset (Site M)) ×ˢ
        (Finset.univ.filter fun p : MacroOffset k × Axis => isMacroTreeOffsetEdge k p.1 p.2)).card := by
    refine Finset.card_bij
      (fun e _ => (macroSiteBlock k M e.1, (macroSiteOffset k M e.1, e.2))) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMultiTreeEdge] at he
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, he]
    · intro e₁ _ e₂ _ heq
      have h1 : macroSiteBlock k M e₁.1 = macroSiteBlock k M e₂.1 := congrArg Prod.fst heq
      have h2 : macroSiteOffset k M e₁.1 = macroSiteOffset k M e₂.1 := congrArg (fun p => p.2.1) heq
      have h3 : e₁.2 = e₂.2 := congrArg (fun p => p.2.2) heq
      refine Prod.ext ?_ h3
      rw [← macroFineSite_macroSite k M e₁.1, ← macroFineSite_macroSite k M e₂.1, h1, h2]
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      refine ⟨(macroFineSite k M q.1 q.2.1, q.2.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMultiTreeEdge,
          macroSiteOffset_macroFineSite, hq]
      · simp only [macroSiteBlock_macroFineSite, macroSiteOffset_macroFineSite]
  rw [hbij, Finset.card_product, Finset.card_univ, card_macroTreeOffsetEdge k, Nat.mul_comm]

/-- Exact count of remaining dynamical links in `k`-scale axial gauge: `(3 * 16^k + 1) * M⁴`
(`49 M⁴` at `k = 1`, `769 M⁴` at `k = 2`, ...). -/
theorem card_multiDynEdge (k : ℕ) (M : ℕ+) :
    (Finset.univ.filter fun e => ¬ isMultiTreeEdge k M e).card =
      (3 * 16 ^ k + 1) * Fintype.card (Site M) := by
  have htot : (Finset.univ.filter (isMultiTreeEdge k M)).card +
      (Finset.univ.filter fun e => ¬ isMultiTreeEdge k M e).card =
      Fintype.card (Site (iterSide k M) × Axis) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsite : Fintype.card (Site (iterSide k M)) = 16 ^ k * Fintype.card (Site M) := by
    rw [← Fintype.card_congr (macroSiteEquiv k M), Fintype.card_prod, card_macroOffset, Nat.mul_comm]
  have hax : Fintype.card Axis = 4 := by decide
  have h16pos : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by decide)
  rw [card_multiTreeEdge k M, Fintype.card_prod, hsite, hax] at htot
  have halg : (16 ^ k - 1) * Fintype.card (Site M) + (3 * 16 ^ k + 1) * Fintype.card (Site M) =
      16 ^ k * Fintype.card (Site M) * 4 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h16pos
    rw [hm, show (1 + m) - 1 = m by omega]; ring
  omega

/-- Coordinate prefix of a `k`-scale macro-offset: keeps axes `< m` and zeros axes `≥ m`. -/
def truncMacroOffset (k : ℕ) (ω : MacroOffset k) (m : ℕ) : MacroOffset k :=
  fun ν => if ν.val < m then ω ν else ⟨0, pow_pos (by decide) k⟩

private lemma truncMacroOffset_zero (k : ℕ) (ω : MacroOffset k) :
    truncMacroOffset k ω 0 = fun _ => ⟨0, pow_pos (by decide) k⟩ := by
  funext ν; simp [truncMacroOffset]

private lemma truncMacroOffset_four (k : ℕ) (ω : MacroOffset k) :
    truncMacroOffset k ω 4 = ω := by
  funext ν; simp [truncMacroOffset, ν.isLt]

private lemma truncMacroOffset_succ (k : ℕ) (ω : MacroOffset k) (μ : Axis) :
    truncMacroOffset k ω (μ.val + 1) = Function.update (truncMacroOffset k ω μ.val) μ (ω μ) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [truncMacroOffset]
  · rw [Function.update_of_ne h]
    unfold truncMacroOffset
    have hne : ν.val ≠ μ.val := fun hv => h (Fin.ext hv)
    by_cases hlt : ν.val < μ.val
    · simp [hlt, show ν.val < μ.val + 1 by omega]
    · simp [hlt, show ¬ ν.val < μ.val + 1 by omega]

/-- One axis leg of the multi-scale spanning-tree parallel transport (length `(ω μ).val`). -/
def macroTreeLeg (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U : Configuration g (iterSide k M)) (y : Site M) (ω : MacroOffset k) (μ : Axis) : g.image :=
  straightPath U (macroFineSite k M y (truncMacroOffset k ω μ.val)) μ (ω μ).val

/-- Explicit 4-leg multi-scale spanning-tree parallel transport from macro-origin `2^k y` to `x`. -/
def multiTreeTransport (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U : Configuration g (iterSide k M)) (x : Site (iterSide k M)) : g.image :=
  let y := macroSiteBlock k M x
  let ω := macroSiteOffset k M x
  macroTreeLeg g k M U y ω 0 *
    (macroTreeLeg g k M U y ω 1 *
      (macroTreeLeg g k M U y ω 2 * macroTreeLeg g k M U y ω 3))

/-- The `k`-scale `(2^k)⁴`-block spanning-tree axial gauge fixing map on `(2^k M)⁴`
for ANY compact `GaugeGroup g`. -/
def multiAxialFix (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U : Configuration g (iterSide k M)) : Configuration g (iterSide k M) :=
  WilsonPolymer.gaugeAct (multiTreeTransport g k M U) U

theorem multiTreeTransport_continuous (g : GaugeGroup) (k : ℕ) (M : ℕ+) (x : Site (iterSide k M)) :
    Continuous (fun U : Configuration g (iterSide k M) => multiTreeTransport g k M U x) := by
  unfold multiTreeTransport macroTreeLeg
  exact (straightPath_continuous ..).mul
    ((straightPath_continuous ..).mul ((straightPath_continuous ..).mul (straightPath_continuous ..)))

theorem multiAxialFix_continuous (g : GaugeGroup) (k : ℕ) (M : ℕ+) :
    Continuous (multiAxialFix g k M) := by
  refine continuous_pi fun e => ?_
  unfold multiAxialFix WilsonPolymer.gaugeAct
  exact ((multiTreeTransport_continuous g k M e.1).mul (continuous_apply e)).mul
    (multiTreeTransport_continuous g k M (e.1 + Pi.single e.2 1)).inv

/-- `multiTreeTransport` depends ONLY on the `(16^k - 1) * M⁴` multi-scale spanning-tree links! -/
theorem multiTreeTransport_eq_of_eq_on_tree (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U V : Configuration g (iterSide k M))
    (hT : ∀ e, isMultiTreeEdge k M e → U e = V e) (x : Site (iterSide k M)) :
    multiTreeTransport g k M U x = multiTreeTransport g k M V x := by
  have hleg (μ : Axis) : macroTreeLeg g k M U (macroSiteBlock k M x) (macroSiteOffset k M x) μ =
      macroTreeLeg g k M V (macroSiteBlock k M x) (macroSiteOffset k M x) μ := by
    set y := macroSiteBlock k M x
    set ω := macroSiteOffset k M x
    unfold macroTreeLeg
    have haux (n : ℕ) (hn : n ≤ (ω μ).val) :
        straightPath U (macroFineSite k M y (truncMacroOffset k ω μ.val)) μ n =
          straightPath V (macroFineSite k M y (truncMacroOffset k ω μ.val)) μ n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [straightPath, straightPath, ih (Nat.le_of_succ_le hn)]
        congr 1
        have hlt : n < 2 ^ k := lt_of_lt_of_le (Nat.lt_of_succ_le hn) (Nat.le_of_lt (ω μ).isLt)
        have h0 : (truncMacroOffset k ω μ.val μ).val = 0 := by simp [truncMacroOffset]
        have hr : (truncMacroOffset k ω μ.val μ).val + n < 2 ^ k := by omega
        rw [macroFineSite_add_nsmul k M y (truncMacroOffset k ω μ.val) μ n hr]
        apply hT
        unfold isMultiTreeEdge isMacroTreeOffsetEdge
        rw [macroSiteOffset_macroFineSite]
        refine ⟨?_, fun ν hν => ?_⟩
        · simp only [Function.update_self, h0, Nat.zero_add]
          exact lt_of_le_of_lt hn (ω μ).isLt
        · have hne : ν ≠ μ := ne_of_gt hν
          rw [Function.update_of_ne hne]
          simp [truncMacroOffset, show ¬ ν.val < μ.val by have : μ.val < ν.val := hν; omega]
    exact haux (ω μ).val le_rfl
  unfold multiTreeTransport
  dsimp only
  rw [hleg 0, hleg 1, hleg 2, hleg 3]

/-- At every macro-block origin `2^k y`, `multiTreeTransport` equals `1`. -/
@[simp] theorem multiTreeTransport_origin (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U : Configuration g (iterSide k M)) (y : Site M) :
    multiTreeTransport g k M U (macroFineSite k M y (fun _ => ⟨0, pow_pos (by decide) k⟩)) = 1 := by
  unfold multiTreeTransport macroTreeLeg
  simp only [macroSiteBlock_macroFineSite, macroSiteOffset_macroFineSite, straightPath, mul_one]

private lemma macroTreeLeg_gauge (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (Ω : Site (iterSide k M) → g.image) (U : Configuration g (iterSide k M))
    (y : Site M) (ω : MacroOffset k) (μ : Axis) :
    macroTreeLeg g k M (WilsonPolymer.gaugeAct Ω U) y ω μ =
      Ω (macroFineSite k M y (truncMacroOffset k ω μ.val)) *
      macroTreeLeg g k M U y ω μ *
      (Ω (macroFineSite k M y (truncMacroOffset k ω (μ.val + 1))))⁻¹ := by
  unfold macroTreeLeg
  rw [straightPath_gauge]
  have h0 : (truncMacroOffset k ω μ.val μ).val = 0 := by simp [truncMacroOffset]
  have hr : (truncMacroOffset k ω μ.val μ).val + (ω μ).val < 2 ^ k := by rw [h0, Nat.zero_add]; exact (ω μ).isLt
  rw [macroFineSite_add_nsmul k M y (truncMacroOffset k ω μ.val) μ (ω μ).val hr]
  have hfin : (⟨(truncMacroOffset k ω μ.val μ).val + (ω μ).val, hr⟩ : Fin (2 ^ k)) = ω μ := by
    apply Fin.ext; simp [h0]
  rw [hfin, ← truncMacroOffset_succ k ω μ]

/-- Exact gauge-transformation law of the `k`-scale spanning-tree parallel transport. -/
theorem multiTreeTransport_gauge (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (Ω : Site (iterSide k M) → g.image) (U : Configuration g (iterSide k M))
    (x : Site (iterSide k M)) :
    multiTreeTransport g k M (WilsonPolymer.gaugeAct Ω U) x =
      Ω (macroFineSite k M (macroSiteBlock k M x) (fun _ => ⟨0, pow_pos (by decide) k⟩)) *
      multiTreeTransport g k M U x *
      (Ω x)⁻¹ := by
  unfold multiTreeTransport
  dsimp only
  set y := macroSiteBlock k M x
  set ω := macroSiteOffset k M x
  rw [macroTreeLeg_gauge g k M Ω U y ω 0, macroTreeLeg_gauge g k M Ω U y ω 1,
    macroTreeLeg_gauge g k M Ω U y ω 2, macroTreeLeg_gauge g k M Ω U y ω 3]
  have ht0 : truncMacroOffset k ω 0 = fun _ => ⟨0, pow_pos (by decide) k⟩ := truncMacroOffset_zero k ω
  have ht4 : macroFineSite k M y (truncMacroOffset k ω 4) = x := by
    rw [truncMacroOffset_four]; exact macroFineSite_macroSite k M x
  change
    (Ω (macroFineSite k M y (truncMacroOffset k ω 0)) * macroTreeLeg g k M U y ω 0 *
      (Ω (macroFineSite k M y (truncMacroOffset k ω 1)))⁻¹) *
    ((Ω (macroFineSite k M y (truncMacroOffset k ω 1)) * macroTreeLeg g k M U y ω 1 *
      (Ω (macroFineSite k M y (truncMacroOffset k ω 2)))⁻¹) *
    ((Ω (macroFineSite k M y (truncMacroOffset k ω 2)) * macroTreeLeg g k M U y ω 2 *
      (Ω (macroFineSite k M y (truncMacroOffset k ω 3)))⁻¹) *
    (Ω (macroFineSite k M y (truncMacroOffset k ω 3)) * macroTreeLeg g k M U y ω 3 *
      (Ω (macroFineSite k M y (truncMacroOffset k ω 4)))⁻¹))) = _
  rw [ht0, ht4]
  group

/-- **Theorem 2B (Exact `k`-Scale Spanning-Tree Axial Gauge Fixing):**
`multiAxialFix g k M U` fixes ALL `(16^k - 1) * M⁴` multi-scale spanning-tree links to `1`! -/
theorem multiAxialFix_eq_one_on_tree (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U : Configuration g (iterSide k M))
    (e : Site (iterSide k M) × Axis) (he : isMultiTreeEdge k M e) :
    multiAxialFix g k M U e = 1 := by
  rcases e with ⟨x, μ⟩
  unfold multiAxialFix WilsonPolymer.gaugeAct
  dsimp only
  set y := macroSiteBlock k M x
  set ω := macroSiteOffset k M x
  have hx : x = macroFineSite k M y ω := (macroFineSite_macroSite k M x).symm
  have htree : (ω μ).val + 1 < 2 ^ k ∧ ∀ ν : Axis, μ < ν → (ω ν).val = 0 := he
  set ω' : MacroOffset k := Function.update ω μ ⟨(ω μ).val + 1, htree.1⟩
  have hstep : x + Pi.single μ 1 = macroFineSite k M y ω' := by
    rw [hx]
    simpa only [one_smul] using macroFineSite_add_nsmul k M y ω μ 1 htree.1
  have htr_eq (κ : Axis) (hκ : κ.val ≤ μ.val) : truncMacroOffset k ω' κ.val = truncMacroOffset k ω κ.val := by
    funext ν
    unfold truncMacroOffset
    by_cases hlt : ν.val < κ.val
    · simp only [hlt, ↓reduceIte]
      exact Function.update_of_ne (fun hv => by rw [hv] at hlt; omega) _ _
    · simp [hlt]
  have hleg_lt (κ : Axis) (hκ : κ.val < μ.val) :
      macroTreeLeg g k M U y ω' κ = macroTreeLeg g k M U y ω κ := by
    unfold macroTreeLeg
    have hne : κ ≠ μ := fun h => by rw [h] at hκ; exact lt_irrefl _ hκ
    simp only [ω', Function.update_of_ne hne, htr_eq κ hκ.le]
  have hleg_zero_gt (κ : Axis) (hκ : μ.val < κ.val) :
      macroTreeLeg g k M U y ω κ = 1 ∧ macroTreeLeg g k M U y ω' κ = 1 := by
    have hne : κ ≠ μ := fun h => by rw [h] at hκ; exact lt_irrefl _ hκ
    have h0 : (ω κ).val = 0 := htree.2 κ hκ
    have h0' : (ω' κ).val = 0 := by dsimp only [ω']; rw [Function.update_of_ne hne]; exact h0
    unfold macroTreeLeg
    rw [h0, h0']; exact ⟨rfl, rfl⟩
  have hleg_at : macroTreeLeg g k M U y ω' μ = macroTreeLeg g k M U y ω μ * U (x, μ) := by
    unfold macroTreeLeg
    rw [htr_eq μ le_rfl]
    have hv : (ω' μ).val = (ω μ).val + 1 := by simp [ω']
    rw [hv, straightPath]
    congr 1
    have h0 : (truncMacroOffset k ω μ.val μ).val = 0 := by simp [truncMacroOffset]
    have hr : (truncMacroOffset k ω μ.val μ).val + (ω μ).val < 2 ^ k := by
      rw [h0, Nat.zero_add]; exact (ω μ).isLt
    rw [macroFineSite_add_nsmul k M y (truncMacroOffset k ω μ.val) μ (ω μ).val hr]
    have hupd : Function.update (truncMacroOffset k ω μ.val) μ ⟨(truncMacroOffset k ω μ.val μ).val + (ω μ).val, hr⟩ = ω := by
      funext ν
      by_cases hν : ν = μ
      · subst hν; apply Fin.ext; simp [h0]
      · rw [Function.update_of_ne hν]; unfold truncMacroOffset
        by_cases hlt : ν.val < μ.val
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          apply Fin.ext
          have hgt : μ < ν := by
            change μ.val < ν.val; have : ν.val ≠ μ.val := fun hv => hν (Fin.ext hv); omega
          exact (htree.2 ν hgt).symm
    rw [hupd, ← hx]
  rw [hstep]
  unfold multiTreeTransport
  dsimp only
  rw [macroSiteBlock_macroFineSite, macroSiteOffset_macroFineSite]
  change (macroTreeLeg g k M U y ω 0 * (macroTreeLeg g k M U y ω 1 *
      (macroTreeLeg g k M U y ω 2 * macroTreeLeg g k M U y ω 3))) * U (x, μ) *
      (macroTreeLeg g k M U y ω' 0 * (macroTreeLeg g k M U y ω' 1 *
      (macroTreeLeg g k M U y ω' 2 * macroTreeLeg g k M U y ω' 3)))⁻¹ = 1
  have h0123 : ∀ (a : Axis), a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by intro a; fin_cases a <;> simp
  rcases h0123 μ with hμ | hμ | hμ | hμ
  · subst hμ
    rw [(hleg_zero_gt 1 (by decide)).1, (hleg_zero_gt 2 (by decide)).1, (hleg_zero_gt 3 (by decide)).1,
      (hleg_zero_gt 1 (by decide)).2, (hleg_zero_gt 2 (by decide)).2, (hleg_zero_gt 3 (by decide)).2,
      hleg_at]
    group
  · subst hμ
    rw [hleg_lt 0 (by decide), (hleg_zero_gt 2 (by decide)).1, (hleg_zero_gt 3 (by decide)).1,
      (hleg_zero_gt 2 (by decide)).2, (hleg_zero_gt 3 (by decide)).2, hleg_at]
    group
  · subst hμ
    rw [hleg_lt 0 (by decide), hleg_lt 1 (by decide), (hleg_zero_gt 3 (by decide)).1,
      (hleg_zero_gt 3 (by decide)).2, hleg_at]
    group
  · subst hμ
    rw [hleg_lt 0 (by decide), hleg_lt 1 (by decide), hleg_lt 2 (by decide), hleg_at]
    group

/-- Exact Wilson-energy invariance of the `k`-scale axial gauge for arbitrary `GaugeGroup g`. -/
theorem multiAxialFix_preserves_wilsonEnergy (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U : Configuration g (iterSide k M)) :
    wilsonEnergy (multiAxialFix g k M U) = wilsonEnergy U :=
  WilsonPolymer.wilsonEnergy_gauge_invariant (multiTreeTransport g k M U) U

/-- **Theorem 2C (Exact Preservation of `multiBlockLinks g k` & Single-Exit-Link Collapse):**
The `k`-scale axial gauge leaves EVERY `k`-step coarse blocked link 100% invariant, and for `k ≥ 1`
collapses the `2^k`-link straight path identically to ONE single macro-block exit link! -/
theorem multiAxialFix_preserves_multiBlockLinks (g : GaugeGroup) (k : ℕ) {M : ℕ+} (hM : 1 < M.val)
    (U : Configuration g (iterSide k M)) :
    multiBlockLinks g k (multiAxialFix g k M U) = multiBlockLinks g k U := by
  change multiBlockLinks g k (WilsonPolymer.gaugeAct (multiTreeTransport g k M U) U) = _
  rw [multiBlockLinks_gauge g k hM]
  funext ⟨y, μ⟩
  simp only [WilsonPolymer.gaugeAct, Function.comp_apply]
  have h0 (z : Site M) : multiTreeTransport g k M U (multiBlockSite k z) = 1 := by
    rw [← macroFineSite_zero_eq_multiBlockSite k M z]
    exact multiTreeTransport_origin g k M U z
  rw [h0 y, h0 (y + Pi.single μ 1), one_mul, inv_one, mul_one]

/-- Exit offset `(2^k - 1) e_μ` inside a `(2^k)⁴` macro-block. -/
def macroExitOffset (k : ℕ) (μ : Axis) : MacroOffset k :=
  Function.update (fun _ => ⟨0, pow_pos (by decide) k⟩) μ
    ⟨2 ^ k - 1, Nat.sub_lt (pow_pos (by decide) k) Nat.zero_lt_one⟩

theorem multiAxialFix_coarse_link_eq_exit (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (U : Configuration g (iterSide k M)) (y : Site M) (μ : Axis) :
    multiBlockLinks g k (multiAxialFix g k M U) (y, μ) =
      multiAxialFix g k M U (macroFineSite k M y (macroExitOffset k μ), μ) := by
  rw [multiBlockLinks_eq_blockLinks_pow2]
  change straightPath (configCast (iterSide_eq_pow2_mul k M) (multiAxialFix g k M U))
      (blockSite (pow2 k) y) μ (2 ^ k) = _
  have hcast_eq : ∀ {l₁ l₂ : ℕ+} (h : l₁ = l₂) (V : Configuration g l₁) (x : Site l₁) (n : ℕ),
      straightPath (configCast h V) (siteCast h x) μ n = straightPath V x μ n := by
    intro l₁ l₂ h; subst h; intros; rfl
  have hsite_eq : blockSite (pow2 k) y =
      siteCast (iterSide_eq_pow2_mul k M) (macroFineSite k M y (fun _ => ⟨0, pow_pos (by decide) k⟩)) := by
    funext t; apply ZMod.val_injective; rw [siteCast_val, macroFineSite_val]
    change (su3BlockCoordinate (pow2 k) M (y t)).val = 2 ^ k * (y t).val + 0
    rw [su3BlockCoordinate_val]; simp [pow2]
  rw [hsite_eq, hcast_eq]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hsplit : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hstep_path : straightPath (multiAxialFix g k M U)
        (macroFineSite k M y (fun _ => ⟨0, pow_pos (by decide) k⟩)) μ (2 ^ k) =
      straightPath (multiAxialFix g k M U)
        (macroFineSite k M y (fun _ => ⟨0, pow_pos (by decide) k⟩)) μ ((2 ^ k - 1) + 1) :=
    congrArg (straightPath (multiAxialFix g k M U)
      (macroFineSite k M y (fun _ => ⟨0, pow_pos (by decide) k⟩)) μ) hsplit
  rw [hstep_path, straightPath]
  have hpre (n : ℕ) (hn : n ≤ 2 ^ k - 1) :
      straightPath (multiAxialFix g k M U) (macroFineSite k M y (fun _ => ⟨0, pow_pos (by decide) k⟩)) μ n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [straightPath, ih (Nat.le_of_succ_le hn), one_mul]
      have hr : (0 : ℕ) + n < 2 ^ k := by omega
      have hstep := macroFineSite_add_nsmul k M y (fun _ => ⟨0, pow_pos (by decide) k⟩) μ n hr
      rw [hstep]
      apply multiAxialFix_eq_one_on_tree
      unfold isMultiTreeEdge isMacroTreeOffsetEdge
      rw [macroSiteOffset_macroFineSite]
      refine ⟨?_, fun ν hν => ?_⟩
      · simp only [Function.update_self]; omega
      · rw [Function.update_of_ne (ne_of_gt hν)]
  rw [hpre (2 ^ k - 1) le_rfl, one_mul]
  have hr : (0 : ℕ) + (2 ^ k - 1) < 2 ^ k := by omega
  have hstep := macroFineSite_add_nsmul k M y (fun _ => ⟨0, pow_pos (by decide) k⟩) μ (2 ^ k - 1) hr
  rw [hstep]
  have hoff : Function.update (fun _ : Axis => (⟨0, pow_pos (by decide) k⟩ : Fin (2 ^ k))) μ
      ⟨(0 : ℕ) + (2 ^ k - 1), hr⟩ = macroExitOffset k μ := by
    unfold macroExitOffset
    funext ν
    by_cases hν : ν = μ
    · subst hν; apply Fin.ext; simp
    · simp [Function.update_of_ne hν]
  rw [hoff]

/-- **Theorem 2D (Exact `k`-Scale Balaban Coarse Gauge Covariance):** -/
theorem multiAxialFix_coarse_gauge_covariant (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (Ω : Site (iterSide k M) → g.image) (U : Configuration g (iterSide k M)) :
    multiAxialFix g k M (WilsonPolymer.gaugeAct Ω U) =
      WilsonPolymer.gaugeAct
        (fun x => Ω (macroFineSite k M (macroSiteBlock k M x) (fun _ => ⟨0, pow_pos (by decide) k⟩)))
        (multiAxialFix g k M U) := by
  funext ⟨x, μ⟩
  change multiTreeTransport g k M (WilsonPolymer.gaugeAct Ω U) x *
      (WilsonPolymer.gaugeAct Ω U (x, μ)) *
      (multiTreeTransport g k M (WilsonPolymer.gaugeAct Ω U) (x + Pi.single μ 1))⁻¹ =
    Ω (macroFineSite k M (macroSiteBlock k M x) (fun _ => ⟨0, pow_pos (by decide) k⟩)) *
      (multiTreeTransport g k M U x * U (x, μ) *
        (multiTreeTransport g k M U (x + Pi.single μ 1))⁻¹) *
      (Ω (macroFineSite k M (macroSiteBlock k M (x + Pi.single μ 1)) (fun _ => ⟨0, pow_pos (by decide) k⟩)))⁻¹
  rw [multiTreeTransport_gauge g k M Ω U x, multiTreeTransport_gauge g k M Ω U (x + Pi.single μ 1)]
  unfold WilsonPolymer.gaugeAct
  dsimp only
  group

/-- Subtype of the `(16^k - 1) * M⁴` multi-scale spanning-tree edges on `(2^k M)⁴`. -/
abbrev MultiTreeEdge (k : ℕ) (M : ℕ+) := {e : Site (iterSide k M) × Axis // isMultiTreeEdge k M e}

/-- Subtype of the `(3 * 16^k + 1) * M⁴` dynamical edges on `(2^k M)⁴`. -/
abbrev MultiDynEdge (k : ℕ) (M : ℕ+) := {e : Site (iterSide k M) × Axis // ¬ isMultiTreeEdge k M e}

/-- Dynamical configuration in `k`-scale spanning-tree axial gauge. -/
abbrev MultiAxialConfig (g : GaugeGroup) (k : ℕ) (M : ℕ+) := MultiDynEdge k M → g.image

/-- Embed a `k`-scale axial configuration into `Configuration g (iterSide k M)` by setting all
`(16^k - 1) * M⁴` multi-scale tree links to `1`. -/
def embedMultiAxial (g : GaugeGroup) (k : ℕ) (M : ℕ+) (W : MultiAxialConfig g k M) :
    Configuration g (iterSide k M) :=
  fun e => if h : isMultiTreeEdge k M e then 1 else W ⟨e, h⟩

theorem embedMultiAxial_continuous (g : GaugeGroup) (k : ℕ) (M : ℕ+) :
    Continuous (embedMultiAxial g k M) := by
  refine continuous_pi fun e => ?_
  unfold embedMultiAxial
  by_cases h : isMultiTreeEdge k M e
  · simp only [dif_pos h]; exact continuous_const
  · simp only [dif_neg h]; exact continuous_apply (⟨e, h⟩ : MultiDynEdge k M)

/-- Product Haar prior on the `(3 * 16^k + 1) * M⁴` dynamical links in `k`-scale axial gauge. -/
def multiAxialPrior (g : GaugeGroup) (k : ℕ) (M : ℕ+) (haar : Measure g.image) :
    Measure (MultiAxialConfig g k M) :=
  Measure.pi fun _ : MultiDynEdge k M => haar

instance multiAxialPrior_isProbability (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (multiAxialPrior g k M haar) := by
  unfold multiAxialPrior; infer_instance

/-- Exact `k`-scale axial-gauge Wilson probability measure for ANY compact `GaugeGroup g`. -/
def multiAxialWilsonLaw (g : GaugeGroup) (k : ℕ) (M : ℕ+) (β : ℝ) (haar : Measure g.image) :
    Measure (MultiAxialConfig g k M) :=
  let density := fun W : MultiAxialConfig g k M => Real.exp (-β * wilsonEnergy (embedMultiAxial g k M W))
  (multiAxialPrior g k M haar).withDensity fun W =>
    ENNReal.ofReal (density W / ∫ V, density V ∂multiAxialPrior g k M haar)

private lemma ms_cont_int {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma gauge_haar_mp_mul_left_right {g : GaugeGroup}
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (a b : g.image) :
    MeasurePreserving (fun u : g.image => a * u * b) haar haar := by
  have hl : MeasurePreserving (fun u : g.image => a * u) haar haar :=
    measurePreserving_mul_left haar a
  have hr : MeasurePreserving (fun u : g.image => u * b) haar haar :=
    ⟨(continuous_mul_const b).measurable, PhaseFour.gaugeImage_haar_map_mul_right haar b⟩
  exact hr.comp hl

private lemma gauge_wilsonEnergy_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (fun U : Configuration g l => wilsonEnergy U) := by
  unfold wilsonEnergy
  refine continuous_finsetSum _ fun p _ => continuous_const.sub ?_
  refine (Complex.continuous_re.comp ?_).div_const _
  have hprod : Continuous (fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold plaquette; fun_prop
  have hval : Continuous (fun u : g.image =>
      ((u : UnitaryRepresentation g.n) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_id.matrix_trace).comp (hval.comp hprod)

private lemma ms_integral_exp_pos {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (ms_cont_int (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Theorem 2E (EXACT MULTI-SCALE ZERO-JACOBIAN HAAR INVARIANCE ACROSS ALL `k` SCALES & ALL COMPACT `GaugeGroup g`):**
For EVERY compact `GaugeGroup g` (including centerless `G₂, F₄, E₈` and `SU(N)`), EVERY `k : ℕ`,
EVERY `M : ℕ+`, EVERY probability Haar measure `haar`, and EVERY continuous observable `H`:
  `∫ U, H (multiAxialFix g k M U) ∂(Measure.pi fun _ => haar) = ∫ W, H (embedMultiAxial g k M W) ∂multiAxialPrior g k M haar`! -/
theorem multiAxialFix_haar_zero_jacobian (g : GaugeGroup) (k : ℕ) (M : ℕ+)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {H : Configuration g (iterSide k M) → ℝ} (hH : Continuous H) :
    ∫ U, H (multiAxialFix g k M U) ∂(Measure.pi fun _ : Site (iterSide k M) × Axis => haar) =
      ∫ W, H (embedMultiAxial g k M W) ∂multiAxialPrior g k M haar := by
  let E := Site (iterSide k M) × Axis
  let prior : Measure (Configuration g (iterSide k M)) := Measure.pi fun _ : E => haar
  let splitEq := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => g.image) (isMultiTreeEdge k M)
  let μT : Measure (MultiTreeEdge k M → g.image) := Measure.pi fun _ => haar
  haveI : IsProbabilityMeasure μT := by unfold μT; infer_instance
  have hmp_split : MeasurePreserving splitEq prior (μT.prod (multiAxialPrior g k M haar)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : E => haar) (isMultiTreeEdge k M)
  have hsplit_cont : Continuous splitEq.symm := by
    refine continuous_pi fun e => ?_
    change Continuous (fun p : (MultiTreeEdge k M → g.image) × MultiAxialConfig g k M =>
      if h : isMultiTreeEdge k M e then p.1 ⟨e, h⟩ else p.2 ⟨e, h⟩)
    by_cases h : isMultiTreeEdge k M e
    · simp only [dif_pos h]; exact (continuous_apply _).comp continuous_fst
    · simp only [dif_neg h]; exact (continuous_apply _).comp continuous_snd
  have hchg : ∫ U, H (multiAxialFix g k M U) ∂prior =
      ∫ p : (MultiTreeEdge k M → g.image) × MultiAxialConfig g k M,
        H (multiAxialFix g k M (splitEq.symm p)) ∂(μT.prod (multiAxialPrior g k M haar)) := by
    rw [← hmp_split.symm.integral_comp' (g := fun U => H (multiAxialFix g k M U))]
  rw [hchg]
  have hjoint_cont : Continuous (fun p : (MultiTreeEdge k M → g.image) × MultiAxialConfig g k M =>
      H (multiAxialFix g k M (splitEq.symm p))) :=
    hH.comp ((multiAxialFix_continuous g k M).comp hsplit_cont)
  rw [integral_prod _ (ms_cont_int hjoint_cont)]
  have hinner (T : MultiTreeEdge k M → g.image) :
      ∫ W, H (multiAxialFix g k M (splitEq.symm (T, W))) ∂multiAxialPrior g k M haar =
        ∫ W, H (embedMultiAxial g k M W) ∂multiAxialPrior g k M haar := by
    let U₀ : Configuration g (iterSide k M) := splitEq.symm (T, fun _ => 1)
    let ΩT : Site (iterSide k M) → g.image := multiTreeTransport g k M U₀
    let coordShift (e : MultiDynEdge k M) (u : g.image) : g.image :=
      ΩT e.1.1 * u * (ΩT (e.1.1 + Pi.single e.1.2 1))⁻¹
    let shiftW : MultiAxialConfig g k M → MultiAxialConfig g k M := fun W e => coordShift e (W e)
    have hmp_shift : MeasurePreserving shiftW (multiAxialPrior g k M haar) (multiAxialPrior g k M haar) :=
      measurePreserving_pi (fun _ : MultiDynEdge k M => haar) (fun _ : MultiDynEdge k M => haar)
        (f := coordShift) fun e =>
          gauge_haar_mp_mul_left_right haar (ΩT e.1.1) (ΩT (e.1.1 + Pi.single e.1.2 1))⁻¹
    have hpt (W : MultiAxialConfig g k M) :
        multiAxialFix g k M (splitEq.symm (T, W)) = embedMultiAxial g k M (shiftW W) := by
      funext e
      by_cases ht : isMultiTreeEdge k M e
      · rw [multiAxialFix_eq_one_on_tree g k M _ e ht]
        unfold embedMultiAxial; rw [dif_pos ht]
      · unfold embedMultiAxial; rw [dif_neg ht]
        unfold multiAxialFix WilsonPolymer.gaugeAct
        have htr_eq : ∀ z, multiTreeTransport g k M (splitEq.symm (T, W)) z = ΩT z := fun z =>
          multiTreeTransport_eq_of_eq_on_tree g k M _ U₀ (fun e' he' => by
            simp only [U₀, splitEq, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos he']) z
        rw [htr_eq e.1, htr_eq (e.1 + Pi.single e.2 1)]
        have hval : splitEq.symm (T, W) e = W ⟨e, ht⟩ := by
          simp only [splitEq, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg ht]
        rw [hval]
    simp_rw [hpt]
    have hcontE : Continuous (fun W : MultiAxialConfig g k M => H (embedMultiAxial g k M W)) :=
      hH.comp (embedMultiAxial_continuous g k M)
    rw [← integral_map hmp_shift.measurable.aemeasurable hcontE.aestronglyMeasurable, hmp_shift.map_eq]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

/-- **Theorem 2F (Exact `k`-Scale Axial-Gauge Wilson-Law Equivalence for Arbitrary `GaugeGroup g`):**
For EVERY compact `GaugeGroup g`, EVERY `k : ℕ`, EVERY `M : ℕ+`, EVERY `β : ℝ`, and EVERY
continuous gauge-invariant observable `F`:
  `∫ U, F U ∂wilsonLaw g (iterSide k M) β haar = ∫ W, F (embedMultiAxial g k M W) ∂multiAxialWilsonLaw g k M β haar`! -/
theorem multiAxial_wilsonLaw_eq (g : GaugeGroup) (k : ℕ) (M : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {F : Configuration g (iterSide k M) → ℝ} (hF : Continuous F)
    (hInv : ∀ Ω U, F (WilsonPolymer.gaugeAct Ω U) = F U) :
    ∫ U, F U ∂wilsonLaw g (iterSide k M) β haar =
      ∫ W, F (embedMultiAxial g k M W) ∂multiAxialWilsonLaw g k M β haar := by
  let prior : Measure (Configuration g (iterSide k M)) := Measure.pi fun _ => haar
  haveI : IsProbabilityMeasure prior := by unfold prior; infer_instance
  have hcontE : Continuous (fun U : Configuration g (iterSide k M) => -β * wilsonEnergy U) :=
    continuous_const.mul (gauge_wilsonEnergy_continuous g (iterSide k M))
  have hcontEA : Continuous (fun W : MultiAxialConfig g k M => -β * wilsonEnergy (embedMultiAxial g k M W)) :=
    hcontE.comp (embedMultiAxial_continuous g k M)
  have hZ_eq : ∫ U, Real.exp (-β * wilsonEnergy U) ∂prior =
      ∫ W, Real.exp (-β * wilsonEnergy (embedMultiAxial g k M W)) ∂multiAxialPrior g k M haar := by
    have hpt : (fun U => Real.exp (-β * wilsonEnergy U)) =
        fun U => Real.exp (-β * wilsonEnergy (multiAxialFix g k M U)) := by
      funext U; rw [multiAxialFix_preserves_wilsonEnergy]
    rw [hpt]
    exact multiAxialFix_haar_zero_jacobian g k M haar (Real.continuous_exp.comp hcontE)
  have hN_eq : ∫ U, Real.exp (-β * wilsonEnergy U) * F U ∂prior =
      ∫ W, Real.exp (-β * wilsonEnergy (embedMultiAxial g k M W)) * F (embedMultiAxial g k M W)
        ∂multiAxialPrior g k M haar := by
    have hpt : (fun U => Real.exp (-β * wilsonEnergy U) * F U) =
        fun U => Real.exp (-β * wilsonEnergy (multiAxialFix g k M U)) * F (multiAxialFix g k M U) := by
      funext U; rw [multiAxialFix_preserves_wilsonEnergy, multiAxialFix, hInv]
    rw [hpt]
    exact multiAxialFix_haar_zero_jacobian g k M haar ((Real.continuous_exp.comp hcontE).mul hF)
  have hZpos : 0 < ∫ U, Real.exp (-β * wilsonEnergy U) ∂prior := ms_integral_exp_pos hcontE
  have hZposA : 0 < ∫ W, Real.exp (-β * wilsonEnergy (embedMultiAxial g k M W)) ∂multiAxialPrior g k M haar :=
    ms_integral_exp_pos hcontEA
  have hLHS : ∫ U, F U ∂wilsonLaw g (iterSide k M) β haar =
      (∫ U, Real.exp (-β * wilsonEnergy U) * F U ∂prior) /
      (∫ V, Real.exp (-β * wilsonEnergy V) ∂prior) := by
    unfold wilsonLaw
    dsimp only
    have hm : Measurable (fun U : Configuration g (iterSide k M) =>
        ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / ∫ V, Real.exp (-β * wilsonEnergy V) ∂prior)) :=
      ((Real.continuous_exp.comp hcontE).measurable.div_const _).ennreal_ofReal
    rw [show (Measure.pi fun _ : Site (iterSide k M) × Axis => haar) = prior from rfl]
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
      div_mul_eq_mul_div, integral_div]
  have hRHS : ∫ W, F (embedMultiAxial g k M W) ∂multiAxialWilsonLaw g k M β haar =
      (∫ W, Real.exp (-β * wilsonEnergy (embedMultiAxial g k M W)) * F (embedMultiAxial g k M W)
          ∂multiAxialPrior g k M haar) /
      (∫ V, Real.exp (-β * wilsonEnergy (embedMultiAxial g k M V)) ∂multiAxialPrior g k M haar) := by
    unfold multiAxialWilsonLaw
    have hm : Measurable (fun W : MultiAxialConfig g k M =>
        ENNReal.ofReal (Real.exp (-β * wilsonEnergy (embedMultiAxial g k M W)) /
          ∫ V, Real.exp (-β * wilsonEnergy (embedMultiAxial g k M V)) ∂multiAxialPrior g k M haar)) :=
      ((Real.continuous_exp.comp hcontEA).measurable.div_const _).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZposA.le), smul_eq_mul,
      div_mul_eq_mul_div, integral_div]
  rw [hLHS, hRHS, hN_eq, hZ_eq]

/-- **Compatibility with Lemma #2 (`SU3BalabanBlockStep`):**
At `k = 1` and `g = su3GaugeGroup`, `multiAxialFix` coincides identically with `blockAxialFix`! -/
theorem multiAxialFix_one_eq_blockAxialFix (M : ℕ+)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    multiAxialFix su3GaugeGroup 1 M U = blockAxialFix M U := by
  let U1 : Configuration su3GaugeGroup (iterSide 1 M) := U
  have htr (x : Site (iterSide 1 M)) : multiTreeTransport su3GaugeGroup 1 M U1 x = blockTreeTransport M U x := by
    have hleg (μ : Axis) : macroTreeLeg su3GaugeGroup 1 M U1 (macroSiteBlock 1 M x) (macroSiteOffset 1 M x) μ =
        treeStep M U (fineSiteBlock M x) (fineSiteOffset M x) μ := by
      unfold macroTreeLeg treeStep
      have hb : macroSiteBlock 1 M x = fineSiteBlock M x := rfl
      have ho : macroSiteOffset 1 M x = fineSiteOffset M x := rfl
      have htrunc : truncMacroOffset 1 (macroSiteOffset 1 M x) μ.val =
          truncOffset (fineSiteOffset M x) μ.val := by
        funext ν; unfold truncMacroOffset truncOffset; rfl
      have hfs : macroFineSite 1 M (macroSiteBlock 1 M x) (truncMacroOffset 1 (macroSiteOffset 1 M x) μ.val) =
          blockFineSite M (fineSiteBlock M x) (truncOffset (fineSiteOffset M x) μ.val) := by
        rw [hb, htrunc]; funext ν; rfl
      by_cases h1 : fineSiteOffset M x μ = 1
      · rw [if_pos h1]
        have hv : (macroSiteOffset 1 M x μ).val = 1 := by rw [ho, h1]; rfl
        rw [hv, straightPath, straightPath, one_mul, zero_smul, add_zero, hfs]
        rfl
      · rw [if_neg h1]
        have hlt := (fineSiteOffset M x μ).isLt
        have hv : (macroSiteOffset 1 M x μ).val = 0 := by
          rw [ho]; have hne : (fineSiteOffset M x μ).val ≠ 1 := fun h => h1 (Fin.ext h); omega
        rw [hv]; rfl
    unfold multiTreeTransport blockTreeTransport
    dsimp only
    rw [hleg 0, hleg 1, hleg 2, hleg 3]
  funext (e : Site (iterSide 1 M) × Axis)
  let x1 : Site (iterSide 1 M) := e.1
  let x2 : Site (iterSide 1 M) := e.1 + Pi.single e.2 1
  change multiTreeTransport su3GaugeGroup 1 M U1 x1 * U1 e *
      (multiTreeTransport su3GaugeGroup 1 M U1 x2)⁻¹ =
    blockTreeTransport M U x1 * U e * (blockTreeTransport M U x2)⁻¹
  rw [htr x1, htr x2]

/-! ## 3. Volume-Uniform Balaban Polymer Banach Norm & Multi-Step Inductive Contraction (Center-Free!) -/

/-- A volume-indexed 4D polymer geometry with a volume-uniform Kotecký–Preiss coordination bound
`coordBound > 0` (100% independent of lattice side `M` and completely center-free!). -/
structure UniformPolymerGeometry where
  Polymer : ℕ+ → Type
  [decEq : ∀ M, DecidableEq (Polymer M)]
  [fintype : ∀ M, Fintype (Polymer M)]
  [nonempty : ∀ M, Nonempty (Polymer M)]
  incompat : ∀ M, Polymer M → Polymer M → Prop
  [decIncompat : ∀ M, DecidableRel (incompat M)]
  refl : ∀ M γ, incompat M γ γ
  symm : ∀ M γ₁ γ₂, incompat M γ₁ γ₂ → incompat M γ₂ γ₁
  /-- Polymer Banach-norm decay weight `w_norm(γ) ≥ 0` (`‖K‖ = sup_{M, γ} ‖K_M(γ)‖ exp(w_norm γ)`). -/
  weight : ∀ M, Polymer M → ℝ
  weight_nonneg : ∀ M γ, 0 ≤ weight M γ
  /-- Kotecký–Preiss test function `a(γ) ≥ 0`. -/
  kpWeight : ∀ M, Polymer M → ℝ
  kpWeight_nonneg : ∀ M γ, 0 ≤ kpWeight M γ
  /-- Volume-uniform coordination ceiling `C_KP > 0` (independent of `M`!). -/
  coordBound : ℝ
  coordBound_pos : 0 < coordBound
  /-- Volume-uniform weighted neighborhood ceiling across ALL lattice sides `M : ℕ+`:
  `∑_{γ' ∼ γ} exp(kpWeight γ' - weight γ') ≤ coordBound * kpWeight γ`. -/
  nbhd_bound : ∀ (M : ℕ+) (γ : Polymer M),
    ∑ γ' ∈ Finset.univ.filter (incompat M γ),
      Real.exp (kpWeight M γ' - weight M γ') ≤ coordBound * kpWeight M γ

attribute [instance] UniformPolymerGeometry.decEq
attribute [instance] UniformPolymerGeometry.fintype
attribute [instance] UniformPolymerGeometry.nonempty
attribute [instance] UniformPolymerGeometry.decIncompat

/-- Exact volume-uniform Kotecký–Preiss convergence radius `κ_KP(G) = G.coordBound⁻¹ > 0`. -/
def kappaKP (G : UniformPolymerGeometry) : ℝ := (G.coordBound)⁻¹

theorem kappaKP_pos (G : UniformPolymerGeometry) : 0 < kappaKP G :=
  inv_pos.mpr G.coordBound_pos

/-- Finite-volume weighted Balaban Banach norm on `G.Polymer M`:
  `‖K‖_{M} := sup_{γ ∈ Polymer M} (‖K γ‖ * exp(weight M γ))`. -/
def volPolymerNorm (G : UniformPolymerGeometry) (M : ℕ+) (K : G.Polymer M → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun γ : G.Polymer M => ‖K γ‖ * Real.exp (G.weight M γ))

theorem volPolymerNorm_le_iff (G : UniformPolymerGeometry) (M : ℕ+) (K : G.Polymer M → ℂ) (C : ℝ) :
    volPolymerNorm G M K ≤ C ↔ ∀ γ : G.Polymer M, ‖K γ‖ * Real.exp (G.weight M γ) ≤ C := by
  unfold volPolymerNorm
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

theorem le_volPolymerNorm (G : UniformPolymerGeometry) (M : ℕ+) (K : G.Polymer M → ℂ)
    (γ : G.Polymer M) :
    ‖K γ‖ * Real.exp (G.weight M γ) ≤ volPolymerNorm G M K :=
  Finset.le_sup' (fun γ : G.Polymer M => ‖K γ‖ * Real.exp (G.weight M γ)) (Finset.mem_univ γ)

theorem volPolymerNorm_nonneg (G : UniformPolymerGeometry) (M : ℕ+) (K : G.Polymer M → ℂ) :
    0 ≤ volPolymerNorm G M K := by
  obtain ⟨γ₀⟩ := G.nonempty M
  exact le_trans (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (le_volPolymerNorm G M K γ₀)

theorem volPolymerNorm_zero (G : UniformPolymerGeometry) (M : ℕ+) :
    volPolymerNorm G M 0 = 0 := by
  apply le_antisymm
  · rw [volPolymerNorm_le_iff]; intro γ; simp
  · exact volPolymerNorm_nonneg G M 0

theorem volPolymerNorm_eq_zero (G : UniformPolymerGeometry) (M : ℕ+) (K : G.Polymer M → ℂ) :
    volPolymerNorm G M K = 0 ↔ K = 0 := by
  constructor
  · intro h
    funext γ
    have hle := (le_volPolymerNorm G M K γ).trans h.le
    have h0 : ‖K γ‖ ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact absurd hle (not_le.mpr (mul_pos hpos (Real.exp_pos _)))
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  · rintro rfl; exact volPolymerNorm_zero G M

theorem volPolymerNorm_smul (G : UniformPolymerGeometry) (M : ℕ+) (c : ℂ) (K : G.Polymer M → ℂ) :
    volPolymerNorm G M (c • K) = ‖c‖ * volPolymerNorm G M K := by
  apply le_antisymm
  · rw [volPolymerNorm_le_iff]; intro γ
    change ‖c * K γ‖ * Real.exp (G.weight M γ) ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_volPolymerNorm G M K γ) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [volPolymerNorm_zero]
    · have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcp, volPolymerNorm_le_iff]
      intro γ
      rw [le_div_iff₀' hcp, ← mul_assoc, ← norm_mul]
      exact le_volPolymerNorm G M (c • K) γ

theorem volPolymerNorm_add_le (G : UniformPolymerGeometry) (M : ℕ+)
    (K₁ K₂ : G.Polymer M → ℂ) :
    volPolymerNorm G M (K₁ + K₂) ≤ volPolymerNorm G M K₁ + volPolymerNorm G M K₂ := by
  rw [volPolymerNorm_le_iff]; intro γ
  change ‖K₁ γ + K₂ γ‖ * Real.exp (G.weight M γ) ≤ _
  calc ‖K₁ γ + K₂ γ‖ * Real.exp (G.weight M γ)
      ≤ (‖K₁ γ‖ + ‖K₂ γ‖) * Real.exp (G.weight M γ) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    _ = ‖K₁ γ‖ * Real.exp (G.weight M γ) + ‖K₂ γ‖ * Real.exp (G.weight M γ) := add_mul ..
    _ ≤ volPolymerNorm G M K₁ + volPolymerNorm G M K₂ :=
        add_le_add (le_volPolymerNorm G M K₁ γ) (le_volPolymerNorm G M K₂ γ)

/-- **Volume-Uniform Balaban Polymer Banach Space** over `G`:
families of finite-volume polymer activities `K_M : G.Polymer M → ℂ` uniformly bounded across ALL
lattice volumes `M : ℕ+`! -/
structure UniformPolymerActivity (G : UniformPolymerGeometry) where
  activity : ∀ M : ℕ+, G.Polymer M → ℂ
  bdd : ∃ C : ℝ, ∀ M : ℕ+, volPolymerNorm G M (activity M) ≤ C

namespace UniformPolymerActivity

variable {G : UniformPolymerGeometry}

@[ext] theorem ext {K₁ K₂ : UniformPolymerActivity G}
    (h : ∀ M γ, K₁.activity M γ = K₂.activity M γ) : K₁ = K₂ := by
  cases K₁; cases K₂; simp only [mk.injEq]
  funext M γ; exact h M γ

instance : Zero (UniformPolymerActivity G) where
  zero := ⟨fun _ => 0, ⟨0, fun M => (volPolymerNorm_zero G M).le⟩⟩

instance : Add (UniformPolymerActivity G) where
  add K₁ K₂ :=
    ⟨fun M => K₁.activity M + K₂.activity M, by
      obtain ⟨C₁, h₁⟩ := K₁.bdd
      obtain ⟨C₂, h₂⟩ := K₂.bdd
      exact ⟨C₁ + C₂, fun M => (volPolymerNorm_add_le G M _ _).trans (add_le_add (h₁ M) (h₂ M))⟩⟩

instance : SMul ℂ (UniformPolymerActivity G) where
  smul c K :=
    ⟨fun M => c • K.activity M, by
      obtain ⟨C, hC⟩ := K.bdd
      exact ⟨‖c‖ * C, fun M => by
        rw [volPolymerNorm_smul]; exact mul_le_mul_of_nonneg_left (hC M) (norm_nonneg c)⟩⟩

end UniformPolymerActivity

/-- **Volume-Uniform Balaban Polymer Banach Norm** (completely independent of volume `M`!):
  `‖K‖_Balaban := sup_{M : ℕ+} sup_{γ ∈ Polymer M} ‖K_M(γ)‖ exp(weight M γ)`. -/
def balabanPolymerNorm (G : UniformPolymerGeometry) (K : UniformPolymerActivity G) : ℝ :=
  sSup (Set.range fun M : ℕ+ => volPolymerNorm G M (K.activity M))

private lemma range_bddAbove (G : UniformPolymerGeometry) (K : UniformPolymerActivity G) :
    BddAbove (Set.range fun M : ℕ+ => volPolymerNorm G M (K.activity M)) := by
  obtain ⟨C, hC⟩ := K.bdd
  exact ⟨C, by rintro _ ⟨M, rfl⟩; exact hC M⟩

theorem volPolymerNorm_le_balabanPolymerNorm (G : UniformPolymerGeometry)
    (K : UniformPolymerActivity G) (M : ℕ+) :
    volPolymerNorm G M (K.activity M) ≤ balabanPolymerNorm G K :=
  le_csSup (range_bddAbove G K) ⟨M, rfl⟩

theorem balabanPolymerNorm_le_iff (G : UniformPolymerGeometry) (K : UniformPolymerActivity G) (C : ℝ) :
    balabanPolymerNorm G K ≤ C ↔ ∀ M : ℕ+, volPolymerNorm G M (K.activity M) ≤ C := by
  unfold balabanPolymerNorm
  constructor
  · intro h M; exact (le_csSup (range_bddAbove G K) ⟨M, rfl⟩).trans h
  · intro h
    refine csSup_le ⟨volPolymerNorm G 1 (K.activity 1), ⟨1, rfl⟩⟩ ?_
    rintro _ ⟨M, rfl⟩; exact h M

theorem balabanPolymerNorm_nonneg (G : UniformPolymerGeometry) (K : UniformPolymerActivity G) :
    0 ≤ balabanPolymerNorm G K :=
  (volPolymerNorm_nonneg G 1 (K.activity 1)).trans (volPolymerNorm_le_balabanPolymerNorm G K 1)

theorem balabanPolymerNorm_zero (G : UniformPolymerGeometry) :
    balabanPolymerNorm G 0 = 0 := by
  apply le_antisymm
  · rw [balabanPolymerNorm_le_iff]; intro M; exact (volPolymerNorm_zero G M).le
  · exact balabanPolymerNorm_nonneg G 0

theorem balabanPolymerNorm_eq_zero (G : UniformPolymerGeometry) (K : UniformPolymerActivity G) :
    balabanPolymerNorm G K = 0 ↔ K = 0 := by
  constructor
  · intro h
    ext M γ
    have hm : volPolymerNorm G M (K.activity M) = 0 :=
      le_antisymm ((volPolymerNorm_le_balabanPolymerNorm G K M).trans h.le) (volPolymerNorm_nonneg G M _)
    have hK := (volPolymerNorm_eq_zero G M (K.activity M)).mp hm
    exact congrFun hK γ
  · rintro rfl; exact balabanPolymerNorm_zero G

theorem balabanPolymerNorm_smul (G : UniformPolymerGeometry) (c : ℂ) (K : UniformPolymerActivity G) :
    balabanPolymerNorm G (c • K) = ‖c‖ * balabanPolymerNorm G K := by
  apply le_antisymm
  · rw [balabanPolymerNorm_le_iff]; intro M
    change volPolymerNorm G M (c • K.activity M) ≤ _
    rw [volPolymerNorm_smul]
    exact mul_le_mul_of_nonneg_left (volPolymerNorm_le_balabanPolymerNorm G K M) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [balabanPolymerNorm_zero, show (0 : ℂ) • K = 0 by ext M γ; change (0 : ℂ) * _ = 0; simp]
    · have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcp, balabanPolymerNorm_le_iff]
      intro M
      rw [le_div_iff₀' hcp, ← volPolymerNorm_smul]
      exact volPolymerNorm_le_balabanPolymerNorm G (c • K) M

theorem balabanPolymerNorm_add_le (G : UniformPolymerGeometry) (K₁ K₂ : UniformPolymerActivity G) :
    balabanPolymerNorm G (K₁ + K₂) ≤ balabanPolymerNorm G K₁ + balabanPolymerNorm G K₂ := by
  rw [balabanPolymerNorm_le_iff]; intro M
  exact (volPolymerNorm_add_le G M (K₁.activity M) (K₂.activity M)).trans
    (add_le_add (volPolymerNorm_le_balabanPolymerNorm G K₁ M) (volPolymerNorm_le_balabanPolymerNorm G K₂ M))

theorem activity_norm_le_balabanPolymerNorm (G : UniformPolymerGeometry)
    (K : UniformPolymerActivity G) (M : ℕ+) (γ : G.Polymer M) :
    ‖K.activity M γ‖ ≤ balabanPolymerNorm G K * Real.exp (-G.weight M γ) := by
  have h1 := (le_volPolymerNorm G M (K.activity M) γ).trans (volPolymerNorm_le_balabanPolymerNorm G K M)
  rw [Real.exp_neg]
  calc ‖K.activity M γ‖
      = (‖K.activity M γ‖ * Real.exp (G.weight M γ)) * (Real.exp (G.weight M γ))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    _ ≤ balabanPolymerNorm G K * (Real.exp (G.weight M γ))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos _).le)

/-- Instantiate `WilsonPolymer.PolymerModel` at lattice side `M` from any `UniformPolymerActivity G`. -/
def polymerModelAt (G : UniformPolymerGeometry) (M : ℕ+) (K : UniformPolymerActivity G) :
    PolymerModel (G.Polymer M) where
  incompat := G.incompat M
  decIncompat := G.decIncompat M
  refl := G.refl M
  symm := G.symm M
  w := K.activity M
  a := G.kpWeight M
  a_nonneg := G.kpWeight_nonneg M

/-- **Theorem 3A (Volume-Uniform Balaban Banach Ball ⇒ Exact Kotecký–Preiss Convergence Across ALL Volumes `M`):**
Whenever `balabanPolymerNorm G K ≤ kappaKP G`, EVERY finite-volume polymer model `polymerModelAt G M K`
satisfies `KoteckyPreissCond Finset.univ`, non-vanishing partition functions `Z(Λ) ≠ 0`, and
volume-uniform ratio & boundary-sensitivity bounds! -/
theorem balabanPolymerNorm_implies_kotecky_preiss (G : UniformPolymerGeometry)
    (K : UniformPolymerActivity G) (hBall : balabanPolymerNorm G K ≤ kappaKP G) (M : ℕ+) :
    let P := polymerModelAt G M K
    P.KoteckyPreissCond Finset.univ ∧
    (∀ Λ ⊆ (Finset.univ : Finset (G.Polymer M)),
      P.Z Λ ≠ 0 ∧
      (∀ γ ∈ Λ, ‖P.Z (Λ.erase γ) / P.Z Λ‖ ≤
        Real.exp (balabanPolymerNorm G K * Real.exp (G.kpWeight M γ - G.weight M γ))) ∧
      (∀ bdy ⊆ Λ, ‖P.Z (Λ \ bdy) / P.Z Λ‖ ≤
        Real.exp (balabanPolymerNorm G K *
          ∑ γ ∈ bdy, Real.exp (G.kpWeight M γ - G.weight M γ)))) := by
  intro P
  have hKP : P.KoteckyPreissCond Finset.univ := by
    intro γ _
    have hterm (γ' : G.Polymer M) :
        ‖P.w γ'‖ * Real.exp (P.a γ') ≤
          balabanPolymerNorm G K * Real.exp (G.kpWeight M γ' - G.weight M γ') := by
      have h1 := activity_norm_le_balabanPolymerNorm G K M γ'
      calc ‖K.activity M γ'‖ * Real.exp (G.kpWeight M γ')
          ≤ (balabanPolymerNorm G K * Real.exp (-G.weight M γ')) * Real.exp (G.kpWeight M γ') :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = balabanPolymerNorm G K * (Real.exp (-G.weight M γ') * Real.exp (G.kpWeight M γ')) := mul_assoc ..
        _ = balabanPolymerNorm G K * Real.exp (G.kpWeight M γ' - G.weight M γ') := by
            rw [← Real.exp_add]; congr 2; ring
    calc ∑ γ' ∈ P.nbhd γ Finset.univ, ‖P.w γ'‖ * Real.exp (P.a γ')
        ≤ ∑ γ' ∈ P.nbhd γ Finset.univ,
            balabanPolymerNorm G K * Real.exp (G.kpWeight M γ' - G.weight M γ') :=
          Finset.sum_le_sum fun γ' _ => hterm γ'
      _ = balabanPolymerNorm G K *
            ∑ γ' ∈ Finset.univ.filter (G.incompat M γ),
              Real.exp (G.kpWeight M γ' - G.weight M γ') := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ balabanPolymerNorm G K * (G.coordBound * G.kpWeight M γ) :=
          mul_le_mul_of_nonneg_left (G.nbhd_bound M γ) (balabanPolymerNorm_nonneg G K)
      _ ≤ (G.coordBound)⁻¹ * (G.coordBound * G.kpWeight M γ) :=
          mul_le_mul_of_nonneg_right hBall (mul_nonneg G.coordBound_pos.le (G.kpWeight_nonneg M γ))
      _ = G.kpWeight M γ := by
          rw [← mul_assoc, inv_mul_cancel₀ G.coordBound_pos.ne', one_mul]
  have hres := P.kotecky_preiss_partition_nonvanishing_and_ratio hKP
  refine ⟨hKP, fun Λ hΛ => ?_⟩
  obtain ⟨hZ, hrat⟩ := hres Λ hΛ
  refine ⟨hZ, fun γ hγ => (hrat γ hγ).trans (Real.exp_le_exp.mpr ?_), fun bdy hbdy => ?_⟩
  · calc ‖K.activity M γ‖ * Real.exp (G.kpWeight M γ)
        ≤ (balabanPolymerNorm G K * Real.exp (-G.weight M γ)) * Real.exp (G.kpWeight M γ) :=
          mul_le_mul_of_nonneg_right (activity_norm_le_balabanPolymerNorm G K M γ) (Real.exp_pos _).le
      _ = balabanPolymerNorm G K * Real.exp (G.kpWeight M γ - G.weight M γ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hb := (P.kotecky_preiss_boundary_ratio_bound hKP hΛ hbdy).2
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    calc ‖K.activity M γ‖ * Real.exp (G.kpWeight M γ)
        ≤ (balabanPolymerNorm G K * Real.exp (-G.weight M γ)) * Real.exp (G.kpWeight M γ) :=
          mul_le_mul_of_nonneg_right (activity_norm_le_balabanPolymerNorm G K M γ) (Real.exp_pos _).le
      _ = balabanPolymerNorm G K * Real.exp (G.kpWeight M γ - G.weight M γ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### Concrete Center-Free Polymer Geometries Wired Directly to Lemma #2 (`SU3BalabanBlockStep`) -/

/-- Concrete Instance 1: `2⁴`-block large-field polymer geometry (`Site M`, `blockAdjacent`, `κ_KP = (81 e)⁻¹`). -/
def blockLargeFieldGeometry : UniformPolymerGeometry where
  Polymer := fun M => Site M
  incompat := blockAdjacent
  refl := blockAdjacent_refl
  symm := blockAdjacent_symm
  weight := fun _ _ => 0
  weight_nonneg := fun _ _ => le_rfl
  kpWeight := fun _ _ => 1
  kpWeight_nonneg := fun _ _ => zero_le_one
  coordBound := 81 * Real.exp 1
  coordBound_pos := by positivity
  nbhd_bound := fun M y => by
    simp only [sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.filter (blockAdjacent M y)).card : ℝ) ≤ 81 := by
      exact_mod_cast card_blockAdjacent_le_81 M y
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos 1).le

/-- Concrete Instance 2: `2⁴`-block face-bridge polymer geometry (`Site M × Axis`, `coarseFaceIncompat`, `κ_KP = (16 e)⁻¹`). -/
def coarseFaceBridgeGeometry : UniformPolymerGeometry where
  Polymer := fun M => Site M × Axis
  incompat := coarseFaceIncompat
  refl := coarseFaceIncompat_refl
  symm := coarseFaceIncompat_symm
  weight := fun _ _ => 0
  weight_nonneg := fun _ _ => le_rfl
  kpWeight := fun _ _ => 1
  kpWeight_nonneg := fun _ _ => zero_le_one
  coordBound := 16 * Real.exp 1
  coordBound_pos := by positivity
  nbhd_bound := fun M e => by
    simp only [sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.filter (coarseFaceIncompat M e)).card : ℝ) ≤ 16 := by
      exact_mod_cast card_coarseFaceIncompat_le_16 M e
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos 1).le

/-- Concrete Instance 3: Exponentially weighted `2⁴`-block Banach polymer geometry with decay exponent `A ≥ 0`. -/
def expWeightedBlockGeometry (A : ℝ) (hA : 0 ≤ A) : UniformPolymerGeometry where
  Polymer := fun M => Site M
  incompat := blockAdjacent
  refl := blockAdjacent_refl
  symm := blockAdjacent_symm
  weight := fun _ _ => A
  weight_nonneg := fun _ _ => hA
  kpWeight := fun _ _ => 1
  kpWeight_nonneg := fun _ _ => zero_le_one
  coordBound := 81 * Real.exp (1 - A)
  coordBound_pos := by positivity
  nbhd_bound := fun M y => by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.filter (blockAdjacent M y)).card : ℝ) ≤ 81 := by
      exact_mod_cast card_blockAdjacent_le_81 M y
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-! ### 1-Step Balaban Reblocking Contraction Operator & Exact `k`-Step Inductive Stability Theorem -/

/-- **1-Step Balaban RG Reblocking Contraction Operator** `R(β, K) = (β', K')` on a volume-uniform
polymer Banach space `UniformPolymerActivity G` (completely center-free, works for arbitrary compact
simple `GaugeGroup g`!).
Notice that contractivity `‖K'‖ ≤ γ ‖K‖ + ε(β)` and coupling flow `β' ∈ [β - Δ₊(β), β - Δ₋(β)]`
are ONLY required inside the inductive Banach ball `‖K‖ ≤ ρ* < κ_KP(G)` — never outside it! -/
structure BalabanReblockOp (G : UniformPolymerGeometry) where
  nextBeta : ℝ → UniformPolymerActivity G → ℝ
  nextPolymer : ℝ → UniformPolymerActivity G → UniformPolymerActivity G
  deltaMinus : ℝ → ℝ
  deltaPlus : ℝ → ℝ
  gamma : ℝ
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1
  rhoStar : ℝ
  rhoStar_pos : 0 < rhoStar
  rhoStar_lt_kp : rhoStar < kappaKP G
  eps : ℝ → ℝ
  eps_nonneg : ∀ β, 0 ≤ eps β
  beta_flow_bounds : ∀ β K, balabanPolymerNorm G K ≤ rhoStar →
    β - deltaPlus β ≤ nextBeta β K ∧ nextBeta β K ≤ β - deltaMinus β
  polymer_contraction : ∀ β K, balabanPolymerNorm G K ≤ rhoStar →
    balabanPolymerNorm G (nextPolymer β K) ≤ gamma * balabanPolymerNorm G K + eps β

/-- Iterated `j`-step Balaban RG trajectory `(β_j, K_j) = R^j(β₀, K₀)`. -/
def rgState {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) : ℕ → ℝ × UniformPolymerActivity G
  | 0 => (β₀, K₀)
  | j + 1 =>
      let st := rgState R β₀ K₀ j
      (R.nextBeta st.1 st.2, R.nextPolymer st.1 st.2)

/-- Effective running coupling `β_j` after `j` Balaban blocking steps. -/
def rgBeta {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) (j : ℕ) : ℝ :=
  (rgState R β₀ K₀ j).1

/-- Effective volume-uniform polymer activity `K_j` after `j` Balaban blocking steps. -/
def rgPolymer {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) (j : ℕ) : UniformPolymerActivity G :=
  (rgState R β₀ K₀ j).2

@[simp] theorem rgBeta_zero {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) : rgBeta R β₀ K₀ 0 = β₀ := rfl

@[simp] theorem rgPolymer_zero {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) : rgPolymer R β₀ K₀ 0 = K₀ := rfl

@[simp] theorem rgBeta_succ {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) (j : ℕ) :
    rgBeta R β₀ K₀ (j + 1) = R.nextBeta (rgBeta R β₀ K₀ j) (rgPolymer R β₀ K₀ j) := rfl

@[simp] theorem rgPolymer_succ {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) (j : ℕ) :
    rgPolymer R β₀ K₀ (j + 1) = R.nextPolymer (rgBeta R β₀ K₀ j) (rgPolymer R β₀ K₀ j) := rfl

/-- **Theorem 3B (EXACT `k`-STEP BALABAN INDUCTIVE POLYMER STABILITY & KP INVARIANCE):**
If `‖K₀‖ ≤ ρ*` and the Balaban source-dominance inequality `ε(β_j) ≤ (1 - γ) ρ*` holds for all
`j < k`, then for EVERY scale `j ≤ k` (100% uniformly in lattice volume `M : ℕ+`!):
1. `balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤ R.rhoStar`,
2. `balabanPolymerNorm G (rgPolymer R β₀ K₀ j) < kappaKP G`,
3. For EVERY lattice volume `M : ℕ+`, the scale-`j` polymer model satisfies `KoteckyPreissCond Finset.univ`,
   non-vanishing partition functions `Z(Λ) ≠ 0`, and uniform-in-`M` ratio & boundary-sensitivity bounds! -/
theorem balaban_multistep_polymer_stability {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) (k : ℕ)
    (hInit : balabanPolymerNorm G K₀ ≤ R.rhoStar)
    (hSrc : ∀ j < k, R.eps (rgBeta R β₀ K₀ j) ≤ (1 - R.gamma) * R.rhoStar) :
    ∀ j ≤ k,
      balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤ R.rhoStar ∧
      balabanPolymerNorm G (rgPolymer R β₀ K₀ j) < kappaKP G ∧
      ∀ M : ℕ+,
        let P := polymerModelAt G M (rgPolymer R β₀ K₀ j)
        P.KoteckyPreissCond Finset.univ ∧
        (∀ Λ ⊆ (Finset.univ : Finset (G.Polymer M)), P.Z Λ ≠ 0) := by
  have hnorm : ∀ j ≤ k, balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤ R.rhoStar := by
    intro j hj
    induction j with
    | zero => exact hInit
    | succ j ih =>
      have hjlt : j < k := Nat.lt_of_succ_le hj
      have hprev : balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤ R.rhoStar := ih hjlt.le
      have hstep := R.polymer_contraction (rgBeta R β₀ K₀ j) (rgPolymer R β₀ K₀ j) hprev
      have heps := hSrc j hjlt
      calc balabanPolymerNorm G (rgPolymer R β₀ K₀ (j + 1))
          ≤ R.gamma * balabanPolymerNorm G (rgPolymer R β₀ K₀ j) + R.eps (rgBeta R β₀ K₀ j) := hstep
        _ ≤ R.gamma * R.rhoStar + (1 - R.gamma) * R.rhoStar :=
            add_le_add (mul_le_mul_of_nonneg_left hprev R.gamma_pos.le) heps
        _ = R.rhoStar := by ring
  intro j hj
  have hle := hnorm j hj
  have hlt := lt_of_le_of_lt hle R.rhoStar_lt_kp
  refine ⟨hle, hlt, fun M => ?_⟩
  have hkp := balabanPolymerNorm_implies_kotecky_preiss G (rgPolymer R β₀ K₀ j) hlt.le M
  exact ⟨hkp.1, fun Λ hΛ => (hkp.2 Λ hΛ).1⟩

/-- **Theorem 3C (Quantitative Geometric Contraction Bound Across `k` Scales):**
If `∀ j < k, R.eps (rgBeta R β₀ K₀ j) ≤ ε_max` with `ε_max ≤ (1 - R.gamma) * R.rhoStar`, then for EVERY `j ≤ k`:
  `‖K_j‖ ≤ γ^j ‖K₀‖ + ((1 - γ^j) / (1 - γ)) * ε_max ≤ ρ*`. -/
theorem balaban_multistep_polymer_geometric_bound {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) (k : ℕ) {ε_max : ℝ}
    (hInit : balabanPolymerNorm G K₀ ≤ R.rhoStar)
    (hEpsCap : ε_max ≤ (1 - R.gamma) * R.rhoStar)
    (hSrc : ∀ j < k, R.eps (rgBeta R β₀ K₀ j) ≤ ε_max) :
    ∀ j ≤ k,
      balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤
        R.gamma ^ j * balabanPolymerNorm G K₀ +
          ((1 - R.gamma ^ j) / (1 - R.gamma)) * ε_max ∧
      R.gamma ^ j * balabanPolymerNorm G K₀ +
        ((1 - R.gamma ^ j) / (1 - R.gamma)) * ε_max ≤ R.rhoStar := by
  have hstab := balaban_multistep_polymer_stability R β₀ K₀ k hInit (fun j hj => (hSrc j hj).trans hEpsCap)
  have h1mg : 0 < 1 - R.gamma := sub_pos.mpr R.gamma_lt_one
  intro j hj
  have hgeo : balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤
      R.gamma ^ j * balabanPolymerNorm G K₀ + ((1 - R.gamma ^ j) / (1 - R.gamma)) * ε_max := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjlt : j < k := Nat.lt_of_succ_le hj
      have hprev := (hstab j hjlt.le).1
      have hstep := R.polymer_contraction (rgBeta R β₀ K₀ j) (rgPolymer R β₀ K₀ j) hprev
      have hih := ih hjlt.le
      calc balabanPolymerNorm G (rgPolymer R β₀ K₀ (j + 1))
          ≤ R.gamma * balabanPolymerNorm G (rgPolymer R β₀ K₀ j) + R.eps (rgBeta R β₀ K₀ j) := hstep
        _ ≤ R.gamma * (R.gamma ^ j * balabanPolymerNorm G K₀ +
              ((1 - R.gamma ^ j) / (1 - R.gamma)) * ε_max) + ε_max :=
            add_le_add (mul_le_mul_of_nonneg_left hih R.gamma_pos.le) (hSrc j hjlt)
        _ = R.gamma ^ (j + 1) * balabanPolymerNorm G K₀ +
              ((1 - R.gamma ^ (j + 1)) / (1 - R.gamma)) * ε_max := by
            rw [pow_succ']; field_simp [h1mg.ne']; ring
  refine ⟨hgeo, ?_⟩
  have hpow_le : R.gamma ^ j ≤ 1 := pow_le_one₀ R.gamma_pos.le R.gamma_lt_one.le
  have hcoeff_nn : 0 ≤ (1 - R.gamma ^ j) / (1 - R.gamma) := div_nonneg (sub_nonneg.mpr hpow_le) h1mg.le
  calc R.gamma ^ j * balabanPolymerNorm G K₀ + ((1 - R.gamma ^ j) / (1 - R.gamma)) * ε_max
      ≤ R.gamma ^ j * R.rhoStar + ((1 - R.gamma ^ j) / (1 - R.gamma)) * ((1 - R.gamma) * R.rhoStar) :=
        add_le_add (mul_le_mul_of_nonneg_left hInit (pow_nonneg R.gamma_pos.le j))
          (mul_le_mul_of_nonneg_left hEpsCap hcoeff_nn)
    _ = R.rhoStar := by field_simp [h1mg.ne']; ring

/-- **Theorem 3D (Exact `k`-Step Coupling-Flow Telescoping Bracket):**
Under `k`-step Balaban polymer stability, the running coupling satisfies
  `β₀ - ∑_{i < j} Δ₊(β_i) ≤ β_j ≤ β₀ - ∑_{i < j} Δ₋(β_i)` for EVERY `j ≤ k`! -/
theorem balaban_multistep_beta_flow {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity G) (k : ℕ)
    (hInit : balabanPolymerNorm G K₀ ≤ R.rhoStar)
    (hSrc : ∀ j < k, R.eps (rgBeta R β₀ K₀ j) ≤ (1 - R.gamma) * R.rhoStar) :
    ∀ j ≤ k,
      β₀ - ∑ i ∈ Finset.range j, R.deltaPlus (rgBeta R β₀ K₀ i) ≤ rgBeta R β₀ K₀ j ∧
      rgBeta R β₀ K₀ j ≤ β₀ - ∑ i ∈ Finset.range j, R.deltaMinus (rgBeta R β₀ K₀ i) := by
  have hstab := balaban_multistep_polymer_stability R β₀ K₀ k hInit hSrc
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j < k := Nat.lt_of_succ_le hj
    obtain ⟨hlo, hhi⟩ := ih hjlt.le
    obtain ⟨hs_lo, hs_hi⟩ := R.beta_flow_bounds (rgBeta R β₀ K₀ j) (rgPolymer R β₀ K₀ j) (hstab j hjlt.le).1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, rgBeta_succ]
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 3E (Exact Finite-Step Canyon-Crossing Step Count):**
If on the canyon `β > β_strong` the 1-step coupling drift obeys `0 < δ_min ≤ Δ₋(β)` AND the
Balaban source inequality `ε(β_j) ≤ (1 - γ) ρ*` holds while `β_j > β_strong`, then within
at most `k_max = ⌈(β₀ - β_strong) / δ_min⌉` Balaban steps the trajectory **exits the canyon**
(`β_k ≤ β_strong`) while maintaining full volume-uniform Kotecký–Preiss convergence at EVERY step `j ≤ k`! -/
theorem balaban_canyon_crossing_step_count {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ β_strong δ_min : ℝ) (K₀ : UniformPolymerActivity G)
    (hδ : 0 < δ_min)
    (hInit : balabanPolymerNorm G K₀ ≤ R.rhoStar)
    (hDrift : ∀ β, β_strong < β → δ_min ≤ R.deltaMinus β)
    (hSrc : ∀ j, (∀ i ≤ j, β_strong < rgBeta R β₀ K₀ i) →
      R.eps (rgBeta R β₀ K₀ j) ≤ (1 - R.gamma) * R.rhoStar) :
    ∃ k : ℕ, k ≤ Nat.ceil ((β₀ - β_strong) / δ_min) ∧
      rgBeta R β₀ K₀ k ≤ β_strong ∧
      ∀ j ≤ k, balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤ R.rhoStar ∧
        balabanPolymerNorm G (rgPolymer R β₀ K₀ j) < kappaKP G := by
  classical
  let k_max : ℕ := Nat.ceil ((β₀ - β_strong) / δ_min)
  have hex : ∃ k ≤ k_max, rgBeta R β₀ K₀ k ≤ β_strong := by
    by_contra hno
    push Not at hno
    have hSrcAll : ∀ j < k_max, R.eps (rgBeta R β₀ K₀ j) ≤ (1 - R.gamma) * R.rhoStar := by
      intro j hj
      exact hSrc j fun i hi => hno i (le_trans hi hj.le)
    have hflow := (balaban_multistep_beta_flow R β₀ K₀ k_max hInit hSrcAll k_max le_rfl).2
    have hsum_ge : (k_max : ℝ) * δ_min ≤ ∑ i ∈ Finset.range k_max, R.deltaMinus (rgBeta R β₀ K₀ i) := by
      calc (k_max : ℝ) * δ_min
          = ∑ _i ∈ Finset.range k_max, δ_min := by simp [Finset.sum_const]
        _ ≤ ∑ i ∈ Finset.range k_max, R.deltaMinus (rgBeta R β₀ K₀ i) :=
            Finset.sum_le_sum fun i hi => hDrift _ (hno i (Finset.mem_range.mp hi).le)
    have hceil : (β₀ - β_strong) / δ_min ≤ (k_max : ℝ) := Nat.le_ceil _
    have hmul : β₀ - β_strong ≤ (k_max : ℝ) * δ_min := (div_le_iff₀ hδ).mp hceil
    have hgt := hno k_max le_rfl
    linarith
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_le : k ≤ k_max := hk_spec.1
  have hk_land : rgBeta R β₀ K₀ k ≤ β_strong := hk_spec.2
  have hk_min : ∀ i < k, β_strong < rgBeta R β₀ K₀ i := by
    intro i hi
    by_contra hle; push Not at hle
    exact Nat.find_min hex hi ⟨le_trans hi.le hk_le, hle⟩
  have hSrc_k : ∀ j < k, R.eps (rgBeta R β₀ K₀ j) ≤ (1 - R.gamma) * R.rhoStar := by
    intro j hj
    exact hSrc j fun i hi => hk_min i (lt_of_le_of_lt hi hj)
  have hstab := balaban_multistep_polymer_stability R β₀ K₀ k hInit hSrc_k
  exact ⟨k, hk_le, hk_land, fun j hj => ⟨(hstab j hj).1, (hstab j hj).2.1⟩⟩

/-- **Concrete `SU(3)` Weak-Coupling Witness Wired to Lemma #2 (`SU3BalabanBlockStep`):**
In the verified weak-coupling regime `β ≥ 1584`, the `SU(3)` face-bridge Mayer polymer activity
at `κ = 1/46` (`SU3BalabanBlock.face_bridge_kp_explicit_kappa`) AND the large-field block activity
at `δ = 1/2, ε = 1/8` (`SU3BalabanBlock.blockLargeFieldActivity_explicit_decay_at_half`) sit
explicitly inside concrete Banach contraction balls with positive headroom! -/
theorem su3_weak_coupling_reblock_source_witness :
    Real.exp (1 / 46 : ℝ) - 1 ≤ kappaKP coarseFaceBridgeGeometry ∧
    (∀ {β : ℝ}, 1584 ≤ β →
      blockLargeFieldActivity (1 / 8) β (1 / 2) < Real.exp (-1)) := by
  refine ⟨?_, fun hβ => (blockLargeFieldActivity_explicit_decay_at_half 1 hβ ∅).1⟩
  unfold kappaKP coarseFaceBridgeGeometry
  dsimp only
  have hkp := face_bridge_kp_explicit_kappa
  have hpos : (0 : ℝ) < 16 * Real.exp 1 := by positivity
  rw [← one_div, le_div_iff₀ hpos]
  linarith

/-! ## 4. Exact Multi-Step Canyon-Crossing & Continuum Physical-Mass Bridge Theorem -/

/-- **Dyadic Physical Scale-Matching Lemma:**
For ANY positive bare lattice spacing `a ≤ R_*`, there ALWAYS exists an integer blocking depth
`k : ℕ` whose coarse physical scale `2^k * a` lies in `(R_* / 2, R_*]`! -/
theorem exists_dyadic_scale_match {a R_star : ℝ} (ha : 0 < a) (hR : 0 < R_star) (hle : a ≤ R_star) :
    ∃ k : ℕ, R_star / 2 < (2 : ℝ) ^ k * a ∧ (2 : ℝ) ^ k * a ≤ R_star := by
  let q : ℕ := ⌊R_star / a⌋₊
  have hq1 : 1 ≤ q := Nat.le_floor (by simpa using (one_le_div ha).mpr hle)
  let k : ℕ := Nat.log 2 q
  refine ⟨k, ?_, ?_⟩
  · have hlt_nat : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    have hq_gt : R_star / a < (q : ℝ) + 1 := Nat.lt_floor_add_one (R_star / a)
    have hle_pow : (q : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    have hlt : R_star / a < (2 : ℝ) ^ (k + 1) := by
      calc R_star / a < (q : ℝ) + 1 := hq_gt
        _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := hle_pow
        _ = (2 : ℝ) ^ (k + 1) := by norm_cast
    rw [pow_succ] at hlt
    have hmul := (div_lt_iff₀ ha).mp hlt
    linarith
  · have hle_nat : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hle_r : (2 : ℝ) ^ k ≤ (q : ℝ) := by exact_mod_cast hle_nat
    have hq_le : (q : ℝ) ≤ R_star / a := Nat.floor_le (div_nonneg hR.le ha.le)
    exact (le_div_iff₀ ha).mp (hle_r.trans hq_le)

private lemma ms_projection_apply_eq_zero_of_diagonal_zero
    {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {S : Set Spacetime} (hS : MeasurableSet S) (ψ : H.carrier)
    (hZero : E.diagonal ψ S = 0) :
    E.projection S ψ = 0 := by
  have hId := E.diagonalIdentity hS ψ
  have hReal : (E.diagonal ψ).real S = 0 := by simp [Measure.real, hZero]
  rw [hReal, Complex.ofReal_zero] at hId
  have hSelf : (E.projection S).adjoint = E.projection S := E.selfAdjoint hS
  have hIdem : (E.projection S).comp (E.projection S) = E.projection S := by
    simpa [Set.inter_self] using E.intersection hS hS
  have hNormSq : inner ℂ (E.projection S ψ) (E.projection S ψ) = 0 := by
    calc inner ℂ (E.projection S ψ) (E.projection S ψ)
        = inner ℂ ψ ((E.projection S).adjoint (E.projection S ψ)) := by
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℂ ψ (((E.projection S).comp (E.projection S)) ψ) := by rw [hSelf]; rfl
      _ = inner ℂ ψ (E.projection S ψ) := by rw [hIdem]
      _ = 0 := hId.symm
  exact inner_self_eq_zero.mp hNormSq

/-- Monotonicity of `OpenAiYmBridge.HasRelativisticMassGap`: a larger relativistic mass gap `Δ₂`
immediately implies any smaller positive relativistic mass gap `0 < Δ₁ ≤ Δ₂`. -/
theorem hasRelativisticMassGap_mono {H : HilbertSpace} {Labels : FieldLabels}
    {T : WightmanTheory H Labels} {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hle : Δ₁ ≤ Δ₂)
    (hGap : HasRelativisticMassGap T Δ₂) : HasRelativisticMassGap T Δ₁ := by
  refine ⟨hΔ₁, ?_⟩
  have hsub : massGapHyperboloid Δ₁ ⊆ massGapHyperboloid Δ₂ := by
    intro p hp
    refine ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 ?_⟩
    exact pow_le_pow_left₀ hΔ₁.le hle 2
  have hmeas (Δ : ℝ) : MeasurableSet (massGapHyperboloid Δ) := by
    unfold massGapHyperboloid
    have hc_t : Continuous YangMills.time := PiLp.continuous_apply 2 (fun _ : Axis => ℝ) YangMills.timeAxis
    have hc_s : Continuous YangMills.spatial :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)
    have hc_m : Continuous YangMills.minkowskiSquare := (hc_t.pow 2).sub (hc_s.norm.pow 2)
    have hcone : MeasurableSet YangMills.forwardCone := (isClosed_le hc_s.norm hc_t).measurableSet
    have hne : MeasurableSet {p : Spacetime | p ≠ 0} :=
      (isClosed_singleton (x := (0 : Spacetime))).isOpen_compl.measurableSet
    have hlt : MeasurableSet {p : Spacetime | YangMills.minkowskiSquare p < Δ ^ 2} :=
      (isOpen_lt hc_m continuous_const).measurableSet
    exact hcone.inter (hne.inter hlt)
  ext ψ
  rw [zero_apply]
  refine ms_projection_apply_eq_zero_of_diagonal_zero T.energyMomentum (hmeas Δ₁) ψ ?_
  refine measure_mono_null hsub ?_
  have hId := T.energyMomentum.diagonalIdentity (hmeas Δ₂) ψ
  rw [hGap.2] at hId
  simp only [zero_apply, inner_zero_right] at hId
  have hreal : (T.energyMomentum.diagonal ψ).real (massGapHyperboloid Δ₂) = 0 := by exact_mod_cast hId
  have hfin : T.energyMomentum.diagonal ψ (massGapHyperboloid Δ₂) ≠ ⊤ := measure_ne_top _ _
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right hfin

/-- **Theorem 4A (Universal Center-Free Compact Simple `GaugeGroup g` Multi-Step Balaban ⇒ Relativistic Mass Gap Bridge):**
Works for **EVERY** compact simple `GaugeGroup g` (including `SU(N)` and centerless `G₂, F₄, E₈`!):
Given a sequence of running bare scales `(β n, k n, a n, K₀ n)` and a reblocking operator `R` on a
center-free `UniformPolymerGeometry G`:
- **(i) Single remaining analytic inequality (crossover-band source control):**
  `∀ n, ‖K₀ n‖ ≤ R.rhoStar` and `∀ j < k n, R.eps (rgBeta R (β n) (K₀ n) j) ≤ (1 - R.gamma) * R.rhoStar`,
- **(ii) Strong-coupling basin landing & positive effective dimensionless mass floor `C_scale > 0`:**
  `∀ n, C_scale ≤ m_eff n`,
- **(iii) Physical scale matching:**
  `∀ n, (2 : ℝ) ^ (k n) * a n ≤ C_scale / m_phys` (with `0 < m_phys`, `0 < a n`),
THEN:
1. Volume-uniform Balaban polymer stability & Kotecký–Preiss convergence (`Z ≠ 0`) hold at EVERY scale `j ≤ k n` and EVERY volume `M : ℕ+`,
2. The induced bare-to-continuum physical mass rate satisfies `m_phys ≤ m_eff n / (2^{k n} * a n)` and
   `exp(-m_eff n * s) ≤ exp(-m_phys * (s * (2^{k n} * a n)))` for ALL `n, s`, AND
3. Any continuum Wightman theory `T` (`W0, W1, W2`) whose vacuum-orthogonal Laplace transforms are reached
   by these `k n`-step blocked shells at physical coarse step `R_phys ∈ (0, C_scale / m_phys]` obeys the
   **exact Lorentz-invariant relativistic Clay mass gap** `HasRelativisticMassGap T m_phys`! -/
theorem gaugeGroup_multistep_balaban_to_relativistic_mass_gap
    {g : GaugeGroup} (hg : g.IsSimple)
    {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β a m_eff : ℕ → ℝ) (k : ℕ → ℕ) (K₀ : ℕ → UniformPolymerActivity G)
    {C_scale m_phys : ℝ} (hC : 0 < C_scale) (hm : 0 < m_phys)
    (ha : ∀ n, 0 < a n)
    (hInit : ∀ n, balabanPolymerNorm G (K₀ n) ≤ R.rhoStar)
    (hAnalytic : ∀ n, ∀ j < k n, R.eps (rgBeta R (β n) (K₀ n) j) ≤ (1 - R.gamma) * R.rhoStar)
    (hMassFloor : ∀ n, C_scale ≤ m_eff n)
    (hScale : ∀ n, (2 : ℝ) ^ (k n) * a n ≤ C_scale / m_phys) :
    g.IsSimple ∧
    (∀ n, ∀ j ≤ k n,
      balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) j) ≤ R.rhoStar ∧
      balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) j) < kappaKP G ∧
      ∀ M : ℕ+, (polymerModelAt G M (rgPolymer R (β n) (K₀ n) j)).KoteckyPreissCond Finset.univ ∧
        ∀ Λ ⊆ (Finset.univ : Finset (G.Polymer M)),
          (polymerModelAt G M (rgPolymer R (β n) (K₀ n) j)).Z Λ ≠ 0) ∧
    (∀ n, m_phys ≤ m_eff n / ((2 : ℝ) ^ (k n) * a n) ∧
      ∀ s : ℕ, Real.exp (-m_eff n * (s : ℝ)) ≤ Real.exp (-m_phys * ((s : ℝ) * ((2 : ℝ) ^ (k n) * a n)))) ∧
    (∀ {H : HilbertSpace} {Labels : FieldLabels} (T : WightmanTheory H Labels),
      T.W0 → T.W1 → T.W2 →
      ∀ {R_phys : ℝ}, 0 < R_phys → R_phys ≤ C_scale / m_phys →
      (∀ ψ : H.carrier, inner ℂ T.fields.vacuum.1 ψ = 0 →
        ∃ (A : ℝ) (f : ℕ → ℕ → ℝ), 0 ≤ A ∧
          (∀ s : ℕ, Tendsto (fun n => f n s) atTop
            (𝓝 (∫ p, Real.exp (-((s : ℝ) * R_phys) * YangMills.time p) ∂(T.energyMomentum.diagonal ψ)))) ∧
          ∀ s : ℕ, ∀ᶠ n in atTop, f n s ≤ A * Real.exp (-m_eff n * (s : ℝ))) →
      HasRelativisticMassGap T m_phys) := by
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro n
    exact balaban_multistep_polymer_stability R (β n) (K₀ n) (k n) (hInit n) (hAnalytic n)
  · intro n
    have hsp : 0 < (2 : ℝ) ^ (k n) * a n := mul_pos (pow_pos (by norm_num) (k n)) (ha n)
    have hrate : m_phys ≤ m_eff n / ((2 : ℝ) ^ (k n) * a n) := by
      rw [le_div_iff₀ hsp]
      have h1 : m_phys * ((2 : ℝ) ^ (k n) * a n) ≤ C_scale := by
        have h := (le_div_iff₀ hm).mp (hScale n)
        linarith
      linarith [hMassFloor n]
    refine ⟨hrate, fun s => ?_⟩
    apply Real.exp_le_exp.mpr
    have hmul := (le_div_iff₀ hsp).mp hrate
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  · intro H Labels T hW0 hW1 hW2 R_phys hRpos hRle hShell
    let α : ℝ := Real.exp (-C_scale)
    have hα_pos : 0 < α := Real.exp_pos _
    have hα_lt1 : α < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlog : (1 / R_phys) * Real.log (1 / α) = C_scale / R_phys := by
      dsimp only [α]
      simp only [one_div, Real.log_inv, Real.log_exp]
      ring
    have hGapBig : HasRelativisticMassGap T ((1 / R_phys) * Real.log (1 / α)) := by
      apply eventual_shell_envelopes_imply_relativistic_mass_gap T hW0 hW1 hW2 hRpos hα_pos hα_lt1
      intro ψ hψ
      obtain ⟨A, f, hA, hlim, hbd⟩ := hShell ψ hψ
      refine ⟨A, f, hA, hlim, fun s => ?_⟩
      filter_upwards [hbd s] with n hn
      have hexp_le : Real.exp (-m_eff n * (s : ℝ)) ≤ α ^ s := by
        dsimp only [α]
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith [hMassFloor n]
      exact hn.trans (mul_le_mul_of_nonneg_left hexp_le hA)
    rw [hlog] at hGapBig
    have hle_m : m_phys ≤ C_scale / R_phys := by
      rw [le_div_iff₀ hRpos]
      have h := (le_div_iff₀ hm).mp hRle
      linarith
    exact hasRelativisticMassGap_mono hm hle_m hGapBig

/-- **Theorem 4B (HEADLINE `SU(3)` MULTI-STEP BALABAN CANYON-CROSSING & PHYSICAL MASS-GAP BRIDGE):**
Wires Foundational Balaban Lemma #3 directly into:
- `SU3PolymerOrW1Gap` (`β_strong ≤ 77 / 200 = 0.385`, `su3RowW1_lt_one_of_le_0385`,
  `su3_w1_unconditional_spectral_mass_gap_at_0385`),
- `SU3BalabanBlockStep` / `WilsonPolymerBridge` (uniform-in-volume KP convergence across all `k(β)` scales), and
- `OpenAiYmBridge` (`HasRelativisticMassGap` and `part1_conditional_mass_gap_over_openai_ym` for `su3GaugeGroup`)!

If a running sequence `(β n, k n, a n, K₀ n)` satisfies:
1. `‖K₀ n‖ ≤ R.rhoStar` and the **SINGLE REMAINING ANALYTIC INEQUALITY**
   `∀ j < k n, R.eps (rgBeta R (β n) (K₀ n) j) ≤ (1 - R.gamma) * R.rhoStar` across the crossover band,
2. Strong-coupling landing `0 < β_{k n} ≤ β_strong ≤ 77 / 200` with polymer-perturbed contraction
   `α_eff := su3RowW1 β_strong + c_poly * R.rhoStar < 1`, and
3. Physical scale matching `2^(k n) * a n ≤ C_scale / m_phys` where `C_scale := -Real.log α_eff > 0`,

THEN:
- Volume-uniform Banach & Kotecký–Preiss convergence (`Z ≠ 0`) holds at EVERY scale `j ≤ k n` and EVERY `M : ℕ+`;
- At every landing coupling `β_eff = β_{k n}`, the pure-Wilson 4D `SU(3)` transfer operator unconditionally
  possesses the full-Hilbert-space spectral gap `-Real.log (su3RowW1 β_eff) > 0` for ALL `L ≥ 2`;
- For any effective dimensionless mass rate `m_eff n ≥ -Real.log (su3RowW1 β_eff + c_poly * ‖K_{k n}‖)`,
  the bare-to-continuum physical mass rate satisfies `m_eff n / (2^{k n} * a n) ≥ m_phys > 0` uniformly in volume;
- Any reconstructed `SU(3)` `OpenAI-YM-20261028` continuum hierarchy `T : Hierarchy C` governed by these
  `k n`-step blocked shells (under `UniformPhaseInsensitivity` + `CharacterExtensional`) achieves phase collapse
  AND the **exact Lorentz-invariant relativistic Clay mass gap** `HasRelativisticMassGap T.theory m_phys`! -/
theorem su3_multistep_balaban_to_physical_mass_gap
    {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β a m_eff : ℕ → ℝ) (k : ℕ → ℕ) (K₀ : ℕ → UniformPolymerActivity G)
    {β_strong c_poly m_phys : ℝ}
    (hβs_pos : 0 < β_strong) (hβs_le : β_strong ≤ 77 / 200)
    (hc_nn : 0 ≤ c_poly) (hm : 0 < m_phys)
    (hMargin : su3RowW1 β_strong + c_poly * R.rhoStar < 1)
    (ha : ∀ n, 0 < a n)
    (hInit : ∀ n, balabanPolymerNorm G (K₀ n) ≤ R.rhoStar)
    (hAnalytic : ∀ n, ∀ j < k n, R.eps (rgBeta R (β n) (K₀ n) j) ≤ (1 - R.gamma) * R.rhoStar)
    (hLand : ∀ n, 0 < rgBeta R (β n) (K₀ n) (k n) ∧ rgBeta R (β n) (K₀ n) (k n) ≤ β_strong)
    (hEffMass : ∀ n,
      -Real.log (su3RowW1 (rgBeta R (β n) (K₀ n) (k n)) +
          c_poly * balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) (k n))) ≤ m_eff n)
    (hScale : ∀ n, (2 : ℝ) ^ (k n) * a n ≤
      (-Real.log (su3RowW1 β_strong + c_poly * R.rhoStar)) / m_phys) :
    let C_scale : ℝ := -Real.log (su3RowW1 β_strong + c_poly * R.rhoStar)
    0 < C_scale ∧
    (∀ n, ∀ j ≤ k n,
      balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) j) ≤ R.rhoStar ∧
      balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) j) < kappaKP G ∧
      ∀ M : ℕ+, (polymerModelAt G M (rgPolymer R (β n) (K₀ n) j)).KoteckyPreissCond Finset.univ ∧
        ∀ Λ ⊆ (Finset.univ : Finset (G.Polymer M)),
          (polymerModelAt G M (rgPolymer R (β n) (K₀ n) j)).Z Λ ≠ 0) ∧
    (∀ n (L : ℕ+) (_hL : 1 < L.val),
      let β_eff := rgBeta R (β n) (K₀ n) (k n)
      ∀ (v : SliceHilbert L), v ∈ excitedSpace (ground L β_eff (hLand n).1) → v ≠ 0 →
        ∀ (r : ℝ), 0 < r → normalizedHilbert L β_eff v = r • v →
          0 < -Real.log (su3RowW1 β_eff) ∧ -Real.log (su3RowW1 β_eff) ≤ -Real.log r) ∧
    (∀ n, m_phys ≤ m_eff n / ((2 : ℝ) ^ (k n) * a n) ∧ 0 < m_eff n / ((2 : ℝ) ^ (k n) * a n)) ∧
    (∀ {C : WilsonFamily su3GaugeGroup} (T : Hierarchy C),
      T.Reconstructed → CharacterExtensional T → UniformPhaseInsensitivity T →
      ∀ {R_phys : ℝ}, 0 < R_phys → R_phys ≤ C_scale / m_phys →
      (∀ ψ : T.H.carrier, inner ℂ T.theory.fields.vacuum.1 ψ = 0 →
        ∃ (A : ℝ) (f : ℕ → ℕ → ℝ), 0 ≤ A ∧
          (∀ s : ℕ, Tendsto (fun n => f n s) atTop
            (𝓝 (∫ p, Real.exp (-((s : ℝ) * R_phys) * YangMills.time p) ∂(T.theory.energyMomentum.diagonal ψ)))) ∧
          ∀ s : ℕ, ∀ᶠ n in atTop, f n s ≤ A * Real.exp (-m_eff n * (s : ℝ))) →
      su3GaugeGroup.IsSimple ∧
      (∀ {n : ℕ} (a_tag : Fin n → T.Tag) (x : Points n),
        x ∈ WilsonFamily.separated n →
        T.correlation none a_tag x = T.correlation (some T.selected) a_tag x) ∧
      (Subsingleton T.Character ∧ T.phaseMeasure = Measure.dirac T.selected) ∧
      HasRelativisticMassGap T.theory m_phys) := by
  intro C_scale
  have hrow_pos : 0 < su3RowW1 β_strong := su3RowW1_pos hβs_pos
  have hα_pos : 0 < su3RowW1 β_strong + c_poly * R.rhoStar := by
    have : 0 ≤ c_poly * R.rhoStar := mul_nonneg hc_nn R.rhoStar_pos.le
    linarith
  have hC_pos : 0 < C_scale := neg_pos.mpr (Real.log_neg hα_pos hMargin)
  have hMassFloor : ∀ n, C_scale ≤ m_eff n := by
    intro n
    have hstab := balaban_multistep_polymer_stability R (β n) (K₀ n) (k n) (hInit n) (hAnalytic n) (k n) le_rfl
    have hmono : su3RowW1 (rgBeta R (β n) (K₀ n) (k n)) ≤ su3RowW1 β_strong :=
      su3RowW1_mono (hLand n).1 (hLand n).2 (by linarith)
    have harg_pos : 0 < su3RowW1 (rgBeta R (β n) (K₀ n) (k n)) +
        c_poly * balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) (k n)) := by
      have h1 := su3RowW1_pos (hLand n).1
      have h2 := mul_nonneg hc_nn (balabanPolymerNorm_nonneg G (rgPolymer R (β n) (K₀ n) (k n)))
      linarith
    have harg_le : su3RowW1 (rgBeta R (β n) (K₀ n) (k n)) +
        c_poly * balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) (k n)) ≤
        su3RowW1 β_strong + c_poly * R.rhoStar :=
      add_le_add hmono (mul_le_mul_of_nonneg_left hstab.1 hc_nn)
    have hlog_le : Real.log (su3RowW1 (rgBeta R (β n) (K₀ n) (k n)) +
        c_poly * balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) (k n))) ≤
        Real.log (su3RowW1 β_strong + c_poly * R.rhoStar) :=
      Real.log_le_log harg_pos harg_le
    calc C_scale
        = -Real.log (su3RowW1 β_strong + c_poly * R.rhoStar) := rfl
      _ ≤ -Real.log (su3RowW1 (rgBeta R (β n) (K₀ n) (k n)) +
            c_poly * balabanPolymerNorm G (rgPolymer R (β n) (K₀ n) (k n))) := neg_le_neg hlog_le
      _ ≤ m_eff n := hEffMass n
  have hgen := gaugeGroup_multistep_balaban_to_relativistic_mass_gap su3_isSimple R β a m_eff k K₀
    hC_pos hm ha hInit hAnalytic hMassFloor hScale
  refine ⟨hC_pos, hgen.2.1, ?_, ?_, ?_⟩
  · intro n L hL β_eff v hv hne r hr eig
    exact su3_w1_unconditional_spectral_mass_gap_at_0385 hL (hLand n).1
      ((hLand n).2.trans hβs_le) v hv hne r hr eig
  · intro n
    have hr := (hgen.2.2.1 n).1
    exact ⟨hr, lt_of_lt_of_le hm hr⟩
  · intro C T hRec hExt hUfbi R_phys hRpos hRle hShell
    have hGap := hgen.2.2.2 T.theory hRec.axioms.w0 hRec.axioms.w1 hRec.axioms.w2 hRpos hRle hShell
    refine ⟨su3_isSimple, ?_, ?_, hGap⟩
    · intro n a_tag x hx
      exact ufbi_collapses_phase_mixture T hRec hUfbi a_tag x hx
    · exact ufbi_collapses_character_space T hRec hExt hUfbi

/-- **Theorem 4C (5-Operator Open-Ball Landing Specialization Wired to `SU3MultiLoopOpenBall`):**
Landing inside the verified 5-operator open ball (`su3_fiveOp_open_ball_010` or
`su3_fiveOp_open_ball_neg_adjoint`) with polymer remainder margin
`su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar < 1` delivers the exact positive
volume-uniform physical mass rate `m_phys ≤ m_eff / (2^k * a)`! -/
theorem su3_multistep_balaban_to_fiveOp_open_ball_gap
    {G : UniformPolymerGeometry} (R : BalabanReblockOp G)
    (β₀ a m_eff : ℝ) (k : ℕ) (K₀ : UniformPolymerActivity G)
    {β3 β8 β6 βR βCr c_poly m_phys : ℝ}
    (ha : 0 < a) (hc_nn : 0 ≤ c_poly) (hm : 0 < m_phys)
    (hRowPos : 0 < su3FiveOpRow β3 β8 β6 βR βCr)
    (hMargin : su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar < 1)
    (hInit : balabanPolymerNorm G K₀ ≤ R.rhoStar)
    (hAnalytic : ∀ j < k, R.eps (rgBeta R β₀ K₀ j) ≤ (1 - R.gamma) * R.rhoStar)
    (hEffMass : -Real.log (su3FiveOpRow β3 β8 β6 βR βCr +
        c_poly * balabanPolymerNorm G (rgPolymer R β₀ K₀ k)) ≤ m_eff)
    (hScale : (2 : ℝ) ^ k * a ≤
      (-Real.log (su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar)) / m_phys) :
    (∀ j ≤ k, balabanPolymerNorm G (rgPolymer R β₀ K₀ j) ≤ R.rhoStar ∧
      balabanPolymerNorm G (rgPolymer R β₀ K₀ j) < kappaKP G) ∧
    0 < -Real.log (su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar) ∧
    m_phys ≤ m_eff / ((2 : ℝ) ^ k * a) := by
  have hstab := balaban_multistep_polymer_stability R β₀ K₀ k hInit hAnalytic
  have hα_pos : 0 < su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar := by
    have := mul_nonneg hc_nn R.rhoStar_pos.le; linarith
  have hC_pos : 0 < -Real.log (su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar) :=
    neg_pos.mpr (Real.log_neg hα_pos hMargin)
  have hk_norm := (hstab k le_rfl).1
  have harg_pos : 0 < su3FiveOpRow β3 β8 β6 βR βCr +
      c_poly * balabanPolymerNorm G (rgPolymer R β₀ K₀ k) := by
    have hnn := mul_nonneg hc_nn (balabanPolymerNorm_nonneg G (rgPolymer R β₀ K₀ k))
    linarith
  have harg_le : su3FiveOpRow β3 β8 β6 βR βCr +
      c_poly * balabanPolymerNorm G (rgPolymer R β₀ K₀ k) ≤
      su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hk_norm hc_nn)
  have hm_ge : -Real.log (su3FiveOpRow β3 β8 β6 βR βCr + c_poly * R.rhoStar) ≤ m_eff :=
    (neg_le_neg (Real.log_le_log harg_pos harg_le)).trans hEffMass
  have hsp : 0 < (2 : ℝ) ^ k * a := mul_pos (pow_pos (by norm_num) k) ha
  refine ⟨fun j hj => ⟨(hstab j hj).1, (hstab j hj).2.1⟩, hC_pos, ?_⟩
  rw [le_div_iff₀ hsp]
  have h1 := (le_div_iff₀ hm).mp hScale
  linarith

/-! ## 5. Five Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Exact scalar affine recursion `x_{j+1} = γ * x_j + ε` starting from `x₀ = 0`, realized
directly on `UniformPolymerActivity G` via constant-norm scaling. -/
def affineNormSeq (γ ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => γ * affineNormSeq γ ε k + ε

/-- Constant-activity polymer family with `balabanPolymerNorm blockLargeFieldGeometry = |c|`. -/
def constBlockActivity (c : ℝ) : UniformPolymerActivity blockLargeFieldGeometry where
  activity := fun _ _ => (c : ℂ)
  bdd := ⟨|c|, fun M => by
    rw [volPolymerNorm_le_iff]; intro y
    change ‖(c : ℂ)‖ * Real.exp 0 ≤ |c|
    simp [Complex.norm_real]⟩

theorem balabanPolymerNorm_constBlockActivity (c : ℝ) :
    balabanPolymerNorm blockLargeFieldGeometry (constBlockActivity c) = |c| := by
  apply le_antisymm
  · rw [balabanPolymerNorm_le_iff]; intro M
    rw [volPolymerNorm_le_iff]; intro y
    change ‖(c : ℂ)‖ * Real.exp 0 ≤ |c|
    simp [Complex.norm_real]
  · let y0 : blockLargeFieldGeometry.Polymer 1 := (0 : Site 1)
    have h1 := le_volPolymerNorm blockLargeFieldGeometry 1 ((constBlockActivity c).activity 1) y0
    have h2 := volPolymerNorm_le_balabanPolymerNorm blockLargeFieldGeometry (constBlockActivity c) 1
    have h3 : ‖(constBlockActivity c).activity 1 y0‖ * Real.exp (blockLargeFieldGeometry.weight 1 y0) = |c| := by
      change ‖(c : ℂ)‖ * Real.exp 0 = |c|
      simp [Complex.norm_real]
    linarith

/-- **Negative Control 1 (`γ ≥ 1` Causes Linear/Exponential Polymer Blowup Across `k` Steps):**
If the contraction factor fails (`γ ≥ 1`) with ANY positive per-step injection `ε₀ > 0` (even
starting from bare `K₀ = 0`!), the iterated Banach norm `‖K_k‖ = affineNormSeq γ ε₀ k` satisfies:
1. `k * ε₀ ≤ ‖K_k‖` for ALL `k : ℕ` (linear divergence at `γ = 1`),
2. For `γ > 1`, exact exponential growth `‖K_k‖ = ε₀ * (γ^k - 1) / (γ - 1)`, AND
3. For EVERY ceiling `κ : ℝ` (including `kappaKP blockLargeFieldGeometry`), `∃ k, κ < ‖K_k‖`! -/
theorem neg_ctrl_gamma_ge_one_polymer_blowup {γ ε₀ : ℝ} (hγ : 1 ≤ γ) (hε : 0 < ε₀) :
    let Kseq : ℕ → UniformPolymerActivity blockLargeFieldGeometry :=
      fun k => constBlockActivity (affineNormSeq γ ε₀ k)
    (∀ k : ℕ, (k : ℝ) * ε₀ ≤ balabanPolymerNorm blockLargeFieldGeometry (Kseq k)) ∧
    (1 < γ → ∀ k : ℕ,
      balabanPolymerNorm blockLargeFieldGeometry (Kseq k) = ε₀ * (γ ^ k - 1) / (γ - 1)) ∧
    (∀ κ : ℝ, ∃ k : ℕ, κ < balabanPolymerNorm blockLargeFieldGeometry (Kseq k)) := by
  intro Kseq
  have hnn : ∀ k : ℕ, 0 ≤ affineNormSeq γ ε₀ k := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => unfold affineNormSeq; nlinarith
  have hnorm_eq (k : ℕ) : balabanPolymerNorm blockLargeFieldGeometry (Kseq k) = affineNormSeq γ ε₀ k := by
    dsimp [Kseq]
    rw [balabanPolymerNorm_constBlockActivity, abs_of_nonneg (hnn k)]
  have hlin : ∀ k : ℕ, (k : ℝ) * ε₀ ≤ affineNormSeq γ ε₀ k := by
    intro k; induction k with
    | zero => simp [affineNormSeq]
    | succ k ih =>
      rw [affineNormSeq, Nat.cast_succ, add_mul, one_mul]
      have h1 : affineNormSeq γ ε₀ k ≤ γ * affineNormSeq γ ε₀ k := by
        nlinarith [hnn k]
      linarith
  refine ⟨fun k => by rw [hnorm_eq]; exact hlin k, ?_, ?_⟩
  · intro hgt k
    rw [hnorm_eq]
    have hsub : γ - 1 ≠ 0 := (sub_pos.mpr hgt).ne'
    induction k with
    | zero => simp [affineNormSeq]
    | succ k ih =>
      rw [affineNormSeq, ih, pow_succ']
      field_simp [hsub]; ring
  · intro κ
    let k : ℕ := Nat.ceil (max 0 (κ / ε₀)) + 1
    refine ⟨k, ?_⟩
    rw [hnorm_eq]
    have hk : κ / ε₀ < (k : ℝ) := by
      have h1 : max 0 (κ / ε₀) ≤ (Nat.ceil (max 0 (κ / ε₀)) : ℝ) := Nat.le_ceil _
      have h2 : κ / ε₀ ≤ max 0 (κ / ε₀) := le_max_right _ _
      have h3 : (k : ℝ) = (Nat.ceil (max 0 (κ / ε₀)) : ℝ) + 1 := by simp [k]
      linarith
    have hmul : κ < (k : ℝ) * ε₀ := (div_lt_iff₀ hε).mp hk
    exact lt_of_lt_of_le hmul (hlin k)

/-- **Negative Control 2 (Violating `ε > (1 - γ) ρ*` Strictly Exits the Stability / KP Ball in Finite Steps):**
For ANY `γ ∈ (0, 1)`, ANY `ρ* > 0`, and ANY excess `δ > 0`, setting `ε = (1 - γ) * ρ* + δ`
(even starting from bare `K₀ = 0`!) drives the Banach norm strictly past `ρ*` in finite steps
(`∃ k, ρ* < ‖K_k‖`), proving our source threshold `ε ≤ (1 - γ) ρ*` is sharp and non-vacuous! -/
theorem neg_ctrl_eps_above_threshold_exits_kp_ball {γ ρ_star δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ : 0 < ρ_star) (hδ : 0 < δ) :
    let ε : ℝ := (1 - γ) * ρ_star + δ
    let Kseq : ℕ → UniformPolymerActivity blockLargeFieldGeometry :=
      fun k => constBlockActivity (affineNormSeq γ ε k)
    (∀ k : ℕ, balabanPolymerNorm blockLargeFieldGeometry (Kseq k) =
      (1 - γ ^ k) * (ρ_star + δ / (1 - γ))) ∧
    (∃ k : ℕ, ρ_star < balabanPolymerNorm blockLargeFieldGeometry (Kseq k)) := by
  intro ε Kseq
  have h1mg : 0 < 1 - γ := sub_pos.mpr hγ1
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith
  have hclosed : ∀ k : ℕ, affineNormSeq γ ε k = (1 - γ ^ k) * (ρ_star + δ / (1 - γ)) := by
    intro k; induction k with
    | zero => simp [affineNormSeq]
    | succ k ih =>
      rw [affineNormSeq, ih, pow_succ']
      dsimp only [ε]
      field_simp [h1mg.ne']; ring
  have hnorm_eq (k : ℕ) :
      balabanPolymerNorm blockLargeFieldGeometry (Kseq k) = (1 - γ ^ k) * (ρ_star + δ / (1 - γ)) := by
    dsimp [Kseq]
    rw [balabanPolymerNorm_constBlockActivity, hclosed k, abs_of_nonneg]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hγ0.le hγ1.le)) (by positivity)
  refine ⟨hnorm_eq, ?_⟩
  have hlim : Tendsto (fun k : ℕ => (1 - γ ^ k) * (ρ_star + δ / (1 - γ))) atTop
      (𝓝 ((1 - 0) * (ρ_star + δ / (1 - γ)))) :=
    ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1)).mul_const _)
  have hlim' : Tendsto (fun k : ℕ => (1 - γ ^ k) * (ρ_star + δ / (1 - γ))) atTop
      (𝓝 (ρ_star + δ / (1 - γ))) := by simpa only [sub_zero, one_mul] using hlim
  have hgt : ρ_star < ρ_star + δ / (1 - γ) := by linarith [div_pos hδ h1mg]
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim').1 ρ_star hgt).exists
  exact ⟨k, by rw [hnorm_eq k]; exact hk⟩

/-- **Negative Control 3 (Missing `2^{k(β)} a(β)` Scale Matching Collapses Physical Mass to `0`):**
(a) If over-blocking causes `2^{k(n)} * a(n) → +∞` while the effective dimensionless mass is bounded
`0 ≤ m_eff(n) ≤ M_max`, then `m_eff(n) / (2^{k(n)} * a(n)) → 0` (continuum mass gap collapses to `0`!).
(b) Conversely, if blocking depth is held fixed (`k = k₀`) under fixed-box refinement `a(x) = R / x`
with `β(x) ≥ β₀ > 0`, the finite-volume minorization physical mass vanishes:
`-Real.log (1 - Real.exp (-(9 * β x * x ^ 3))) / ((2 : ℝ) ^ k₀ * (R / x)) → 0`! -/
theorem neg_ctrl_missing_dyadic_scaling_collapses_physical_mass :
    (∀ (k : ℕ → ℕ) (a m_eff : ℕ → ℝ) (M_max : ℝ),
      (∀ n, 0 ≤ m_eff n ∧ m_eff n ≤ M_max) →
      Tendsto (fun n => (2 : ℝ) ^ (k n) * a n) atTop atTop →
      Tendsto (fun n => m_eff n / ((2 : ℝ) ^ (k n) * a n)) atTop (𝓝 0)) ∧
    (∀ (k₀ : ℕ) (R β₀ : ℝ), 0 < R → 0 < β₀ →
      ∀ (β : ℝ → ℝ), (∀ᶠ x in atTop, β₀ ≤ β x) →
      Tendsto (fun x : ℝ =>
        -Real.log (1 - Real.exp (-(9 * β x * x ^ 3))) / ((2 : ℝ) ^ k₀ * (R / x)))
        atTop (𝓝 0)) := by
  constructor
  · intro k a m_eff M_max hm hdiv
    have hinv : Tendsto (fun n => M_max / ((2 : ℝ) ^ (k n) * a n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => ((2 : ℝ) ^ (k n) * a n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hdiv
      simpa only [div_eq_mul_inv, mul_zero] using h0.const_mul M_max
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [hdiv.eventually_gt_atTop 0] with n hn
      exact div_nonneg (hm n).1 hn.le
    · filter_upwards [hdiv.eventually_gt_atTop 0] with n hn
      exact div_le_div_of_nonneg_right (hm n).2 hn.le
  · intro k₀ R β₀ hR hβ₀ β hrun
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := pow_pos (by norm_num) k₀
    have hbase := su3_fixed_box_refinement_loss ((2 : ℝ) ^ k₀ * R) β₀ (mul_pos h2pos hR) hβ₀ β hrun
    refine hbase.congr fun x => ?_
    congr 1; ring

/-- Deliberately broken 2-step blocking map that reverses the multiplication order in the second
`2⁴`-blocking step: `U_coarse(y, μ) = V(2y + e_μ, μ) * V(2y, μ)` instead of `V(2y, μ) * V(2y + e_μ, μ)`. -/
def wrongOrderBlock2 (M : ℕ+) (V : Configuration su3GaugeGroup ((2 : ℕ+) * M)) :
    Configuration su3GaugeGroup M :=
  fun e => V (blockSite (2 : ℕ+) e.1 + Pi.single e.2 1, e.2) * V (blockSite (2 : ℕ+) e.1, e.2)

/-- Broken 2-step composite blocking map (`wrongOrderBlock2 ∘ blockLinks 2`). -/
def wrongOrderTwoStep (M : ℕ+) (U : Configuration su3GaugeGroup (iterSide 2 M)) :
    Configuration su3GaugeGroup M :=
  wrongOrderBlock2 M (blockLinks su3GaugeGroup (2 : ℕ+) U)

/-- **Negative Control 4 (Wrong-Order 2-Step Composition Strictly Breaks `SU(3)` Gauge Covariance):**
For EVERY `M : ℕ+`, there exist an explicit `SU(3)` gauge field `U` and gauge transformation `Ω`
on `(4M)⁴` (supported at the scale-1 interior midpoint `2 e₀`) such that `wrongOrderTwoStep`
strictly violates coarse gauge covariance at `(0, 0)`! -/
theorem neg_ctrl_wrong_order_composition_breaks_gauge_covariance (M : ℕ+) :
    ∃ (Ω : Site (iterSide 2 M) → G3) (U : Configuration su3GaugeGroup (iterSide 2 M)),
      wrongOrderTwoStep M (WilsonPolymer.gaugeAct Ω U) (0, 0) ≠
        WilsonPolymer.gaugeAct (Ω ∘ multiBlockSite 2) (wrongOrderTwoStep M U) (0, 0) := by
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
  have hnoncomm : gA * gB * gA⁻¹ ≠ gB := by
    intro h
    have h01 : su3Mat (gA * gB * gA⁻¹) 0 1 = su3Mat gB 0 1 := congrArg (fun g => su3Mat g 0 1) h
    have hstarA : star A_mat = A_mat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A_mat, Matrix.star_apply]
    change (A_mat * B_mat * star A_mat) 0 1 = B_mat 0 1 at h01
    rw [hstarA] at h01
    simp [A_mat, B_mat, Matrix.mul_apply, Fin.sum_univ_three] at h01
    norm_num at h01
  have h4M : 4 ≤ (iterSide 2 M).val := by
    rw [iterSide_val]; have := M.pos; omega
  have h2M : 2 ≤ (iterSide 1 M).val := by
    rw [iterSide_val]; have := M.pos; omega
  let x0 : Site (iterSide 2 M) := 0
  let x1 : Site (iterSide 2 M) := Pi.single 0 1
  let x2 : Site (iterSide 2 M) := (2 : ℕ) • Pi.single 0 1
  let x3 : Site (iterSide 2 M) := (3 : ℕ) • Pi.single 0 1
  have hval_k (n : ℕ) (hn : n < 4) : (((n : ℕ) • (Pi.single 0 1 : Site (iterSide 2 M))) 0).val = n := by
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    exact ZMod.val_natCast_of_lt (by omega)
  have hx0_val : (x0 0).val = 0 := ZMod.val_zero
  have hx1_val : (x1 0).val = 1 := by
    have h := hval_k 1 (by decide)
    rwa [one_smul] at h
  have hx2_val : (x2 0).val = 2 := hval_k 2 (by decide)
  have hx3_val : (x3 0).val = 3 := hval_k 3 (by decide)
  have hx0_ne_x2 : x0 ≠ x2 := fun h => by
    have hv := congrArg (fun z : Site (iterSide 2 M) => (z 0).val) h; omega
  have hx2_ne_x0 : x2 ≠ x0 := hx0_ne_x2.symm
  have hx1_ne_x0 : x1 ≠ x0 := fun h => by
    have hv := congrArg (fun z : Site (iterSide 2 M) => (z 0).val) h; omega
  have hx3_ne_x0 : x3 ≠ x0 := fun h => by
    have hv := congrArg (fun z : Site (iterSide 2 M) => (z 0).val) h; omega
  -- `Ω` is supported ONLY at the scale-1 interior midpoint `x2 = 2 e₀`!
  let Ω : Site (iterSide 2 M) → G3 := fun x => if x = x2 then gA else 1
  -- `U` is `gB` ONLY on the single link `(0, 0)` and `1` everywhere else!
  let U : Configuration su3GaugeGroup (iterSide 2 M) := fun e => if e = (x0, 0) then gB else 1
  have hΩ_mbs (y : Site M) : Ω (multiBlockSite 2 y) = 1 := by
    dsimp [Ω]
    rw [if_neg]
    intro heq
    have hv := congrArg (fun z : Site (iterSide 2 M) => (z 0).val) heq
    have hm : (multiBlockSite 2 y 0).val = 4 * (y 0).val := by
      rw [← macroFineSite_zero_eq_multiBlockSite 2 M y, macroFineSite_val]; simp
    omega
  have hstep_b0 : blockSite (2 : ℕ+) (0 : Site (iterSide 1 M)) = x0 := by
    funext t; change su3BlockCoordinate (2 : ℕ+) (iterSide 1 M) 0 = 0; exact map_zero _
  have hstep_b1 : blockSite (2 : ℕ+) (Pi.single 0 1 : Site (iterSide 1 M)) = x2 := by
    have h := blockSite_step (2 : ℕ+) (show 1 < (iterSide 1 M).val by omega) (0 : Site (iterSide 1 M)) 0
    rw [zero_add, hstep_b0] at h
    exact h.trans (zero_add _)
  have hx2_step : x2 + Pi.single 0 1 = x3 := by
    dsimp only [x2, x3]; abel
  have hx3_step_ne_x2 : x3 + Pi.single 0 1 ≠ x2 := by
    intro heq
    have hv := congrArg (fun z : Site (iterSide 2 M) => (z 0).val) heq
    have h4 : ((x3 + Pi.single 0 1 : Site (iterSide 2 M)) 0).val = 4 % (4 * M.val) := by
      have hs : (x3 + Pi.single 0 1 : Site (iterSide 2 M)) 0 = ((4 : ℕ) : ZMod (iterSide 2 M).val) := by
        dsimp only [x3]; simp only [Pi.add_apply, Pi.single_eq_same, nsmul_eq_mul]
        norm_num
      rw [hs, ZMod.val_natCast, iterSide_val]
      norm_num
    have hmod : 4 % (4 * M.val) ≠ 2 := by
      by_cases hM1 : M.val = 1
      · rw [hM1]; decide
      · have hgt4 : 4 < 4 * M.val := by have := M.pos; omega
        rw [Nat.mod_eq_of_lt hgt4]; decide
    omega
  let Ω' : Site ((2 : ℕ+) * iterSide 1 M) → G3 := Ω
  let U' : Configuration su3GaugeGroup ((2 : ℕ+) * iterSide 1 M) := U
  have hV_U_0 : blockLinks su3GaugeGroup (2 : ℕ+) U' (0, 0) = gB := by
    change straightPath U (blockSite (2 : ℕ+) (0 : Site (iterSide 1 M))) 0 2 = gB
    rw [hstep_b0]
    simp only [straightPath, zero_smul, add_zero, one_smul, one_mul, U, ↓reduceIte]
    have hx01 : x0 + Pi.single 0 1 = x1 := zero_add _
    rw [hx01, if_neg (fun h => hx1_ne_x0 (Prod.mk.inj h).1), mul_one]
  have hV_U_1 : blockLinks su3GaugeGroup (2 : ℕ+) U' (Pi.single 0 1, 0) = 1 := by
    change straightPath U (blockSite (2 : ℕ+) (Pi.single 0 1 : Site (iterSide 1 M))) 0 2 = 1
    rw [hstep_b1]
    simp only [straightPath, zero_smul, add_zero, one_smul, one_mul, hx2_step, U]
    rw [if_neg (fun h => hx2_ne_x0 (Prod.mk.inj h).1),
      if_neg (fun h => hx3_ne_x0 (Prod.mk.inj h).1), mul_one]
  have hV_gU_0 : blockLinks su3GaugeGroup (2 : ℕ+) (WilsonPolymer.gaugeAct Ω' U') (0, 0) = gB * gA⁻¹ := by
    change straightPath (WilsonPolymer.gaugeAct Ω U) (blockSite (2 : ℕ+) (0 : Site (iterSide 1 M))) 0 2 = _
    rw [straightPath_gauge, hstep_b0]
    have h0 : straightPath U x0 0 2 = gB := by rw [← hstep_b0]; exact hV_U_0
    rw [h0]
    have hΩ0 : Ω x0 = 1 := if_neg hx0_ne_x2
    have hΩ2 : Ω (x0 + (2 : ℕ) • Pi.single 0 1) = gA := by
      have : x0 + (2 : ℕ) • Pi.single 0 1 = x2 := zero_add x2
      rw [this]; exact if_pos rfl
    rw [hΩ0, hΩ2, one_mul]
  have hV_gU_1 : blockLinks su3GaugeGroup (2 : ℕ+) (WilsonPolymer.gaugeAct Ω' U') (Pi.single 0 1, 0) = gA := by
    change straightPath (WilsonPolymer.gaugeAct Ω U) (blockSite (2 : ℕ+) (Pi.single 0 1 : Site (iterSide 1 M))) 0 2 = _
    rw [straightPath_gauge, hstep_b1]
    have h1 : straightPath U x2 0 2 = 1 := by rw [← hstep_b1]; exact hV_U_1
    rw [h1]
    have hΩ2 : Ω x2 = gA := if_pos rfl
    have hΩ4 : Ω (x2 + (2 : ℕ) • Pi.single 0 1) = 1 := by
      have h4 : x2 + (2 : ℕ) • Pi.single 0 1 = x3 + Pi.single 0 1 := by
        dsimp only [x2, x3]; abel
      rw [h4]; exact if_neg hx3_step_ne_x2
    rw [hΩ2, hΩ4, mul_one, inv_one, mul_one]
  refine ⟨Ω, U, ?_⟩
  let s0 : Site (iterSide 1 M) := blockSite (2 : ℕ+) (0 : Site M)
  let s1 : Site (iterSide 1 M) := s0 + (Pi.single (0 : Axis) 1 : Site (iterSide 1 M))
  have hs0 : s0 = (0 : Site (iterSide 1 M)) := by
    funext t; change su3BlockCoordinate (2 : ℕ+) M 0 = 0; exact map_zero _
  have hs1 : s1 = (Pi.single 0 1 : Site (iterSide 1 M)) := by
    dsimp only [s1]; rw [hs0, zero_add]
  have hLHS : wrongOrderTwoStep M (WilsonPolymer.gaugeAct Ω U) (0, 0) = gA * gB * gA⁻¹ := by
    change blockLinks su3GaugeGroup (2 : ℕ+) (WilsonPolymer.gaugeAct Ω' U') (s1, 0) *
      blockLinks su3GaugeGroup (2 : ℕ+) (WilsonPolymer.gaugeAct Ω' U') (s0, 0) = gA * gB * gA⁻¹
    rw [hs1, hs0, hV_gU_1, hV_gU_0, mul_assoc]
  have hRHS : WilsonPolymer.gaugeAct (Ω ∘ multiBlockSite 2) (wrongOrderTwoStep M U) (0, 0) = gB := by
    change Ω (multiBlockSite 2 (0 : Site M)) *
      (blockLinks su3GaugeGroup (2 : ℕ+) U' (s1, 0) *
       blockLinks su3GaugeGroup (2 : ℕ+) U' (s0, 0)) *
      (Ω (multiBlockSite 2 ((0 : Site M) + Pi.single 0 1)))⁻¹ = gB
    rw [hΩ_mbs, hΩ_mbs, hs1, hs0, hV_U_1, hV_U_0, one_mul, one_mul, inv_one, mul_one]
  rw [hLHS, hRHS]
  exact hnoncomm

/-- **Negative Control 5 (Kotecký–Preiss Condition Strictly Fails Above `κ_KP = (81 e)⁻¹`):**
On `blockLargeFieldGeometry` at `M = 3` (where every site has exact `81` `L∞ ≤ 1` neighbors),
constant unit polymer activity `w = 1` (`‖K‖ = 1 > (81 e)⁻¹`) strictly violates
`P.KoteckyPreissCond Finset.univ` (`81 e > 1`), confirming non-vacuity of `ρ* < κ_KP`! -/
theorem neg_ctrl_kp_fails_above_kappa_threshold :
    ¬ (polymerModelAt blockLargeFieldGeometry (3 : ℕ+) (constBlockActivity 1)).KoteckyPreissCond Finset.univ := by
  intro hKP
  let y0 : blockLargeFieldGeometry.Polymer (3 : ℕ+) := (0 : Site (3 : ℕ+))
  have h0 := hKP y0 (Finset.mem_univ y0)
  have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 0 + 1 ∨ z = 0 - 1 := by decide
  have hcard : (Finset.univ.filter (blockAdjacent (3 : ℕ+) (0 : Site (3 : ℕ+)))).card = 81 := by
    have hall : Finset.univ.filter (blockAdjacent (3 : ℕ+) (0 : Site (3 : ℕ+))) = Finset.univ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, blockAdjacent]
      intro μ
      exact hz3 (y μ)
    rw [hall, Finset.card_univ, Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 by decide]
    norm_num
  have hsum : ∑ y' ∈ (polymerModelAt blockLargeFieldGeometry (3 : ℕ+) (constBlockActivity 1)).nbhd y0 Finset.univ,
      ‖(polymerModelAt blockLargeFieldGeometry (3 : ℕ+) (constBlockActivity 1)).w y'‖ *
      Real.exp ((polymerModelAt blockLargeFieldGeometry (3 : ℕ+) (constBlockActivity 1)).a y') =
      81 * Real.exp 1 := by
    change ∑ _y' ∈ Finset.univ.filter (blockAdjacent (3 : ℕ+) (0 : Site (3 : ℕ+))),
      ‖((1 : ℝ) : ℂ)‖ * Real.exp 1 = _
    simp [Finset.sum_const, hcard]
  change ∑ y' ∈ (polymerModelAt blockLargeFieldGeometry (3 : ℕ+) (constBlockActivity 1)).nbhd y0 Finset.univ,
      ‖(polymerModelAt blockLargeFieldGeometry (3 : ℕ+) (constBlockActivity 1)).w y'‖ *
      Real.exp ((polymerModelAt blockLargeFieldGeometry (3 : ℕ+) (constBlockActivity 1)).a y') ≤ 1 at h0
  rw [hsum] at h0
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

/-! ## 6. Complete Kernel Axiom Audit (`#print axioms`) -/

#print axioms blockLinks_gauge
#print axioms blockLinks_mul_eq_comp
#print axioms multiBlockLinks_gauge
#print axioms su3MultiBlockLinks_gauge
#print axioms su3MultiBlockedPlaquette_gauge
#print axioms multiBlockLinks_add
#print axioms su3MultiBlockLinks_add
#print axioms multiBlockLinks_eq_blockLinks_pow2
#print axioms su3MultiBlockLinks_eq_su3BlockLinks_pow2
#print axioms multiBlockedWilsonLaw_add
#print axioms multiBlockedWilsonLaw_gauge_invariant
#print axioms card_macroTreeOffsetEdge
#print axioms card_multiTreeEdge
#print axioms card_multiDynEdge
#print axioms multiAxialFix_eq_one_on_tree
#print axioms multiAxialFix_preserves_wilsonEnergy
#print axioms multiAxialFix_preserves_multiBlockLinks
#print axioms multiAxialFix_coarse_link_eq_exit
#print axioms multiAxialFix_coarse_gauge_covariant
#print axioms multiAxialFix_haar_zero_jacobian
#print axioms multiAxial_wilsonLaw_eq
#print axioms multiAxialFix_one_eq_blockAxialFix
#print axioms balabanPolymerNorm_eq_zero
#print axioms balabanPolymerNorm_smul
#print axioms balabanPolymerNorm_add_le
#print axioms balabanPolymerNorm_implies_kotecky_preiss
#print axioms balaban_multistep_polymer_stability
#print axioms balaban_multistep_polymer_geometric_bound
#print axioms balaban_multistep_beta_flow
#print axioms balaban_canyon_crossing_step_count
#print axioms su3_weak_coupling_reblock_source_witness
#print axioms exists_dyadic_scale_match
#print axioms hasRelativisticMassGap_mono
#print axioms gaugeGroup_multistep_balaban_to_relativistic_mass_gap
#print axioms su3_multistep_balaban_to_physical_mass_gap
#print axioms su3_multistep_balaban_to_fiveOp_open_ball_gap
#print axioms neg_ctrl_gamma_ge_one_polymer_blowup
#print axioms neg_ctrl_eps_above_threshold_exits_kp_ball
#print axioms neg_ctrl_missing_dyadic_scaling_collapses_physical_mass
#print axioms neg_ctrl_wrong_order_composition_breaks_gauge_covariance
#print axioms neg_ctrl_kp_fails_above_kappa_threshold

end
end YangMills.SU3BalabanMultiStep
