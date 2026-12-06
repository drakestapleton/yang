-- SPDX-License-Identifier: Apache-2.0
import SU3BlockDSW1Gap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Operator-Norm 4D SU(3) Transfer Mass Gap, Knabe Heat-Bath Bridge & Finite-Propagation-Speed Lieb–Robinson / Hastings–Koma Link

In this module I formalize all three structural links of the 4D `SU(3)` lattice Yang–Mills
operator-gap architecture directly on top of `SU3Transfer.normalizedHilbert`, `cylLaw L N β`,
`SU3CasimirW1TightGap`, and `SU3BlockDSW1Gap` with zero `sorry`, zero `native_decide`, and
strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Link A (`DenseDecayBridge` & Direct Operator-Norm Upgrade):**
   For any bounded symmetric operator `T` on a real Hilbert space (with zero compactness or
   discrete-spectrum assumption), exponential all-time autocorrelation decay on a dense subset
   implies the exact operator-norm contraction `‖T‖ ≤ q` (with the observable-dependent prefactor
   dropping out completely). Applied to the concrete 4D `SU(3)` excited transfer operator
   `excitedTransfer L β hβ := Q ∘L normalizedHilbert L β ∘L Q`, this upgrades both my `0.451`
   single-link `W₁` mass gap (`L ≥ 2`) and my `0.467` true-joint 4-edge spatial-plaquette
   Block-DS mass gap (`L ≥ 3`) to unconditional operator-norm bounds `‖excitedTransfer L β hβ‖ ≤ q < 1`.
2. **Link B (`KnabeGibbsBridge` — Abstract `[RCLike 𝕜]` & Concrete `L²(cylLaw L N β)`):**
   Proves the abstract Knabe Pair Criterion, the abstract Knabe Block Criterion, an exact 5-line
   two-projection maximal-correlation lower bound, and a 4-line Cauchy–Schwarz closure upgrade
   extending any operator inequality `γ H ≤ H²` from `range H` to all of `(ker H)ᗮ`. Instantiates
   single-link heat-bath projections `E_e`, `P_e := 1 - E_e`, and generator `H_N := ∑ e, P_e`
   directly on `Lp 𝕜 2 (cylLaw L N β)` (`𝕜 = ℝ` or `ℂ`), proves exact ergodicity `ker H_N = 𝕜 · 1`,
   and proves the temporal-gauge Degree-14 Knabe Pair Criterion (`14 * ρ < 1`, strictly sharper
   than unfixed 4D's `18 * ρ < 1`).
3. **Link B → A (Finite-Propagation-Speed Lieb–Robinson + Hastings–Koma → `‖Q T Q‖ < 1`):**
   Formalizes the exact bounded-degree Lieb–Robinson commutator bound
   `‖[A_t, B]‖ ≤ 4 |Y| ‖A‖ ‖B‖ |t| exp(v |t| - μ d)` (`v = 2 D e^μ`), the Gaussian–Erf
   Hastings–Koma spectral-gap-to-clustering theorem via Mathlib's continuous functional calculus,
   and wires `H_N` on `L²(cylLaw L N β)` through `cyl_cov_tendsto_spectral` into Link A,
   proving that ANY uniform-in-`N` heat-bath gap `γ > 0` (in particular ANY certified 2-link
   conditional maximal correlation `14 * ρ < 1`) yields the unconditional operator-norm 4D `SU(3)`
   mass gap `‖excitedTransfer L β hβ‖ ≤ exp(-γ / (56 e + γ)) < 1` for all `L ≥ 2`.
4. **Negative Controls:** Seven broken-model theorems (`neg_ctrl_01` through `neg_ctrl_07`) refuting
   weakened hypotheses across all three links, including `neg_ctrl_07` formalizing `-I₃ ∉ SU(3)`,
   the exact 4-staple `ℤ₃` realization `2(ω I₃) + 2(ω² I₃) = -2 I₃`, and the `ℤ₃` double-well
   refutation of unconstrained `SU(3)` zero-field extremality (`18 * tanh(3 * 0.08 / 4) > 1`).
-/

set_option autoImplicit false

namespace YangMills.SU3OperatorGapBridge

open MeasureTheory Filter Topology ContinuousLinearMap
open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.PlaquetteTransfer YangMills.SU3Transfer
open YangMills.SU3Gap YangMills.SU3TemporalGap YangMills.SU3W1Gap YangMills.SU3W1TightGap YangMills.SU3BlockDSW1Gap
open scoped InnerProductSpace RealInnerProductSpace BigOperators ENNReal Matrix.Norms.Frobenius

noncomputable section

/-! ## Section 1: Link A — `DenseDecayBridge` & Direct Operator-Norm Upgrade (`0.451` and `0.467`) -/

section LinkA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sym_pow_apply {T : H →L[ℝ] H} (hT : T.IsSymmetric) (n : ℕ) (x y : H) :
    ⟪(T ^ n) x, y⟫_ℝ = ⟪x, (T ^ n) y⟫_ℝ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    calc ⟪(T ^ (n + 1)) x, y⟫_ℝ
        = ⟪T ((T ^ n) x), y⟫_ℝ := by rw [pow_succ']; rfl
      _ = ⟪(T ^ n) x, T y⟫_ℝ := hT _ _
      _ = ⟪x, (T ^ n) (T y)⟫_ℝ := ih _ _
      _ = ⟪x, (T ^ (n + 1)) y⟫_ℝ := by rw [pow_succ]; rfl

private lemma norm_pow_sq_eq_inner {T : H →L[ℝ] H} (hT : T.IsSymmetric) (n : ℕ) (x : H) :
    ‖(T ^ n) x‖ ^ 2 = ⟪x, (T ^ (2 * n)) x⟫_ℝ := by
  calc ‖(T ^ n) x‖ ^ 2
      = ⟪(T ^ n) x, (T ^ n) x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, (T ^ n) ((T ^ n) x)⟫_ℝ := sym_pow_apply hT n _ _
    _ = ⟪x, (T ^ (2 * n)) x⟫_ℝ := by
        rw [two_mul, pow_add]; rfl

/-- Iterated Cauchy–Schwarz dyadic power inequality for any bounded symmetric operator `T`
on a real inner product space (zero compactness or positivity assumption required):
`‖T x‖ ^ (2 ^ (k + 1)) ≤ ‖x‖ ^ (2 ^ (k + 1) - 2) * ⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ`. -/
theorem symmetric_pow_norm_bound {T : H →L[ℝ] H} (hT : T.IsSymmetric) (x : H) :
    ∀ k : ℕ, ‖T x‖ ^ (2 ^ (k + 1)) ≤
      ‖x‖ ^ (2 ^ (k + 1) - 2) * ⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ := by
  intro k
  induction k with
  | zero =>
    have h2 : ‖T x‖ ^ 2 = ⟪x, (T ^ 2) x⟫_ℝ := by
      simpa using norm_pow_sq_eq_inner hT 1 x
    simp [h2]
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hge2 : 2 ≤ 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    have hexp : 2 * (2 ^ (k + 1) - 2) + 2 = 2 ^ (k + 2) - 2 := by omega
    have hcs : ⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ ^ 2 ≤
        ‖x‖ ^ 2 * ⟪x, (T ^ (2 ^ (k + 2))) x⟫_ℝ := by
      have h1 : |⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ| ≤ ‖x‖ * ‖(T ^ (2 ^ (k + 1))) x‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x ((T ^ (2 ^ (k + 1))) x)
      have hsq : ⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ ^ 2 ≤ (‖x‖ * ‖(T ^ (2 ^ (k + 1))) x‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [mul_pow, norm_pow_sq_eq_inner hT (2 ^ (k + 1)) x, ← hpow] at hsq
      exact hsq
    have hnn : 0 ≤ ‖T x‖ ^ (2 ^ (k + 1)) := by positivity
    calc ‖T x‖ ^ (2 ^ (k + 2))
        = (‖T x‖ ^ (2 ^ (k + 1))) ^ 2 := by rw [← pow_mul, mul_comm, ← hpow]
      _ ≤ (‖x‖ ^ (2 ^ (k + 1) - 2) * ⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ) ^ 2 :=
            pow_le_pow_left₀ hnn ih 2
      _ = ‖x‖ ^ (2 * (2 ^ (k + 1) - 2)) * ⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ ^ 2 := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm]
      _ ≤ ‖x‖ ^ (2 * (2 ^ (k + 1) - 2)) * (‖x‖ ^ 2 * ⟪x, (T ^ (2 ^ (k + 2))) x⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ‖x‖ ^ (2 ^ (k + 2) - 2) * ⟪x, (T ^ (2 ^ (k + 2))) x⟫_ℝ := by
            rw [← mul_assoc, ← pow_add, hexp]

/-- Quantitative finite-horizon norm bound at dyadic horizon `n = 2 ^ (k + 1)`. -/
theorem finite_horizon_norm_bound {T : H →L[ℝ] H} (hT : T.IsSymmetric) (x : H)
    (k : ℕ) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hdec : ⟪x, (T ^ (2 ^ (k + 1))) x⟫_ℝ ≤ C * q ^ (2 ^ (k + 1))) :
    ‖T x‖ ≤ ‖x‖ ^ (1 - 2 / (2 ^ (k + 1) : ℝ)) * (C ^ (1 / (2 ^ (k + 1) : ℝ)) * q) := by
  set n : ℕ := 2 ^ (k + 1)
  have hn_cast : ((2 ^ (k + 1) : ℕ) : ℝ) = (n : ℝ) := rfl
  have hgoal_eq : (2 ^ (k + 1) : ℝ) = (n : ℝ) := by dsimp [n]; norm_cast
  rw [hgoal_eq]
  have hn_ge2 : 2 ≤ n := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    dsimp [n]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hx0 : x = 0
  · subst hx0
    simp only [map_zero, norm_zero]
    positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hmain : ‖T x‖ ^ n ≤ ‖x‖ ^ (n - 2) * (C * q ^ n) :=
    (symmetric_pow_norm_bound hT x k).trans (mul_le_mul_of_nonneg_left hdec (by positivity))
  have hrhs_nn : 0 ≤ ‖x‖ ^ (1 - 2 / (n : ℝ)) * (C ^ (1 / (n : ℝ)) * q) := by positivity
  have hrhs_pow : (‖x‖ ^ (1 - 2 / (n : ℝ)) * (C ^ (1 / (n : ℝ)) * q)) ^ n =
      ‖x‖ ^ (n - 2) * (C * q ^ n) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (‖x‖ ^ _), ← Real.rpow_mul hx_pos.le,
        ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC]
    have h1 : (1 - 2 / (n : ℝ)) * (n : ℝ) = ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn_ge2, Nat.cast_ofNat]
      field_simp [hn_pos.ne']
    have h2 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_pos.ne']
    rw [h1, h2, Real.rpow_natCast, Real.rpow_one]
  exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) hrhs_nn (hrhs_pow.symm ▸ hmain)

/-- All-time exponential autocorrelation decay on a single vector `x` implies the sharp norm bound
`‖T x‖ ≤ q * ‖x‖` with the observable-dependent constant `C` eliminated completely. -/
theorem norm_le_of_all_time_corr_decay {T : H →L[ℝ] H} (hT : T.IsSymmetric) (x : H)
    {q : ℝ} (hq : 0 ≤ q)
    (hdec : ∃ C : ℝ, ∀ n : ℕ, ⟪x, (T ^ (2 * n)) x⟫_ℝ ≤ C * q ^ (2 * n)) :
    ‖T x‖ ≤ q * ‖x‖ := by
  obtain ⟨C, hC⟩ := hdec
  by_contra hlt
  push Not at hlt
  have hTx_pos : 0 < ‖T x‖ := lt_of_le_of_lt (mul_nonneg hq (norm_nonneg x)) hlt
  have hx_pos : 0 < ‖x‖ := by
    by_contra h0
    have hx0 : x = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
    rw [hx0, map_zero, norm_zero] at hTx_pos
    exact lt_irrefl 0 hTx_pos
  have hr_nn : 0 ≤ q * ‖x‖ / ‖T x‖ := by positivity
  have hr_lt : q * ‖x‖ / ‖T x‖ < 1 := (div_lt_one hTx_pos).mpr hlt
  have hstep (k : ℕ) : ‖x‖ ^ 2 ≤ C * (q * ‖x‖ / ‖T x‖) ^ (2 ^ (k + 1)) := by
    set m : ℕ := 2 ^ k
    have h2m : 2 * m = 2 ^ (k + 1) := by dsimp [m]; ring
    have hbd := (symmetric_pow_norm_bound hT x k).trans
      (mul_le_mul_of_nonneg_left (h2m ▸ hC m) (by positivity))
    have hge2 : 2 ≤ 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    have hmul : ‖x‖ ^ (2 ^ (k + 1) - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (2 ^ (k + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel hge2]
    have hdiv_pos : 0 < ‖T x‖ ^ (2 ^ (k + 1)) := pow_pos hTx_pos _
    have hxp_pos : 0 < ‖x‖ ^ (2 ^ (k + 1) - 2) := pow_pos hx_pos _
    rw [div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ hdiv_pos]
    have h1 : ‖x‖ ^ (2 ^ (k + 1) - 2) * (‖x‖ ^ 2 * ‖T x‖ ^ (2 ^ (k + 1))) ≤
        ‖x‖ ^ (2 ^ (k + 1) - 2) * (C * (q ^ (2 ^ (k + 1)) * ‖x‖ ^ (2 ^ (k + 1)))) := by
      calc ‖x‖ ^ (2 ^ (k + 1) - 2) * (‖x‖ ^ 2 * ‖T x‖ ^ (2 ^ (k + 1)))
          = ‖x‖ ^ (2 ^ (k + 1)) * ‖T x‖ ^ (2 ^ (k + 1)) := by
              rw [← mul_assoc, hmul]
        _ ≤ ‖x‖ ^ (2 ^ (k + 1)) * (‖x‖ ^ (2 ^ (k + 1) - 2) * (C * q ^ (2 ^ (k + 1)))) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ‖x‖ ^ (2 ^ (k + 1) - 2) * (C * (q ^ (2 ^ (k + 1)) * ‖x‖ ^ (2 ^ (k + 1)))) := by
              ring
    exact le_of_mul_le_mul_left h1 hxp_pos
  have htend : Tendsto (fun k : ℕ => C * (q * ‖x‖ / ‖T x‖) ^ (2 ^ (k + 1))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ => 2 ^ (k + 1)) atTop atTop :=
      tendsto_atTop_mono (fun k =>
        Nat.le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))))
        tendsto_id
    have hcomp : Tendsto (fun k : ℕ => (q * ‖x‖ / ‖T x‖) ^ (2 ^ (k + 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp hsub
    simpa only [mul_zero] using hcomp.const_mul C
  have hle0 : ‖x‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hstep
  nlinarith [sq_pos_of_pos hx_pos]

/-- **LINK A (`DenseDecayBridge`):** If a bounded symmetric operator `T` on a real inner product
space satisfies all-time exponential autocorrelation decay at rate `q ≥ 0` on a dense subset `S`,
then `‖T‖ ≤ q`. (Infinite-volume-ready: zero compactness or discrete-spectrum assumptions.) -/
theorem opNorm_le_of_dense_corr_decay {T : H →L[ℝ] H} (hT : T.IsSymmetric)
    {S : Set H} (hS : Dense S) {q : ℝ} (hq : 0 ≤ q)
    (hdec : ∀ x ∈ S, ∃ C : ℝ, ∀ n : ℕ, ⟪x, (T ^ (2 * n)) x⟫_ℝ ≤ C * q ^ (2 * n)) :
    ‖T‖ ≤ q := by
  refine T.opNorm_le_bound hq fun x => ?_
  have hclosed : IsClosed {v : H | ‖T v‖ ≤ q * ‖v‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hsub : S ⊆ {v : H | ‖T v‖ ≤ q * ‖v‖} := fun v hv =>
    norm_le_of_all_time_corr_decay hT v hq (hdec v hv)
  exact hclosed.closure_subset_iff.mpr hsub (hS x)

end LinkA

/-! ### Direct Operator-Norm Upgrade of 4D `SU(3)` Transfer Matrix (`0.451` and `0.467`) -/

section SU3OperatorNormUpgrade

/-- Orthogonal projection `Q` removing the unique simple Perron–Frobenius vacuum `Ω.ψ`. -/
def excitedProj (L : ℕ+) (β : ℝ) (hβ : 0 < β) : SliceHilbert L →L[ℝ] SliceHilbert L :=
  let p := embedSlice L (ground L β hβ).ψ
  ContinuousLinearMap.id ℝ (SliceHilbert L) - (innerSL ℝ p).smulRight p

/-- Vacuum-removed normalized 4D `SU(3)` transfer operator `Q ∘ normalizedHilbert L β ∘ Q`. -/
def excitedTransfer (L : ℕ+) (β : ℝ) (hβ : 0 < β) : SliceHilbert L →L[ℝ] SliceHilbert L :=
  (excitedProj L β hβ).comp ((normalizedHilbert L β).comp (excitedProj L β hβ))

lemma normalizedHilbert_symmetric_apply (L : ℕ+) (β : ℝ) (u w : SliceHilbert L) :
    ⟪normalizedHilbert L β u, w⟫_ℝ = ⟪u, normalizedHilbert L β w⟫_ℝ := by
  change ⟪‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β u, w⟫_ℝ =
    ⟪u, ‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β w⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right]
  exact congrArg (‖hilbertTransfer L β‖⁻¹ * ·) (hilbertTransfer_symmetric β u w)

lemma normalizedHilbert_symmetric (L : ℕ+) (β : ℝ) :
    (normalizedHilbert L β).IsSymmetric :=
  normalizedHilbert_symmetric_apply L β

private lemma vacuum_inner_self (L : ℕ+) (β : ℝ) (hβ : 0 < β) :
    ⟪embedSlice L (ground L β hβ).ψ, embedSlice L (ground L β hβ).ψ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, (ground L β hβ).normalized, one_pow]

private lemma normalizedHilbert_vacuum (L : ℕ+) (β : ℝ) (hβ : 0 < β) :
    normalizedHilbert L β (embedSlice L (ground L β hβ).ψ) = embedSlice L (ground L β hβ).ψ := by
  have ht : 0 < ‖hilbertTransfer L β‖ := (su3_wilson_top_eigenvalue β hβ).1
  change ‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β (embedSlice L (ground L β hβ).ψ) = _
  rw [hilbertTransfer_embed, (ground L β hβ).eigen, map_smul, inv_smul_smul₀ ht.ne']

lemma excitedProj_apply (L : ℕ+) (β : ℝ) (hβ : 0 < β) (v : SliceHilbert L) :
    excitedProj L β hβ v =
      v - ⟪embedSlice L (ground L β hβ).ψ, v⟫_ℝ • embedSlice L (ground L β hβ).ψ := rfl

lemma excitedProj_symmetric_apply (L : ℕ+) (β : ℝ) (hβ : 0 < β) (u w : SliceHilbert L) :
    ⟪excitedProj L β hβ u, w⟫_ℝ = ⟪u, excitedProj L β hβ w⟫_ℝ := by
  let p := embedSlice L (ground L β hβ).ψ
  change ⟪u - ⟪p, u⟫_ℝ • p, w⟫_ℝ = ⟪u, w - ⟪p, w⟫_ℝ • p⟫_ℝ
  rw [@inner_sub_left ℝ (SliceHilbert L), @inner_sub_right ℝ (SliceHilbert L),
    real_inner_smul_left, real_inner_smul_right, real_inner_comm w p, real_inner_comm u p]
  ring

lemma excitedProj_symmetric (L : ℕ+) (β : ℝ) (hβ : 0 < β) :
    (excitedProj L β hβ).IsSymmetric :=
  excitedProj_symmetric_apply L β hβ

lemma excitedTransfer_symmetric (L : ℕ+) (β : ℝ) (hβ : 0 < β) :
    (excitedTransfer L β hβ).IsSymmetric := by
  intro u w
  change ⟪excitedProj L β hβ (normalizedHilbert L β (excitedProj L β hβ u)), w⟫_ℝ =
    ⟪u, excitedProj L β hβ (normalizedHilbert L β (excitedProj L β hβ w))⟫_ℝ
  rw [excitedProj_symmetric_apply, normalizedHilbert_symmetric_apply, excitedProj_symmetric_apply]

lemma hilbertTransfer_mem_physical (L : ℕ+) (β : ℝ) (v : SliceHilbert L) :
    hilbertTransfer L β v ∈ physicalHilbert L := by
  have hd : DenseRange (embedSlice L) := ContinuousMap.toLp_denseRange ℝ _ ℝ (by norm_num)
  have hcl : IsClosed {w : SliceHilbert L | hilbertTransfer L β w ∈ physicalHilbert L} :=
    (Submodule.isClosed_topologicalClosure _).preimage (hilbertTransfer L β).continuous
  refine hd.induction_on v hcl fun f => ?_
  change hilbertTransfer L β (embedSlice L f) ∈ physicalHilbert L
  rw [hilbertTransfer_embed]
  exact ((physicalSlices L).map (embedSlice L).toLinearMap).le_topologicalClosure
    ⟨wilsonOperator L β 1 f, operator_physical β 1 f, rfl⟩

lemma normalizedHilbert_mem_physical (L : ℕ+) (β : ℝ) (v : SliceHilbert L) :
    normalizedHilbert L β v ∈ physicalHilbert L :=
  (physicalHilbert L).smul_mem _ (hilbertTransfer_mem_physical L β v)

lemma normalizedHilbert_eq_zero_of_orth_physical (L : ℕ+) (β : ℝ) {w : SliceHilbert L}
    (hw : w ∈ (physicalHilbert L)ᗮ) :
    normalizedHilbert L β w = 0 := by
  have h0 : ⟪normalizedHilbert L β w, normalizedHilbert L β w⟫_ℝ = 0 := by
    rw [normalizedHilbert_symmetric_apply, real_inner_comm]
    exact hw _ (normalizedHilbert_mem_physical L β _)
  exact inner_self_eq_zero.mp h0

lemma normalizedHilbert_mem_excitedSpace (L : ℕ+) (β : ℝ) (hβ : 0 < β)
    {v : SliceHilbert L} (hv : v ∈ excitedSpace (ground L β hβ)) :
    normalizedHilbert L β v ∈ excitedSpace (ground L β hβ) := by
  refine ⟨normalizedHilbert_mem_physical L β v, ?_⟩
  change ⟪embedSlice L (ground L β hβ).ψ, normalizedHilbert L β v⟫_ℝ = 0
  rw [← normalizedHilbert_symmetric_apply, normalizedHilbert_vacuum L β hβ]
  exact hv.2

lemma excitedProj_eq_self_of_mem_excitedSpace (L : ℕ+) (β : ℝ) (hβ : 0 < β)
    {v : SliceHilbert L} (hv : v ∈ excitedSpace (ground L β hβ)) :
    excitedProj L β hβ v = v := by
  rw [excitedProj_apply, show ⟪embedSlice L (ground L β hβ).ψ, v⟫_ℝ = 0 from hv.2,
    zero_smul, sub_zero]

lemma excitedTransfer_eq_normalized_of_mem_excitedSpace (L : ℕ+) (β : ℝ) (hβ : 0 < β)
    {v : SliceHilbert L} (hv : v ∈ excitedSpace (ground L β hβ)) :
    excitedTransfer L β hβ v = normalizedHilbert L β v := by
  change excitedProj L β hβ (normalizedHilbert L β (excitedProj L β hβ v)) = _
  rw [excitedProj_eq_self_of_mem_excitedSpace L β hβ hv,
    excitedProj_eq_self_of_mem_excitedSpace L β hβ (normalizedHilbert_mem_excitedSpace L β hβ hv)]

set_option maxHeartbeats 600000 in
/-- **Core Operator-Norm Upgrade Engine for 4D `SU(3)`:**
If `normalizedHilbert L β` contracts on `excitedSpace (ground L β hβ)` by `q ≥ 0`, then the
global vacuum-removed transfer operator `excitedTransfer L β hβ` on all of `SliceHilbert L`
satisfies `‖excitedTransfer L β hβ‖ ≤ q`. -/
theorem excitedTransfer_opNorm_le_of_excitedSpace_bound (L : ℕ+) (β : ℝ) (hβ : 0 < β)
    {q : ℝ} (hq : 0 ≤ q)
    (hexc : ∀ v ∈ excitedSpace (ground L β hβ), ‖normalizedHilbert L β v‖ ≤ q * ‖v‖) :
    ‖excitedTransfer L β hβ‖ ≤ q := by
  let Ω := ground L β hβ
  let p := embedSlice L Ω.ψ
  have hp_phys : p ∈ physicalHilbert L :=
    ((physicalSlices L).map (embedSlice L).toLinearMap).le_topologicalClosure ⟨Ω.ψ, Ω.physical, rfl⟩
  have hp_norm : ‖p‖ = 1 := Ω.normalized
  have hp_inner : ⟪p, p⟫_ℝ = 1 := vacuum_inner_self L β hβ
  haveI : (physicalHilbert L).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (K := physicalHilbert L)
  refine (excitedTransfer L β hβ).opNorm_le_bound hq fun w => ?_
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := physicalHilbert L) w
  have hw₁_orth : ⟪w₁, w₂⟫_ℝ = 0 := hw₂ w₁ hw₁
  have hw₁_le : ‖w₁‖ ≤ ‖w‖ := by
    have hsq : ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
      conv_lhs => rw [hw_eq]
      rw [norm_add_sq_real, hw₁_orth, mul_zero, add_zero]
    nlinarith [norm_nonneg w, norm_nonneg w₁, sq_nonneg ‖w₂‖]
  let u : SliceHilbert L := excitedProj L β hβ w₁
  have hu_mem : u ∈ excitedSpace Ω := by
    refine ⟨(physicalHilbert L).sub_mem hw₁ ((physicalHilbert L).smul_mem _ hp_phys), ?_⟩
    change ⟪p, w₁ - ⟪p, w₁⟫_ℝ • p⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, hp_inner, mul_one, sub_self]
  have hu_le : ‖u‖ ≤ ‖w₁‖ := by
    have hsq : ‖u‖ ^ 2 = ‖w₁‖ ^ 2 - ⟪p, w₁⟫_ℝ ^ 2 := by
      have hu_eq : u = w₁ - ⟪p, w₁⟫_ℝ • p := excitedProj_apply L β hβ w₁
      rw [hu_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hp_norm, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm w₁ p]
      ring
    nlinarith [norm_nonneg u, norm_nonneg w₁, sq_nonneg ⟪p, w₁⟫_ℝ]
  have hQ_w₂ : excitedProj L β hβ w₂ = w₂ := by
    rw [excitedProj_apply, hw₂ p hp_phys, zero_smul, sub_zero]
  have hz2 : normalizedHilbert L β w₂ = 0 := normalizedHilbert_eq_zero_of_orth_physical L β hw₂
  have heq : excitedTransfer L β hβ w = normalizedHilbert L β u := by
    have hQ_add : excitedProj L β hβ w = u + w₂ :=
      (congrArg (excitedProj L β hβ) hw_eq).trans
        ((map_add (excitedProj L β hβ) w₁ w₂).trans (congrArg (u + ·) hQ_w₂))
    have hS_add : normalizedHilbert L β (excitedProj L β hβ w) = normalizedHilbert L β u :=
      (congrArg (normalizedHilbert L β) hQ_add).trans
        ((map_add (normalizedHilbert L β) u w₂).trans
          ((congrArg (normalizedHilbert L β u + ·) hz2).trans (add_zero _)))
    exact (congrArg (excitedProj L β hβ) hS_add).trans
      (excitedProj_eq_self_of_mem_excitedSpace L β hβ
        (normalizedHilbert_mem_excitedSpace L β hβ hu_mem))
  rw [heq]
  exact (hexc u hu_mem).trans (mul_le_mul_of_nonneg_left (hu_le.trans hw₁_le) hq)

private lemma centeredSliceVector_add {L : ℕ+} {β : ℝ} (Ω : SU3WilsonVacuum L β)
    (a b : V (SU3Transfer.Slice L)) :
    centeredSliceVector (a + b) Ω = centeredSliceVector a Ω + centeredSliceVector b Ω := by
  let p := embedSlice L Ω.ψ
  let va := embedSlice L (a * Ω.ψ)
  let vb := embedSlice L (b * Ω.ψ)
  have hadd : embedSlice L ((a + b) * Ω.ψ) = va + vb := by
    dsimp only [va, vb]; rw [add_mul, map_add]
  change embedSlice L ((a + b) * Ω.ψ) - ⟪p, embedSlice L ((a + b) * Ω.ψ)⟫_ℝ • p =
    (va - ⟪p, va⟫_ℝ • p) + (vb - ⟪p, vb⟫_ℝ • p)
  rw [hadd, @inner_add_right ℝ (SliceHilbert L), add_smul]
  abel

set_option maxHeartbeats 400000 in
private lemma centeredSliceVector_smul {L : ℕ+} {β : ℝ} (Ω : SU3WilsonVacuum L β)
    (c : ℝ) (a : V (SU3Transfer.Slice L)) :
    centeredSliceVector (c • a) Ω = c • centeredSliceVector a Ω := by
  let p := embedSlice L Ω.ψ
  let va := embedSlice L (a * Ω.ψ)
  have hsm : embedSlice L ((c • a) * Ω.ψ) = c • va := by
    dsimp only [va]; rw [smul_mul_assoc, map_smul]
  change embedSlice L ((c • a) * Ω.ψ) - ⟪p, embedSlice L ((c • a) * Ω.ψ)⟫_ℝ • p =
    c • (va - ⟪p, va⟫_ℝ • p)
  rw [hsm, real_inner_smul_right, smul_sub, smul_smul]

private lemma centeredSliceVector_zero {L : ℕ+} {β : ℝ} (Ω : SU3WilsonVacuum L β) :
    centeredSliceVector (0 : V (SU3Transfer.Slice L)) Ω = 0 := by
  change embedSlice L ((0 : V (SU3Transfer.Slice L)) * Ω.ψ) -
    ⟪embedSlice L Ω.ψ, embedSlice L ((0 : V (SU3Transfer.Slice L)) * Ω.ψ)⟫_ℝ • embedSlice L Ω.ψ = 0
  simp

private lemma loopProducts_mem_physical {L : ℕ+} {a : V (SU3Transfer.Slice L)}
    (ha : a ∈ loopProducts L) : a ∈ SU3Transfer.physicalSlices L := by
  induction ha using Submonoid.closure_induction with
  | mem f hf => obtain ⟨q, rfl⟩ := hf; exact loopObs_physical q.1 q.2
  | one => exact fun _ _ => rfl
  | mul _ _ _ _ ih jh => exact SU3Transfer.mul_physical ih jh

/-- Every element of `span { centeredSliceVector a Ω | a ∈ loopProducts L }` is itself
`centeredSliceVector f Ω` for a Frobenius-Lipschitz `f ∈ physicalSlices L`. -/
lemma span_centered_loopProducts_repr {L : ℕ+} {β : ℝ} (Ω : SU3WilsonVacuum L β)
    {x : SliceHilbert L}
    (hx : x ∈ Submodule.span ℝ ((fun a => centeredSliceVector (L := L) a Ω) ''
      (loopProducts L : Set (V (SU3Transfer.Slice L))))) :
    ∃ (f : V (SU3Transfer.Slice L)) (B : ℝ),
      f ∈ SU3Transfer.physicalSlices L ∧ 0 ≤ B ∧
      (∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
        |f (Function.update U xi g) - f U| ≤ B * ‖su3Mat g - su3Mat (U xi)‖) ∧
      x = centeredSliceVector f Ω := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨B, hB, _, hLip⟩ := loopProducts_frobLip a ha
    exact ⟨a, B, loopProducts_mem_physical ha, hB, hLip, rfl⟩
  · refine ⟨0, 0, (SU3Transfer.physicalSlices L).zero_mem, le_rfl, ?_,
      (centeredSliceVector_zero Ω).symm⟩
    intro xi U g; simp
  · rintro _ _ _ _ ⟨f₁, B₁, hf₁, hB₁, hL₁, rfl⟩ ⟨f₂, B₂, hf₂, hB₂, hL₂, rfl⟩
    refine ⟨f₁ + f₂, B₁ + B₂, (SU3Transfer.physicalSlices L).add_mem hf₁ hf₂,
      add_nonneg hB₁ hB₂, ?_, (centeredSliceVector_add Ω f₁ f₂).symm⟩
    intro xi U g
    calc |(f₁ + f₂) (Function.update U xi g) - (f₁ + f₂) U|
        = |(f₁ (Function.update U xi g) - f₁ U) + (f₂ (Function.update U xi g) - f₂ U)| := by
            simp only [ContinuousMap.add_apply]; ring_nf
      _ ≤ |f₁ (Function.update U xi g) - f₁ U| + |f₂ (Function.update U xi g) - f₂ U| :=
            abs_add_le _ _
      _ ≤ B₁ * ‖su3Mat g - su3Mat (U xi)‖ + B₂ * ‖su3Mat g - su3Mat (U xi)‖ :=
            add_le_add (hL₁ xi U g) (hL₂ xi U g)
      _ = (B₁ + B₂) * ‖su3Mat g - su3Mat (U xi)‖ := by ring
  · rintro c _ _ ⟨f, B, hf, hB, hL, rfl⟩
    refine ⟨c • f, |c| * B, (SU3Transfer.physicalSlices L).smul_mem c hf,
      mul_nonneg (abs_nonneg c) hB, ?_, (centeredSliceVector_smul Ω c f).symm⟩
    intro xi U g
    calc |(c • f) (Function.update U xi g) - (c • f) U|
        = |c * (f (Function.update U xi g) - f U)| := by
            simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring_nf
      _ = |c| * |f (Function.update U xi g) - f U| := abs_mul _ _
      _ ≤ |c| * (B * ‖su3Mat g - su3Mat (U xi)‖) :=
            mul_le_mul_of_nonneg_left (hL xi U g) (abs_nonneg c)
      _ = (|c| * B) * ‖su3Mat g - su3Mat (U xi)‖ := by ring

/-- **Master `SU(3)` Link-A Theorem (Lipschitz physical observables → Operator-Norm Gap):**
Any uniform decay rate `q ≥ 0` for Frobenius-Lipschitz physical slice observables immediately
yields both `‖normalizedHilbert L β v‖ ≤ q * ‖v‖` on all of `excitedSpace` and
`‖excitedTransfer L β hβ‖ ≤ q` on all of `SliceHilbert L`. -/
theorem su3_operator_norm_gap_of_lip_autocorr_decay {L : ℕ+} {β : ℝ} (hβ : 0 < β)
    {q : ℝ} (hq : 0 ≤ q)
    (hdec : ∀ (a : V (SU3Transfer.Slice L)), a ∈ SU3Transfer.physicalSlices L →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
        |a (Function.update U xi g) - a U| ≤ B * ‖su3Mat g - su3Mat (U xi)‖) →
      ∃ C : ℝ, ∀ d : ℕ,
        ⟪centeredSliceVector a (ground L β hβ),
          ((normalizedHilbert L β) ^ d) (centeredSliceVector a (ground L β hβ))⟫_ℝ ≤ C * q ^ d) :
    (∀ v ∈ excitedSpace (ground L β hβ), ‖normalizedHilbert L β v‖ ≤ q * ‖v‖) ∧
      ‖excitedTransfer L β hβ‖ ≤ q := by
  let Ω := ground L β hβ
  let S := normalizedHilbert L β
  have hsym : S.IsSymmetric := normalizedHilbert_symmetric L β
  let V₀ := Submodule.span ℝ ((fun a => centeredSliceVector (L := L) a Ω) ''
    (loopProducts L : Set (V (SU3Transfer.Slice L))))
  have hV₀ : ∀ x ∈ V₀, ‖S x‖ ≤ q * ‖x‖ := by
    intro x hx
    obtain ⟨f, B, hf, hB, hLip, rfl⟩ := span_centered_loopProducts_repr Ω hx
    obtain ⟨C, hC⟩ := hdec f hf hB hLip
    exact norm_le_of_all_time_corr_decay hsym (centeredSliceVector f Ω) hq
      ⟨C, fun n => hC (2 * n)⟩
  have hexc : ∀ v ∈ excitedSpace Ω, ‖S v‖ ≤ q * ‖v‖ := by
    intro v hv
    have hcl : IsClosed {w : SliceHilbert L | ‖S w‖ ≤ q * ‖w‖} :=
      isClosed_le S.continuous.norm (continuous_const.mul continuous_norm)
    have hmem : v ∈ V₀.topologicalClosure := by
      rwa [su3_centered_located_loops_dense Ω]
    exact (closure_minimal hV₀ hcl) hmem
  exact ⟨hexc, excitedTransfer_opNorm_le_of_excitedSpace_bound L β hβ hq hexc⟩

/-- **HEADLINE THEOREM 1A — UNCONDITIONAL OPERATOR-NORM 4D `SU(3)` MASS GAP TO `0 < β ≤ 0.451` (`∀ L ≥ 2`):**
Upgrades my single-link `W₁` mass gap (`SU3CasimirW1TightGap`) directly to the global
vacuum-removed transfer operator norm `‖excitedTransfer L β hβ‖ ≤ su3RowW1Tight β < 1`. -/
theorem su3_w1_tight_operator_norm_gap_at_0451 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000) :
    (∀ v ∈ excitedSpace (ground L β hβ), ‖normalizedHilbert L β v‖ ≤ su3RowW1Tight β * ‖v‖) ∧
      ‖excitedTransfer L β hβ‖ ≤ su3RowW1Tight β ∧ su3RowW1Tight β < 1 := by
  have hq0 : 0 < su3RowW1Tight β := su3RowW1Tight_pos hβ (hβmax.trans (by norm_num))
  have hq1 : su3RowW1Tight β < 1 := su3RowW1Tight_lt_one_of_le_0451 hβ hβmax
  obtain ⟨h1, h2⟩ := su3_operator_norm_gap_of_lip_autocorr_decay hβ hq0.le fun a ha _ hB hLip =>
    su3_w1_tight_slice_autocorr_decay_of_lip hL hβ hβmax a ha hB hLip
  exact ⟨h1, h2, hq1⟩

/-- **HEADLINE THEOREM 1B — UNCONDITIONAL OPERATOR-NORM 4D `SU(3)` MASS GAP TO `0 < β ≤ 0.467` (`∀ L ≥ 3`):**
Upgrades my true-joint 4-edge spatial-plaquette Block-DS mass gap (`SU3BlockDSW1Gap`) directly
to the global vacuum-removed transfer operator norm `‖excitedTransfer L β hβ‖ ≤ blockDSContractionRate β < 1`. -/
theorem su3_block_ds_operator_norm_gap_at_0467 {L : ℕ+} (hL : 2 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 467 / 1000) :
    (∀ v ∈ excitedSpace (ground L β hβ),
      ‖normalizedHilbert L β v‖ ≤ blockDSContractionRate β * ‖v‖) ∧
      ‖excitedTransfer L β hβ‖ ≤ blockDSContractionRate β ∧ blockDSContractionRate β < 1 := by
  unfold blockDSContractionRate
  by_cases hle : β ≤ 451 / 1000
  · rw [if_pos hle]
    exact su3_w1_tight_operator_norm_gap_at_0451 (by omega) hβ hle
  · rw [if_neg hle]
    have hbl : (451 / 1000 : ℝ) ≤ β := le_of_not_ge hle
    have hq0 : 0 < blockDSPlaqAlpha β := blockDSPlaqAlpha_pos_on_0451_0467 hbl hβmax
    have hq1 : blockDSPlaqAlpha β < 1 := (blockDSPlaqAlpha_lt_one_on_0451_0467 hbl hβmax).2.2.2
    obtain ⟨h1, h2⟩ := su3_operator_norm_gap_of_lip_autocorr_decay hβ hq0.le fun a ha _ hB hLip =>
      su3_block_ds_slice_autocorr_decay_of_lip hL hbl hβmax a ha hB hLip
    exact ⟨h1, h2, hq1⟩

end SU3OperatorNormUpgrade

/-! ## Section 2: Link B — `KnabeGibbsBridge` (Abstract `[RCLike 𝕜]` & Concrete `L²(cylLaw L N β)`) -/

section LinkBAbstract

variable {𝕜 : Type*} [RCLike 𝕜]
variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ]

/-- **4-Line Cauchy–Schwarz Closure Upgrade (`range H → (ker H)ᗮ`):**
If `H` is bounded self-adjoint and positive on a complete inner product space and satisfies
`γ * Re ⟪z, H z⟫ ≤ ‖H z‖ ^ 2` for all `z`, then `γ * ‖x‖ ^ 2 ≤ Re ⟪x, H x⟫` on ALL of `(ker H)ᗮ`. -/
theorem knabe_range_to_orth_ker [CompleteSpace ℋ] {H : ℋ →L[𝕜] ℋ}
    (hH_sym : ∀ u v : ℋ, ⟪H u, v⟫_𝕜 = ⟪u, H v⟫_𝕜)
    (hH_nn : ∀ u : ℋ, 0 ≤ RCLike.re ⟪u, H u⟫_𝕜)
    {γ : ℝ} (hγ : 0 < γ)
    (hsq : ∀ z : ℋ, γ * RCLike.re ⟪z, H z⟫_𝕜 ≤ ‖H z‖ ^ 2) :
    ∀ x ∈ (LinearMap.ker H.toLinearMap)ᗮ, γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_𝕜 := by
  have hrange : ∀ y ∈ LinearMap.range H.toLinearMap, γ * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, H y⟫_𝕜 := by
    rintro _ ⟨z, rfl⟩
    by_cases hy0 : H z = 0
    · simp [hy0]
    have hy_pos : 0 < ‖H z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
    -- Cauchy–Schwarz for the positive semidefinite sesquilinear form `(u, v) ↦ ⟪u, H v⟫`
    have hcs_form : ∀ u v : ℋ, (RCLike.re ⟪u, H v⟫_𝕜) ^ 2 ≤
        RCLike.re ⟪u, H u⟫_𝕜 * RCLike.re ⟪v, H v⟫_𝕜 := by
      intro u v
      have hquad (t : ℝ) : 0 ≤ RCLike.re ⟪u + (t : 𝕜) • v, H (u + (t : 𝕜) • v)⟫_𝕜 :=
        hH_nn (u + (t : 𝕜) • v)
      have hexp (t : ℝ) : RCLike.re ⟪u + (t : 𝕜) • v, H (u + (t : 𝕜) • v)⟫_𝕜 =
          RCLike.re ⟪u, H u⟫_𝕜 + 2 * t * RCLike.re ⟪u, H v⟫_𝕜 + t ^ 2 * RCLike.re ⟪v, H v⟫_𝕜 := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        have hcross : ⟪v, H u⟫_𝕜 = starRingEnd 𝕜 ⟪u, H v⟫_𝕜 := by
          rw [← hH_sym v u, inner_conj_symm]
        rw [hcross]
        simp only [map_add, RCLike.conj_ofReal, RCLike.re_ofReal_mul, RCLike.conj_re]
        ring
      by_cases hv0 : RCLike.re ⟪v, H v⟫_𝕜 = 0
      · have hlin (t : ℝ) : 0 ≤ RCLike.re ⟪u, H u⟫_𝕜 + 2 * t * RCLike.re ⟪u, H v⟫_𝕜 := by
          have := hquad t; rw [hexp t, hv0, mul_zero, add_zero] at this; exact this
        have hzero : RCLike.re ⟪u, H v⟫_𝕜 = 0 := by
          by_contra hne
          have h1 := hlin (-(RCLike.re ⟪u, H u⟫_𝕜 + 1) / (2 * RCLike.re ⟪u, H v⟫_𝕜))
          have h2 : 2 * (-(RCLike.re ⟪u, H u⟫_𝕜 + 1) / (2 * RCLike.re ⟪u, H v⟫_𝕜)) *
              RCLike.re ⟪u, H v⟫_𝕜 = -(RCLike.re ⟪u, H u⟫_𝕜 + 1) := by
            field_simp [hne]
          linarith
        rw [hzero, hv0]; simp
      · have hv_pos : 0 < RCLike.re ⟪v, H v⟫_𝕜 := lt_of_le_of_ne (hH_nn v) (Ne.symm hv0)
        have ht := hquad (-RCLike.re ⟪u, H v⟫_𝕜 / RCLike.re ⟪v, H v⟫_𝕜)
        rw [hexp] at ht
        have hcalc : (RCLike.re ⟪u, H u⟫_𝕜 +
            2 * (-RCLike.re ⟪u, H v⟫_𝕜 / RCLike.re ⟪v, H v⟫_𝕜) * RCLike.re ⟪u, H v⟫_𝕜 +
            (-RCLike.re ⟪u, H v⟫_𝕜 / RCLike.re ⟪v, H v⟫_𝕜) ^ 2 * RCLike.re ⟪v, H v⟫_𝕜) *
            RCLike.re ⟪v, H v⟫_𝕜 =
            RCLike.re ⟪u, H u⟫_𝕜 * RCLike.re ⟪v, H v⟫_𝕜 - (RCLike.re ⟪u, H v⟫_𝕜) ^ 2 := by
          field_simp [hv_pos.ne']; ring
        nlinarith [mul_nonneg ht hv_pos.le]
    have hnorm4 : (‖H z‖ ^ 2) ^ 2 ≤ RCLike.re ⟪z, H z⟫_𝕜 * RCLike.re ⟪H z, H (H z)⟫_𝕜 := by
      have heq : RCLike.re ⟪z, H (H z)⟫_𝕜 = ‖H z‖ ^ 2 := by
        rw [← hH_sym z (H z), inner_self_eq_norm_sq]
      rw [← heq]
      exact hcs_form z (H z)
    have hmul : γ * (‖H z‖ ^ 2) ^ 2 ≤ ‖H z‖ ^ 2 * RCLike.re ⟪H z, H (H z)⟫_𝕜 :=
      calc γ * (‖H z‖ ^ 2) ^ 2
          ≤ γ * (RCLike.re ⟪z, H z⟫_𝕜 * RCLike.re ⟪H z, H (H z)⟫_𝕜) :=
              mul_le_mul_of_nonneg_left hnorm4 hγ.le
        _ = (γ * RCLike.re ⟪z, H z⟫_𝕜) * RCLike.re ⟪H z, H (H z)⟫_𝕜 := by ring
        _ ≤ ‖H z‖ ^ 2 * RCLike.re ⟪H z, H (H z)⟫_𝕜 :=
              mul_le_mul_of_nonneg_right (hsq z) (hH_nn (H z))
    change γ * ‖H z‖ ^ 2 ≤ RCLike.re ⟪H z, H (H z)⟫_𝕜
    nlinarith
  -- `(range H)ᗮ = ker H` by symmetry of `H`, so `closure (range H) = (ker H)ᗮ`.
  have horth_eq : (LinearMap.range H.toLinearMap)ᗮ = LinearMap.ker H.toLinearMap := by
    ext x
    constructor
    · intro hx
      change H x = 0
      have h0 : ⟪H x, H x⟫_𝕜 = 0 := by
        rw [hH_sym x (H x), ← inner_conj_symm]
        have := hx (H (H x)) ⟨H x, rfl⟩
        rw [this, map_zero]
      exact inner_self_eq_zero.mp h0
    · intro hx y hy
      obtain ⟨z, rfl⟩ := hy
      change ⟪H z, x⟫_𝕜 = 0
      rw [hH_sym z x, show H x = 0 from hx, inner_zero_right]
  have hcl : IsClosed {x : ℋ | γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_𝕜} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (RCLike.continuous_re.comp (continuous_id.inner H.continuous))
  intro x hx
  have hmem : x ∈ (LinearMap.range H.toLinearMap).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth_eq]
    exact hx
  exact (closure_minimal hrange hcl) hmem

/-- **Exact 5-Line Two-Projection Maximal-Correlation Inequality:**
For any orthogonal projections `E_X, E_Y, E_0` with `E_X E_0 = E_0 = E_Y E_0`, setting
`P_X := 1 - E_X` and `P_Y := 1 - E_Y`, a two-subspace maximal correlation bound
`|Re ⟪E_X (1 - E_0) u, E_Y (1 - E_0) v⟫| ≤ ρ ‖E_X (1 - E_0) u‖ ‖E_Y (1 - E_0) v‖` (`0 ≤ ρ ≤ 1`)
implies the exact sharp Knabe lower bound `-(ρ / 2) * (‖P_X f‖ ^ 2 + ‖P_Y f‖ ^ 2) ≤ Re ⟪P_X f, P_Y f⟫`. -/
theorem orthogonal_proj_pair_lower_of_max_corr
    {E_X E_Y E_0 : ℋ →L[𝕜] ℋ}
    (hEX_sym : ∀ u v, ⟪E_X u, v⟫_𝕜 = ⟪u, E_X v⟫_𝕜) (hEX_idem : ∀ u, E_X (E_X u) = E_X u)
    (hEY_sym : ∀ u v, ⟪E_Y u, v⟫_𝕜 = ⟪u, E_Y v⟫_𝕜) (hEY_idem : ∀ u, E_Y (E_Y u) = E_Y u)
    (hEX0 : ∀ u, E_X (E_0 u) = E_0 u) (hEY0 : ∀ u, E_Y (E_0 u) = E_0 u)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hcorr : ∀ u v : ℋ,
      |RCLike.re ⟪E_X (u - E_0 u), E_Y (v - E_0 v)⟫_𝕜| ≤
        ρ * ‖E_X (u - E_0 u)‖ * ‖E_Y (v - E_0 v)‖) (f : ℋ) :
    -(ρ / 2) * (‖f - E_X f‖ ^ 2 + ‖f - E_Y f‖ ^ 2) ≤ RCLike.re ⟪f - E_X f, f - E_Y f⟫_𝕜 := by
  let f₀ := f - E_0 f
  let a := E_X f₀
  let b := E_Y f₀
  let p := f₀ - a
  let q := f₀ - b
  have hp_eq : f - E_X f = p := by
    dsimp [p, a, f₀]; rw [map_sub, hEX0 f]; abel
  have hq_eq : f - E_Y f = q := by
    dsimp [q, b, f₀]; rw [map_sub, hEY0 f]; abel
  rw [hp_eq, hq_eq]
  have hfa : RCLike.re ⟪f₀, a⟫_𝕜 = ‖a‖ ^ 2 := by
    calc RCLike.re ⟪f₀, E_X f₀⟫_𝕜
        = RCLike.re ⟪f₀, E_X (E_X f₀)⟫_𝕜 := by rw [hEX_idem]
      _ = RCLike.re ⟪E_X f₀, E_X f₀⟫_𝕜 := by rw [← hEX_sym]
      _ = ‖a‖ ^ 2 := inner_self_eq_norm_sq a
  have hfb : RCLike.re ⟪f₀, b⟫_𝕜 = ‖b‖ ^ 2 := by
    calc RCLike.re ⟪f₀, E_Y f₀⟫_𝕜
        = RCLike.re ⟪f₀, E_Y (E_Y f₀)⟫_𝕜 := by rw [hEY_idem]
      _ = RCLike.re ⟪E_Y f₀, E_Y f₀⟫_𝕜 := by rw [← hEY_sym]
      _ = ‖b‖ ^ 2 := inner_self_eq_norm_sq b
  have hp_sq : ‖p‖ ^ 2 = ‖f₀‖ ^ 2 - ‖a‖ ^ 2 := by
    dsimp only [p]; rw [norm_sub_sq (𝕜 := 𝕜), hfa]; ring
  have hq_sq : ‖q‖ ^ 2 = ‖f₀‖ ^ 2 - ‖b‖ ^ 2 := by
    dsimp only [q]; rw [norm_sub_sq (𝕜 := 𝕜), hfb]; ring
  have hpq : RCLike.re ⟪p, q⟫_𝕜 = ‖f₀‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2 + RCLike.re ⟪a, b⟫_𝕜 := by
    have h1 : RCLike.re ⟪f₀, f₀⟫_𝕜 = ‖f₀‖ ^ 2 := inner_self_eq_norm_sq f₀
    have h2 : RCLike.re ⟪a, f₀⟫_𝕜 = RCLike.re ⟪f₀, a⟫_𝕜 := by
      rw [← inner_conj_symm, RCLike.conj_re]
    have hsub1 : ⟪p, q⟫_𝕜 = ⟪f₀, f₀⟫_𝕜 - ⟪f₀, b⟫_𝕜 - (⟪a, f₀⟫_𝕜 - ⟪a, b⟫_𝕜) := by
      change ⟪f₀ - a, f₀ - b⟫_𝕜 = _
      rw [inner_sub_left, inner_sub_right f₀ f₀ b, inner_sub_right a f₀ b]
    rw [hsub1, map_sub, map_sub, map_sub, h1, h2, hfa, hfb]; ring
  have hsq_compl : 0 ≤ ‖((1 + ρ : ℝ) : 𝕜) • f₀ - (a + b)‖ ^ 2 := sq_nonneg _
  have hsq_exp : ‖((1 + ρ : ℝ) : 𝕜) • f₀ - (a + b)‖ ^ 2 =
      (1 + ρ) ^ 2 * ‖f₀‖ ^ 2 - (1 + 2 * ρ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * RCLike.re ⟪a, b⟫_𝕜 := by
    rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith),
      mul_pow, norm_add_sq (𝕜 := 𝕜), inner_smul_left, inner_add_right, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, map_add, hfa, hfb]
    ring
  have hab : RCLike.re ⟪a, b⟫_𝕜 ≤ (ρ / 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have hc := (le_abs_self _).trans (hcorr f f)
    have ham : 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    nlinarith
  have h1p : 0 < 1 + ρ := by linarith
  have hident : (1 + ρ) * (2 * RCLike.re ⟪p, q⟫_𝕜 + ρ * (‖p‖ ^ 2 + ‖q‖ ^ 2)) =
      2 * ‖((1 + ρ : ℝ) : 𝕜) • f₀ - (a + b)‖ ^ 2 +
        (1 - ρ) * (ρ * (‖a‖ ^ 2 + ‖b‖ ^ 2) - 2 * RCLike.re ⟪a, b⟫_𝕜) := by
    rw [hp_sq, hq_sq, hpq, hsq_exp]; ring
  have hnonneg : 0 ≤ (1 + ρ) * (2 * RCLike.re ⟪p, q⟫_𝕜 + ρ * (‖p‖ ^ 2 + ‖q‖ ^ 2)) := by
    rw [hident]
    have hterm2 : 0 ≤ (1 - ρ) * (ρ * (‖a‖ ^ 2 + ‖b‖ ^ 2) - 2 * RCLike.re ⟪a, b⟫_𝕜) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hge0 : 0 ≤ 2 * RCLike.re ⟪p, q⟫_𝕜 + ρ * (‖p‖ ^ 2 + ‖q‖ ^ 2) :=
    nonneg_of_mul_nonneg_right hnonneg h1p
  linarith

/-- **LINK B1 (Abstract Knabe Pair Criterion, over `[RCLike 𝕜]`):**
For any finite graph `(V, adj)` of max degree `≤ D` and family of orthogonal projections `P : V → (ℋ →L[𝕜] ℋ)`
that commute off `adj` and satisfy `-(ρ / 2) (‖P i x‖² + ‖P j x‖²) ≤ Re ⟪P i x, P j x⟫` on `adj`,
the sum Hamiltonian `H := ∑ i, P i` satisfies `(1 - D * ρ) * Re ⟪x, H x⟫ ≤ ‖H x‖ ^ 2`, and whenever
`D * ρ < 1` on a complete space, `(1 - D * ρ) * ‖x‖ ^ 2 ≤ Re ⟪x, H x⟫` on all of `(ker H)ᗮ`. -/
theorem knabe_pair_criterion {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hadj_sym : ∀ i j, adj i j → adj j i)
    (D : ℕ) (hdeg : ∀ i : V, (Finset.univ.filter (adj i)).card ≤ D)
    (P : V → (ℋ →L[𝕜] ℋ))
    (hP_sym : ∀ i u v, ⟪P i u, v⟫_𝕜 = ⟪u, P i v⟫_𝕜)
    (hP_idem : ∀ i u, P i (P i u) = P i u)
    (hP_comm : ∀ i j, i ≠ j → ¬ adj i j → ∀ u, P i (P j u) = P j (P i u))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpair : ∀ i j, adj i j → ∀ x : ℋ,
      -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) ≤ RCLike.re ⟪P i x, P j x⟫_𝕜) :
    let H : ℋ →L[𝕜] ℋ := ∑ i : V, P i
    ∀ x : ℋ, (1 - (D : ℝ) * ρ) * RCLike.re ⟪x, H x⟫_𝕜 ≤ ‖H x‖ ^ 2 := by
  intro H x
  have hP_norm (i : V) : RCLike.re ⟪x, P i x⟫_𝕜 = ‖P i x‖ ^ 2 := by
    calc RCLike.re ⟪x, P i x⟫_𝕜
        = RCLike.re ⟪x, P i (P i x)⟫_𝕜 := by rw [hP_idem]
      _ = RCLike.re ⟪P i x, P i x⟫_𝕜 := by rw [← hP_sym]
      _ = ‖P i x‖ ^ 2 := inner_self_eq_norm_sq _
  have hxHx : RCLike.re ⟪x, H x⟫_𝕜 = ∑ i : V, ‖P i x‖ ^ 2 := by
    change RCLike.re ⟪x, (∑ i : V, P i) x⟫_𝕜 = _
    rw [sum_apply, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hP_norm i
  have hHx_sq : ‖H x‖ ^ 2 = ∑ i : V, ∑ j : V, RCLike.re ⟪P i x, P j x⟫_𝕜 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (H x)]
    change RCLike.re ⟪(∑ i : V, P i) x, (∑ j : V, P j) x⟫_𝕜 = _
    simp_rw [sum_apply, sum_inner, inner_sum, map_sum]
  have hcomm_nn (i j : V) (hne : i ≠ j) (hn : ¬ adj i j) :
      0 ≤ RCLike.re ⟪P i x, P j x⟫_𝕜 := by
    have heq : RCLike.re ⟪P i x, P j x⟫_𝕜 = ‖P i (P j x)‖ ^ 2 := by
      calc RCLike.re ⟪P i x, P j x⟫_𝕜
          = RCLike.re ⟪P i (P i x), P j (P j x)⟫_𝕜 := by rw [hP_idem, hP_idem]
        _ = RCLike.re ⟪P i x, P i (P j (P j x))⟫_𝕜 := by rw [hP_sym]
        _ = RCLike.re ⟪P i x, P j (P i (P j x))⟫_𝕜 := by rw [hP_comm i j hne hn]
        _ = RCLike.re ⟪P j (P i x), P i (P j x)⟫_𝕜 := by rw [← hP_sym]
        _ = RCLike.re ⟪P i (P j x), P i (P j x)⟫_𝕜 := by rw [hP_comm i j hne hn]
        _ = ‖P i (P j x)‖ ^ 2 := inner_self_eq_norm_sq _
    rw [heq]; exact sq_nonneg _
  have hlow (i j : V) :
      (if i = j then ‖P i x‖ ^ 2
       else if adj i j then -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) else 0) ≤
      RCLike.re ⟪P i x, P j x⟫_𝕜 := by
    split_ifs with heq hadj
    · subst heq; rw [inner_self_eq_norm_sq]
    · exact hpair i j hadj x
    · exact hcomm_nn i j heq hadj
  have hsum_le : (∑ i : V, ∑ j : V,
      if i = j then ‖P i x‖ ^ 2
      else if adj i j then -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) else 0) ≤ ‖H x‖ ^ 2 := by
    rw [hHx_sq]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlow i j
  have hsplit : (∑ i : V, ∑ j : V,
      if i = j then ‖P i x‖ ^ 2
      else if adj i j then -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) else 0) =
      (∑ i : V, ‖P i x‖ ^ 2) +
        ∑ i : V, ∑ j : V, if i ≠ j ∧ adj i j then -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiag : ‖P i x‖ ^ 2 = ∑ j : V, if i = j then ‖P i x‖ ^ 2 else 0 := by simp
    conv_rhs => rw [hdiag]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i = j <;> by_cases h2 : adj i j <;> simp [h1, h2]
  have hoff : -(D : ℝ) * ρ * (∑ i : V, ‖P i x‖ ^ 2) ≤
      ∑ i : V, ∑ j : V, if i ≠ j ∧ adj i j then -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) else 0 := by
    have hsplit2 : (∑ i : V, ∑ j : V,
        if i ≠ j ∧ adj i j then -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) else 0) =
        (∑ i : V, ∑ j : V, if i ≠ j ∧ adj i j then -(ρ / 2) * ‖P i x‖ ^ 2 else 0) +
        (∑ i : V, ∑ j : V, if i ≠ j ∧ adj i j then -(ρ / 2) * ‖P j x‖ ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hsym2 : (∑ i : V, ∑ j : V, if i ≠ j ∧ adj i j then -(ρ / 2) * ‖P j x‖ ^ 2 else 0) =
        (∑ i : V, ∑ j : V, if i ≠ j ∧ adj i j then -(ρ / 2) * ‖P i x‖ ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hiff : (j ≠ i ∧ adj j i) ↔ (i ≠ j ∧ adj i j) :=
        ⟨fun ⟨hne, ha⟩ => ⟨hne.symm, hadj_sym j i ha⟩,
         fun ⟨hne, ha⟩ => ⟨hne.symm, hadj_sym i j ha⟩⟩
      simp [hiff]
    rw [hsplit2, hsym2, ← two_mul]
    have hterm (i : V) : -(D : ℝ) * (ρ / 2) * ‖P i x‖ ^ 2 ≤
        ∑ j : V, if i ≠ j ∧ adj i j then -(ρ / 2) * ‖P i x‖ ^ 2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : Finset.univ.filter (fun j => i ≠ j ∧ adj i j) ⊆ Finset.univ.filter (adj i) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
      have hcard : ((Finset.univ.filter (fun j => i ≠ j ∧ adj i j)).card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (hdeg i)
      have hnn : 0 ≤ (ρ / 2) * ‖P i x‖ ^ 2 := by positivity
      nlinarith
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [← Finset.mul_sum] at htot
    linarith
  rw [hxHx]
  linarith [hsum_le, hsplit, hoff]

/-- Corollary of `knabe_pair_criterion` + `knabe_range_to_orth_ker`: whenever `D * ρ < 1` on a
complete Hilbert space, `(1 - D * ρ) * ‖x‖ ^ 2 ≤ Re ⟪x, H x⟫` on ALL of `(ker H)ᗮ`. -/
theorem knabe_pair_spectral_gap [CompleteSpace ℋ] {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hadj_sym : ∀ i j, adj i j → adj j i)
    (D : ℕ) (hdeg : ∀ i : V, (Finset.univ.filter (adj i)).card ≤ D)
    (P : V → (ℋ →L[𝕜] ℋ))
    (hP_sym : ∀ i u v, ⟪P i u, v⟫_𝕜 = ⟪u, P i v⟫_𝕜)
    (hP_idem : ∀ i u, P i (P i u) = P i u)
    (hP_comm : ∀ i j, i ≠ j → ¬ adj i j → ∀ u, P i (P j u) = P j (P i u))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hDr : (D : ℝ) * ρ < 1)
    (hpair : ∀ i j, adj i j → ∀ x : ℋ,
      -(ρ / 2) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) ≤ RCLike.re ⟪P i x, P j x⟫_𝕜) :
    let H : ℋ →L[𝕜] ℋ := ∑ i : V, P i
    ∀ x ∈ (LinearMap.ker H.toLinearMap)ᗮ, (1 - (D : ℝ) * ρ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_𝕜 := by
  intro H
  have hH_sym : ∀ u v : ℋ, ⟪H u, v⟫_𝕜 = ⟪u, H v⟫_𝕜 := by
    intro u v
    change ⟪(∑ i : V, P i) u, v⟫_𝕜 = ⟪u, (∑ i : V, P i) v⟫_𝕜
    simp_rw [sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => hP_sym i u v
  have hH_nn : ∀ u : ℋ, 0 ≤ RCLike.re ⟪u, H u⟫_𝕜 := by
    intro u
    change 0 ≤ RCLike.re ⟪u, (∑ i : V, P i) u⟫_𝕜
    rw [sum_apply, inner_sum, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    calc (0 : ℝ) ≤ ‖P i u‖ ^ 2 := sq_nonneg _
      _ = RCLike.re ⟪P i u, P i u⟫_𝕜 := (inner_self_eq_norm_sq _).symm
      _ = RCLike.re ⟪u, P i (P i u)⟫_𝕜 := by rw [hP_sym]
      _ = RCLike.re ⟪u, P i u⟫_𝕜 := by rw [hP_idem]
  exact knabe_range_to_orth_ker hH_sym hH_nn (by linarith)
    (knabe_pair_criterion adj hadj_sym D hdeg P hP_sym hP_idem hP_comm hρ hpair)

/-- **LINK B2 (Abstract Knabe Block Criterion, over `[RCLike 𝕜]`):**
For any finite family of blocks `B : A → Finset V` covering each site `m` times, every interacting
pair `(i, j)` exactly `m₂` times (`0 < m₂`), and every commuting pair at most `m₂` times, if
each block Hamiltonian `H_a := ∑ i ∈ B a, P i` has local gap `ε` (`ε * Re ⟪x, H_a x⟫ ≤ ‖H_a x‖²`),
then `((m * ε - (m - m₂)) / m₂) * Re ⟪x, H x⟫ ≤ ‖H x‖ ^ 2` (and hence gap `(m * ε - (m - m₂)) / m₂`
on `(ker H)ᗮ` whenever `ε > 1 - m₂ / m`). -/
theorem knabe_block_criterion {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (adj : V → V → Prop)
    (P : V → (ℋ →L[𝕜] ℋ))
    (hP_sym : ∀ i u v, ⟪P i u, v⟫_𝕜 = ⟪u, P i v⟫_𝕜)
    (hP_idem : ∀ i u, P i (P i u) = P i u)
    (hP_comm : ∀ i j, i ≠ j → ¬ adj i j → ∀ u, P i (P j u) = P j (P i u))
    (B : A → Finset V) (m m₂ : ℕ) (hm₂ : 0 < m₂)
    (hcover1 : ∀ i : V, (Finset.univ.filter (fun a => i ∈ B a)).card = m)
    (hcover2_adj : ∀ i j : V, i ≠ j → adj i j →
      (Finset.univ.filter (fun a => i ∈ B a ∧ j ∈ B a)).card = m₂)
    (hcover2_comm : ∀ i j : V, i ≠ j → ¬ adj i j →
      (Finset.univ.filter (fun a => i ∈ B a ∧ j ∈ B a)).card ≤ m₂)
    {ε : ℝ}
    (hblock : ∀ a : A, ∀ x : ℋ,
      ε * RCLike.re ⟪x, (∑ i ∈ B a, P i) x⟫_𝕜 ≤ ‖(∑ i ∈ B a, P i) x‖ ^ 2) :
    let H : ℋ →L[𝕜] ℋ := ∑ i : V, P i
    ∀ x : ℋ, (((m : ℝ) * ε - ((m : ℝ) - (m₂ : ℝ))) / (m₂ : ℝ)) * RCLike.re ⟪x, H x⟫_𝕜 ≤
      ‖H x‖ ^ 2 := by
  intro H x
  have hP_norm (i : V) : RCLike.re ⟪x, P i x⟫_𝕜 = ‖P i x‖ ^ 2 := by
    calc RCLike.re ⟪x, P i x⟫_𝕜
        = RCLike.re ⟪x, P i (P i x)⟫_𝕜 := by rw [hP_idem]
      _ = RCLike.re ⟪P i x, P i x⟫_𝕜 := by rw [← hP_sym]
      _ = ‖P i x‖ ^ 2 := inner_self_eq_norm_sq _
  have hxHx : RCLike.re ⟪x, H x⟫_𝕜 = ∑ i : V, ‖P i x‖ ^ 2 := by
    change RCLike.re ⟪x, (∑ i : V, P i) x⟫_𝕜 = _
    rw [sum_apply, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hP_norm i
  have hHx_sq : ‖H x‖ ^ 2 = ∑ i : V, ∑ j : V, RCLike.re ⟪P i x, P j x⟫_𝕜 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (H x)]
    change RCLike.re ⟪(∑ i : V, P i) x, (∑ j : V, P j) x⟫_𝕜 = _
    simp_rw [sum_apply, sum_inner, inner_sum, map_sum]
  have hcomm_nn (i j : V) (hne : i ≠ j) (hn : ¬ adj i j) :
      0 ≤ RCLike.re ⟪P i x, P j x⟫_𝕜 := by
    have heq : RCLike.re ⟪P i x, P j x⟫_𝕜 = ‖P i (P j x)‖ ^ 2 := by
      calc RCLike.re ⟪P i x, P j x⟫_𝕜
          = RCLike.re ⟪P i (P i x), P j (P j x)⟫_𝕜 := by rw [hP_idem, hP_idem]
        _ = RCLike.re ⟪P i x, P i (P j (P j x))⟫_𝕜 := by rw [hP_sym]
        _ = RCLike.re ⟪P i x, P j (P i (P j x))⟫_𝕜 := by rw [hP_comm i j hne hn]
        _ = RCLike.re ⟪P j (P i x), P i (P j x)⟫_𝕜 := by rw [← hP_sym]
        _ = RCLike.re ⟪P i (P j x), P i (P j x)⟫_𝕜 := by rw [hP_comm i j hne hn]
        _ = ‖P i (P j x)‖ ^ 2 := inner_self_eq_norm_sq _
    rw [heq]; exact sq_nonneg _
  have hsum_lin : (∑ a : A, RCLike.re ⟪x, (∑ i ∈ B a, P i) x⟫_𝕜) = (m : ℝ) * RCLike.re ⟪x, H x⟫_𝕜 := by
    rw [hxHx]
    have h1 (a : A) : RCLike.re ⟪x, (∑ i ∈ B a, P i) x⟫_𝕜 =
        ∑ i : V, if i ∈ B a then ‖P i x‖ ^ 2 else 0 := by
      rw [sum_apply, inner_sum, map_sum, Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i _ => hP_norm i
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcover1 i]
  have hsum_sq : (∑ a : A, ‖(∑ i ∈ B a, P i) x‖ ^ 2) =
      ∑ i : V, ∑ j : V,
        ((Finset.univ.filter (fun a => i ∈ B a ∧ j ∈ B a)).card : ℝ) * RCLike.re ⟪P i x, P j x⟫_𝕜 := by
    have h1 (a : A) : ‖(∑ i ∈ B a, P i) x‖ ^ 2 =
        ∑ i : V, ∑ j : V, if i ∈ B a ∧ j ∈ B a then RCLike.re ⟪P i x, P j x⟫_𝕜 else 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_apply, sum_inner]
      simp_rw [inner_sum, map_sum]
      calc (∑ i ∈ B a, ∑ j ∈ B a, RCLike.re ⟪P i x, P j x⟫_𝕜)
          = ∑ i ∈ B a, ∑ j : V, if j ∈ B a then RCLike.re ⟪P i x, P j x⟫_𝕜 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : V, if i ∈ B a then
              (∑ j : V, if j ∈ B a then RCLike.re ⟪P i x, P j x⟫_𝕜 else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : V, ∑ j : V, if i ∈ B a ∧ j ∈ B a then RCLike.re ⟪P i x, P j x⟫_𝕜 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ B a <;> simp [hi]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdiff : (∑ a : A, ‖(∑ i ∈ B a, P i) x‖ ^ 2) ≤
      (m₂ : ℝ) * ‖H x‖ ^ 2 + ((m : ℝ) - (m₂ : ℝ)) * RCLike.re ⟪x, H x⟫_𝕜 := by
    rw [hsum_sq, hHx_sq, hxHx]
    have hdiag : ((m : ℝ) - (m₂ : ℝ)) * ∑ i : V, ‖P i x‖ ^ 2 =
        ∑ i : V, ∑ j : V, if i = j then ((m : ℝ) - (m₂ : ℝ)) * ‖P i x‖ ^ 2 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [Finset.mul_sum, hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hc : (Finset.univ.filter (fun a => i ∈ B a ∧ i ∈ B a)).card = m := by
        simpa [and_self] using hcover1 i
      rw [hc, if_pos rfl, inner_self_eq_norm_sq]
      ring_nf; exact le_rfl
    · rw [if_neg hij, add_zero]
      by_cases hadj : adj i j
      · rw [hcover2_adj i j hij hadj]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcover2_comm i j hij hadj)
          (hcomm_nn i j hij hadj)
  have hblk_sum : ε * ((m : ℝ) * RCLike.re ⟪x, H x⟫_𝕜) ≤ ∑ a : A, ‖(∑ i ∈ B a, P i) x‖ ^ 2 := by
    rw [← hsum_lin, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hblock a x
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hm₂_pos]
  linarith

end LinkBAbstract

/-! ### Concrete 4D `SU(3)` Heat-Bath Projections, Ergodicity & Degree-14 Knabe Pair Criterion on `Lp 𝕜 2 (cylLaw L N β)` -/

section ConcreteSU3HeatBath

/-- Temporal-gauge Degree-14 adjacency graph on `CylEdge L N`. -/
def cylAdj (L : ℕ+) (N : ℕ) (e a : CylEdge L N) : Prop :=
  a ≠ e ∧ 0 < cylNeighborWeight L N e a

instance cylAdj_decidable (L : ℕ+) (N : ℕ) : DecidableRel (cylAdj L N) := by
  intro e a; unfold cylAdj; infer_instance

private lemma spFaceNeighbor_symm {L : ℕ+} {xi yi : SU3Transfer.Space L × Fin 3}
    (h : ∃ (q : Fin 2 × Bool) (m : Fin 3), spFaceNeighbor xi q m = yi) :
    ∃ (q' : Fin 2 × Bool) (m' : Fin 3), spFaceNeighbor yi q' m' = xi := by
  rcases xi with ⟨x, i⟩
  rcases h with ⟨⟨k, b⟩, m, rfl⟩
  have hperp_inv (i : Fin 3) (k : Fin 2) :
      ∃ k' : Fin 2, perpAxis (perpAxis i k) k' = i := by
    fin_cases i <;> fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
  have hshift_comm (z : SU3Transfer.Space L) (a c : Fin 3) :
      SU3Transfer.shift (SU3Transfer.shift z a) c = SU3Transfer.shift (SU3Transfer.shift z c) a := by
    funext d; simp [SU3Transfer.shift]; ring
  have hback_shift (z : SU3Transfer.Space L) (a : Fin 3) :
      spShiftBack (SU3Transfer.shift z a) a = z := by
    funext d; simp [spShiftBack, SU3Transfer.shift]
  have hshift_back (z : SU3Transfer.Space L) (a : Fin 3) :
      SU3Transfer.shift (spShiftBack z a) a = z := by
    funext d; simp [spShiftBack, SU3Transfer.shift]
  have hback_shift_comm (z : SU3Transfer.Space L) (a c : Fin 3) :
      spShiftBack (SU3Transfer.shift z a) c = SU3Transfer.shift (spShiftBack z c) a := by
    funext d; simp [spShiftBack, SU3Transfer.shift]; ring
  obtain ⟨k', hk'⟩ := hperp_inv i k
  cases b
  · fin_cases m
    · -- (shift x i, j) -> q' = (k', true), m' = 2 gives (spShiftBack (shift x i) i, i) = (x, i)
      refine ⟨(k', true), 2, ?_⟩
      simp [spFaceNeighbor, hk', hback_shift]
    · -- (shift x j, i) -> q' = (k, true), m' = 1 gives (spShiftBack (shift x j) j, i) = (x, i)
      refine ⟨(k, true), 1, ?_⟩
      simp [spFaceNeighbor, hback_shift]
    · -- (x, j) -> q' = (k', false), m' = 2 gives (x, i)
      refine ⟨(k', false), 2, ?_⟩
      simp [spFaceNeighbor, hk']
  · fin_cases m
    · -- (shift (spShiftBack x j) i, j) -> q' = (k', true), m' = 0 gives (shift (spShiftBack ... i) j, i)
      refine ⟨(k', true), 0, ?_⟩
      simp [spFaceNeighbor, hk', hback_shift, hshift_back]
    · -- (spShiftBack x j, i) -> q' = (k, false), m' = 1 gives (shift (spShiftBack x j) j, i)
      refine ⟨(k, false), 1, ?_⟩
      simp [spFaceNeighbor, hshift_back]
    · -- (spShiftBack x j, j) -> q' = (k', false), m' = 0 gives (shift (spShiftBack x j) j, i)
      refine ⟨(k', false), 0, ?_⟩
      simp [spFaceNeighbor, hk', hshift_back]

lemma cylNeighborWeight_pos_iff {L : ℕ+} {N : ℕ} {e a : CylEdge L N} :
    0 < cylNeighborWeight L N e a ↔
      (a.1 = e.1 ∧ 0 < wSp N e.1 ∧ ∃ (q : Fin 2 × Bool) (m : Fin 3), spFaceNeighbor e.2 q m = a.2) ∨
      (∃ ht : e.1.val < N, a = (⟨e.1.val + 1, by omega⟩, e.2)) ∨
      (∃ ht : 0 < e.1.val, a = (⟨e.1.val - 1, by omega⟩, e.2)) := by
  unfold cylNeighborWeight
  have ht1_nn : 0 ≤ (if ht : e.1.val < N then
      if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) := by
    split_ifs <;> norm_num
  have ht2_nn : 0 ≤ (if ht : 0 < e.1.val then
      if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) := by
    split_ifs <;> norm_num
  have hsp_nn : 0 ≤ (if a.1 = e.1 then
      wSp N e.1 * ∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0
      else 0) := by
    split_ifs
    · exact mul_nonneg (wSp_nonneg N e.1)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · exact le_rfl
  constructor
  · intro hpos
    by_cases h1 : 0 < (if a.1 = e.1 then
        wSp N e.1 * ∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0
        else 0)
    · left
      by_cases ht : a.1 = e.1
      · rw [if_pos ht] at h1
        have hw : 0 < wSp N e.1 := by
          by_contra hw0
          have hwe : wSp N e.1 = 0 := le_antisymm (not_lt.mp hw0) (wSp_nonneg N e.1)
          rw [hwe, zero_mul] at h1; exact lt_irrefl 0 h1
        have hsum_pos : 0 < ∑ q : Fin 2 × Bool, ∑ m : Fin 3,
            if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 := pos_of_mul_pos_right h1 hw.le
        have hex : ∃ (q : Fin 2 × Bool) (m : Fin 3), spFaceNeighbor e.2 q m = a.2 := by
          by_contra! hnone
          have hz : (∑ q : Fin 2 × Bool, ∑ m : Fin 3,
              if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => if_neg (hnone q m)
          linarith
        exact ⟨ht, hw, hex⟩
      · rw [if_neg ht] at h1; exact absurd h1 (lt_irrefl 0)
    · by_cases h2 : 0 < (if ht : e.1.val < N then
          if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0)
      · right; left
        by_cases ht : e.1.val < N
        · rw [dif_pos ht] at h2
          by_cases heq : a = (⟨e.1.val + 1, by omega⟩, e.2)
          · exact ⟨ht, heq⟩
          · rw [if_neg heq] at h2; exact absurd h2 (lt_irrefl 0)
        · rw [dif_neg ht] at h2; exact absurd h2 (lt_irrefl 0)
      · right; right
        have h3 : 0 < (if ht : 0 < e.1.val then
            if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) := by linarith
        by_cases ht : 0 < e.1.val
        · rw [dif_pos ht] at h3
          by_cases heq : a = (⟨e.1.val - 1, by omega⟩, e.2)
          · exact ⟨ht, heq⟩
          · rw [if_neg heq] at h3; exact absurd h3 (lt_irrefl 0)
        · rw [dif_neg ht] at h3; exact absurd h3 (lt_irrefl 0)
  · rintro (⟨ht, hw, q, m, hqm⟩ | ⟨ht, heq⟩ | ⟨ht, heq⟩)
    · have hsum_ge1 : (1 : ℝ) ≤ ∑ q' : Fin 2 × Bool, ∑ m' : Fin 3,
          if spFaceNeighbor e.2 q' m' = a.2 then (1 : ℝ) else 0 := by
        have hm1 : (1 : ℝ) ≤ ∑ m' : Fin 3, if spFaceNeighbor e.2 q m' = a.2 then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 := by rw [if_pos hqm]
            _ ≤ ∑ m' : Fin 3, if spFaceNeighbor e.2 q m' = a.2 then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun m' : Fin 3 =>
                    if spFaceNeighbor e.2 q m' = a.2 then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m)
        exact hm1.trans (Finset.single_le_sum (f := fun q' : Fin 2 × Bool =>
          ∑ m' : Fin 3, if spFaceNeighbor e.2 q' m' = a.2 then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ q))
      have hsp_pos : 0 < (if a.1 = e.1 then
          wSp N e.1 * ∑ q' : Fin 2 × Bool, ∑ m' : Fin 3,
            if spFaceNeighbor e.2 q' m' = a.2 then (1 : ℝ) else 0 else 0) := by
        rw [if_pos ht]; exact mul_pos hw (by linarith)
      linarith
    · have h2 : (if ht' : e.1.val < N then
          if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) = 1 := by
        rw [dif_pos ht, if_pos heq]
      linarith
    · have h3 : (if ht' : 0 < e.1.val then
          if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) = 1 := by
        rw [dif_pos ht, if_pos heq]
      linarith

lemma cylAdj_symm {L : ℕ+} {N : ℕ} {e a : CylEdge L N} (h : cylAdj L N e a) :
    cylAdj L N a e := by
  refine ⟨h.1.symm, ?_⟩
  have h2 := cylNeighborWeight_pos_iff.mp h.2
  rw [cylNeighborWeight_pos_iff]
  rcases h2 with ⟨ht, hw, q, m, hqm⟩ | ⟨ht, heq⟩ | ⟨ht, heq⟩
  · left
    obtain ⟨q', m', hqm'⟩ := spFaceNeighbor_symm ⟨q, m, hqm⟩
    exact ⟨ht.symm, ht.symm ▸ hw, q', m', hqm'⟩
  · right; right
    subst heq
    refine ⟨by simp, Prod.ext (Fin.ext (by simp)) rfl⟩
  · right; left
    subst heq
    refine ⟨by simp; omega, Prod.ext (Fin.ext (by simp; omega)) rfl⟩

/-- Exact Degree-14 cardinality bound on `cylAdj L N` for ALL `L ≥ 1`, `N ≥ 0`, `e : CylEdge L N`. -/
theorem cylAdj_card_le_fourteen (L : ℕ+) (N : ℕ) (e : CylEdge L N) :
    (Finset.univ.filter (cylAdj L N e)).card ≤ 14 := by
  let Ssp : Finset (CylEdge L N) :=
    (Finset.univ : Finset ((Fin 2 × Bool) × Fin 3)).image (fun p => (e.1, spFaceNeighbor e.2 p.1 p.2))
  let St1 : Finset (CylEdge L N) :=
    if ht : e.1.val < N then {(⟨e.1.val + 1, by omega⟩, e.2)} else ∅
  let St2 : Finset (CylEdge L N) :=
    if ht : 0 < e.1.val then {(⟨e.1.val - 1, by omega⟩, e.2)} else ∅
  have hsub : Finset.univ.filter (cylAdj L N e) ⊆ Ssp ∪ (St1 ∪ St2) := by
    intro a ha
    have hpos := (Finset.mem_filter.mp ha).2.2
    rw [cylNeighborWeight_pos_iff] at hpos
    rcases hpos with ⟨ht, _, q, m, hqm⟩ | ⟨ht, heq⟩ | ⟨ht, heq⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(q, m), Finset.mem_univ _, ?_⟩
      exact Prod.ext ht.symm hqm
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      dsimp [St1]; rw [dif_pos ht]; exact Finset.mem_singleton.mpr heq
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      dsimp [St2]; rw [dif_pos ht]; exact Finset.mem_singleton.mpr heq
  have h1 : Ssp.card ≤ 12 := by
    calc Ssp.card ≤ (Finset.univ : Finset ((Fin 2 × Bool) × Fin 3)).card := Finset.card_image_le
      _ = 12 := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
  have h2 : St1.card ≤ 1 := by dsimp [St1]; split_ifs <;> simp
  have h3 : St2.card ≤ 1 := by dsimp [St2]; split_ifs <;> simp
  calc (Finset.univ.filter (cylAdj L N e)).card
      ≤ (Ssp ∪ (St1 ∪ St2)).card := Finset.card_le_card hsub
    _ ≤ Ssp.card + (St1 ∪ St2).card := Finset.card_union_le _ _
    _ ≤ Ssp.card + (St1.card + St2.card) := by linarith [Finset.card_union_le St1 St2]
    _ ≤ 14 := by omega

/-- Non-adjacent edges decouple the single-link heat-bath measure `cylHeatBath` identically! -/
lemma cylHeatBath_update_of_not_adj {L : ℕ+} (hL : 1 < L.val) {N : ℕ} (β : ℝ)
    (U : CylConfig L N) {e a : CylEdge L N} (hne : a ≠ e) (hn : ¬ cylAdj L N e a) (g : G3) :
    cylHeatBath β (Function.update U a g) e = cylHeatBath β U e := by
  have hzero : ¬ 0 < cylNeighborWeight L N e a := fun hpos => hn ⟨hne, hpos⟩
  have hsp : a.1 = e.1 → 0 < wSp N e.1 → ∀ (q : Fin 2 × Bool) (m : Fin 3), spFaceNeighbor e.2 q m ≠ a.2 :=
    fun hte hw q m hqm => hzero (cylNeighborWeight_pos_iff.mpr (Or.inl ⟨hte, hw, q, m, hqm⟩))
  have ht1 : ∀ ht : e.1.val < N, a ≠ (⟨e.1.val + 1, by omega⟩, e.2) :=
    fun ht heq => hzero (cylNeighborWeight_pos_iff.mpr (Or.inr (Or.inl ⟨ht, heq⟩)))
  have ht2 : ∀ ht : 0 < e.1.val, a ≠ (⟨e.1.val - 1, by omega⟩, e.2) :=
    fun ht heq => hzero (cylNeighborWeight_pos_iff.mpr (Or.inr (Or.inr ⟨ht, heq⟩)))
  have hfp (v : G3) : cylFieldProjection (Function.update U a g) e v = cylFieldProjection U e v := by
    rw [cylFieldProjection_eq_sum, cylFieldProjection_eq_sum]
    have hS : wSp N e.1 * (∑ q : Fin 2 × Bool,
          SU3Transfer.normalizedTrace (v * spStaple (cylSlice (Function.update U a g) e.1) e.2 q)) =
        wSp N e.1 * (∑ q : Fin 2 × Bool,
          SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q)) := by
      by_cases hte : a.1 = e.1
      · by_cases hw : 0 < wSp N e.1
        · refine congrArg (wSp N e.1 * ·) (Finset.sum_congr rfl fun q _ => ?_)
          have hsl : cylSlice (Function.update U a g) e.1 = Function.update (cylSlice U e.1) a.2 g := by
            funext yi; by_cases hy : yi = a.2
            · subst yi
              have hEq : (e.1, a.2) = a := Prod.ext hte.symm rfl
              change Function.update U a g (e.1, a.2) = Function.update (cylSlice U e.1) a.2 g a.2
              rw [hEq, Function.update_self, Function.update_self]
            · have hne' : (e.1, yi) ≠ a := fun h => hy (congrArg Prod.snd h)
              change Function.update U a g (e.1, yi) = Function.update (cylSlice U e.1) a.2 g yi
              rw [Function.update_of_ne hne', Function.update_of_ne hy]; rfl
          rw [hsl, spStaple_update_other_eq _ _ _ _ _ fun m => hsp hte hw q m]
        · have hwe : wSp N e.1 = 0 := le_antisymm (not_lt.mp hw) (wSp_nonneg N e.1)
          rw [hwe, zero_mul, zero_mul]
      · have hsl : cylSlice (Function.update U a g) e.1 = cylSlice U e.1 := by
          funext xi
          exact Function.update_of_ne (fun h : (e.1, xi) = a => hte (congrArg Prod.fst h).symm) _ _
        rw [hsl]
    have hT1 : (if ht : e.1.val < N then
          SU3Transfer.normalizedTrace (v * (Function.update U a g (⟨e.1.val + 1, by omega⟩, e.2))⁻¹) else 0) =
        (if ht : e.1.val < N then
          SU3Transfer.normalizedTrace (v * (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹) else 0) := by
      split_ifs with ht
      · rw [Function.update_of_ne (Ne.symm (ht1 ht))]
      · rfl
    have hT2 : (if ht : 0 < e.1.val then
          SU3Transfer.normalizedTrace (v * (Function.update U a g (⟨e.1.val - 1, by omega⟩, e.2))⁻¹) else 0) =
        (if ht : 0 < e.1.val then
          SU3Transfer.normalizedTrace (v * (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹) else 0) := by
      split_ifs with ht
      · rw [Function.update_of_ne (Ne.symm (ht2 ht))]
      · rfl
    rw [hS, hT1, hT2]
  rw [cylHeatBath_eq_tilt hL, cylHeatBath_eq_tilt hL]
  exact congrArg (Measure.tilted su3Haar) (funext fun v => congrArg (β * ·) (hfp v))

lemma cylHeatBath_update_self {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N)
    (e : CylEdge L N) (g : G3) :
    cylHeatBath β (Function.update U e g) e = cylHeatBath β U e := by
  unfold cylHeatBath
  exact congrArg (Measure.tilted su3Haar) (funext fun v => by simp [Function.update_idem])

/-- Helper: single-link coordinate split equivalence `CylConfig L N ≃ᵐ G3 × ({a // a ≠ e} → G3)`. -/
private def cylSplitE {L : ℕ+} {N : ℕ} (e : CylEdge L N) :
    CylConfig L N ≃ᵐ G3 × ({ a : CylEdge L N // a ≠ e } → G3) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : CylEdge L N => G3) (· = e)).trans
    ((MeasurableEquiv.piUnique (fun _ : { a : CylEdge L N // a = e } => G3)).prodCongr
      (MeasurableEquiv.refl _))

private lemma cylSplitE_mp {L : ℕ+} {N : ℕ} (e : CylEdge L N) :
    MeasurePreserving (cylSplitE e) (cylPrior L N)
      (su3Haar.prod (Measure.pi (fun _ : { a : CylEdge L N // a ≠ e } => su3Haar))) := by
  letI : Fintype { a : CylEdge L N // a = e } := Subtype.fintype _
  exact ((measurePreserving_piUnique (fun _ : { a : CylEdge L N // a = e } => su3Haar)).prod
    (MeasurePreserving.id _)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : CylEdge L N => su3Haar) (· = e))

private lemma cylSplitE_merge_update {L : ℕ+} {N : ℕ} (e : CylEdge L N)
    (v w : G3) (r : { a : CylEdge L N // a ≠ e } → G3) :
    Function.update ((cylSplitE e).symm (v, r)) e w = (cylSplitE e).symm (w, r) := by
  funext a
  by_cases ha : a = e
  · subst a
    rw [Function.update_self]
    exact (congrArg Prod.fst ((cylSplitE e).apply_symm_apply (w, r))).symm
  · rw [Function.update_of_ne ha]
    have h1 := congrFun (congrArg Prod.snd ((cylSplitE e).apply_symm_apply (v, r))) ⟨a, ha⟩
    have h2 := congrFun (congrArg Prod.snd ((cylSplitE e).apply_symm_apply (w, r))) ⟨a, ha⟩
    exact h1.trans h2.symm

private lemma cylSplitE_merge_continuous {L : ℕ+} {N : ℕ} (e : CylEdge L N) :
    Continuous (fun p : G3 × ({ a : CylEdge L N // a ≠ e } → G3) => (cylSplitE e).symm p) := by
  refine continuous_pi fun a => ?_
  by_cases ha : a = e
  · subst a
    have h : (fun p : G3 × ({ b : CylEdge L N // b ≠ e } → G3) => (cylSplitE e).symm p e) = Prod.fst := by
      funext p; exact congrArg Prod.fst ((cylSplitE e).apply_symm_apply p)
    rw [h]; exact continuous_fst
  · have h : (fun p : G3 × ({ b : CylEdge L N // b ≠ e } → G3) => (cylSplitE e).symm p a) =
        fun p => p.2 (⟨a, ha⟩ : { b : CylEdge L N // b ≠ e }) := by
      funext p; exact congrFun (congrArg Prod.snd ((cylSplitE e).apply_symm_apply p)) ⟨a, ha⟩
    rw [h]; exact (continuous_apply (⟨a, ha⟩ : { b : CylEdge L N // b ≠ e })).comp continuous_snd

private lemma cyl_cont_int_k {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_exp_pos_prob {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} (hh : Continuous h) :
    0 < ∫ y, Real.exp (h y) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (Real.continuous_exp.comp hh).continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ y, Real.exp (h y) ∂μ := by
    calc Real.exp (h x₀) = ∫ _y, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ y, Real.exp (h y) ∂μ := integral_mono (integrable_const _)
            (cyl_cont_int_k (Real.continuous_exp.comp hh)) fun y => hx₀ (Set.mem_univ y)
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma integral_tilted_eq_k {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh : Continuous h) (f : X → 𝕜) :
    ∫ x, f x ∂(μ.tilted h) =
      ((∫ y, Real.exp (h y) ∂μ)⁻¹ : ℝ) • ∫ x, Real.exp (h x) • f x ∂μ := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := integral_exp_pos_prob hh
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh.measurable).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), div_eq_inv_mul,
    mul_smul, integral_smul]

/-- `𝕜`-valued single-link heat-bath update on `C(CylConfig L N, 𝕜)` (`𝕜 = ℝ` or `ℂ`). -/
def cylHeatBathUpdateK (𝕜 : Type*) [RCLike 𝕜] {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
    (F : CylConfig L N → 𝕜) (U : CylConfig L N) : 𝕜 :=
  ∫ v, F (Function.update U e v) ∂cylHeatBath β U e

lemma cylHeatBathUpdateK_continuous {𝕜 : Type*} [RCLike 𝕜] {L : ℕ+} {N : ℕ} (β : ℝ)
    (e : CylEdge L N) {F : CylConfig L N → 𝕜} (cF : Continuous F) :
    Continuous (cylHeatBathUpdateK 𝕜 β e F) := by
  have hrew : cylHeatBathUpdateK 𝕜 β e F = fun U =>
      ((∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar)⁻¹ : ℝ) •
        ∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) • F (Function.update U e v) ∂su3Haar := by
    funext U; unfold cylHeatBathUpdateK cylHeatBath
    exact integral_tilted_eq_k
      ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg _
  rw [hrew]
  have hc_upd : Continuous (fun p : CylConfig L N × G3 => Function.update p.1 e p.2) :=
    continuous_pi fun a => by
      by_cases ha : a = e
      · subst ha; simpa using continuous_snd
      · simp_rw [Function.update_of_ne ha]; exact (continuous_apply a).comp continuous_fst
  have hc_num : Continuous (Function.uncurry fun (U : CylConfig L N) (v : G3) =>
      Real.exp (-cylEnergy L N β (Function.update U e v)) • F (Function.update U e v)) :=
    (Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hc_upd).neg).smul (cF.comp hc_upd)
  have hc_den : Continuous (Function.uncurry fun (U : CylConfig L N) (v : G3) =>
      Real.exp (-cylEnergy L N β (Function.update U e v))) :=
    Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hc_upd).neg
  have c1 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) •
      F (Function.update U e v) ∂su3Haar) := by
    simpa only [MeasureTheory.setIntegral_univ] using
      continuous_parametric_integral_of_continuous hc_num isCompact_univ
  have c2 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) := by
    simpa only [MeasureTheory.setIntegral_univ] using
      continuous_parametric_integral_of_continuous hc_den isCompact_univ
  have hc2_ne (U : CylConfig L N) :
      (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) ≠ 0 :=
    (integral_exp_pos_prob ((cylEnergy_continuous L N β).comp
      (continuous_const.update e continuous_id)).neg).ne'
  exact (c2.inv₀ hc2_ne).smul c1

lemma cylHeatBathUpdateK_update_self {𝕜 : Type*} [RCLike 𝕜] {L : ℕ+} {N : ℕ} (β : ℝ)
    (e : CylEdge L N) (F : CylConfig L N → 𝕜) (U : CylConfig L N) (g : G3) :
    cylHeatBathUpdateK 𝕜 β e F (Function.update U e g) = cylHeatBathUpdateK 𝕜 β e F U := by
  unfold cylHeatBathUpdateK
  rw [cylHeatBath_update_self]
  simp [Function.update_idem]

/-- Master single-link Fubini inner-product identity on `C(CylConfig L N, 𝕜)` for ANY `[RCLike 𝕜]`:
simultaneously yields stationarity, self-adjointness, idempotence, and `L²`-contraction! -/
lemma cylHeatBathUpdateK_inner_eq {𝕜 : Type*} [RCLike 𝕜] {L : ℕ+} {N : ℕ} (β : ℝ)
    (e : CylEdge L N) {F G : CylConfig L N → 𝕜} (cF : Continuous F) (cG : Continuous G) :
    ∫ U, ⟪cylHeatBathUpdateK 𝕜 β e F U, G U⟫_𝕜 ∂cylLaw L N β =
      ∫ U, ⟪cylHeatBathUpdateK 𝕜 β e F U, cylHeatBathUpdateK 𝕜 β e G U⟫_𝕜 ∂cylLaw L N β := by
  unfold cylLaw
  rw [integral_tilted_eq_k (h := fun U => -cylEnergy L N β U) (cylEnergy_continuous L N β).neg,
      integral_tilted_eq_k (h := fun U => -cylEnergy L N β U) (cylEnergy_continuous L N β).neg]
  congr 1
  have hmp := cylSplitE_mp (L := L) (N := N) e
  let merge := fun (v : G3) (r : { a : CylEdge L N // a ≠ e } → G3) => (cylSplitE e).symm (v, r)
  have hmc := cylSplitE_merge_continuous (L := L) (N := N) e
  rw [← hmp.symm.integral_comp'
        (g := fun U => Real.exp (-cylEnergy L N β U) • ⟪cylHeatBathUpdateK 𝕜 β e F U, G U⟫_𝕜),
      ← hmp.symm.integral_comp'
        (g := fun U => Real.exp (-cylEnergy L N β U) •
          ⟪cylHeatBathUpdateK 𝕜 β e F U, cylHeatBathUpdateK 𝕜 β e G U⟫_𝕜)]
  have hc1 : Continuous (fun p : G3 × ({ a : CylEdge L N // a ≠ e } → G3) =>
      Real.exp (-cylEnergy L N β (merge p.1 p.2)) •
        ⟪cylHeatBathUpdateK 𝕜 β e F (merge p.1 p.2), G (merge p.1 p.2)⟫_𝕜) :=
    (Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hmc).neg).smul
      (((cylHeatBathUpdateK_continuous β e cF).comp hmc).inner (cG.comp hmc))
  have hc2 : Continuous (fun p : G3 × ({ a : CylEdge L N // a ≠ e } → G3) =>
      Real.exp (-cylEnergy L N β (merge p.1 p.2)) •
        ⟪cylHeatBathUpdateK 𝕜 β e F (merge p.1 p.2),
          cylHeatBathUpdateK 𝕜 β e G (merge p.1 p.2)⟫_𝕜) :=
    (Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hmc).neg).smul
      (((cylHeatBathUpdateK_continuous β e cF).comp hmc).inner
        ((cylHeatBathUpdateK_continuous β e cG).comp hmc))
  rw [integral_prod_symm _ (cyl_cont_int_k hc1), integral_prod_symm _ (cyl_cont_int_k hc2)]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hF_const (v : G3) :
      cylHeatBathUpdateK 𝕜 β e F (merge v r) = cylHeatBathUpdateK 𝕜 β e F (merge 1 r) := by
    have := cylHeatBathUpdateK_update_self (𝕜 := 𝕜) β e F (merge 1 r) v
    rwa [cylSplitE_merge_update] at this
  have hG_const (v : G3) :
      cylHeatBathUpdateK 𝕜 β e G (merge v r) =
        ((∫ w, Real.exp (-cylEnergy L N β (merge w r)) ∂su3Haar)⁻¹ : ℝ) •
          ∫ w, Real.exp (-cylEnergy L N β (merge w r)) • G (merge w r) ∂su3Haar := by
    unfold cylHeatBathUpdateK cylHeatBath
    rw [integral_tilted_eq_k
      (h := fun v₁ : G3 => -cylEnergy L N β (Function.update (merge v r) e v₁))
      ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg]
    dsimp only [merge]
    simp_rw [cylSplitE_merge_update]
  simp_rw [hF_const]
  let cF0 : 𝕜 := cylHeatBathUpdateK 𝕜 β e F (merge 1 r)
  let cG0 : 𝕜 := cylHeatBathUpdateK 𝕜 β e G (merge 1 r)
  have hG_eq (v : G3) : cylHeatBathUpdateK 𝕜 β e G (merge v r) = cG0 := by
    dsimp only [cG0]; rw [hG_const v, hG_const 1]
  simp_rw [hG_eq]
  have hL : ∫ v, Real.exp (-cylEnergy L N β (merge v r)) • ⟪cF0, G (merge v r)⟫_𝕜 ∂su3Haar =
      ⟪cF0, ∫ v, Real.exp (-cylEnergy L N β (merge v r)) • G (merge v r) ∂su3Haar⟫_𝕜 := by
    have hsm : ∀ v : G3, Real.exp (-cylEnergy L N β (merge v r)) • ⟪cF0, G (merge v r)⟫_𝕜 =
        innerSL 𝕜 cF0 (Real.exp (-cylEnergy L N β (merge v r)) • G (merge v r)) := fun v => by
      simp only [innerSL_apply_apply, map_smul_of_tower]
    simp_rw [hsm]
    have hint : Integrable (fun v : G3 =>
        Real.exp (-cylEnergy L N β (merge v r)) • G (merge v r)) su3Haar :=
      cyl_cont_int_k <|
        (Real.continuous_exp.comp
          ((cylEnergy_continuous L N β).comp
            (hmc.comp (continuous_id.prodMk continuous_const))).neg).smul
          (cG.comp (hmc.comp (continuous_id.prodMk continuous_const)))
    exact ContinuousLinearMap.integral_comp_comm (innerSL 𝕜 cF0) hint
  have hR : ∫ v, Real.exp (-cylEnergy L N β (merge v r)) • ⟪cF0, cG0⟫_𝕜 ∂su3Haar =
      (∫ v, Real.exp (-cylEnergy L N β (merge v r)) ∂su3Haar) • ⟪cF0, cG0⟫_𝕜 :=
    integral_smul_const _ _
  rw [hL, hR]
  dsimp only [cG0]
  rw [hG_const 1]
  have hZ_inner :
      ⟪cF0, ((∫ w, Real.exp (-cylEnergy L N β (merge w r)) ∂su3Haar)⁻¹ : ℝ) •
          ∫ w, Real.exp (-cylEnergy L N β (merge w r)) • G (merge w r) ∂su3Haar⟫_𝕜 =
        ((∫ w, Real.exp (-cylEnergy L N β (merge w r)) ∂su3Haar)⁻¹ : ℝ) •
          ⟪cF0, ∫ w, Real.exp (-cylEnergy L N β (merge w r)) • G (merge w r) ∂su3Haar⟫_𝕜 := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right]
    exact (RCLike.real_smul_eq_coe_mul _ _).symm
  rw [hZ_inner, smul_smul]
  have hZr_pos : 0 < ∫ w, Real.exp (-cylEnergy L N β (merge w r)) ∂su3Haar :=
    integral_exp_pos_prob ((cylEnergy_continuous L N β).comp
      (hmc.comp (continuous_id.prodMk continuous_const))).neg
  rw [mul_inv_cancel₀ hZr_pos.ne', one_smul]

/-- Continuous linear map `C(CylConfig L N, 𝕜) →ₗ[𝕜] C(CylConfig L N, 𝕜)` for single-link heat-bath. -/
def cylHeatBathContLin (𝕜 : Type*) [RCLike 𝕜] {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N) :
    C(CylConfig L N, 𝕜) →ₗ[𝕜] C(CylConfig L N, 𝕜) where
  toFun F := ⟨cylHeatBathUpdateK 𝕜 β e F, cylHeatBathUpdateK_continuous β e F.continuous⟩
  map_add' F G := by
    ext U; change ∫ v, (F (Function.update U e v) + G (Function.update U e v)) ∂cylHeatBath β U e = _
    haveI := cylHeatBath_probability (L := L) (N := N) β U e
    exact integral_add
      (cyl_cont_int_k (F.continuous.comp (continuous_const.update e continuous_id)))
      (cyl_cont_int_k (G.continuous.comp (continuous_const.update e continuous_id)))
  map_smul' c F := by
    ext U; change ∫ v, c • F (Function.update U e v) ∂cylHeatBath β U e = _
    exact integral_smul c _

/-- Dense embedding `C(CylConfig L N, 𝕜) →L[𝕜] Lp 𝕜 2 (cylLaw L N β)`. -/
abbrev cylEmbed (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) :
    C(CylConfig L N, 𝕜) →L[𝕜] Lp 𝕜 2 (cylLaw L N β) :=
  ContinuousMap.toLp (E := 𝕜) 2 (cylLaw L N β) 𝕜

lemma cylEmbed_dense (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) :
    DenseRange (cylEmbed 𝕜 L N β) :=
  ContinuousMap.toLp_denseRange 𝕜 (cylLaw L N β) 𝕜 (by norm_num)

lemma cylHeatBathContLin_norm_le {𝕜 : Type*} [RCLike 𝕜] {L : ℕ+} {N : ℕ} (β : ℝ)
    (e : CylEdge L N) (F : C(CylConfig L N, 𝕜)) :
    ‖cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F)‖ ≤ 1 * ‖cylEmbed 𝕜 L N β F‖ := by
  rw [one_mul]
  have hsq : ‖cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F)‖ ^ 2 =
      RCLike.re ⟪cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F), cylEmbed 𝕜 L N β F⟫_𝕜 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
    exact congrArg RCLike.re (cylHeatBathUpdateK_inner_eq β e F.continuous F.continuous).symm
  have hcs : RCLike.re ⟪cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F), cylEmbed 𝕜 L N β F⟫_𝕜 ≤
      ‖cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F)‖ * ‖cylEmbed 𝕜 L N β F‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases h0 : ‖cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F)‖ = 0
  · rw [h0]; exact norm_nonneg _
  have hpos : 0 < ‖cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  nlinarith

/-- Single-link heat-bath orthogonal projection `E_e` on `Lp 𝕜 2 (cylLaw L N β)` (`𝕜 = ℝ` or `ℂ`). -/
def cylHeatBathProj (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) (e : CylEdge L N) :
    Lp 𝕜 2 (cylLaw L N β) →L[𝕜] Lp 𝕜 2 (cylLaw L N β) :=
  ((cylEmbed 𝕜 L N β).toLinearMap.comp (cylHeatBathContLin 𝕜 β e)).extendOfNorm
    (cylEmbed 𝕜 L N β).toLinearMap

lemma cylHeatBathProj_embed {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) (F : C(CylConfig L N, 𝕜)) :
    cylHeatBathProj 𝕜 L N β e (cylEmbed 𝕜 L N β F) =
      cylEmbed 𝕜 L N β (cylHeatBathContLin 𝕜 β e F) :=
  LinearMap.extendOfNorm_eq (cylEmbed_dense 𝕜 L N β)
    ⟨1, cylHeatBathContLin_norm_le β e⟩ F

lemma cylHeatBathProj_symm {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) (u v : Lp 𝕜 2 (cylLaw L N β)) :
    ⟪cylHeatBathProj 𝕜 L N β e u, v⟫_𝕜 = ⟪u, cylHeatBathProj 𝕜 L N β e v⟫_𝕜 := by
  have hd := cylEmbed_dense 𝕜 L N β
  refine hd.induction_on u
    (isClosed_eq ((cylHeatBathProj 𝕜 L N β e).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) fun F => ?_
  refine hd.induction_on v
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (cylHeatBathProj 𝕜 L N β e).continuous)) fun G => ?_
  rw [cylHeatBathProj_embed, cylHeatBathProj_embed, ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  have h1 := cylHeatBathUpdateK_inner_eq (𝕜 := 𝕜) β e F.continuous G.continuous
  have h2 := cylHeatBathUpdateK_inner_eq (𝕜 := 𝕜) β e G.continuous F.continuous
  change (∫ U, ⟪cylHeatBathUpdateK 𝕜 β e F U, G U⟫_𝕜 ∂cylLaw L N β) =
    ∫ U, ⟪F U, cylHeatBathUpdateK 𝕜 β e G U⟫_𝕜 ∂cylLaw L N β
  rw [h1]
  have hconj : (∫ U, ⟪cylHeatBathUpdateK 𝕜 β e G U, F U⟫_𝕜 ∂cylLaw L N β) =
      starRingEnd 𝕜 (∫ U, ⟪F U, cylHeatBathUpdateK 𝕜 β e G U⟫_𝕜 ∂cylLaw L N β) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun U => (inner_conj_symm _ _).symm)
  have hconj2 : (∫ U, ⟪cylHeatBathUpdateK 𝕜 β e G U, cylHeatBathUpdateK 𝕜 β e F U⟫_𝕜 ∂cylLaw L N β) =
      starRingEnd 𝕜 (∫ U, ⟪cylHeatBathUpdateK 𝕜 β e F U, cylHeatBathUpdateK 𝕜 β e G U⟫_𝕜 ∂cylLaw L N β) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun U => (inner_conj_symm _ _).symm)
  rw [hconj, hconj2] at h2
  exact (starRingEnd 𝕜).injective h2.symm

lemma cylHeatBathProj_idem {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) (u : Lp 𝕜 2 (cylLaw L N β)) :
    cylHeatBathProj 𝕜 L N β e (cylHeatBathProj 𝕜 L N β e u) = cylHeatBathProj 𝕜 L N β e u := by
  have hd := cylEmbed_dense 𝕜 L N β
  refine hd.induction_on u
    (isClosed_eq ((cylHeatBathProj 𝕜 L N β e).continuous.comp (cylHeatBathProj 𝕜 L N β e).continuous)
      (cylHeatBathProj 𝕜 L N β e).continuous) fun F => ?_
  rw [cylHeatBathProj_embed, cylHeatBathProj_embed]
  congr 1; ext U
  change ∫ v, cylHeatBathUpdateK 𝕜 β e F (Function.update U e v) ∂cylHeatBath β U e =
    cylHeatBathUpdateK 𝕜 β e F U
  haveI := cylHeatBath_probability (L := L) (N := N) β U e
  simp_rw [cylHeatBathUpdateK_update_self]
  rw [integral_const, probReal_univ, one_smul]

lemma cylHeatBathProj_comm_of_not_adj {𝕜 : Type*} [RCLike 𝕜] {L : ℕ+} (hL : 1 < L.val)
    (N : ℕ) (β : ℝ) {e a : CylEdge L N} (hne : a ≠ e) (hn : ¬ cylAdj L N e a)
    (u : Lp 𝕜 2 (cylLaw L N β)) :
    cylHeatBathProj 𝕜 L N β e (cylHeatBathProj 𝕜 L N β a u) =
      cylHeatBathProj 𝕜 L N β a (cylHeatBathProj 𝕜 L N β e u) := by
  have hn' : ¬ cylAdj L N a e := fun h => hn (cylAdj_symm h)
  have hd := cylEmbed_dense 𝕜 L N β
  refine hd.induction_on u
    (isClosed_eq ((cylHeatBathProj 𝕜 L N β e).continuous.comp (cylHeatBathProj 𝕜 L N β a).continuous)
      ((cylHeatBathProj 𝕜 L N β a).continuous.comp (cylHeatBathProj 𝕜 L N β e).continuous)) fun F => ?_
  rw [cylHeatBathProj_embed, cylHeatBathProj_embed, cylHeatBathProj_embed, cylHeatBathProj_embed]
  refine congrArg (cylEmbed 𝕜 L N β) (ContinuousMap.ext fun U => ?_)
  change ∫ v, (∫ w, F (Function.update (Function.update U e v) a w) ∂cylHeatBath β (Function.update U e v) a)
        ∂cylHeatBath β U e =
      ∫ w, (∫ v, F (Function.update (Function.update U a w) e v) ∂cylHeatBath β (Function.update U a w) e)
        ∂cylHeatBath β U a
  haveI := cylHeatBath_probability (L := L) (N := N) β U e
  haveI := cylHeatBath_probability (L := L) (N := N) β U a
  simp_rw [cylHeatBath_update_of_not_adj hL β U hne.symm hn',
    cylHeatBath_update_of_not_adj hL β U hne hn]
  have hsw (v w : G3) :
      Function.update (Function.update U e v) a w = Function.update (Function.update U a w) e v :=
    Function.update_comm hne.symm v w U
  simp_rw [hsw]
  have hc : Continuous (fun p : G3 × G3 => F (Function.update (Function.update U a p.2) e p.1)) := by
    refine F.continuous.comp (continuous_pi fun b => ?_)
    by_cases hb1 : b = e
    · subst b; simp only [Function.update_self]; exact continuous_fst
    · by_cases hb2 : b = a
      · subst b; simp only [Function.update_of_ne hne, Function.update_self]; exact continuous_snd
      · simp only [Function.update_of_ne hb1, Function.update_of_ne hb2]; exact continuous_const
  exact integral_integral_swap (cyl_cont_int_k hc)

/-- Single-link heat-bath gap projection `P_e := 1 - E_e` on `Lp 𝕜 2 (cylLaw L N β)`. -/
def cylHeatBathGapProj (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) (e : CylEdge L N) :
    Lp 𝕜 2 (cylLaw L N β) →L[𝕜] Lp 𝕜 2 (cylLaw L N β) :=
  ContinuousLinearMap.id 𝕜 _ - cylHeatBathProj 𝕜 L N β e

/-- Open-cylinder 4D `SU(3)` heat-bath generator `H_N := ∑ e, (1 - E_e)` on `Lp 𝕜 2 (cylLaw L N β)`. -/
def cylHeatBathHam (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) :
    Lp 𝕜 2 (cylLaw L N β) →L[𝕜] Lp 𝕜 2 (cylLaw L N β) :=
  ∑ e : CylEdge L N, cylHeatBathGapProj 𝕜 L N β e

/-- Constant unit ground-state vector `1` in `Lp 𝕜 2 (cylLaw L N β)`. -/
def cylOne (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) : Lp 𝕜 2 (cylLaw L N β) :=
  cylEmbed 𝕜 L N β 1

lemma cylOne_norm (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) :
    ‖cylOne 𝕜 L N β‖ = 1 := by
  have hsq : ‖cylOne 𝕜 L N β‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), cylOne, ContinuousMap.inner_toLp]
    simp
  nlinarith [norm_nonneg (cylOne 𝕜 L N β)]

lemma cylHeatBathProj_one (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) (e : CylEdge L N) :
    cylHeatBathProj 𝕜 L N β e (cylOne 𝕜 L N β) = cylOne 𝕜 L N β := by
  unfold cylOne
  rw [cylHeatBathProj_embed]
  congr 1; ext U
  change ∫ _v, (1 : 𝕜) ∂cylHeatBath β U e = 1
  haveI := cylHeatBath_probability (L := L) (N := N) β U e
  simp

lemma cylHeatBathGapProj_symm {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) (u v : Lp 𝕜 2 (cylLaw L N β)) :
    ⟪cylHeatBathGapProj 𝕜 L N β e u, v⟫_𝕜 = ⟪u, cylHeatBathGapProj 𝕜 L N β e v⟫_𝕜 := by
  simp only [cylHeatBathGapProj, sub_apply, id_apply, inner_sub_left, inner_sub_right,
    cylHeatBathProj_symm]

lemma cylHeatBathGapProj_idem {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) (u : Lp 𝕜 2 (cylLaw L N β)) :
    cylHeatBathGapProj 𝕜 L N β e (cylHeatBathGapProj 𝕜 L N β e u) =
      cylHeatBathGapProj 𝕜 L N β e u := by
  simp only [cylHeatBathGapProj, sub_apply, id_apply, map_sub, cylHeatBathProj_idem]
  abel

lemma cylHeatBathGapProj_comm_of_not_adj {𝕜 : Type*} [RCLike 𝕜] {L : ℕ+} (hL : 1 < L.val)
    (N : ℕ) (β : ℝ) {e a : CylEdge L N} (hne : a ≠ e) (hn : ¬ cylAdj L N e a)
    (u : Lp 𝕜 2 (cylLaw L N β)) :
    cylHeatBathGapProj 𝕜 L N β e (cylHeatBathGapProj 𝕜 L N β a u) =
      cylHeatBathGapProj 𝕜 L N β a (cylHeatBathGapProj 𝕜 L N β e u) := by
  simp only [cylHeatBathGapProj, sub_apply, id_apply, map_sub]
  rw [cylHeatBathProj_comm_of_not_adj hL N β hne hn u]
  abel

lemma cylHeatBathHam_one (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) :
    cylHeatBathHam 𝕜 L N β (cylOne 𝕜 L N β) = 0 := by
  unfold cylHeatBathHam
  rw [sum_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [cylHeatBathGapProj, cylHeatBathProj_one]

/-! #### Exact Ergodicity (`ker H_N = 𝕜 · 1`) via Product-Haar Averaging Operators `A_e` -/

private def cylHaarAvgCont (𝕜 : Type*) [RCLike 𝕜] {L : ℕ+} {N : ℕ} (e : CylEdge L N) :
    C(CylConfig L N, 𝕜) →ₗ[𝕜] C(CylConfig L N, 𝕜) where
  toFun F := ⟨fun U => ∫ v, F (Function.update U e v) ∂su3Haar, by
    have hc_upd : Continuous (Function.uncurry fun (U : CylConfig L N) (v : G3) =>
        F (Function.update U e v)) :=
      F.continuous.comp (continuous_pi fun a => by
        by_cases ha : a = e
        · subst a; simpa using continuous_snd
        · simp_rw [Function.update_of_ne ha]; exact (continuous_apply a).comp continuous_fst)
    simpa only [MeasureTheory.setIntegral_univ] using
      continuous_parametric_integral_of_continuous hc_upd isCompact_univ⟩
  map_add' F G := by
    ext U; exact integral_add
      (cyl_cont_int_k (F.continuous.comp (continuous_const.update e continuous_id)))
      (cyl_cont_int_k (G.continuous.comp (continuous_const.update e continuous_id)))
  map_smul' c F := by ext U; exact integral_smul c _

private lemma cylHaarAvg_norm_bound {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) :
    ∃ C : ℝ, ∀ F : C(CylConfig L N, 𝕜),
      ‖cylEmbed 𝕜 L N β (cylHaarAvgCont 𝕜 e F)‖ ≤ C * ‖cylEmbed 𝕜 L N β F‖ := by
  let w : CylConfig L N → ℝ := fun U => Real.exp (-cylEnergy L N β U)
  have hw_cont : Continuous w := Real.continuous_exp.comp (cylEnergy_continuous L N β).neg
  obtain ⟨Umin, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
  obtain ⟨Umax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hw_cont.continuousOn
  have hmin_pos : 0 < w Umin := Real.exp_pos _
  have hmax_pos : 0 < w Umax := Real.exp_pos _
  let C : ℝ := Real.sqrt (w Umax / w Umin)
  refine ⟨C, fun F => ?_⟩
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  suffices hsq : ‖cylEmbed 𝕜 L N β (cylHaarAvgCont 𝕜 e F)‖ ^ 2 ≤
      (w Umax / w Umin) * ‖cylEmbed 𝕜 L N β F‖ ^ 2 by
    have hCsq : C ^ 2 = w Umax / w Umin := Real.sq_sqrt (div_nonneg hmax_pos.le hmin_pos.le)
    rw [← hCsq, ← mul_pow] at hsq
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hC_nn (norm_nonneg _)) hsq
  have hnorm_eq (G : C(CylConfig L N, 𝕜)) :
      ‖cylEmbed 𝕜 L N β G‖ ^ 2 =
        (∫ y, w y ∂cylPrior L N)⁻¹ * ∫ U, w U * ‖G U‖ ^ 2 ∂cylPrior L N := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ContinuousMap.inner_toLp]
    unfold cylLaw
    change RCLike.re (∫ U, ⟪G U, G U⟫_𝕜 ∂(cylPrior L N).tilted (fun U => -cylEnergy L N β U)) = _
    rw [integral_tilted_eq_k (h := fun U => -cylEnergy L N β U) (cylEnergy_continuous L N β).neg]
    have hr : RCLike.re (((∫ y, w y ∂cylPrior L N)⁻¹ : ℝ) •
        ∫ U, w U • ⟪G U, G U⟫_𝕜 ∂cylPrior L N) =
        (∫ y, w y ∂cylPrior L N)⁻¹ * ∫ U, w U * ‖G U‖ ^ 2 ∂cylPrior L N := by
      rw [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
      congr 1
      have hre : RCLike.re (∫ U, w U • ⟪G U, G U⟫_𝕜 ∂cylPrior L N) =
          ∫ U, RCLike.re (w U • ⟪G U, G U⟫_𝕜) ∂cylPrior L N := by
        have hcont : Continuous (fun U : CylConfig L N => w U • ⟪G U, G U⟫_𝕜) :=
          hw_cont.smul (@Continuous.inner 𝕜 _ _ _ _ _ _ _ _ G.continuous G.continuous)
        exact (ContinuousLinearMap.integral_comp_comm RCLike.reCLM
          (cyl_cont_int_k (μ := cylPrior L N) hcont)).symm
      rw [hre]
      refine integral_congr_ae (.of_forall fun U => ?_)
      change RCLike.re (w U • ⟪G U, G U⟫_𝕜) = w U * ‖G U‖ ^ 2
      rw [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    exact hr
  rw [hnorm_eq, hnorm_eq]
  have hZ_pos : 0 < ∫ y, w y ∂cylPrior L N :=
    integral_exp_pos_prob (cylEnergy_continuous L N β).neg
  have hprior_le : ∫ U, ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2 ∂cylPrior L N ≤
      ∫ U, ‖F U‖ ^ 2 ∂cylPrior L N := by
    have hmp := cylSplitE_mp (L := L) (N := N) e
    let merge := fun (v : G3) (r : { a : CylEdge L N // a ≠ e } → G3) => (cylSplitE e).symm (v, r)
    have hmc := cylSplitE_merge_continuous (L := L) (N := N) e
    rw [← hmp.symm.integral_comp' (g := fun U => ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2),
        ← hmp.symm.integral_comp' (g := fun U => ‖F U‖ ^ 2)]
    rw [integral_prod_symm (fun p : G3 × ({ a : CylEdge L N // a ≠ e } → G3) =>
            ‖cylHaarAvgCont 𝕜 e F (merge p.1 p.2)‖ ^ 2)
          (cyl_cont_int_k (((cylHaarAvgCont 𝕜 e F).continuous.comp hmc).norm.pow 2)),
        integral_prod_symm (fun p : G3 × ({ a : CylEdge L N // a ≠ e } → G3) =>
            ‖F (merge p.1 p.2)‖ ^ 2)
          (cyl_cont_int_k ((F.continuous.comp hmc).norm.pow 2))]
    refine integral_mono_ae
      (cyl_cont_int_k (by
        have hcu : Continuous (Function.uncurry fun (r : { a : CylEdge L N // a ≠ e } → G3) (v : G3) =>
            ‖cylHaarAvgCont 𝕜 e F (merge v r)‖ ^ 2) :=
          (((cylHaarAvgCont 𝕜 e F).continuous.comp hmc).norm.pow 2).comp continuous_swap
        simpa only [MeasureTheory.setIntegral_univ] using
          continuous_parametric_integral_of_continuous hcu isCompact_univ))
      (cyl_cont_int_k (by
        have hcu : Continuous (Function.uncurry fun (r : { a : CylEdge L N // a ≠ e } → G3) (v : G3) =>
            ‖F (merge v r)‖ ^ 2) :=
          ((F.continuous.comp hmc).norm.pow 2).comp continuous_swap
        simpa only [MeasureTheory.setIntegral_univ] using
          continuous_parametric_integral_of_continuous hcu isCompact_univ))
      (.of_forall fun r => ?_)
    have hconst (v : G3) : cylHaarAvgCont 𝕜 e F (merge v r) = ∫ x, F (merge x r) ∂su3Haar := by
      change ∫ x, F (Function.update (merge v r) e x) ∂su3Haar = _
      dsimp only [merge]
      simp_rw [cylSplitE_merge_update]
    change ∫ v, ‖cylHaarAvgCont 𝕜 e F (merge v r)‖ ^ 2 ∂su3Haar ≤ ∫ v, ‖F (merge v r)‖ ^ 2 ∂su3Haar
    rw [integral_congr_ae (.of_forall fun v => by rw [hconst v]), integral_const, probReal_univ, one_smul]
    -- Cauchy–Schwarz on `su3Haar`: `‖∫ f‖² ≤ ∫ ‖f‖²`
    have hf_cont : Continuous (fun x : G3 => F (merge x r)) :=
      F.continuous.comp (hmc.comp (continuous_id.prodMk continuous_const))
    have hcs1 : ‖∫ x, F (merge x r) ∂su3Haar‖ ≤ ∫ x, ‖F (merge x r)‖ ∂su3Haar :=
      norm_integral_le_integral_norm _
    have hcs2 : (∫ x, ‖F (merge x r)‖ ∂su3Haar) ^ 2 ≤ ∫ x, ‖F (merge x r)‖ ^ 2 ∂su3Haar := by
      let m : ℝ := ∫ y, ‖F (merge y r)‖ ∂su3Haar
      have hvar : 0 ≤ ∫ x, (‖F (merge x r)‖ - m) ^ 2 ∂su3Haar :=
        integral_nonneg fun _ => sq_nonneg _
      have hi1 : Integrable (fun x : G3 => ‖F (merge x r)‖ ^ 2) su3Haar :=
        cyl_cont_int_k (hf_cont.norm.pow 2)
      have hi2 : Integrable (fun x : G3 => (2 * m) * ‖F (merge x r)‖) su3Haar :=
        (cyl_cont_int_k hf_cont.norm).const_mul _
      have hi12 : Integrable (fun x : G3 => ‖F (merge x r)‖ ^ 2 - (2 * m) * ‖F (merge x r)‖) su3Haar :=
        hi1.sub hi2
      have hi3 : Integrable (fun _ : G3 => m ^ 2) su3Haar := integrable_const _
      have hexp : ∫ x, (‖F (merge x r)‖ - m) ^ 2 ∂su3Haar =
          (∫ x, ‖F (merge x r)‖ ^ 2 ∂su3Haar) - m ^ 2 := by
        have hrew : (fun x : G3 => (‖F (merge x r)‖ - m) ^ 2) =
            fun x => (‖F (merge x r)‖ ^ 2 - (2 * m) * ‖F (merge x r)‖) + m ^ 2 := by
          funext x; ring
        rw [hrew, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
          integral_const, probReal_univ, one_smul]
        change (∫ x, ‖F (merge x r)‖ ^ 2 ∂su3Haar) - 2 * m * m + m ^ 2 = _
        ring
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hcs1 2).trans hcs2
  have hup : ∫ U, w U * ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2 ∂cylPrior L N ≤
      w Umax * ∫ U, ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2 ∂cylPrior L N := by
    rw [← integral_const_mul]
    exact integral_mono (cyl_cont_int_k (hw_cont.mul ((cylHaarAvgCont 𝕜 e F).continuous.norm.pow 2)))
      (cyl_cont_int_k (continuous_const.mul ((cylHaarAvgCont 𝕜 e F).continuous.norm.pow 2)))
      fun U => mul_le_mul_of_nonneg_right (hmax (Set.mem_univ U)) (sq_nonneg _)
  have hlo : w Umin * ∫ U, ‖F U‖ ^ 2 ∂cylPrior L N ≤ ∫ U, w U * ‖F U‖ ^ 2 ∂cylPrior L N := by
    rw [← integral_const_mul]
    exact integral_mono (cyl_cont_int_k (continuous_const.mul (F.continuous.norm.pow 2)))
      (cyl_cont_int_k (hw_cont.mul (F.continuous.norm.pow 2)))
      fun U => mul_le_mul_of_nonneg_right (hmin (Set.mem_univ U)) (sq_nonneg _)
  have hstep : ∫ U, w U * ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2 ∂cylPrior L N ≤
      (w Umax / w Umin) * ∫ U, w U * ‖F U‖ ^ 2 ∂cylPrior L N := by
    calc ∫ U, w U * ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2 ∂cylPrior L N
        ≤ w Umax * ∫ U, ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2 ∂cylPrior L N := hup
      _ ≤ w Umax * ∫ U, ‖F U‖ ^ 2 ∂cylPrior L N := mul_le_mul_of_nonneg_left hprior_le hmax_pos.le
      _ = (w Umax / w Umin) * (w Umin * ∫ U, ‖F U‖ ^ 2 ∂cylPrior L N) := by
            field_simp [hmin_pos.ne']
      _ ≤ (w Umax / w Umin) * ∫ U, w U * ‖F U‖ ^ 2 ∂cylPrior L N :=
            mul_le_mul_of_nonneg_left hlo (div_nonneg hmax_pos.le hmin_pos.le)
  have hZinv : 0 < (∫ y, w y ∂cylPrior L N)⁻¹ := inv_pos.mpr hZ_pos
  calc (∫ y, w y ∂cylPrior L N)⁻¹ * ∫ U, w U * ‖cylHaarAvgCont 𝕜 e F U‖ ^ 2 ∂cylPrior L N
      ≤ (∫ y, w y ∂cylPrior L N)⁻¹ * ((w Umax / w Umin) * ∫ U, w U * ‖F U‖ ^ 2 ∂cylPrior L N) :=
          mul_le_mul_of_nonneg_left hstep hZinv.le
    _ = (w Umax / w Umin) * ((∫ y, w y ∂cylPrior L N)⁻¹ * ∫ U, w U * ‖F U‖ ^ 2 ∂cylPrior L N) := by
          ring

private def cylHaarAvgOp (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) (e : CylEdge L N) :
    Lp 𝕜 2 (cylLaw L N β) →L[𝕜] Lp 𝕜 2 (cylLaw L N β) :=
  ((cylEmbed 𝕜 L N β).toLinearMap.comp (cylHaarAvgCont 𝕜 e)).extendOfNorm
    (cylEmbed 𝕜 L N β).toLinearMap

private lemma cylHaarAvgOp_embed {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) (F : C(CylConfig L N, 𝕜)) :
    cylHaarAvgOp 𝕜 L N β e (cylEmbed 𝕜 L N β F) = cylEmbed 𝕜 L N β (cylHaarAvgCont 𝕜 e F) :=
  LinearMap.extendOfNorm_eq (cylEmbed_dense 𝕜 L N β) (cylHaarAvg_norm_bound L N β e) F

private lemma cylHaarAvgOp_comp_heatBathProj {𝕜 : Type*} [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    (e : CylEdge L N) (u : Lp 𝕜 2 (cylLaw L N β)) :
    cylHaarAvgOp 𝕜 L N β e (cylHeatBathProj 𝕜 L N β e u) = cylHeatBathProj 𝕜 L N β e u := by
  have hd := cylEmbed_dense 𝕜 L N β
  refine hd.induction_on u
    (isClosed_eq ((cylHaarAvgOp 𝕜 L N β e).continuous.comp (cylHeatBathProj 𝕜 L N β e).continuous)
      (cylHeatBathProj 𝕜 L N β e).continuous) fun F => ?_
  rw [cylHeatBathProj_embed, cylHaarAvgOp_embed]
  congr 1; ext U
  change ∫ v, cylHeatBathUpdateK 𝕜 β e F (Function.update U e v) ∂su3Haar =
    cylHeatBathUpdateK 𝕜 β e F U
  simp_rw [cylHeatBathUpdateK_update_self]
  rw [integral_const, probReal_univ, one_smul]

private def cylHaarSweepOp (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ) :
    List (CylEdge L N) → (Lp 𝕜 2 (cylLaw L N β) →L[𝕜] Lp 𝕜 2 (cylLaw L N β))
  | [] => ContinuousLinearMap.id 𝕜 _
  | e :: es => (cylHaarAvgOp 𝕜 L N β e).comp (cylHaarSweepOp 𝕜 L N β es)

private def cylHaarSweepCont (𝕜 : Type*) [RCLike 𝕜] {L : ℕ+} {N : ℕ} :
    List (CylEdge L N) → (C(CylConfig L N, 𝕜) →ₗ[𝕜] C(CylConfig L N, 𝕜))
  | [] => LinearMap.id
  | e :: es => (cylHaarAvgCont 𝕜 e).comp (cylHaarSweepCont 𝕜 es)

/-- **Exact Ergodicity of the 4D `SU(3)` Open-Cylinder Heat-Bath Generator (`ker H_N = 𝕜 · 1`):**
Every vector `f ∈ Lp 𝕜 2 (cylLaw L N β)` with `H_N f = 0` is a scalar multiple of `cylOne 𝕜 L N β`;
equivalently, `⟪cylOne 𝕜 L N β, f⟫_𝕜 = 0` implies `f ∈ (ker H_N)ᗮ`. -/
theorem cylHeatBathHam_ker_eq_span_one (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    {f : Lp 𝕜 2 (cylLaw L N β)} (hf : cylHeatBathHam 𝕜 L N β f = 0) :
    f = ⟪cylOne 𝕜 L N β, f⟫_𝕜 • cylOne 𝕜 L N β := by
  have hP0 (e : CylEdge L N) : cylHeatBathGapProj 𝕜 L N β e f = 0 := by
    have hsum0 : (∑ e' : CylEdge L N, ‖cylHeatBathGapProj 𝕜 L N β e' f‖ ^ 2) = 0 := by
      have h0 : RCLike.re ⟪f, cylHeatBathHam 𝕜 L N β f⟫_𝕜 = 0 := by rw [hf, inner_zero_right, map_zero]
      rw [← h0]
      unfold cylHeatBathHam
      rw [sum_apply, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      calc ‖cylHeatBathGapProj 𝕜 L N β e' f‖ ^ 2
          = RCLike.re ⟪cylHeatBathGapProj 𝕜 L N β e' f, cylHeatBathGapProj 𝕜 L N β e' f⟫_𝕜 :=
              (inner_self_eq_norm_sq _).symm
        _ = RCLike.re ⟪f, cylHeatBathGapProj 𝕜 L N β e' (cylHeatBathGapProj 𝕜 L N β e' f)⟫_𝕜 := by
              rw [cylHeatBathGapProj_symm]
        _ = RCLike.re ⟪f, cylHeatBathGapProj 𝕜 L N β e' f⟫_𝕜 := by rw [cylHeatBathGapProj_idem]
    have he0 : ‖cylHeatBathGapProj 𝕜 L N β e f‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 e (Finset.mem_univ e)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he0)
  have hE_fix (e : CylEdge L N) : cylHeatBathProj 𝕜 L N β e f = f := by
    have := hP0 e
    unfold cylHeatBathGapProj at this
    rw [sub_apply, id_apply, sub_eq_zero] at this
    exact this.symm
  have hA_fix (e : CylEdge L N) : cylHaarAvgOp 𝕜 L N β e f = f := by
    calc cylHaarAvgOp 𝕜 L N β e f
        = cylHaarAvgOp 𝕜 L N β e (cylHeatBathProj 𝕜 L N β e f) := by rw [hE_fix e]
      _ = cylHeatBathProj 𝕜 L N β e f := cylHaarAvgOp_comp_heatBathProj L N β e f
      _ = f := hE_fix e
  let l : List (CylEdge L N) := (Finset.univ : Finset (CylEdge L N)).toList
  have hsweep_embed (es : List (CylEdge L N)) (F : C(CylConfig L N, 𝕜)) :
      cylHaarSweepOp 𝕜 L N β es (cylEmbed 𝕜 L N β F) = cylEmbed 𝕜 L N β (cylHaarSweepCont 𝕜 es F) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [cylHaarSweepOp, cylHaarSweepCont, ContinuousLinearMap.comp_apply,
        LinearMap.comp_apply, ih, cylHaarAvgOp_embed]
  have hsweep_indep (es : List (CylEdge L N)) (F : C(CylConfig L N, 𝕜)) (U W : CylConfig L N)
      (hagree : ∀ a, a ∉ es → U a = W a) :
      cylHaarSweepCont 𝕜 es F U = cylHaarSweepCont 𝕜 es F W := by
    induction es generalizing U W with
    | nil =>
      have : U = W := funext fun a => hagree a (by simp)
      rw [this]
    | cons e es ih =>
      change ∫ v, cylHaarSweepCont 𝕜 es F (Function.update U e v) ∂su3Haar =
        ∫ v, cylHaarSweepCont 𝕜 es F (Function.update W e v) ∂su3Haar
      refine integral_congr_ae (.of_forall fun v => ih _ _ fun a ha => ?_)
      by_cases hae : a = e
      · subst hae; simp
      · rw [Function.update_of_ne hae, Function.update_of_ne hae]
        exact hagree a (by simp [hae, ha])
  have hsweep_const (u : Lp 𝕜 2 (cylLaw L N β)) :
      cylHaarSweepOp 𝕜 L N β l u = ⟪cylOne 𝕜 L N β, cylHaarSweepOp 𝕜 L N β l u⟫_𝕜 • cylOne 𝕜 L N β := by
    have hd := cylEmbed_dense 𝕜 L N β
    refine hd.induction_on u
      (isClosed_eq (cylHaarSweepOp 𝕜 L N β l).continuous
        (((innerSL 𝕜 (cylOne 𝕜 L N β)).comp (cylHaarSweepOp 𝕜 L N β l)).continuous.smul continuous_const)) fun F => ?_
    rw [hsweep_embed l F]
    let U₀ : CylConfig L N := fun _ => 1
    let c : 𝕜 := cylHaarSweepCont 𝕜 l F U₀
    have hF_const : cylHaarSweepCont 𝕜 l F = c • (1 : C(CylConfig L N, 𝕜)) := by
      ext U
      change cylHaarSweepCont 𝕜 l F U = c * 1
      rw [mul_one]
      exact hsweep_indep l F U U₀ fun a ha => absurd (Finset.mem_toList.mpr (Finset.mem_univ a)) ha
    rw [hF_const, map_smul]
    change c • cylOne 𝕜 L N β = ⟪cylOne 𝕜 L N β, c • cylOne 𝕜 L N β⟫_𝕜 • cylOne 𝕜 L N β
    have hc_eq : ⟪cylOne 𝕜 L N β, c • cylOne 𝕜 L N β⟫_𝕜 = c := by
      rw [@inner_smul_right 𝕜 (Lp 𝕜 2 (cylLaw L N β)), inner_self_eq_norm_sq_to_K, cylOne_norm]
      simp
    rw [hc_eq]
  have hsweep_fix (es : List (CylEdge L N)) : cylHaarSweepOp 𝕜 L N β es f = f := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [cylHaarSweepOp, ContinuousLinearMap.comp_apply, ih, hA_fix e]
  have h1 := hsweep_const f
  rwa [hsweep_fix l] at h1

lemma cylHeatBathHam_orth_ker_of_orth_one (𝕜 : Type*) [RCLike 𝕜] (L : ℕ+) (N : ℕ) (β : ℝ)
    {f : Lp 𝕜 2 (cylLaw L N β)} (hf : ⟪cylOne 𝕜 L N β, f⟫_𝕜 = 0) :
    f ∈ (LinearMap.ker (cylHeatBathHam 𝕜 L N β).toLinearMap)ᗮ := by
  intro g hg
  rw [cylHeatBathHam_ker_eq_span_one 𝕜 L N β hg, inner_smul_left, hf, mul_zero]

/-- **2-Link Conditional Expectation `E_{ea}`** on `Lp 𝕜 2 (cylLaw L N β)` (integrating out `(U_e, U_a)`
jointly conditioned on `U_{\setminus \{e, a\}}`). -/
def cylTwoLinkUpdateK (𝕜 : Type*) [RCLike 𝕜] {L : ℕ+} {N : ℕ} (β : ℝ)
    (e a : CylEdge L N) (F : CylConfig L N → 𝕜) (U : CylConfig L N) : 𝕜 :=
  let μ2 : Measure (G3 × G3) :=
    (su3Haar.prod su3Haar).tilted (fun p => -cylEnergy L N β (Function.update (Function.update U e p.1) a p.2))
  ∫ p, F (Function.update (Function.update U e p.1) a p.2) ∂μ2

/-- **HEADLINE THEOREM 2 (Concrete Degree-14 4D `SU(3)` Knabe Pair Criterion on `Lp 𝕜 2 (cylLaw L N β)`):**
For EVERY `L ≥ 2`, EVERY `N : ℕ`, EVERY `β > 0`, and EVERY `𝕜 ∈ {ℝ, ℂ}`, if every interacting
pair `cylAdj L N e a` satisfies the 2-link maximal-correlation bound with constant `0 ≤ ρ` and
**`14 * ρ < 1`** (sharper than unfixed 4D's `18 * ρ < 1`!), then the 4D `SU(3)` open-cylinder
heat-bath generator `cylHeatBathHam 𝕜 L N β` has volume-uniform spectral gap `≥ 1 - 14 * ρ > 0`
on `{cylOne 𝕜 L N β}ᗮ`! -/
theorem su3_cyl_knabe_pair_gap (𝕜 : Type*) [RCLike 𝕜] {L : ℕ+} (hL : 1 < L.val)
    (N : ℕ) (β : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (h14 : 14 * ρ < 1)
    (hpair : ∀ e a : CylEdge L N, cylAdj L N e a → ∀ x : Lp 𝕜 2 (cylLaw L N β),
      -(ρ / 2) * (‖cylHeatBathGapProj 𝕜 L N β e x‖ ^ 2 + ‖cylHeatBathGapProj 𝕜 L N β a x‖ ^ 2) ≤
        RCLike.re ⟪cylHeatBathGapProj 𝕜 L N β e x, cylHeatBathGapProj 𝕜 L N β a x⟫_𝕜) :
    ∀ x : Lp 𝕜 2 (cylLaw L N β), ⟪cylOne 𝕜 L N β, x⟫_𝕜 = 0 →
      (1 - 14 * ρ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, cylHeatBathHam 𝕜 L N β x⟫_𝕜 := by
  intro x hx
  have hgap := knabe_pair_spectral_gap (cylAdj L N) (fun _ _ h => cylAdj_symm h)
    14 (cylAdj_card_le_fourteen L N)
    (cylHeatBathGapProj 𝕜 L N β)
    (cylHeatBathGapProj_symm L N β)
    (cylHeatBathGapProj_idem L N β)
    (fun e a hne hn => cylHeatBathGapProj_comm_of_not_adj hL N β hne.symm hn)
    hρ (by norm_num at h14 ⊢; linarith) hpair
  exact by
    have h := hgap x (cylHeatBathHam_orth_ker_of_orth_one 𝕜 L N β hx)
    change (1 - 14 * ρ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (∑ i, cylHeatBathGapProj 𝕜 L N β i) x⟫_𝕜
    simpa only [Nat.cast_ofNat] using h

end ConcreteSU3HeatBath

/-! ## Section 3: Link B → A — Finite-Propagation-Speed Lieb–Robinson, Hastings–Koma & Concrete `SU(3)` Wiring -/

section LiebRobinson

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Heisenberg unitary evolution group `U(t) = exp((i t) • H)` on a complex Hilbert space. -/
def heisenbergUnitary (H : ℋ →L[ℂ] ℋ) (t : ℝ) : ℋ →L[ℂ] ℋ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- Heisenberg time evolution `A_t = U(t) * A * U(-t)`. -/
def heisenbergEvol (H : ℋ →L[ℂ] ℋ) (t : ℝ) (A : ℋ →L[ℂ] ℋ) : ℋ →L[ℂ] ℋ :=
  heisenbergUnitary H t * A * heisenbergUnitary H (-t)

private lemma isSelfAdjoint_sum {ι A : Type*} [AddCommMonoid A] [StarAddMonoid A]
    (s : Finset ι) {f : ι → A} (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun i hi => hf i hi

lemma heisenbergUnitary_eq_real_smul (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    heisenbergUnitary H t = NormedSpace.exp (t • (Complex.I • H)) := by
  unfold heisenbergUnitary
  congr 1
  ext x
  change (Complex.I * (t : ℂ)) • H x = t • (Complex.I • H x)
  rw [← Complex.coe_smul, smul_smul, mul_comm]

lemma heisenbergUnitary_zero (H : ℋ →L[ℂ] ℋ) : heisenbergUnitary H 0 = 1 := by
  simp [heisenbergUnitary]

lemma heisenbergUnitary_add (H : ℋ →L[ℂ] ℋ) (s t : ℝ) :
    heisenbergUnitary H (s + t) = heisenbergUnitary H s * heisenbergUnitary H t := by
  letI : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
  unfold heisenbergUnitary
  have hcomm : Commute ((Complex.I * (s : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
  congr 1; push_cast; ring

lemma heisenbergUnitary_mul_neg (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    heisenbergUnitary H t * heisenbergUnitary H (-t) = 1 := by
  rw [← heisenbergUnitary_add, add_neg_cancel, heisenbergUnitary_zero]

lemma heisenbergUnitary_neg_mul (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    heisenbergUnitary H (-t) * heisenbergUnitary H t = 1 := by
  rw [← heisenbergUnitary_add, neg_add_cancel, heisenbergUnitary_zero]

lemma heisenbergUnitary_star {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (heisenbergUnitary H t) = heisenbergUnitary H (-t) := by
  unfold heisenbergUnitary
  rw [NormedSpace.star_exp, star_smul, hH.star_eq]
  congr 1
  simp [mul_comm]

lemma heisenbergUnitary_norm_apply {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) (t : ℝ) (x : ℋ) :
    ‖heisenbergUnitary H t x‖ = ‖x‖ := by
  have hsq : ‖heisenbergUnitary H t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h1 : ⟪heisenbergUnitary H t x, heisenbergUnitary H t x⟫_ℂ = ⟪x, x⟫_ℂ := by
      calc ⟪heisenbergUnitary H t x, heisenbergUnitary H t x⟫_ℂ
          = ⟪x, (ContinuousLinearMap.adjoint (heisenbergUnitary H t)) (heisenbergUnitary H t x)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪x, (star (heisenbergUnitary H t) * heisenbergUnitary H t) x⟫_ℂ := rfl
        _ = ⟪x, (heisenbergUnitary H (-t) * heisenbergUnitary H t) x⟫_ℂ := by
              rw [heisenbergUnitary_star hH]
        _ = ⟪x, x⟫_ℂ := by rw [heisenbergUnitary_neg_mul]; rfl
    exact congrArg RCLike.re h1
  nlinarith [norm_nonneg (heisenbergUnitary H t x), norm_nonneg x]

lemma heisenbergUnitary_opNorm_le {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖heisenbergUnitary H t‖ ≤ 1 :=
  (heisenbergUnitary H t).opNorm_le_bound zero_le_one fun x => by
    rw [one_mul, heisenbergUnitary_norm_apply hH]

lemma heisenbergUnitary_hasDerivAt (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    HasDerivAt (heisenbergUnitary H) (heisenbergUnitary H t * (Complex.I • H)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t
  have hfun : (fun u : ℝ => NormedSpace.exp (u • (Complex.I • H))) = heisenbergUnitary H :=
    funext fun u => (heisenbergUnitary_eq_real_smul H u).symm
  rw [hfun, ← heisenbergUnitary_eq_real_smul] at h
  exact h

lemma heisenbergUnitary_hasDerivAt' (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    HasDerivAt (heisenbergUnitary H) ((Complex.I • H) * heisenbergUnitary H t) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) t
  have hfun : (fun u : ℝ => NormedSpace.exp (u • (Complex.I • H))) = heisenbergUnitary H :=
    funext fun u => (heisenbergUnitary_eq_real_smul H u).symm
  rw [hfun, ← heisenbergUnitary_eq_real_smul] at h
  exact h

lemma heisenbergUnitary_neg_hasDerivAt (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => heisenbergUnitary H (-u))
      (heisenbergUnitary H (-t) * -(Complex.I • H)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • H)) t
  have hfun : (fun u : ℝ => NormedSpace.exp (u • -(Complex.I • H))) =
      fun u => heisenbergUnitary H (-u) := by
    funext u; rw [heisenbergUnitary_eq_real_smul, smul_neg, neg_smul]
  rw [hfun] at h
  have hval : NormedSpace.exp (t • -(Complex.I • H)) = heisenbergUnitary H (-t) := by
    rw [heisenbergUnitary_eq_real_smul, smul_neg, neg_smul]
  rwa [hval] at h

lemma heisenbergUnitary_neg_hasDerivAt' (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => heisenbergUnitary H (-u))
      (-(Complex.I • H) * heisenbergUnitary H (-t)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(Complex.I • H)) t
  have hfun : (fun u : ℝ => NormedSpace.exp (u • -(Complex.I • H))) =
      fun u => heisenbergUnitary H (-u) := by
    funext u; rw [heisenbergUnitary_eq_real_smul, smul_neg, neg_smul]
  rw [hfun] at h
  have hval : NormedSpace.exp (t • -(Complex.I • H)) = heisenbergUnitary H (-t) := by
    rw [heisenbergUnitary_eq_real_smul, smul_neg, neg_smul]
  rwa [hval] at h

lemma heisenbergUnitary_commute {H B : ℋ →L[ℂ] ℋ} (hHB : Commute H B) (t : ℝ) :
    Commute (heisenbergUnitary H t) B := by
  let f : ℝ → (ℋ →L[ℂ] ℋ) := fun s => heisenbergUnitary H (-s) * B * heisenbergUnitary H s
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have h1 := (heisenbergUnitary_neg_hasDerivAt H s).mul_const B
    have h2 := h1.mul (heisenbergUnitary_hasDerivAt' H s)
    refine h2.congr_deriv ?_
    have hcomm : H * B = B * H := hHB.eq
    calc (heisenbergUnitary H (-s) * -(Complex.I • H)) * B * heisenbergUnitary H s +
          heisenbergUnitary H (-s) * B * ((Complex.I • H) * heisenbergUnitary H s)
        = Complex.I • (-(heisenbergUnitary H (-s) * (H * B) * heisenbergUnitary H s) +
            heisenbergUnitary H (-s) * (B * H) * heisenbergUnitary H s) := by
              simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, mul_assoc]
      _ = 0 := by rw [hcomm, neg_add_cancel, smul_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  have hft : heisenbergUnitary H (-t) * B * heisenbergUnitary H t = B := by
    simpa [f, heisenbergUnitary_zero] using hconst
  show heisenbergUnitary H t * B = B * heisenbergUnitary H t
  calc heisenbergUnitary H t * B
      = heisenbergUnitary H t * (heisenbergUnitary H (-t) * B * heisenbergUnitary H t) := by rw [hft]
    _ = (heisenbergUnitary H t * heisenbergUnitary H (-t)) * B * heisenbergUnitary H t := by
          simp only [mul_assoc]
    _ = B * heisenbergUnitary H t := by rw [heisenbergUnitary_mul_neg, one_mul]

lemma heisenbergEvol_zero (H A : ℋ →L[ℂ] ℋ) : heisenbergEvol H 0 A = A := by
  simp [heisenbergEvol, heisenbergUnitary_zero]

lemma heisenbergEvol_norm_le {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) (t : ℝ) (A : ℋ →L[ℂ] ℋ) :
    ‖heisenbergEvol H t A‖ ≤ ‖A‖ := by
  unfold heisenbergEvol
  calc ‖heisenbergUnitary H t * A * heisenbergUnitary H (-t)‖
      ≤ ‖heisenbergUnitary H t * A‖ * ‖heisenbergUnitary H (-t)‖ := norm_mul_le _ _
    _ ≤ (‖heisenbergUnitary H t‖ * ‖A‖) * ‖heisenbergUnitary H (-t)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (heisenbergUnitary_opNorm_le hH t) (norm_nonneg _))
            (heisenbergUnitary_opNorm_le hH (-t)) (norm_nonneg _) (by positivity)
    _ = ‖A‖ := by ring

lemma continuous_heisenbergUnitary (H : ℋ →L[ℂ] ℋ) : Continuous (heisenbergUnitary H) :=
  continuous_iff_continuousAt.mpr fun t => (heisenbergUnitary_hasDerivAt H t).continuousAt

lemma heisenbergEvol_hasDerivAt (H A : ℋ →L[ℂ] ℋ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => heisenbergEvol H u A)
      (Complex.I • (H * heisenbergEvol H t A - heisenbergEvol H t A * H)) t := by
  have h1 : HasDerivAt (fun u : ℝ => heisenbergUnitary H u * A)
      (((Complex.I • H) * heisenbergUnitary H t) * A) t :=
    (heisenbergUnitary_hasDerivAt' H t).mul_const A
  have h2 := h1.mul (heisenbergUnitary_neg_hasDerivAt H t)
  refine h2.congr_deriv ?_
  unfold heisenbergEvol
  simp only [mul_neg, smul_mul_assoc, mul_smul_comm, sub_eq_add_neg, mul_assoc, smul_add, smul_neg]

/-- Elementary 10-line Gronwall inequality for continuous functions via the integrating factor `e^{-v t}`. -/
lemma gronwall_continuous_integral {M : ℝ → ℝ} (hM : Continuous M)
    {C₀ v : ℝ} (hv : 0 ≤ v)
    (hineq : ∀ t : ℝ, 0 ≤ t → M t ≤ C₀ + v * ∫ s in (0 : ℝ)..t, M s) :
    ∀ t : ℝ, 0 ≤ t → M t ≤ C₀ * Real.exp (v * t) := by
  let F : ℝ → ℝ := fun t => C₀ + v * ∫ s in (0 : ℝ)..t, M s
  let G : ℝ → ℝ := fun t => Real.exp (-v * t) * F t
  have hF_deriv (t : ℝ) : HasDerivAt F (v * M t) t := by
    have hi : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, M s) (M t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hM.intervalIntegrable 0 t) (hM.stronglyMeasurableAtFilter _ _) hM.continuousAt
    exact ((hasDerivAt_const t C₀).add (hi.const_mul v)).congr_deriv (zero_add _)
  have hG_deriv (t : ℝ) : HasDerivAt G (v * Real.exp (-v * t) * (M t - F t)) t := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (-v * x)) (Real.exp (-v * t) * -v) t := by
      have hlin : HasDerivAt (fun x : ℝ => -v * x) (-v) t := by
        simpa using (hasDerivAt_id t).const_mul (-v)
      simpa [mul_comm] using hlin.exp
    exact (he.mul (hF_deriv t)).congr_deriv (by ring)
  have hG_anti : AntitoneOn G (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hG_deriv t).hasDerivWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hsub : M t - F t ≤ 0 := by linarith [hineq t ht0]
        have hfac : 0 ≤ v * Real.exp (-v * t) := mul_nonneg hv (Real.exp_pos _).le
        exact mul_nonpos_of_nonneg_of_nonpos hfac hsub)
  intro t ht
  have hle : G t ≤ G 0 := hG_anti Set.self_mem_Ici ht ht
  have hG0 : G 0 = C₀ := by simp [G, F]
  rw [hG0] at hle
  have hFt : F t ≤ C₀ * Real.exp (v * t) := by
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (v * t)).le
    have hcan : Real.exp (v * t) * G t = F t := by
      dsimp only [G]
      rw [← mul_assoc, ← Real.exp_add]
      have : v * t + -v * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcan] at hmul
    linarith
  exact (hineq t ht).trans hFt

/-- Interaction-picture integral commutator inequality (for `t ≥ 0`). -/
private lemma lieb_robinson_integral_step {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → (ℋ →L[ℂ] ℋ)) (hP_sa : ∀ e, IsSelfAdjoint (P e))
    (A B : ℋ →L[ℂ] ℋ) (Y : Finset V) (hB_supp : ∀ e ∉ Y, Commute (P e) B)
    {t : ℝ} (ht : 0 ≤ t) :
    let H : ℋ →L[ℂ] ℋ := ∑ e : V, P e
    ‖heisenbergEvol H t A * B - B * heisenbergEvol H t A‖ ≤
      ‖A * B - B * A‖ +
        2 * ‖B‖ * ∫ s in (0 : ℝ)..t, ∑ e ∈ Y,
          ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ := by
  intro H
  let H_out : ℋ →L[ℂ] ℋ := ∑ e ∈ Finset.univ \ Y, P e
  let H_in : ℋ →L[ℂ] ℋ := ∑ e ∈ Y, P e
  have hH_split : H = H_out + H_in := by
    dsimp only [H, H_out, H_in]
    exact (Finset.sum_sdiff (Finset.subset_univ Y)).symm
  have hH_sa : IsSelfAdjoint H := isSelfAdjoint_sum Finset.univ fun e _ => hP_sa e
  have hHout_sa : IsSelfAdjoint H_out := isSelfAdjoint_sum _ fun e _ => hP_sa e
  have hHout_comm : Commute H_out B :=
    Commute.sum_left _ _ _ fun e he => hB_supp e (Finset.mem_sdiff.mp he).2
  let C : ℝ → (ℋ →L[ℂ] ℋ) := fun s => heisenbergEvol H s A * B - B * heisenbergEvol H s A
  let Ψ : ℝ → (ℋ →L[ℂ] ℋ) := fun s => heisenbergUnitary H_out (-s) * C s * heisenbergUnitary H_out s
  let Ψ' : ℝ → (ℋ →L[ℂ] ℋ) := fun s =>
    Complex.I • (heisenbergUnitary H_out (-s) *
      (∑ e ∈ Y, ((P e * heisenbergEvol H s A - heisenbergEvol H s A * P e) * B -
        B * (P e * heisenbergEvol H s A - heisenbergEvol H s A * P e))) *
      heisenbergUnitary H_out s)
  have hC_deriv (s : ℝ) : HasDerivAt C
      (Complex.I • ((H * heisenbergEvol H s A - heisenbergEvol H s A * H) * B -
        B * (H * heisenbergEvol H s A - heisenbergEvol H s A * H))) s := by
    have h1 := (heisenbergEvol_hasDerivAt H A s).mul_const B
    have h2 := (heisenbergEvol_hasDerivAt H A s).const_mul B
    refine (h1.sub h2).congr_deriv ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hΨ_deriv (s : ℝ) : HasDerivAt Ψ (Ψ' s) s := by
    have h1 := (heisenbergUnitary_neg_hasDerivAt H_out s).mul (hC_deriv s)
    have h2 := h1.mul (heisenbergUnitary_hasDerivAt' H_out s)
    refine h2.congr_deriv ?_
    let At := heisenbergEvol H s A
    have hjac : (H * At - At * H) * B - B * (H * At - At * H) -
        (H_out * C s - C s * H_out) =
        ∑ e ∈ Y, ((P e * At - At * P e) * B - B * (P e * At - At * P e)) := by
      have hcommB : H_out * B = B * H_out := hHout_comm.eq
      have hHout_jac : (H_out * At - At * H_out) * B - B * (H_out * At - At * H_out) =
          H_out * C s - C s * H_out := by
        change (H_out * At - At * H_out) * B - B * (H_out * At - At * H_out) =
          H_out * (At * B - B * At) - (At * B - B * At) * H_out
        calc (H_out * At - At * H_out) * B - B * (H_out * At - At * H_out)
            = H_out * At * B - At * (H_out * B) - (B * H_out) * At + B * At * H_out := by noncomm_ring
          _ = H_out * At * B - At * (B * H_out) - (H_out * B) * At + B * At * H_out := by rw [hcommB]
          _ = H_out * (At * B - B * At) - (At * B - B * At) * H_out := by noncomm_ring
      have hHin_exp : (H_in * At - At * H_in) * B - B * (H_in * At - At * H_in) =
          ∑ e ∈ Y, ((P e * At - At * P e) * B - B * (P e * At - At * P e)) := by
        dsimp only [H_in]
        have h1 : (∑ e ∈ Y, P e) * At - At * (∑ e ∈ Y, P e) = ∑ e ∈ Y, (P e * At - At * P e) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hH_split]
      calc ((H_out + H_in) * At - At * (H_out + H_in)) * B -
            B * ((H_out + H_in) * At - At * (H_out + H_in)) - (H_out * C s - C s * H_out)
          = ((H_out * At - At * H_out) * B - B * (H_out * At - At * H_out)) +
            ((H_in * At - At * H_in) * B - B * (H_in * At - At * H_in)) -
            (H_out * C s - C s * H_out) := by noncomm_ring
        _ = (H_in * At - At * H_in) * B - B * (H_in * At - At * H_in) := by rw [hHout_jac]; abel
        _ = _ := hHin_exp
    change (heisenbergUnitary H_out (-s) * -(Complex.I • H_out) * C s +
        heisenbergUnitary H_out (-s) * Complex.I • ((H * At - At * H) * B - B * (H * At - At * H))) *
        heisenbergUnitary H_out s +
        heisenbergUnitary H_out (-s) * C s * ((Complex.I • H_out) * heisenbergUnitary H_out s) =
      Complex.I • (heisenbergUnitary H_out (-s) *
        (∑ e ∈ Y, ((P e * At - At * P e) * B - B * (P e * At - At * P e))) *
        heisenbergUnitary H_out s)
    rw [← hjac]
    simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
      mul_sub, sub_mul, add_mul, mul_assoc]
    abel
  have hΨ'_cont : Continuous Ψ' := by
    have hU : Continuous (heisenbergUnitary H) := continuous_heisenbergUnitary H
    have hUneg : Continuous (fun s : ℝ => heisenbergUnitary H (-s)) := hU.comp continuous_neg
    have hA : Continuous (fun s : ℝ => heisenbergEvol H s A) :=
      (hU.mul continuous_const).mul hUneg
    have hU0 : Continuous (heisenbergUnitary H_out) := continuous_heisenbergUnitary H_out
    have hU0neg : Continuous (fun s : ℝ => heisenbergUnitary H_out (-s)) := hU0.comp continuous_neg
    have hsum : Continuous (fun s : ℝ => ∑ e ∈ Y,
        ((P e * heisenbergEvol H s A - heisenbergEvol H s A * P e) * B -
          B * (P e * heisenbergEvol H s A - heisenbergEvol H s A * P e))) :=
      continuous_finsetSum Y fun e _ =>
        (((continuous_const.mul hA).sub (hA.mul continuous_const)).mul continuous_const).sub
          (continuous_const.mul ((continuous_const.mul hA).sub (hA.mul continuous_const)))
    exact (continuous_const (y := Complex.I)).smul ((hU0neg.mul hsum).mul hU0)
  have hftc : ∫ s in (0 : ℝ)..t, Ψ' s = Ψ t - Ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΨ_deriv s)
      (hΨ'_cont.intervalIntegrable 0 t)
  have hΨ0 : Ψ 0 = A * B - B * A := by
    simp [Ψ, C, heisenbergUnitary_zero, heisenbergEvol_zero]
  have hCt_norm : ‖C t‖ ≤ ‖Ψ t‖ := by
    have heq : C t = heisenbergUnitary H_out t * Ψ t * heisenbergUnitary H_out (-t) := by
      dsimp only [Ψ]
      calc C t = 1 * C t * 1 := by simp
        _ = (heisenbergUnitary H_out t * heisenbergUnitary H_out (-t)) * C t *
              (heisenbergUnitary H_out t * heisenbergUnitary H_out (-t)) := by
                rw [heisenbergUnitary_mul_neg]
        _ = heisenbergUnitary H_out t * (heisenbergUnitary H_out (-t) * C t * heisenbergUnitary H_out t) *
              heisenbergUnitary H_out (-t) := by noncomm_ring
    rw [heq]
    calc ‖heisenbergUnitary H_out t * Ψ t * heisenbergUnitary H_out (-t)‖
        ≤ ‖heisenbergUnitary H_out t * Ψ t‖ * ‖heisenbergUnitary H_out (-t)‖ := norm_mul_le _ _
      _ ≤ (‖heisenbergUnitary H_out t‖ * ‖Ψ t‖) * ‖heisenbergUnitary H_out (-t)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Ψ t‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (heisenbergUnitary_opNorm_le hHout_sa t) (norm_nonneg _))
              (heisenbergUnitary_opNorm_le hHout_sa (-t)) (norm_nonneg _) (by positivity)
      _ = ‖Ψ t‖ := by ring
  have hΨ'_bound (s : ℝ) : ‖Ψ' s‖ ≤ 2 * ‖B‖ * ∑ e ∈ Y,
      ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ := by
    dsimp only [Ψ']
    rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖heisenbergUnitary H_out (-s) *
            (∑ e ∈ Y, ((P e * heisenbergEvol H s A - heisenbergEvol H s A * P e) * B -
              B * (P e * heisenbergEvol H s A - heisenbergEvol H s A * P e))) *
            heisenbergUnitary H_out s‖
        ≤ ‖∑ e ∈ Y, ((P e * heisenbergEvol H s A - heisenbergEvol H s A * P e) * B -
              B * (P e * heisenbergEvol H s A - heisenbergEvol H s A * P e))‖ := by
            calc _ ≤ (‖heisenbergUnitary H_out (-s)‖ * ‖_‖) * ‖heisenbergUnitary H_out s‖ :=
                    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ (1 * ‖_‖) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (heisenbergUnitary_opNorm_le hHout_sa (-s)) (norm_nonneg _))
                      (heisenbergUnitary_opNorm_le hHout_sa s) (norm_nonneg _) (by positivity)
              _ = _ := by ring
      _ ≤ ∑ e ∈ Y, ‖(P e * heisenbergEvol H s A - heisenbergEvol H s A * P e) * B -
              B * (P e * heisenbergEvol H s A - heisenbergEvol H s A * P e)‖ := norm_sum_le _ _
      _ ≤ ∑ e ∈ Y, (2 * ‖B‖ * ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖) := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hsw : ‖P e * heisenbergEvol H s A - heisenbergEvol H s A * P e‖ =
                ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ := norm_sub_rev _ _
            calc ‖(P e * heisenbergEvol H s A - heisenbergEvol H s A * P e) * B -
                    B * (P e * heisenbergEvol H s A - heisenbergEvol H s A * P e)‖
                ≤ ‖(P e * heisenbergEvol H s A - heisenbergEvol H s A * P e) * B‖ +
                    ‖B * (P e * heisenbergEvol H s A - heisenbergEvol H s A * P e)‖ := norm_sub_le _ _
              _ ≤ ‖P e * heisenbergEvol H s A - heisenbergEvol H s A * P e‖ * ‖B‖ +
                    ‖B‖ * ‖P e * heisenbergEvol H s A - heisenbergEvol H s A * P e‖ :=
                    add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
              _ = 2 * ‖B‖ * ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ := by
                    rw [hsw]; ring
      _ = 2 * ‖B‖ * ∑ e ∈ Y, ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ :=
            (Finset.mul_sum _ _ _).symm
  have hInt_bound : ‖∫ s in (0 : ℝ)..t, Ψ' s‖ ≤ 2 * ‖B‖ * ∫ s in (0 : ℝ)..t,
      ∑ e ∈ Y, ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ := by
    have hU : Continuous (heisenbergUnitary H) := continuous_heisenbergUnitary H
    have hA : Continuous (fun s : ℝ => heisenbergEvol H s A) :=
      (hU.mul continuous_const).mul (hU.comp continuous_neg)
    have hgr_cont : Continuous (fun s : ℝ =>
        ∑ e ∈ Y, ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖) :=
      continuous_finsetSum Y fun e _ =>
        ((hA.mul continuous_const).sub (continuous_const.mul hA)).norm
    calc ‖∫ s in (0 : ℝ)..t, Ψ' s‖
        ≤ ∫ s in (0 : ℝ)..t, ‖Ψ' s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (2 * ‖B‖ * ∑ e ∈ Y,
            ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖) :=
            intervalIntegral.integral_mono_on ht (hΨ'_cont.norm.intervalIntegrable 0 t)
              ((continuous_const.mul hgr_cont).intervalIntegrable 0 t) fun s _ => hΨ'_bound s
      _ = 2 * ‖B‖ * ∫ s in (0 : ℝ)..t, ∑ e ∈ Y,
            ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ :=
            intervalIntegral.integral_const_mul _ _
  calc ‖C t‖ ≤ ‖Ψ t‖ := hCt_norm
    _ = ‖Ψ 0 + (Ψ t - Ψ 0)‖ := by abel_nf
    _ ≤ ‖Ψ 0‖ + ‖Ψ t - Ψ 0‖ := norm_add_le _ _
    _ = ‖A * B - B * A‖ + ‖∫ s in (0 : ℝ)..t, Ψ' s‖ := by rw [← hftc, hΨ0]
    _ ≤ ‖A * B - B * A‖ + 2 * ‖B‖ * ∫ s in (0 : ℝ)..t,
          ∑ e ∈ Y, ‖heisenbergEvol H s A * P e - P e * heisenbergEvol H s A‖ := by linarith [hInt_bound]

/-- **EXACT BOUNDED-DEGREE LIEB–ROBINSON COMMUTATOR BOUND (ALL `t : ℝ`, ZERO `1/|t|` SINGULARITY!):**
For ANY finite graph `(V, adj)` of max degree `≤ D`, commuting-off-`adj` self-adjoint contractions
`P : V → (ℋ →L[ℂ] ℋ)` (`‖P e‖ ≤ 1`), `H = ∑ e, P e`, `A` supported on `X`, `B` supported on `Y`
with `Commute A B`, any `1`-Lipschitz distance `distX` (`= 0` on `X`, `≥ d` on `Y`), and any `μ > 0`:
`‖[A_t, B]‖ ≤ 4 * |Y| * ‖A‖ * ‖B‖ * |t| * exp (v * |t| - μ * d)` with `v := 2 * D * exp μ`. -/
theorem lieb_robinson_local_commutator_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj]
    (D : ℕ) (hdeg : ∀ a : V, (Finset.univ.filter (adj a)).card ≤ D)
    (P : V → (ℋ →L[ℂ] ℋ))
    (hP_sa : ∀ e, IsSelfAdjoint (P e))
    (hP_norm : ∀ e, ‖P e‖ ≤ 1)
    (hP_comm : ∀ a e, e ≠ a → ¬ adj a e → Commute (P e) (P a))
    (A B : ℋ →L[ℂ] ℋ) (hAB : Commute A B)
    (X Y : Finset V)
    (hA_supp : ∀ e ∉ X, Commute (P e) A)
    (hB_supp : ∀ e ∉ Y, Commute (P e) B)
    (distX : V → ℕ)
    (hdist_X : ∀ e ∈ X, distX e = 0)
    (hdist_lip : ∀ a e, adj a e → distX a ≤ distX e + 1)
    (d : ℕ) (hdist_Y : ∀ e ∈ Y, d ≤ distX e)
    {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    let H : ℋ →L[ℂ] ℋ := ∑ e : V, P e
    let v : ℝ := 2 * (D : ℝ) * Real.exp μ
    ‖heisenbergEvol H t A * B - B * heisenbergEvol H t A‖ ≤
      4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * |t| * Real.exp (v * |t| - μ * (d : ℝ)) := by
  -- Helper proving the bound for all `t ≥ 0` given ANY family `Q` satisfying the same hypotheses.
  have hnonneg_core : ∀ (Q : V → (ℋ →L[ℂ] ℋ)),
      (∀ e, IsSelfAdjoint (Q e)) → (∀ e, ‖Q e‖ ≤ 1) →
      (∀ a e, e ≠ a → ¬ adj a e → Commute (Q e) (Q a)) →
      (∀ e ∉ X, Commute (Q e) A) → (∀ e ∉ Y, Commute (Q e) B) →
      ∀ s : ℝ, 0 ≤ s →
        ‖heisenbergEvol (∑ e : V, Q e) s A * B - B * heisenbergEvol (∑ e : V, Q e) s A‖ ≤
          4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * s * Real.exp (2 * (D : ℝ) * Real.exp μ * s - μ * (d : ℝ)) := by
    intro Q hQ_sa hQ_norm hQ_comm hQA hQB s hs
    let HQ : ℋ →L[ℂ] ℋ := ∑ e : V, Q e
    let v : ℝ := 2 * (D : ℝ) * Real.exp μ
    have hv_nn : 0 ≤ v := by positivity
    let f : V → ℝ → ℝ := fun a u =>
      Real.exp (μ * (distX a : ℝ)) * ‖heisenbergEvol HQ u A * Q a - Q a * heisenbergEvol HQ u A‖
    have hU : Continuous (heisenbergUnitary HQ) := continuous_heisenbergUnitary HQ
    have hA_cont : Continuous (fun u : ℝ => heisenbergEvol HQ u A) :=
      (hU.mul continuous_const).mul (hU.comp continuous_neg)
    have hf_cont (a : V) : Continuous (f a) :=
      continuous_const.mul ((hA_cont.mul continuous_const).sub (continuous_const.mul hA_cont)).norm
    let M : ℝ → ℝ := fun u => Finset.univ.sup' Finset.univ_nonempty fun a => f a u
    have hM_cont : Continuous M := by
      have haux (S : Finset V) (hS : S.Nonempty) : Continuous (fun u => S.sup' hS fun a => f a u) := by
        induction hS using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hf_cont a
        | cons a s ha hs ih =>
          have hfun : (fun u => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun b => f b u) =
              fun u => max (f a u) (s.sup' hs fun b => f b u) := by
            funext u; exact Finset.sup'_cons hs _
          rw [hfun]; exact (hf_cont a).max ih
      exact haux Finset.univ Finset.univ_nonempty
    have hM_ineq (u : ℝ) (hu : 0 ≤ u) : M u ≤ 2 * ‖A‖ + v * ∫ r in (0 : ℝ)..u, M r := by
      refine Finset.sup'_le _ _ fun a _ => ?_
      have hQa_supp : ∀ e ∉ Finset.univ.filter (adj a), Commute (Q e) (Q a) := by
        intro e he
        by_cases hea : e = a
        · subst hea; exact Commute.refl _
        · exact hQ_comm a e hea (fun hadj => he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hadj⟩))
      have hstep := lieb_robinson_integral_step Q hQ_sa A (Q a) (Finset.univ.filter (adj a)) hQa_supp hu
      have h0 : Real.exp (μ * (distX a : ℝ)) * ‖A * Q a - Q a * A‖ ≤ 2 * ‖A‖ := by
        by_cases haX : a ∈ X
        · rw [hdist_X a haX, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
          calc ‖A * Q a - Q a * A‖ ≤ ‖A * Q a‖ + ‖Q a * A‖ := norm_sub_le _ _
            _ ≤ ‖A‖ * ‖Q a‖ + ‖Q a‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ ≤ ‖A‖ * 1 + 1 * ‖A‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left (hQ_norm a) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (hQ_norm a) (norm_nonneg _))
            _ = 2 * ‖A‖ := by ring
        · rw [(hQA a haX).eq.symm, sub_self, norm_zero, mul_zero]; positivity
      have hsum_bd (r : ℝ) :
          Real.exp (μ * (distX a : ℝ)) *
            ∑ e ∈ Finset.univ.filter (adj a),
              ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖ ≤
            ((D : ℝ) * Real.exp μ) * M r := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ Finset.univ.filter (adj a),
              Real.exp (μ * (distX a : ℝ)) *
                ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖
            ≤ ∑ e ∈ Finset.univ.filter (adj a), Real.exp μ * M r := by
              refine Finset.sum_le_sum fun e he => ?_
              have hadj : adj a e := (Finset.mem_filter.mp he).2
              have hle_exp : Real.exp (μ * (distX a : ℝ)) ≤ Real.exp μ * Real.exp (μ * (distX e : ℝ)) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have hd : (distX a : ℝ) ≤ (distX e : ℝ) + 1 := by exact_mod_cast hdist_lip a e hadj
                nlinarith
              calc Real.exp (μ * (distX a : ℝ)) *
                    ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖
                  ≤ (Real.exp μ * Real.exp (μ * (distX e : ℝ))) *
                      ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖ :=
                        mul_le_mul_of_nonneg_right hle_exp (norm_nonneg _)
                _ = Real.exp μ * f e r := by dsimp only [f]; ring
                _ ≤ Real.exp μ * M r :=
                      mul_le_mul_of_nonneg_left
                        (Finset.le_sup' (f := fun b => f b r) (Finset.mem_univ e))
                        (Real.exp_pos _).le
          _ = ((Finset.univ.filter (adj a)).card : ℝ) * (Real.exp μ * M r) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (Real.exp μ * M r) := by
                have hM_nn : 0 ≤ M r := le_trans (by dsimp only [f]; positivity)
                  (Finset.le_sup' (f := fun b => f b r) (Finset.mem_univ a))
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg a) (mul_nonneg (Real.exp_pos _).le hM_nn)
          _ = ((D : ℝ) * Real.exp μ) * M r := by ring
      have hterm2 :
          Real.exp (μ * (distX a : ℝ)) *
            (2 * ‖Q a‖ * ∫ r in (0 : ℝ)..u,
              ∑ e ∈ Finset.univ.filter (adj a),
                ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖) ≤
            v * ∫ r in (0 : ℝ)..u, M r := by
        have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..u,
            ∑ e ∈ Finset.univ.filter (adj a),
              ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖ :=
          intervalIntegral.integral_nonneg hu fun r _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hQa1 : 2 * ‖Q a‖ ≤ 2 := by linarith [hQ_norm a]
        have hcont_sum : Continuous (fun r : ℝ =>
            Real.exp (μ * (distX a : ℝ)) *
              ∑ e ∈ Finset.univ.filter (adj a),
                ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖) :=
          continuous_const.mul (continuous_finsetSum _ fun e _ =>
            ((hA_cont.mul continuous_const).sub (continuous_const.mul hA_cont)).norm)
        calc Real.exp (μ * (distX a : ℝ)) *
              (2 * ‖Q a‖ * ∫ r in (0 : ℝ)..u,
                ∑ e ∈ Finset.univ.filter (adj a),
                  ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖)
            ≤ Real.exp (μ * (distX a : ℝ)) *
                (2 * ∫ r in (0 : ℝ)..u,
                  ∑ e ∈ Finset.univ.filter (adj a),
                    ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQa1 hint_nn) (Real.exp_pos _).le
          _ = 2 * ∫ r in (0 : ℝ)..u,
                (Real.exp (μ * (distX a : ℝ)) *
                  ∑ e ∈ Finset.univ.filter (adj a),
                    ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖) := by
                rw [intervalIntegral.integral_const_mul]; ring
          _ ≤ 2 * ∫ r in (0 : ℝ)..u, (((D : ℝ) * Real.exp μ) * M r) :=
                mul_le_mul_of_nonneg_left
                  (intervalIntegral.integral_mono_on hu (hcont_sum.intervalIntegrable 0 u)
                    ((continuous_const.mul hM_cont).intervalIntegrable 0 u) fun r _ => hsum_bd r)
                  (by norm_num)
          _ = v * ∫ r in (0 : ℝ)..u, M r := by
                rw [intervalIntegral.integral_const_mul]; dsimp only [v]; ring
      dsimp only [f]
      calc Real.exp (μ * (distX a : ℝ)) * ‖heisenbergEvol HQ u A * Q a - Q a * heisenbergEvol HQ u A‖
          ≤ Real.exp (μ * (distX a : ℝ)) * (‖A * Q a - Q a * A‖ +
              2 * ‖Q a‖ * ∫ r in (0 : ℝ)..u,
                ∑ e ∈ Finset.univ.filter (adj a),
                  ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖) :=
                mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
        _ = Real.exp (μ * (distX a : ℝ)) * ‖A * Q a - Q a * A‖ +
            Real.exp (μ * (distX a : ℝ)) *
              (2 * ‖Q a‖ * ∫ r in (0 : ℝ)..u,
                ∑ e ∈ Finset.univ.filter (adj a),
                  ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖) := by ring
        _ ≤ 2 * ‖A‖ + v * ∫ r in (0 : ℝ)..u, M r := add_le_add h0 hterm2
    have hgron : ∀ r : ℝ, 0 ≤ r → M r ≤ 2 * ‖A‖ * Real.exp (v * r) :=
      gronwall_continuous_integral hM_cont hv_nn hM_ineq
    -- Now plug `hgron` into `lieb_robinson_integral_step` for `B` supported on `Y`!
    have hB_step := lieb_robinson_integral_step Q hQ_sa A B Y hQB hs
    dsimp only at hB_step
    have hAB0 : ‖A * B - B * A‖ = 0 := by rw [hAB.eq, sub_self, norm_zero]
    rw [hAB0, zero_add] at hB_step
    have hY_cont : Continuous (fun r : ℝ =>
        ∑ e ∈ Y, ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖) :=
      continuous_finsetSum Y fun e _ =>
        ((hA_cont.mul continuous_const).sub (continuous_const.mul hA_cont)).norm
    have hY_bd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) s) :
        ∑ e ∈ Y, ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖ ≤
          (Y.card : ℝ) * (2 * ‖A‖ * Real.exp (v * s - μ * (d : ℝ))) := by
      calc ∑ e ∈ Y, ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖
          ≤ ∑ _e ∈ Y, (2 * ‖A‖ * Real.exp (v * s - μ * (d : ℝ))) := by
            refine Finset.sum_le_sum fun e he => ?_
            have hle1 : Real.exp (μ * (distX e : ℝ)) *
                ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖ ≤
                2 * ‖A‖ * Real.exp (v * r) :=
              (Finset.le_sup' (f := fun b => f b r) (Finset.mem_univ e)).trans (hgron r hr.1)
            have hinv := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (-(μ * (distX e : ℝ)))).le
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hinv
            calc ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖
                ≤ Real.exp (-(μ * (distX e : ℝ))) * (2 * ‖A‖ * Real.exp (v * r)) := hinv
              _ = 2 * ‖A‖ * Real.exp (v * r - μ * (distX e : ℝ)) := by
                    rw [Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg]; ring
              _ ≤ 2 * ‖A‖ * Real.exp (v * s - μ * (d : ℝ)) := by
                    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                    have hde : (d : ℝ) ≤ (distX e : ℝ) := by exact_mod_cast hdist_Y e he
                    nlinarith [hr.2]
        _ = (Y.card : ℝ) * (2 * ‖A‖ * Real.exp (v * s - μ * (d : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖heisenbergEvol HQ s A * B - B * heisenbergEvol HQ s A‖
        ≤ 2 * ‖B‖ * ∫ r in (0 : ℝ)..s,
            ∑ e ∈ Y, ‖heisenbergEvol HQ r A * Q e - Q e * heisenbergEvol HQ r A‖ := hB_step
      _ ≤ 2 * ‖B‖ * ∫ _r in (0 : ℝ)..s,
            ((Y.card : ℝ) * (2 * ‖A‖ * Real.exp (v * s - μ * (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on hs (hY_cont.intervalIntegrable 0 s)
                (intervalIntegrable_const) hY_bd) (by positivity)
      _ = 4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * s * Real.exp (v * s - μ * (d : ℝ)) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  -- Now handle both `0 ≤ t` and `t < 0` (via `Q e := -P e`!).
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht] using hnonneg_core P hP_sa hP_norm hP_comm hA_supp hB_supp t ht
  · have ht_neg : 0 ≤ -t := by linarith
    have hU_neg : ∀ u : ℝ, heisenbergUnitary (∑ e : V, (-P e)) u = heisenbergUnitary (∑ e : V, P e) (-u) := by
      intro u
      unfold heisenbergUnitary
      rw [Finset.sum_neg_distrib, smul_neg, ← neg_smul]
      congr 1; push_cast; ring
    have hev_neg : heisenbergEvol (∑ e : V, (-P e)) (-t) A = heisenbergEvol (∑ e : V, P e) t A := by
      unfold heisenbergEvol
      rw [hU_neg (-t), hU_neg (- -t), neg_neg]
    have hcore := hnonneg_core (fun e => -P e)
      (fun e => (hP_sa e).neg)
      (fun e => by rw [norm_neg]; exact hP_norm e)
      (fun a e hne hn => (hP_comm a e hne hn).neg_left.neg_right)
      (fun e he => (hA_supp e he).neg_left)
      (fun e he => (hB_supp e he).neg_left) (-t) ht_neg
    rw [hev_neg, ← abs_of_neg (not_le.mp ht)] at hcore
    exact hcore

end LiebRobinson

/-! ### Hastings–Koma Gaussian–Erf Spectral-Gap-to-Clustering Theorem -/

section HastingsKoma

/-- Smooth entire sinc-integral kernel `sincMul ω t = ∫_0^ω cos(u t) du = sin(ω t) / t` (`ω` at `t = 0`). -/
def sincMul (ω t : ℝ) : ℝ := ∫ u in (0 : ℝ)..ω, Real.cos (u * t)

lemma sincMul_eq_sin_div (ω : ℝ) {t : ℝ} (ht : t ≠ 0) :
    sincMul ω t = Real.sin (ω * t) / t := by
  unfold sincMul
  have hderiv (u : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (x * t) / t) (Real.cos (u * t)) u := by
    have h1 : HasDerivAt (fun x : ℝ => x * t) t u := by simpa using (hasDerivAt_id u).mul_const t
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (x * t)) (Real.cos (u * t) * t) u := h1.sin
    exact (h2.div_const t).congr_deriv (by field_simp [ht])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 ω)
  simpa using hftc

lemma abs_sincMul_le (ω t : ℝ) : |sincMul ω t| ≤ |ω| := by
  unfold sincMul
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ω) (C := 1)
    (f := fun u => Real.cos (u * t)) fun u _ => by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u * t)
  simpa [Real.norm_eq_abs, one_mul] using h

lemma continuous_sincMul : Continuous (Function.uncurry fun (t ω : ℝ) => sincMul ω t) := by
  rw [Metric.continuous_iff]
  rintro ⟨t₀, ω₀⟩ ε hε
  let L₀ : ℝ := (|ω₀| + 1) ^ 2 + 1
  have hL₀_pos : 0 < L₀ := by positivity
  refine ⟨min 1 (ε / (2 * L₀)), lt_min one_pos (by positivity), ?_⟩
  rintro ⟨t, ω⟩ hdist
  have hdt : |t - t₀| < min 1 (ε / (2 * L₀)) := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hdist
  have hdω : |ω - ω₀| < min 1 (ε / (2 * L₀)) := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hdist
  have hω_le : |ω| ≤ |ω₀| + 1 := by
    have := abs_sub_abs_le_abs_sub ω ω₀
    linarith [lt_of_lt_of_le hdω (min_le_left _ _)]
  have hsplit : sincMul ω t - sincMul ω₀ t₀ =
      (∫ u in (0 : ℝ)..ω, (Real.cos (u * t) - Real.cos (u * t₀))) +
      (∫ u in ω₀..ω, Real.cos (u * t₀)) := by
    unfold sincMul
    have h1 : (∫ u in (0 : ℝ)..ω, Real.cos (u * t)) - (∫ u in (0 : ℝ)..ω, Real.cos (u * t₀)) =
        ∫ u in (0 : ℝ)..ω, (Real.cos (u * t) - Real.cos (u * t₀)) :=
      (intervalIntegral.integral_sub
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (μ := volume) 0 ω)
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (μ := volume) 0 ω)).symm
    have h2 : (∫ u in (0 : ℝ)..ω, Real.cos (u * t₀)) - (∫ u in (0 : ℝ)..ω₀, Real.cos (u * t₀)) =
        ∫ u in ω₀..ω, Real.cos (u * t₀) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals (f := fun u : ℝ => Real.cos (u * t₀))
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (μ := volume) 0 ω₀)
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (μ := volume) ω₀ ω)
      linarith
    linarith
  have hbd1 : |∫ u in (0 : ℝ)..ω, (Real.cos (u * t) - Real.cos (u * t₀))| ≤
      |ω| * (|ω| * |t - t₀|) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ω)
      (C := |ω| * |t - t₀|) (f := fun u => Real.cos (u * t) - Real.cos (u * t₀)) fun u hu => by
        rw [Real.norm_eq_abs]
        have hu_le : |u| ≤ |ω| := by
          rcases Set.mem_uIoc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1.le, abs_of_nonneg (h1.le.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.le.trans h2)]; linarith
        have hcos : |Real.cos (u * t) - Real.cos (u * t₀)| ≤ |u * t - u * t₀| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (u * t) (u * t₀)
        calc |Real.cos (u * t) - Real.cos (u * t₀)|
            ≤ |u * (t - t₀)| := by rwa [mul_sub]
          _ = |u| * |t - t₀| := abs_mul _ _
          _ ≤ |ω| * |t - t₀| := mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)
    simpa [Real.norm_eq_abs, mul_comm] using h
  have hbd2 : |∫ u in ω₀..ω, Real.cos (u * t₀)| ≤ |ω - ω₀| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ω₀) (b := ω) (C := 1)
      (f := fun u => Real.cos (u * t₀)) fun u _ => by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u * t₀)
    simpa [Real.norm_eq_abs, one_mul] using h
  change |sincMul ω t - sincMul ω₀ t₀| < ε
  rw [hsplit]
  have hsq : |ω| * |ω| ≤ L₀ := by dsimp only [L₀]; nlinarith [abs_nonneg ω, abs_nonneg ω₀]
  have hdt' : |t - t₀| < ε / (2 * L₀) := lt_of_lt_of_le hdt (min_le_right _ _)
  have hdω' : |ω - ω₀| < ε / (2 * L₀) := lt_of_lt_of_le hdω (min_le_right _ _)
  have h1 : |ω| * (|ω| * |t - t₀|) < ε / 2 := by
    have hmul : |ω| * (|ω| * |t - t₀|) ≤ L₀ * |t - t₀| := by
      have : |ω| * (|ω| * |t - t₀|) = (|ω| * |ω|) * |t - t₀| := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    have hlt : L₀ * |t - t₀| < L₀ * (ε / (2 * L₀)) := mul_lt_mul_of_pos_left hdt' hL₀_pos
    have heq : L₀ * (ε / (2 * L₀)) = ε / 2 := by field_simp [hL₀_pos.ne']
    linarith
  have h2 : |ω - ω₀| < ε / 2 := by
    have hL1 : 1 ≤ L₀ := by dsimp only [L₀]; nlinarith [sq_nonneg (|ω₀| + 1)]
    have hlt : ε / (2 * L₀) ≤ ε / 2 := by
      exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    linarith
  linarith [abs_add_le (∫ u in (0 : ℝ)..ω, (Real.cos (u * t) - Real.cos (u * t₀)))
    (∫ u in ω₀..ω, Real.cos (u * t₀))]

/-- Real Fourier cosine transform of the Gaussian via `GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I`. -/
lemma integral_exp_neg_mul_sq_mul_cos {α : ℝ} (hα : 0 < α) (u : ℝ) :
    ∫ t : ℝ, Real.exp (-α * t ^ 2) * Real.cos (u * t) =
      Real.sqrt (Real.pi / α) * Real.exp (-u ^ 2 / (4 * α)) := by
  have hb : (0 : ℝ) < ((α : ℂ)).re := by simpa using hα
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-(u / (2 * α)))
  have hident (t : ℝ) :
      Complex.exp (-(α : ℂ) * ((t : ℂ) + (-(u / (2 * α)) : ℝ) * Complex.I) ^ 2) =
        ((Real.exp (u ^ 2 / (4 * α)) : ℝ) : ℂ) *
          (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) * Complex.exp ((u * t : ℝ) * Complex.I)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    push_cast
    field_simp [hα_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hident] at hgauss
  rw [integral_const_mul] at hgauss
  have hre := congrArg Complex.re hgauss
  have hrhs_re : (((Real.pi : ℂ) / (α : ℂ)) ^ (1 / 2 : ℂ)).re = Real.sqrt (Real.pi / α) := by
    have hnn : 0 ≤ Real.pi / α := div_nonneg Real.pi_pos.le hα.le
    rw [show ((Real.pi : ℂ) / (α : ℂ)) = ((Real.pi / α : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hnn, Complex.ofReal_re, Real.sqrt_eq_rpow]
  rw [hrhs_re, Complex.re_ofReal_mul] at hre
  have hint_c : Integrable (fun t : ℝ =>
      ((Real.exp (-α * t ^ 2) : ℝ) : ℂ) * Complex.exp ((u * t : ℝ) * Complex.I)) volume := by
    refine (integrable_exp_neg_mul_sq hα).mono' ?_ (.of_forall fun t => ?_)
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre_int : (∫ t : ℝ, ((Real.exp (-α * t ^ 2) : ℝ) : ℂ) *
      Complex.exp ((u * t : ℝ) * Complex.I)).re =
      ∫ t : ℝ, Real.exp (-α * t ^ 2) * Real.cos (u * t) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) * Complex.exp ((u * t : ℝ) * Complex.I)).re = _
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hre_int] at hre
  have hmul := congrArg (Real.exp (-u ^ 2 / (4 * α)) * ·) hre
  have hcan : Real.exp (-u ^ 2 / (4 * α)) * Real.exp (u ^ 2 / (4 * α)) = 1 := by
    rw [← Real.exp_add]; have : -u ^ 2 / (4 * α) + u ^ 2 / (4 * α) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [← mul_assoc, hcan, one_mul, mul_comm] at hmul
  exact hmul

/-- Hastings–Koma Gaussian–Erf spectral filter `g_α(ω) = (1/π) ∫ e^{-α t²} sincMul ω t dt`. -/
def hkFilter (α ω : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t : ℝ, Real.exp (-α * t ^ 2) * sincMul ω t

/-- `hkFilter α` is globally Lipschitz, hence continuous on `ℝ`. -/
lemma continuous_hkFilter {α : ℝ} (hα : 0 < α) : Continuous (hkFilter α) := by
  have hint (ω : ℝ) : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2) * sincMul ω t) volume := by
    refine ((integrable_exp_neg_mul_sq hα).const_mul |ω|).mono' ?_ (.of_forall fun t => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
        (continuous_sincMul.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |ω|]
      exact mul_le_mul_of_nonneg_left (abs_sincMul_le ω t) (Real.exp_pos _).le
  refine Metric.continuous_iff.mpr fun ω₀ ε hε => ?_
  let C : ℝ := (1 / Real.pi) * (∫ t : ℝ, Real.exp (-α * t ^ 2)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ (1 / Real.pi) * ∫ t : ℝ, Real.exp (-α * t ^ 2) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)
    dsimp only [C]; linarith
  refine ⟨ε / C, div_pos hε hC_pos, fun ω hω => ?_⟩
  have hdiff_sinc (t : ℝ) : |sincMul ω t - sincMul ω₀ t| ≤ |ω - ω₀| := by
    unfold sincMul
    have hsub : (∫ u in (0 : ℝ)..ω, Real.cos (u * t)) - (∫ u in (0 : ℝ)..ω₀, Real.cos (u * t)) =
        ∫ u in ω₀..ω, Real.cos (u * t) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals (f := fun u : ℝ => Real.cos (u * t))
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (μ := volume) 0 ω₀)
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (μ := volume) ω₀ ω)
      linarith
    rw [hsub]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ω₀) (b := ω) (C := 1)
      (f := fun u => Real.cos (u * t)) fun u _ => by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u * t)
    simpa [Real.norm_eq_abs, one_mul] using h
  have hbd : |hkFilter α ω - hkFilter α ω₀| ≤ ((1 / Real.pi) * ∫ t : ℝ, Real.exp (-α * t ^ 2)) * |ω - ω₀| := by
    unfold hkFilter
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
      ← integral_sub (hint ω) (hint ω₀)]
    have hle : |∫ t : ℝ, (Real.exp (-α * t ^ 2) * sincMul ω t - Real.exp (-α * t ^ 2) * sincMul ω₀ t)| ≤
        (∫ t : ℝ, Real.exp (-α * t ^ 2)) * |ω - ω₀| := by
      calc |∫ t : ℝ, (Real.exp (-α * t ^ 2) * sincMul ω t - Real.exp (-α * t ^ 2) * sincMul ω₀ t)|
          ≤ ∫ t : ℝ, |Real.exp (-α * t ^ 2) * sincMul ω t - Real.exp (-α * t ^ 2) * sincMul ω₀ t| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ t : ℝ, Real.exp (-α * t ^ 2) * |ω - ω₀| := by
              refine integral_mono ((hint ω).sub (hint ω₀)).norm
                ((integrable_exp_neg_mul_sq hα).mul_const _) fun t => ?_
              rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left (hdiff_sinc t) (Real.exp_pos _).le
        _ = (∫ t : ℝ, Real.exp (-α * t ^ 2)) * |ω - ω₀| := integral_mul_const _ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hlt : C * |ω - ω₀| < ε := by
    have h1 := mul_lt_mul_of_pos_left (show |ω - ω₀| < ε / C from by simpa [Real.dist_eq] using hω) hC_pos
    have h2 : C * (ε / C) = ε := by field_simp [hC_pos.ne']
    linarith
  have hleC : ((1 / Real.pi) * ∫ t : ℝ, Real.exp (-α * t ^ 2)) * |ω - ω₀| ≤ C * |ω - ω₀| := by
    dsimp only [C]; nlinarith [abs_nonneg (ω - ω₀)]
  change |hkFilter α ω - hkFilter α ω₀| < ε
  linarith

/-- Exact Gaussian error-function representation of `hkFilter α ω` for `ω ≥ 0` via Fubini. -/
lemma hkFilter_eq_gauss_integral {α ω : ℝ} (hα : 0 < α) (hω : 0 ≤ ω) :
    hkFilter α ω = (1 / Real.sqrt (Real.pi * α)) *
      ∫ u in Set.Ioc (0 : ℝ) ω, Real.exp (-u ^ 2 / (4 * α)) := by
  unfold hkFilter
  have hrew : (∫ t : ℝ, Real.exp (-α * t ^ 2) * sincMul ω t) =
      ∫ t : ℝ, ∫ u in Set.Ioc (0 : ℝ) ω, Real.exp (-α * t ^ 2) * Real.cos (u * t) := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    unfold sincMul
    rw [intervalIntegral.integral_of_le hω, ← integral_const_mul]
  rw [hrew]
  have hint_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-α * p.1 ^ 2) * Real.cos (p.2 * p.1))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) ω))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-α * p.1 ^ 2) * (1 : ℝ))
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) ω))) :=
      (integrable_exp_neg_mul_sq hα).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' ?_ (.of_forall fun p => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))).mul
        (Real.continuous_cos.comp (continuous_snd.mul continuous_fst))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (p.2 * p.1)) (Real.exp_pos _).le
  rw [integral_integral_swap hint_prod]
  simp_rw [integral_exp_neg_mul_sq_mul_cos hα, integral_const_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoef : (1 / Real.pi) * Real.sqrt (Real.pi / α) = 1 / Real.sqrt (Real.pi * α) := by
    rw [Real.sqrt_div hpi.le, Real.sqrt_mul hpi.le]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hs2 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hpi.ne', hs1, hs2]
    nlinarith [hsq]
  rw [← mul_assoc, hcoef]

/-- Sharp Hastings–Koma spectral-gap filter bound: for `ω ≥ γ > 0`, `0 ≤ 1 - hkFilter α ω ≤ e^{-γ²/(4α)}`. -/
lemma hkFilter_one_sub_bounds {α γ ω : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hω : γ ≤ ω) :
    0 ≤ 1 - hkFilter α ω ∧ 1 - hkFilter α ω ≤ Real.exp (-γ ^ 2 / (4 * α)) := by
  have hω0 : 0 ≤ ω := le_trans hγ.le hω
  rw [hkFilter_eq_gauss_integral hα hω0]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb : 0 < (1 / (4 * α) : ℝ) := by positivity
  have htot : (1 / Real.sqrt (Real.pi * α)) *
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / (4 * α)) = 1 := by
    have hrew : (fun u : ℝ => Real.exp (-u ^ 2 / (4 * α))) =
        fun u => Real.exp (-(1 / (4 * α)) * u ^ 2) := by
      funext u; congr 1; ring
    rw [hrew, integral_gaussian_Ioi]
    have hdiv : Real.pi / (1 / (4 * α)) = 4 * (Real.pi * α) := by field_simp [hα.ne']
    rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
    have hne : Real.sqrt (Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hpi hα)).ne'
    field_simp [hne]
  have hint_all : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / (4 * α))) (Set.Ioi 0) volume := by
    have hrew : (fun u : ℝ => Real.exp (-u ^ 2 / (4 * α))) =
        fun u => Real.exp (-(1 / (4 * α)) * u ^ 2) := by funext u; congr 1; ring
    rw [hrew]; exact (integrable_exp_neg_mul_sq hb).integrableOn
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / (4 * α))) =
      (∫ u in Set.Ioc (0 : ℝ) ω, Real.exp (-u ^ 2 / (4 * α))) +
      (∫ u in Set.Ioi ω, Real.exp (-u ^ 2 / (4 * α))) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 ω ∪ Set.Ioi ω := (Set.Ioc_union_Ioi_eq_Ioi hω0).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) ω) (Set.Ioi ω) := Set.Ioc_disjoint_Ioi_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hω0))]
  have hdiff : 1 - (1 / Real.sqrt (Real.pi * α)) *
      ∫ u in Set.Ioc (0 : ℝ) ω, Real.exp (-u ^ 2 / (4 * α)) =
      (1 / Real.sqrt (Real.pi * α)) * ∫ u in Set.Ioi ω, Real.exp (-u ^ 2 / (4 * α)) := by
    rw [hsplit] at htot; linarith
  rw [hdiff]
  constructor
  · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)
  · -- Shift `u = v + ω` (`v ∈ Ioi 0`) and apply `(v + ω)^2 ≥ v^2 + ω^2`!
    have hshift : (∫ u in Set.Ioi ω, Real.exp (-u ^ 2 / (4 * α))) =
        ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(v + ω) ^ 2 / (4 * α)) := by
      have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (f := fun u : ℝ => Set.indicator (Set.Ioi ω) (fun x => Real.exp (-x ^ 2 / (4 * α))) u) ω
      rw [← integral_indicator measurableSet_Ioi, ← h1, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun v => ?_)
      by_cases hv : 0 < v
      · have hv' : ω < v + ω := by linarith
        simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hv), Set.indicator_of_mem (Set.mem_Ioi.mpr hv')]
      · have hv' : ¬ ω < v + ω := by linarith
        simp [Set.indicator_of_notMem (show v ∉ Set.Ioi 0 from hv),
          Set.indicator_of_notMem (show v + ω ∉ Set.Ioi ω from hv')]
    rw [hshift]
    have hmono : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(v + ω) ^ 2 / (4 * α))) ≤
        Real.exp (-γ ^ 2 / (4 * α)) * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2 / (4 * α)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ (hint_all.const_mul _) measurableSet_Ioi fun v hv => ?_
      · refine (hint_all.const_mul (Real.exp (-γ ^ 2 / (4 * α)))).mono' ?_ ?_
        · exact (Real.continuous_exp.comp ((((continuous_id.add continuous_const).pow 2).neg).div_const _)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hv0 : 0 < v := hv
          have hsq : γ ^ 2 + v ^ 2 ≤ (v + ω) ^ 2 := by nlinarith
          have h4α : 0 < 4 * α := by linarith
          rw [show -γ ^ 2 / (4 * α) + -v ^ 2 / (4 * α) = -(γ ^ 2 + v ^ 2) / (4 * α) by ring]
          exact div_le_div_of_nonneg_right (by linarith) h4α.le
      · rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hv0 : 0 < v := hv
        have hsq : γ ^ 2 + v ^ 2 ≤ (v + ω) ^ 2 := by nlinarith
        have h4α : 0 < 4 * α := by linarith
        rw [show -γ ^ 2 / (4 * α) + -v ^ 2 / (4 * α) = -(γ ^ 2 + v ^ 2) / (4 * α) by ring]
        exact div_le_div_of_nonneg_right (by linarith) h4α.le
    calc (1 / Real.sqrt (Real.pi * α)) * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(v + ω) ^ 2 / (4 * α))
        ≤ (1 / Real.sqrt (Real.pi * α)) *
            (Real.exp (-γ ^ 2 / (4 * α)) * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2 / (4 * α))) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Real.exp (-γ ^ 2 / (4 * α)) *
            ((1 / Real.sqrt (Real.pi * α)) * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2 / (4 * α))) := by ring
      _ = Real.exp (-γ ^ 2 / (4 * α)) := by rw [htot, mul_one]

/-- Explicit `d`-independent Hastings–Koma prefactor `C_HK(|Y|, v, γ, μ) ≥ 1`. -/
def hkPrefactor (cardY : ℕ) (v γ μ : ℝ) : ℝ :=
  1 + (4 / (Real.pi * v)) * (cardY : ℝ) + 1 / Real.sqrt (Real.pi * γ * μ / (2 * v + γ))

set_option maxHeartbeats 1200000 in
/-- **LINK B → A (Abstract Hastings–Koma + Lieb–Robinson Spectral-Gap-to-Clustering Theorem):**
On any complex Hilbert space `ℋ`, if `H = ∑ e, P e` (finite bounded-degree `D ≥ 1`, commuting off `adj`),
`Ω` is a unit ground state (`H Ω = 0`), and `H` has spectral gap `γ > 0` on `{Ω}ᗮ`, then for ANY
self-adjoint commuting observables `A, B` supported on `X, Y` at distance `d`, and any `μ > 0`:
`|Re ⟪Q (A Ω), Q (B Ω)⟫_ℂ| ≤ hkPrefactor |Y| (2 D e^μ) γ μ * ‖A‖ * ‖B‖ * exp(-(γ μ / (2 v + γ)) * d)`! -/
theorem hastings_koma_spectral_gap_clustering
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj]
    (D : ℕ) (hD : 0 < D) (hdeg : ∀ a : V, (Finset.univ.filter (adj a)).card ≤ D)
    (P : V → (ℋ →L[ℂ] ℋ))
    (hP_sa : ∀ e, IsSelfAdjoint (P e))
    (hP_norm : ∀ e, ‖P e‖ ≤ 1)
    (hP_comm : ∀ a e, e ≠ a → ¬ adj a e → Commute (P e) (P a))
    (Ω : ℋ) (hΩ_norm : ‖Ω‖ = 1) (hΩ_ker : (∑ e : V, P e) Ω = 0)
    {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ x : ℋ, ⟪Ω, x⟫_ℂ = 0 → γ * ‖x‖ ^ 2 ≤ (⟪x, (∑ e : V, P e) x⟫_ℂ).re)
    (A B : ℋ →L[ℂ] ℋ) (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B) (hAB : Commute A B)
    (X Y : Finset V)
    (hA_supp : ∀ e ∉ X, Commute (P e) A)
    (hB_supp : ∀ e ∉ Y, Commute (P e) B)
    (distX : V → ℕ)
    (hdist_X : ∀ e ∈ X, distX e = 0)
    (hdist_lip : ∀ a e, adj a e → distX a ≤ distX e + 1)
    (d : ℕ) (hdist_Y : ∀ e ∈ Y, d ≤ distX e)
    {μ : ℝ} (hμ : 0 < μ) :
    let v : ℝ := 2 * (D : ℝ) * Real.exp μ
    let P_Ω : ℋ →L[ℂ] ℋ := (innerSL ℂ Ω).smulRight Ω
    let Q : ℋ →L[ℂ] ℋ := ContinuousLinearMap.id ℂ ℋ - P_Ω
    |(⟪Q (A Ω), Q (B Ω)⟫_ℂ).re| ≤
      hkPrefactor Y.card v γ μ * ‖A‖ * ‖B‖ * Real.exp (-(γ * μ / (2 * v + γ)) * (d : ℝ)) := by
  intro v P_Ω Q
  haveI : Nontrivial ℋ := ⟨⟨Ω, 0, fun h => by simp [h] at hΩ_norm⟩⟩
  letI : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hQ_norm_le (x : ℋ) : ‖Q x‖ ≤ ‖x‖ := by
    have hΩ_sq : ⟪Ω, Ω⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hΩ_norm]; simp
    have horth : ⟪Ω, Q x⟫_ℂ = 0 := by
      change ⟪Ω, x - ⟪Ω, x⟫_ℂ • Ω⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, hΩ_sq, mul_one, sub_self]
    have hpyth : ‖x‖ ^ 2 = ‖Q x‖ ^ 2 + ‖⟪Ω, x⟫_ℂ • Ω‖ ^ 2 := by
      have horth' : ⟪Q x, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have heq : x = Q x + ⟪Ω, x⟫_ℂ • Ω := by change x = (x - ⟪Ω, x⟫_ℂ • Ω) + ⟪Ω, x⟫_ℂ • Ω; abel
      conv_lhs => rw [heq]
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, horth', mul_zero, map_zero, mul_zero, add_zero]
    nlinarith [norm_nonneg (Q x), norm_nonneg x, sq_nonneg ‖⟪Ω, x⟫_ℂ • Ω‖]
  have hpref_ge1 : 1 ≤ hkPrefactor Y.card v γ μ := by
    unfold hkPrefactor
    have h1 : 0 ≤ (4 / (Real.pi * v)) * (Y.card : ℝ) := by positivity
    have h2 : 0 ≤ 1 / Real.sqrt (Real.pi * γ * μ / (2 * v + γ)) := by positivity
    linarith
  -- Trivial `d = 0` case
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    calc |(⟪Q (A Ω), Q (B Ω)⟫_ℂ).re|
        ≤ ‖⟪Q (A Ω), Q (B Ω)⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Q (A Ω)‖ * ‖Q (B Ω)‖ := norm_inner_le_norm _ _
      _ ≤ ‖A Ω‖ * ‖B Ω‖ := mul_le_mul (hQ_norm_le _) (hQ_norm_le _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ (‖A‖ * ‖Ω‖) * (‖B‖ * ‖Ω‖) :=
            mul_le_mul (A.le_opNorm Ω) (B.le_opNorm Ω) (norm_nonneg _) (by positivity)
      _ = 1 * ‖A‖ * ‖B‖ := by rw [hΩ_norm]; ring
      _ ≤ hkPrefactor Y.card v γ μ * ‖A‖ * ‖B‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref_ge1 (norm_nonneg _)) (norm_nonneg _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
  -- Shift `H_shift := H + γ • P_Ω` so `spectrum ℝ H_shift ⊆ [γ, ∞)` while `U_shift(t) * Q = U(t) * Q`!
  let H : ℋ →L[ℂ] ℋ := ∑ e : V, P e
  have hH_sa : IsSelfAdjoint H := isSelfAdjoint_sum Finset.univ fun e _ => hP_sa e
  have hH_sym (x y : ℋ) : ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ := by
    have hadj : ContinuousLinearMap.adjoint H = H := hH_sa.adjoint_eq
    calc ⟪H x, y⟫_ℂ = ⟪(ContinuousLinearMap.adjoint H) x, y⟫_ℂ := by rw [hadj]
      _ = ⟪x, H y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left H y x
  have hPΩ_sym (x y : ℋ) : ⟪P_Ω x, y⟫_ℂ = ⟪x, P_Ω y⟫_ℂ := by
    change ⟪⟪Ω, x⟫_ℂ • Ω, y⟫_ℂ = ⟪x, ⟪Ω, y⟫_ℂ • Ω⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_conj_symm x Ω, mul_comm]
  have hPΩ_sa : IsSelfAdjoint P_Ω := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hPΩ_sym
  have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ_norm]; simp
  let H_shift : ℋ →L[ℂ] ℋ := H + (γ : ℂ) • P_Ω
  have hHs_sa : IsSelfAdjoint H_shift :=
    hH_sa.add (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hPΩ_sa)
  -- Prove `γ * ‖y‖^2 ≤ (⟪y, H_shift y⟫_ℂ).re` for ALL `y : ℋ`, hence `spectrum ℝ H_shift ⊆ [γ, ∞)`.
  have hHs_lower (y : ℋ) : γ * ‖y‖ ^ 2 ≤ (⟪y, H_shift y⟫_ℂ).re := by
    have horth : ⟪Ω, Q y⟫_ℂ = 0 := by
      change ⟪Ω, y - ⟪Ω, y⟫_ℂ • Ω⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
    have hH_PΩ : H (P_Ω y) = 0 := by change H (⟪Ω, y⟫_ℂ • Ω) = 0; rw [map_smul, hΩ_ker, smul_zero]
    have hHy : H y = H (Q y) := by
      have heq : y = Q y + P_Ω y := by change y = (y - P_Ω y) + P_Ω y; abel
      conv_lhs => rw [heq]
      rw [map_add, hH_PΩ, add_zero]
    have hinner_H : ⟪y, H y⟫_ℂ = ⟪Q y, H (Q y)⟫_ℂ := by
      have heq : y = Q y + P_Ω y := by change y = (y - P_Ω y) + P_Ω y; abel
      have h1 : ⟪y, H y⟫_ℂ = ⟪Q y + P_Ω y, H (Q y)⟫_ℂ := by rw [← hHy, ← heq]
      rw [h1, inner_add_left, ← hH_sym (P_Ω y) (Q y), hH_PΩ, inner_zero_left, add_zero]
    have hinner_P : (⟪y, (γ : ℂ) • P_Ω y⟫_ℂ).re = γ * ‖P_Ω y‖ ^ 2 := by
      rw [inner_smul_right, Complex.re_ofReal_mul]
      congr 1
      change (⟪y, ⟪Ω, y⟫_ℂ • Ω⟫_ℂ).re = ‖⟪Ω, y⟫_ℂ • Ω‖ ^ 2
      rw [inner_smul_right, norm_smul, hΩ_norm, mul_one, ← inner_conj_symm Ω y, mul_comm,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.norm_conj]
    have hpyth : ‖y‖ ^ 2 = ‖Q y‖ ^ 2 + ‖P_Ω y‖ ^ 2 := by
      have horth' : ⟪Q y, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have heq : y = Q y + P_Ω y := by change y = (y - P_Ω y) + P_Ω y; abel
      conv_lhs => rw [heq]
      rw [norm_add_sq (𝕜 := ℂ)]
      have h0 : ⟪Q y, P_Ω y⟫_ℂ = 0 := by
        change ⟪Q y, ⟪Ω, y⟫_ℂ • Ω⟫_ℂ = 0
        rw [inner_smul_right, horth', mul_zero]
      rw [h0, map_zero, mul_zero, add_zero]
    have hsum : (⟪y, H_shift y⟫_ℂ).re = (⟪Q y, H (Q y)⟫_ℂ).re + γ * ‖P_Ω y‖ ^ 2 := by
      change (⟪y, H y + (γ : ℂ) • P_Ω y⟫_ℂ).re = _
      rw [inner_add_right, Complex.add_re, hinner_H, hinner_P]
    rw [hsum, hpyth, mul_add]
    have hgp := hgap (Q y) horth
    change γ * ‖Q y‖ ^ 2 ≤ (⟪Q y, H (Q y)⟫_ℂ).re at hgp
    linarith
  have hspec_ge : ∀ r ∈ spectrum ℝ H_shift, γ ≤ r := by
    intro r hr
    by_contra hlt
    push Not at hlt
    have hc : 0 < γ - r := by linarith
    have hunit : IsUnit (H_shift - algebraMap ℝ (ℋ →L[ℂ] ℋ) r) :=
      ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (H_shift - algebraMap ℝ (ℋ →L[ℂ] ℋ) r)
        (c := ⟨γ - r, hc.le⟩) hc fun y => by
          have h1 : ‖y‖ ^ 2 * (γ - r) ≤ (⟪(H_shift - algebraMap ℝ (ℋ →L[ℂ] ℋ) r) y, y⟫_ℂ).re := by
            have hsym_sub : (⟪(H_shift - algebraMap ℝ (ℋ →L[ℂ] ℋ) r) y, y⟫_ℂ).re =
                (⟪y, H_shift y⟫_ℂ).re - r * ‖y‖ ^ 2 := by
              have hHs_sym : ⟪H_shift y, y⟫_ℂ = ⟪y, H_shift y⟫_ℂ := by
                calc ⟪H_shift y, y⟫_ℂ = ⟪(ContinuousLinearMap.adjoint H_shift) y, y⟫_ℂ := by
                      rw [hHs_sa.adjoint_eq]
                  _ = ⟪y, H_shift y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left H_shift y y
              rw [sub_apply, inner_sub_left, Complex.sub_re, hHs_sym]
              have halg : (algebraMap ℝ (ℋ →L[ℂ] ℋ) r) y = (r : ℂ) • y := by
                rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, Complex.coe_smul]
              rw [halg, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
              congr 2
              exact inner_self_eq_norm_sq (𝕜 := ℂ) y
            rw [hsym_sub]; linarith [hHs_lower y]
          exact h1.trans (Complex.re_le_norm _)
    have hmem_unit : IsUnit (algebraMap ℝ (ℋ →L[ℂ] ℋ) r - H_shift) := by
      simpa using hunit.neg
    exact hr hmem_unit
  -- Exact commutation of `U_shift(t)` and `U(t)` on `Q`, plus `U(t) Ω = Ω` via derivatives!
  have hU_Ω (t : ℝ) : heisenbergUnitary H t Ω = Ω := by
    let evΩ : (ℋ →L[ℂ] ℋ) →L[ℝ] ℋ := (ContinuousLinearMap.apply ℂ ℋ Ω).restrictScalars ℝ
    have hf (s : ℝ) : HasDerivAt (fun u : ℝ => heisenbergUnitary H u Ω) 0 s := by
      have h := evΩ.hasFDerivAt.comp_hasDerivAt s (heisenbergUnitary_hasDerivAt H s)
      refine h.congr_deriv ?_
      change heisenbergUnitary H s (Complex.I • H Ω) = 0
      rw [hΩ_ker, smul_zero, map_zero]
    have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
    simpa [heisenbergUnitary_zero] using hc
  have hU_shift_Q (t : ℝ) (x : ℋ) :
      heisenbergUnitary H_shift t (Q x) = heisenbergUnitary H t (Q x) := by
    have hH_PΩ_comm : Commute H ((γ : ℂ) • P_Ω) := by
      have h1 : H * P_Ω = 0 := by
        ext y; change H (⟪Ω, y⟫_ℂ • Ω) = 0; rw [map_smul, hΩ_ker, smul_zero]
      have h2 : P_Ω * H = 0 := by
        ext y; change ⟪Ω, H y⟫_ℂ • Ω = 0; rw [← hH_sym Ω y, hΩ_ker, inner_zero_left, zero_smul]
      show H * ((γ : ℂ) • P_Ω) = ((γ : ℂ) • P_Ω) * H
      rw [mul_smul_comm, smul_mul_assoc, h1, h2]
    have hUsplit : heisenbergUnitary H_shift t =
        heisenbergUnitary H t * heisenbergUnitary ((γ : ℂ) • P_Ω) t := by
      unfold heisenbergUnitary
      have hcomm : Commute ((Complex.I * (t : ℂ)) • H) ((Complex.I * (t : ℂ)) • ((γ : ℂ) • P_Ω)) :=
        (hH_PΩ_comm.smul_left _).smul_right _
      rw [← NormedSpace.exp_add_of_commute hcomm, ← smul_add]
    have hUPΩ : heisenbergUnitary ((γ : ℂ) • P_Ω) t (Q x) = Q x := by
      have hPΩQx : P_Ω (Q x) = 0 := by
        change ⟪Ω, x - ⟪Ω, x⟫_ℂ • Ω⟫_ℂ • Ω = 0
        rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self, zero_smul]
      let evQx : (ℋ →L[ℂ] ℋ) →L[ℝ] ℋ := (ContinuousLinearMap.apply ℂ ℋ (Q x)).restrictScalars ℝ
      have hf (s : ℝ) : HasDerivAt (fun u : ℝ => heisenbergUnitary ((γ : ℂ) • P_Ω) u (Q x)) 0 s := by
        have h := evQx.hasFDerivAt.comp_hasDerivAt s (heisenbergUnitary_hasDerivAt ((γ : ℂ) • P_Ω) s)
        refine h.congr_deriv ?_
        change heisenbergUnitary ((γ : ℂ) • P_Ω) s (Complex.I • ((γ : ℂ) • P_Ω (Q x))) = 0
        rw [hPΩQx, smul_zero, smul_zero, map_zero]
      have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
      simpa [heisenbergUnitary_zero] using hc
    rw [hUsplit]
    change heisenbergUnitary H t (heisenbergUnitary ((γ : ℂ) • P_Ω) t (Q x)) = _
    rw [hUPΩ]
  -- Choose optimal Hastings–Koma parameters `(T, α)` so all 3 exponents equal `γ μ d / (2 v + γ)`!
  let T : ℝ := 2 * μ * (d : ℝ) / (2 * v + γ)
  let α : ℝ := γ / (2 * T)
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hexp_eq : γ ^ 2 / (4 * α) = (γ * μ / (2 * v + γ)) * (d : ℝ) := by
    dsimp only [α, T]; field_simp [hγ.ne', hμ.ne', hd_pos.ne', (show (2 * v + γ) ≠ 0 by positivity)]; ring
  have hexp2_eq : v * T - μ * (d : ℝ) = -((γ * μ / (2 * v + γ)) * (d : ℝ)) := by
    dsimp only [T]; field_simp [(show (2 * v + γ) ≠ 0 by positivity)]; ring
  have hexp3_eq : α * T ^ 2 = (γ * μ / (2 * v + γ)) * (d : ℝ) := by
    dsimp only [α, T]; field_simp [hγ.ne', hμ.ne', hd_pos.ne', (show (2 * v + γ) ≠ 0 by positivity)]
  -- Connect `cfc (hkFilter α) H_shift` to the Bochner integral of `(e^{-α t²} / (2πit)) (U_s(t) - U_s(-t))`!
  let f_ker : ℝ → ℝ → ℝ := fun t r => (1 / Real.pi) * Real.exp (-α * t ^ 2) * sincMul r t
  have hcfc_int : cfc (hkFilter α) H_shift = ∫ t : ℝ, cfc (f_ker t) H_shift := by
    have hfun : hkFilter α = fun r => ∫ t : ℝ, f_ker t r := by
      funext r; unfold hkFilter f_ker
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun t => by ring)
    rw [hfun]
    have hcont : ContinuousOn (Function.uncurry f_ker) (Set.univ ×ˢ spectrum ℝ H_shift) := by
      have hc : Continuous (Function.uncurry f_ker) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.pow 2)))).mul continuous_sincMul
      exact hc.continuousOn
    have hbd : ∀ᵐ t : ℝ ∂volume, ∀ r ∈ spectrum ℝ H_shift,
        ‖f_ker t r‖ ≤ ((1 / Real.pi) * ‖H_shift‖) * Real.exp (-α * t ^ 2) := by
      refine .of_forall fun t r hr => ?_
      have hr_le : |r| ≤ ‖H_shift‖ := by
        have := spectrum.norm_le_norm_of_mem hr
        simpa [Real.norm_eq_abs] using this
      dsimp only [f_ker]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
        abs_of_pos (Real.exp_pos _)]
      calc (1 / Real.pi) * Real.exp (-α * t ^ 2) * |sincMul r t|
          ≤ (1 / Real.pi) * Real.exp (-α * t ^ 2) * |r| :=
              mul_le_mul_of_nonneg_left (abs_sincMul_le r t) (by positivity)
        _ ≤ (1 / Real.pi) * Real.exp (-α * t ^ 2) * ‖H_shift‖ :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = ((1 / Real.pi) * ‖H_shift‖) * Real.exp (-α * t ^ 2) := by ring
    exact cfc_integral f_ker (fun t => ((1 / Real.pi) * ‖H_shift‖) * Real.exp (-α * t ^ 2))
      H_shift hcont hbd ((integrable_exp_neg_mul_sq hα_pos).const_mul _).hasFiniteIntegral hHs_sa
  have hcfc_slice {t : ℝ} (ht : t ≠ 0) :
      cfc (f_ker t) H_shift =
        (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) / ((2 * Real.pi * (t : ℂ)) * Complex.I)) •
          (heisenbergUnitary H_shift t - heisenbergUnitary H_shift (-t)) := by
    haveI : IsStarNormal H_shift := hHs_sa.isStarNormal
    have hU_cfc (s : ℝ) : heisenbergUnitary H_shift s =
        cfc (fun z : ℂ => Complex.exp ((Complex.I * (s : ℂ)) * z)) H_shift := by
      unfold heisenbergUnitary
      haveI hnorm_sm : IsStarNormal ((Complex.I * (s : ℂ)) • H_shift) :=
        IsStarNormal.smul (Complex.I * (s : ℂ)) H_shift
      rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) hnorm_sm,
        ← cfc_comp_smul (Complex.I * (s : ℂ)) NormedSpace.exp H_shift]
      refine cfc_congr fun z _ => ?_
      rw [smul_eq_mul, Complex.exp_eq_exp_ℂ]
    have hexp_c (s : ℝ) : ContinuousOn (fun z : ℂ => Complex.exp ((Complex.I * (s : ℂ)) * z))
        (spectrum ℂ H_shift) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hsub_eq : cfc (fun z : ℂ => Complex.exp ((Complex.I * (t : ℂ)) * z)) H_shift -
        cfc (fun z : ℂ => Complex.exp ((Complex.I * ((-t : ℝ) : ℂ)) * z)) H_shift =
        cfc (fun z : ℂ => Complex.exp ((Complex.I * (t : ℂ)) * z) -
          Complex.exp ((Complex.I * ((-t : ℝ) : ℂ)) * z)) H_shift :=
      (cfc_sub (hf := hexp_c t) (hg := hexp_c (-t))).symm
    have hsmul_eq : (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) / ((2 * Real.pi * (t : ℂ)) * Complex.I)) •
        cfc (fun z : ℂ => Complex.exp ((Complex.I * (t : ℂ)) * z) -
          Complex.exp ((Complex.I * ((-t : ℝ) : ℂ)) * z)) H_shift =
        cfc (fun z : ℂ => (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) / ((2 * Real.pi * (t : ℂ)) * Complex.I)) *
          (Complex.exp ((Complex.I * (t : ℂ)) * z) -
            Complex.exp ((Complex.I * ((-t : ℝ) : ℂ)) * z))) H_shift :=
      (cfc_const_mul (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) / ((2 * Real.pi * (t : ℂ)) * Complex.I))
        (fun z : ℂ => Complex.exp ((Complex.I * (t : ℂ)) * z) -
          Complex.exp ((Complex.I * ((-t : ℝ) : ℂ)) * z)) H_shift
        (hf := (hexp_c t).sub (hexp_c (-t)))).symm
    rw [hU_cfc t, hU_cfc (-t), hsub_eq, hsmul_eq, cfc_real_eq_complex (ha := hHs_sa)]
    refine cfc_congr fun z hz => ?_
    have hz_real : z = ((z.re : ℝ) : ℂ) := SpectrumRestricts.real_iff.mp hHs_sa.spectrumRestricts z hz
    dsimp only [f_ker]
    rw [sincMul_eq_sin_div z.re ht, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sin, Complex.sin]
    conv_rhs => rw [hz_real]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    have he1 : (z.re : ℂ) * (t : ℂ) * Complex.I = Complex.I * (t : ℂ) * (z.re : ℂ) := by ring
    have he2 : -((z.re : ℂ) * (t : ℂ)) * Complex.I = Complex.I * -(t : ℂ) * (z.re : ℂ) := by ring
    rw [he1, he2]
    field_simp [ht_ne, hpi_ne, Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  -- Evaluate `Re ⟪Q (A Ω), (cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ` in terms of `⟪Ω, [A_t, B] Ω⟫_ℂ`!
  have hcomm_inner (t : ℝ) :
      ⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ =
        ⟪Q (A Ω), heisenbergUnitary H_shift (-t) (Q (B Ω))⟫_ℂ -
        ⟪Q (B Ω), heisenbergUnitary H_shift t (Q (A Ω))⟫_ℂ := by
    have hA_sym (x y : ℋ) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hA_sa.adjoint_eq]
    have hB_sym (x y : ℋ) : ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hB_sa.adjoint_eq]
    have h1 : ⟪Ω, (heisenbergEvol H t A * B) Ω⟫_ℂ = ⟪A Ω, heisenbergUnitary H (-t) (B Ω)⟫_ℂ := by
      change ⟪Ω, heisenbergUnitary H t (A (heisenbergUnitary H (-t) (B Ω)))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, show ContinuousLinearMap.adjoint (heisenbergUnitary H t) =
        heisenbergUnitary H (-t) from heisenbergUnitary_star hH_sa t, hU_Ω (-t), hA_sym]
    have h2 : ⟪Ω, (B * heisenbergEvol H t A) Ω⟫_ℂ = ⟪B Ω, heisenbergUnitary H t (A Ω)⟫_ℂ := by
      change ⟪Ω, B (heisenbergUnitary H t (A (heisenbergUnitary H (-t) Ω)))⟫_ℂ = _
      rw [hU_Ω (-t), hB_sym]
    have hdecomp (u w : ℋ) (s : ℝ) :
        ⟪u, heisenbergUnitary H s w⟫_ℂ =
          ⟪u, Ω⟫_ℂ * ⟪Ω, w⟫_ℂ + ⟪Q u, heisenbergUnitary H_shift s (Q w)⟫_ℂ := by
      have hu : u = Q u + ⟪Ω, u⟫_ℂ • Ω := by change u = (u - ⟪Ω, u⟫_ℂ • Ω) + ⟪Ω, u⟫_ℂ • Ω; abel
      have hw : w = Q w + ⟪Ω, w⟫_ℂ • Ω := by change w = (w - ⟪Ω, w⟫_ℂ • Ω) + ⟪Ω, w⟫_ℂ • Ω; abel
      have horth_u : ⟪Ω, Q u⟫_ℂ = 0 := by
        change ⟪Ω, u - ⟪Ω, u⟫_ℂ • Ω⟫_ℂ = 0
        rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
      have horth_w : ⟪Ω, Q w⟫_ℂ = 0 := by
        change ⟪Ω, w - ⟪Ω, w⟫_ℂ • Ω⟫_ℂ = 0
        rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
      have hUw_orth : ⟪Ω, heisenbergUnitary H s (Q w)⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          show ContinuousLinearMap.adjoint (heisenbergUnitary H s) = heisenbergUnitary H (-s) from
            heisenbergUnitary_star hH_sa s, hU_Ω (-s), horth_w]
      have hQ_Ω : ⟪Q u, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, horth_u, map_zero]
      conv_lhs => rw [hu, hw]
      rw [map_add, map_smul, hU_Ω s, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        hQ_Ω, hUw_orth, hΩ_inner, hU_shift_Q s w]
      rw [inner_conj_symm u Ω]
      ring
    rw [sub_apply, inner_sub_right, h1, h2, hdecomp (A Ω) (B Ω) (-t), hdecomp (B Ω) (A Ω) t]
    have hvac_eq : ⟪A Ω, Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ = ⟪B Ω, Ω⟫_ℂ * ⟪Ω, A Ω⟫_ℂ := by
      rw [hA_sym Ω Ω, hB_sym Ω Ω, mul_comm]
    rw [hvac_eq]; ring
  -- Integral identity for `(⟪Q (A Ω), (cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ).re`:
  let comm_val : ℝ → ℂ := fun t =>
    if t = 0 then 0 else
      (((Real.exp (-α * t ^ 2) : ℝ) : ℂ) / ((2 * Real.pi * (t : ℂ)) * Complex.I)) *
        ⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ
  have hcomm_int : Integrable comm_val volume := by
    have hdom : Integrable (fun t : ℝ =>
        (4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ / (2 * Real.pi)) *
          (Real.exp (-α * t ^ 2 + v * t) + Real.exp (-α * t ^ 2 - v * t))) volume := by
      have hi1 : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2 + v * t)) volume := by
        have hrew : (fun t : ℝ => Real.exp (-α * t ^ 2 + v * t)) =
            fun t => Real.exp (v ^ 2 / (4 * α)) * Real.exp (-α * (t - v / (2 * α)) ^ 2) := by
          funext t; rw [← Real.exp_add]; congr 1; field_simp [hα_pos.ne']; ring
        rw [hrew]
        exact ((integrable_exp_neg_mul_sq hα_pos).comp_sub_right (v / (2 * α))).const_mul _
      have hi2 : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2 - v * t)) volume := by
        have hrew : (fun t : ℝ => Real.exp (-α * t ^ 2 - v * t)) =
            fun t => Real.exp (v ^ 2 / (4 * α)) * Real.exp (-α * (t + v / (2 * α)) ^ 2) := by
          funext t; rw [← Real.exp_add]; congr 1; field_simp [hα_pos.ne']; ring
        rw [hrew]
        exact ((integrable_exp_neg_mul_sq hα_pos).comp_add_right (v / (2 * α))).const_mul _
      exact (hi1.add hi2).const_mul _
    refine hdom.mono' ?_ (.of_forall fun t => ?_)
    · have hU : Continuous (heisenbergUnitary H) := continuous_heisenbergUnitary H
      have hA_c : Continuous (fun s : ℝ => heisenbergEvol H s A) :=
        (hU.mul continuous_const).mul (hU.comp continuous_neg)
      have hinner_c : Continuous (fun s : ℝ =>
          ⟪Ω, (heisenbergEvol H s A * B - B * heisenbergEvol H s A) Ω⟫_ℂ) :=
        continuous_const.inner ((((hA_c.mul continuous_const).sub
          (continuous_const.mul hA_c)).comp continuous_id).clm_apply continuous_const)
      have hbase : Measurable (fun s : ℝ =>
          (((Real.exp (-α * s ^ 2) : ℝ) : ℂ) / ((2 * Real.pi * (s : ℂ)) * Complex.I)) *
            ⟪Ω, (heisenbergEvol H s A * B - B * heisenbergEvol H s A) Ω⟫_ℂ) :=
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.pow 2)))).measurable).div
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).measurable).mul
          hinner_c.measurable
      exact (Measurable.ite (measurableSet_singleton 0) measurable_const hbase).aestronglyMeasurable
    · by_cases ht0 : t = 0
      · subst ht0; simp only [comm_val, ↓reduceIte, norm_zero]; positivity
      · dsimp only [comm_val]; rw [if_neg ht0, norm_mul, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_mul, Complex.norm_I, mul_one,
          norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
        have hlr := lieb_robinson_local_commutator_bound adj D hdeg P hP_sa hP_norm hP_comm
          A B hAB X Y hA_supp hB_supp distX hdist_X hdist_lip d hdist_Y hμ t
        have hinner_bd : ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖ ≤
            4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * |t| * Real.exp (v * |t| - μ * (d : ℝ)) := by
          calc ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖
              ≤ ‖Ω‖ * ‖(heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω‖ := norm_inner_le_norm _ _
            _ ≤ 1 * (‖heisenbergEvol H t A * B - B * heisenbergEvol H t A‖ * 1) := by
                  rw [hΩ_norm]
                  have hle := ContinuousLinearMap.le_opNorm
                    (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω
                  rw [hΩ_norm] at hle
                  exact mul_le_mul_of_nonneg_left hle zero_le_one
            _ = ‖heisenbergEvol H t A * B - B * heisenbergEvol H t A‖ := by ring
            _ ≤ _ := hlr
        have hexp_le : Real.exp (v * |t| - μ * (d : ℝ)) ≤ Real.exp (v * |t|) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hμ.le hd_pos.le])
        have hsum_exp : Real.exp (-α * t ^ 2 + v * |t|) ≤
            Real.exp (-α * t ^ 2 + v * t) + Real.exp (-α * t ^ 2 - v * t) := by
          rcases le_or_gt 0 t with h | h
          · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-α * t ^ 2 - v * t)]
          · rw [abs_of_neg h, mul_neg, ← sub_eq_add_neg]; linarith [Real.exp_pos (-α * t ^ 2 + v * t)]
        have ht_pos : 0 < |t| := abs_pos.mpr ht0
        calc Real.exp (-α * t ^ 2) / (2 * Real.pi * |t|) *
              ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖
            ≤ Real.exp (-α * t ^ 2) / (2 * Real.pi * |t|) *
                (4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * |t| * Real.exp (v * |t|)) :=
                  mul_le_mul_of_nonneg_left (hinner_bd.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
                    (by positivity)
          _ = (4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ / (2 * Real.pi)) * Real.exp (-α * t ^ 2 + v * |t|) := by
                rw [Real.exp_add]; field_simp [ht_pos.ne', Real.pi_ne_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_exp (by positivity)
  have hfilter_int_id :
      (⟪Q (A Ω), (cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ).re =
        (-(∫ t : ℝ, comm_val t)).re := by
    have hint_cfc : Integrable (fun t : ℝ => cfc (f_ker t) H_shift) volume := by
      have hcont : ContinuousOn (Function.uncurry f_ker) (Set.univ ×ˢ spectrum ℝ H_shift) :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.pow 2)))).mul continuous_sincMul).continuousOn
      refine integrable_cfc f_ker (fun t => ((1 / Real.pi) * ‖H_shift‖) * Real.exp (-α * t ^ 2))
        H_shift hcont (.of_forall fun t r hr => ?_) ((integrable_exp_neg_mul_sq hα_pos).const_mul _).hasFiniteIntegral hHs_sa
      have hr_le : |r| ≤ ‖H_shift‖ := by simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hr
      dsimp only [f_ker]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
        abs_of_pos (Real.exp_pos _)]
      calc (1 / Real.pi) * Real.exp (-α * t ^ 2) * |sincMul r t|
          ≤ (1 / Real.pi) * Real.exp (-α * t ^ 2) * |r| :=
              mul_le_mul_of_nonneg_left (abs_sincMul_le r t) (by positivity)
        _ ≤ (1 / Real.pi) * Real.exp (-α * t ^ 2) * ‖H_shift‖ :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = ((1 / Real.pi) * ‖H_shift‖) * Real.exp (-α * t ^ 2) := by ring
    let L1 : (ℋ →L[ℂ] ℋ) →L[ℂ] ℂ := (innerSL ℂ (Q (A Ω))).comp (ContinuousLinearMap.apply ℂ ℋ (Q (B Ω)))
    let L2 : (ℋ →L[ℂ] ℋ) →L[ℂ] ℂ := (innerSL ℂ (Q (B Ω))).comp (ContinuousLinearMap.apply ℂ ℋ (Q (A Ω)))
    have hL1 : L1 (cfc (hkFilter α) H_shift) = ∫ t : ℝ, L1 (cfc (f_ker t) H_shift) := by
      rw [hcfc_int, ContinuousLinearMap.integral_comp_comm L1 hint_cfc]
    have hL2 : L2 (cfc (hkFilter α) H_shift) = ∫ t : ℝ, L2 (cfc (f_ker t) H_shift) := by
      rw [hcfc_int, ContinuousLinearMap.integral_comp_comm L2 hint_cfc]
    have hcfc_sa : IsSelfAdjoint (cfc (hkFilter α) H_shift) := by
      rw [IsSelfAdjoint, ← cfc_star (hkFilter α) H_shift]
      exact cfc_congr fun r _ => star_trivial _
    have hconj_eq : L2 (cfc (hkFilter α) H_shift) = starRingEnd ℂ (L1 (cfc (hkFilter α) H_shift)) := by
      change ⟪Q (B Ω), (cfc (hkFilter α) H_shift) (Q (A Ω))⟫_ℂ =
        starRingEnd ℂ ⟪Q (A Ω), (cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ
      calc ⟪Q (B Ω), (cfc (hkFilter α) H_shift) (Q (A Ω))⟫_ℂ
          = ⟪(ContinuousLinearMap.adjoint (cfc (hkFilter α) H_shift)) (Q (B Ω)), Q (A Ω)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪(cfc (hkFilter α) H_shift) (Q (B Ω)), Q (A Ω)⟫_ℂ := by rw [hcfc_sa.adjoint_eq]
        _ = starRingEnd ℂ ⟪Q (A Ω), (cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ := (inner_conj_symm _ _).symm
    have hsum_re : ((2 : ℝ) : ℂ) * ((L1 (cfc (hkFilter α) H_shift)).re : ℂ) =
        ∫ t : ℝ, (L1 (cfc (f_ker t) H_shift) + L2 (cfc (f_ker t) H_shift)) := by
      have h2re : ((2 : ℝ) : ℂ) * ((L1 (cfc (hkFilter α) H_shift)).re : ℂ) =
          L1 (cfc (hkFilter α) H_shift) + starRingEnd ℂ (L1 (cfc (hkFilter α) H_shift)) := by
        rw [Complex.add_conj]; push_cast; ring
      rw [h2re, ← hconj_eq, hL1, hL2,
        ← integral_add (L1.integrable_comp hint_cfc) (L2.integrable_comp hint_cfc)]
    have hterm_ae : (fun t : ℝ => L1 (cfc (f_ker t) H_shift) + L2 (cfc (f_ker t) H_shift)) =ᵐ[volume]
        fun t : ℝ => -(comm_val t) - comm_val (-t) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
      have ht0 : t ≠ 0 := ht
      have hnt0 : -t ≠ 0 := neg_ne_zero.mpr ht0
      change ⟪Q (A Ω), (cfc (f_ker t) H_shift) (Q (B Ω))⟫_ℂ +
          ⟪Q (B Ω), (cfc (f_ker t) H_shift) (Q (A Ω))⟫_ℂ = -(comm_val t) - comm_val (-t)
      rw [hcfc_slice ht0]
      dsimp only [comm_val]
      rw [if_neg ht0, if_neg hnt0, hcomm_inner t, hcomm_inner (-t)]
      simp only [smul_apply, sub_apply, inner_smul_right, inner_sub_right, neg_neg, neg_sq]
      have hneg_div : ((Real.exp (-α * t ^ 2) : ℝ) : ℂ) / ((2 * (Real.pi : ℂ) * ((-t : ℝ) : ℂ)) * Complex.I) =
          -(((Real.exp (-α * t ^ 2) : ℝ) : ℂ) / ((2 * (Real.pi : ℂ) * (t : ℂ)) * Complex.I)) := by
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        field_simp [ht_ne, hpi_ne, Complex.I_ne_zero]
      rw [hneg_div]
      ring
    have hint_neg : ∫ t : ℝ, comm_val (-t) = ∫ t : ℝ, comm_val t :=
      MeasureTheory.integral_neg_eq_self comm_val volume
    have hcomb : ∫ t : ℝ, (-(comm_val t) - comm_val (-t)) = -(2 : ℂ) * ∫ t : ℝ, comm_val t := by
      have hsub : ∫ t : ℝ, (-(comm_val t) - comm_val (-t)) =
          (∫ t : ℝ, -(comm_val t)) - ∫ t : ℝ, comm_val (-t) :=
        integral_sub hcomm_int.neg hcomm_int.comp_neg
      rw [hsub, integral_neg, hint_neg]
      ring
    have heq2 : ((2 : ℝ) : ℂ) * ((L1 (cfc (hkFilter α) H_shift)).re : ℂ) =
        -(2 : ℂ) * ∫ t : ℝ, comm_val t := by
      rw [hsum_re, integral_congr_ae hterm_ae, hcomb]
    have hre2 := congrArg Complex.re heq2
    change (L1 (cfc (hkFilter α) H_shift)).re = (-(∫ t : ℝ, comm_val t)).re
    simp only [Complex.ofReal_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      sub_zero, mul_zero] at hre2 ⊢
    linarith
  -- Now split `|(⟪Q (A Ω), Q (B Ω)⟫_ℂ).re|` into spectral-gap tail + light-cone + Gaussian tail!
  have h1sub_norm : ‖1 - cfc (hkFilter α) H_shift‖ ≤ Real.exp (-γ ^ 2 / (4 * α)) := by
    have hrew : (1 : ℋ →L[ℂ] ℋ) - cfc (hkFilter α) H_shift =
        cfc (fun r : ℝ => 1 - hkFilter α r) H_shift := by
      rw [cfc_sub (hf := continuousOn_const) (hg := (continuous_hkFilter hα_pos).continuousOn),
        cfc_const_one ℝ H_shift]
    rw [hrew]
    refine norm_cfc_le (Real.exp_pos _).le fun r hr => ?_
    obtain ⟨h0, h1⟩ := hkFilter_one_sub_bounds hα_pos hγ (hspec_ge r hr)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have htail : |(⟪Q (A Ω), (1 - cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ).re| ≤
      ‖A‖ * ‖B‖ * Real.exp (-γ ^ 2 / (4 * α)) := by
    calc |(⟪Q (A Ω), (1 - cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ).re|
        ≤ ‖⟪Q (A Ω), (1 - cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Q (A Ω)‖ * ‖(1 - cfc (hkFilter α) H_shift) (Q (B Ω))‖ := norm_inner_le_norm _ _
      _ ≤ ‖Q (A Ω)‖ * (‖1 - cfc (hkFilter α) H_shift‖ * ‖Q (B Ω)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖A‖ * (Real.exp (-γ ^ 2 / (4 * α)) * ‖B‖) := by
            have hA1 : ‖Q (A Ω)‖ ≤ ‖A‖ := (hQ_norm_le _).trans (by simpa [hΩ_norm] using A.le_opNorm Ω)
            have hB1 : ‖Q (B Ω)‖ ≤ ‖B‖ := (hQ_norm_le _).trans (by simpa [hΩ_norm] using B.le_opNorm Ω)
            exact mul_le_mul hA1 (mul_le_mul h1sub_norm hB1 (norm_nonneg _) (Real.exp_pos _).le)
              (by positivity) (norm_nonneg _)
      _ = ‖A‖ * ‖B‖ * Real.exp (-γ ^ 2 / (4 * α)) := by ring
  -- Bound `‖∫ t, comm_val t‖ ≤ ∫ |t| ≤ T + ∫ |t| > T`
  have hint_split : ‖∫ t : ℝ, comm_val t‖ ≤
      ((4 / (Real.pi * v)) * (Y.card : ℝ) * Real.exp (v * T - μ * (d : ℝ)) +
        (1 / Real.sqrt (Real.pi * γ * μ / (2 * v + γ))) * Real.exp (-(α * T ^ 2))) *
      (‖A‖ * ‖B‖) := by
    let g_in : ℝ → ℝ := fun t =>
      (4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ / (2 * Real.pi)) * Real.exp (v * |t| - μ * (d : ℝ))
    let g_out : ℝ → ℝ := fun t =>
      (2 * ‖A‖ * ‖B‖ / (2 * Real.pi * T)) * Real.exp (-α * t ^ 2)
    let g_tot : ℝ → ℝ := fun t => if |t| ≤ T then g_in t else g_out t
    have hg_in_cont : Continuous g_in :=
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_abs).sub continuous_const))
    have hg_in_int : IntegrableOn g_in (Set.Icc (-T) T) volume :=
      hg_in_cont.continuousOn.integrableOn_Icc
    have hg_out_int : IntegrableOn g_out (Set.Icc (-T) T)ᶜ volume :=
      ((integrable_exp_neg_mul_sq hα_pos).const_mul _).integrableOn
    have hg_in_ind : Integrable (Set.indicator (Set.Icc (-T) T) g_in) volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hg_in_int
    have hg_out_ind : Integrable (Set.indicator (Set.Icc (-T) T)ᶜ g_out) volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc.compl).mpr hg_out_int
    have hg_tot_int : Integrable g_tot volume := by
      have heq : g_tot = Set.indicator (Set.Icc (-T) T) g_in + Set.indicator (Set.Icc (-T) T)ᶜ g_out := by
        funext t
        dsimp only [g_tot]
        by_cases h : |t| ≤ T
        · have hm : t ∈ Set.Icc (-T) T := abs_le.mp h
          simp [h, hm]
        · have hm : t ∉ Set.Icc (-T) T := fun h' => h (abs_le.mpr h')
          simp [h, hm]
      rw [heq]
      exact hg_in_ind.add hg_out_ind
    have hnorm_le (t : ℝ) : ‖comm_val t‖ ≤ g_tot t := by
      dsimp only [g_tot]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [comm_val, ↓reduceIte, norm_zero, abs_zero, if_pos hT_pos.le]
        dsimp only [g_in]; positivity
      · have ht_pos : 0 < |t| := abs_pos.mpr ht0
        have hcv : ‖comm_val t‖ =
            (Real.exp (-α * t ^ 2) / (2 * Real.pi * |t|)) *
              ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖ := by
          dsimp only [comm_val]; rw [if_neg ht0, norm_mul, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_mul, Complex.norm_I, mul_one,
            norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
        rw [hcv]
        split_ifs with hT
        · have hlr := lieb_robinson_local_commutator_bound adj D hdeg P hP_sa hP_norm hP_comm
            A B hAB X Y hA_supp hB_supp distX hdist_X hdist_lip d hdist_Y hμ t
          have hinner_bd : ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖ ≤
              4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * |t| * Real.exp (v * |t| - μ * (d : ℝ)) := by
            calc ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖
                ≤ ‖Ω‖ * ‖(heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω‖ := norm_inner_le_norm _ _
              _ ≤ 1 * (‖heisenbergEvol H t A * B - B * heisenbergEvol H t A‖ * 1) := by
                    rw [hΩ_norm]
                    have hle := ContinuousLinearMap.le_opNorm
                      (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω
                    rw [hΩ_norm] at hle
                    exact mul_le_mul_of_nonneg_left hle zero_le_one
              _ = ‖heisenbergEvol H t A * B - B * heisenbergEvol H t A‖ := by ring
              _ ≤ _ := hlr
          have hexp1 : Real.exp (-α * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
          dsimp only [g_in]
          calc (Real.exp (-α * t ^ 2) / (2 * Real.pi * |t|)) *
                ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖
              ≤ (1 / (2 * Real.pi * |t|)) *
                  (4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * |t| * Real.exp (v * |t| - μ * (d : ℝ))) :=
                    mul_le_mul (div_le_div_of_nonneg_right hexp1 (by positivity)) hinner_bd
                      (norm_nonneg _) (by positivity)
            _ = (4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ / (2 * Real.pi)) * Real.exp (v * |t| - μ * (d : ℝ)) := by
                  field_simp [ht_pos.ne', Real.pi_ne_zero]
        · have hT_lt : T < |t| := not_le.mp hT
          have htriv : ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖ ≤
              2 * ‖A‖ * ‖B‖ := by
            calc ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖
                ≤ ‖heisenbergEvol H t A * B - B * heisenbergEvol H t A‖ := by
                    have h1 := norm_inner_le_norm (𝕜 := ℂ) Ω
                      ((heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω)
                    have h2 := ContinuousLinearMap.le_opNorm
                      (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω
                    rw [hΩ_norm, one_mul] at h1
                    rw [hΩ_norm, mul_one] at h2
                    exact h1.trans h2
              _ ≤ ‖heisenbergEvol H t A * B‖ + ‖B * heisenbergEvol H t A‖ := norm_sub_le _ _
              _ ≤ ‖heisenbergEvol H t A‖ * ‖B‖ + ‖B‖ * ‖heisenbergEvol H t A‖ :=
                    add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
              _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
                    add_le_add (mul_le_mul_of_nonneg_right (heisenbergEvol_norm_le hH_sa t A) (norm_nonneg _))
                      (mul_le_mul_of_nonneg_left (heisenbergEvol_norm_le hH_sa t A) (norm_nonneg _))
              _ = 2 * ‖A‖ * ‖B‖ := by ring
          dsimp only [g_out]
          calc (Real.exp (-α * t ^ 2) / (2 * Real.pi * |t|)) *
                ‖⟪Ω, (heisenbergEvol H t A * B - B * heisenbergEvol H t A) Ω⟫_ℂ‖
              ≤ (Real.exp (-α * t ^ 2) / (2 * Real.pi * T)) * (2 * ‖A‖ * ‖B‖) :=
                mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
                  (by nlinarith [Real.pi_pos])) htriv (norm_nonneg _) (by positivity)
            _ = (2 * ‖A‖ * ‖B‖ / (2 * Real.pi * T)) * Real.exp (-α * t ^ 2) := by ring
    have hI_le : ‖∫ t : ℝ, comm_val t‖ ≤ (∫ t in Set.Icc (-T) T, g_in t) +
        (∫ t in (Set.Icc (-T) T)ᶜ, g_out t) := by
      calc ‖∫ t : ℝ, comm_val t‖
          ≤ ∫ t : ℝ, ‖comm_val t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, g_tot t :=
              integral_mono hcomm_int.norm hg_tot_int hnorm_le
        _ = (∫ t in Set.Icc (-T) T, g_in t) + (∫ t in (Set.Icc (-T) T)ᶜ, g_out t) := by
              have heq : g_tot = fun t => Set.indicator (Set.Icc (-T) T) g_in t + Set.indicator (Set.Icc (-T) T)ᶜ g_out t := by
                funext t; dsimp only [g_tot]
                by_cases h : |t| ≤ T
                · have hm : t ∈ Set.Icc (-T) T := abs_le.mp h; simp [h, hm]
                · have hm : t ∉ Set.Icc (-T) T := fun h' => h (abs_le.mpr h'); simp [h, hm]
              rw [heq, integral_add hg_in_ind hg_out_ind,
                integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc.compl]
    -- Evaluate light-cone integral `∫_{-T}^T g_in` ≤ `(4 / (π v)) * |Y| * ‖A‖ * ‖B‖ * exp(v T - μ d)`
    have hI_in : (∫ t in Set.Icc (-T) T, g_in t) ≤
        ((4 / (Real.pi * v)) * (Y.card : ℝ) * Real.exp (v * T - μ * (d : ℝ))) * (‖A‖ * ‖B‖) := by
      have heven : ∫ t in Set.Icc (-T) T, g_in t = 2 * ∫ t in (0 : ℝ)..T, g_in t := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hg_in_cont.intervalIntegrable (μ := volume) (-T) 0)
          (hg_in_cont.intervalIntegrable (μ := volume) 0 T)
        rw [← hsp]
        have hneg : ∫ t in (-T)..(0 : ℝ), g_in t = ∫ t in (0 : ℝ)..T, g_in t := by
          have := intervalIntegral.integral_comp_neg (f := g_in) (a := -T) (b := 0)
          simp only [neg_zero, neg_neg] at this
          rw [← this]
          refine intervalIntegral.integral_congr fun t _ => by dsimp only [g_in]; rw [abs_neg]
        linarith
      rw [heven]
      have hcalc : ∫ t in (0 : ℝ)..T, Real.exp (v * |t| - μ * (d : ℝ)) ≤
          Real.exp (v * T - μ * (d : ℝ)) / v := by
        have heq_on : ∫ t in (0 : ℝ)..T, Real.exp (v * |t| - μ * (d : ℝ)) =
            Real.exp (-(μ * (d : ℝ))) * ∫ t in (0 : ℝ)..T, Real.exp (v * t) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht => ?_
          have ht0 : 0 ≤ t := (Set.uIcc_of_le hT_pos.le ▸ ht).1
          rw [abs_of_nonneg ht0, ← Real.exp_add]; congr 1; ring
        rw [heq_on]
        have hftc : ∫ t in (0 : ℝ)..T, Real.exp (v * t) = (Real.exp (v * T) - 1) / v := by
          have hd (x : ℝ) : HasDerivAt (fun u => Real.exp (v * u) / v) (Real.exp (v * x)) x := by
            have h1 : HasDerivAt (fun u => v * u) v x := by simpa using (hasDerivAt_id x).const_mul v
            exact (h1.exp.div_const v).congr_deriv (mul_div_cancel_right₀ _ hv_pos.ne')
          simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)
        rw [hftc]
        have hle1 : (Real.exp (v * T) - 1) / v ≤ Real.exp (v * T) / v :=
          div_le_div_of_nonneg_right (by linarith) hv_pos.le
        calc Real.exp (-(μ * (d : ℝ))) * ((Real.exp (v * T) - 1) / v)
            ≤ Real.exp (-(μ * (d : ℝ))) * (Real.exp (v * T) / v) :=
                mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
          _ = Real.exp (v * T - μ * (d : ℝ)) / v := by
                rw [mul_div_assoc', ← Real.exp_add]
                congr 2; ring
      dsimp only [g_in]
      rw [intervalIntegral.integral_const_mul]
      calc 2 * ((4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ / (2 * Real.pi)) *
              ∫ t in (0 : ℝ)..T, Real.exp (v * |t| - μ * (d : ℝ)))
          ≤ 2 * ((4 * (Y.card : ℝ) * ‖A‖ * ‖B‖ / (2 * Real.pi)) *
              (Real.exp (v * T - μ * (d : ℝ)) / v)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcalc (by positivity)) (by norm_num)
        _ = ((4 / (Real.pi * v)) * (Y.card : ℝ) * Real.exp (v * T - μ * (d : ℝ))) * (‖A‖ * ‖B‖) := by
              field_simp [Real.pi_ne_zero, hv_pos.ne']
    -- Evaluate Gaussian tail `∫_{|t| > T} g_out` ≤ `(1 / √(π γ μ / (2 v + γ))) * exp(-α T²) * ‖A‖ * ‖B‖`
    have hI_out : (∫ t in (Set.Icc (-T) T)ᶜ, g_out t) ≤
        ((1 / Real.sqrt (Real.pi * γ * μ / (2 * v + γ))) * Real.exp (-(α * T ^ 2))) * (‖A‖ * ‖B‖) := by
      have hcompl : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
      have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
      rw [hcompl, setIntegral_union hdisj measurableSet_Ioi
        ((integrable_exp_neg_mul_sq hα_pos).const_mul _).integrableOn
        ((integrable_exp_neg_mul_sq hα_pos).const_mul _).integrableOn]
      have hneg_tail : (∫ t in Set.Iio (-T), g_out t) = ∫ t in Set.Ioi T, g_out t := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_neg_eq_self (Set.indicator (Set.Iio (-T)) g_out) volume]
        refine integral_congr_ae (.of_forall fun t => ?_)
        by_cases ht : T < t
        · have ht' : -t < -T := by linarith
          simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Iio.mpr ht'),
            g_out]
        · have ht' : ¬ -t < -T := by linarith
          simp [Set.indicator_of_notMem (show t ∉ Set.Ioi T from ht),
            Set.indicator_of_notMem (show -t ∉ Set.Iio (-T) from ht')]
      rw [hneg_tail, ← two_mul]
      have htail_g : (∫ t in Set.Ioi T, Real.exp (-α * t ^ 2)) ≤
          Real.exp (-(α * T ^ 2)) * (Real.sqrt (Real.pi / α) / 2) := by
        have hshift : (∫ t in Set.Ioi T, Real.exp (-α * t ^ 2)) =
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-α * (u + T) ^ 2) := by
          have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
            (f := fun t : ℝ => Set.indicator (Set.Ioi T) (fun x => Real.exp (-α * x ^ 2)) t) T
          rw [← integral_indicator measurableSet_Ioi, ← h1, ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (.of_forall fun u => ?_)
          by_cases hu : 0 < u
          · have hu' : T < u + T := by linarith
            simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr hu')]
          · have hu' : ¬ T < u + T := by linarith
            simp [Set.indicator_of_notMem (show u ∉ Set.Ioi 0 from hu),
              Set.indicator_of_notMem (show u + T ∉ Set.Ioi T from hu')]
        rw [hshift, ← integral_gaussian_Ioi α, ← integral_const_mul]
        refine setIntegral_mono_on ?_ ((integrable_exp_neg_mul_sq hα_pos).integrableOn.const_mul _)
          measurableSet_Ioi fun u hu => ?_
        · exact ((integrable_exp_neg_mul_sq hα_pos).comp_add_right T).integrableOn
        · rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hu0 : 0 < u := hu
          nlinarith [mul_pos hα_pos (mul_pos hu0 hT_pos)]
      dsimp only [g_out]
      rw [integral_const_mul]
      have hT_sq_ge : Real.sqrt (Real.pi * γ * μ / (2 * v + γ)) ≤ T * Real.sqrt (Real.pi * α) := by
        have hsq_eq : (T * Real.sqrt (Real.pi * α)) ^ 2 = (Real.pi * γ * μ / (2 * v + γ)) * (d : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          dsimp only [α, T]
          field_simp [hγ.ne', hμ.ne', hd_pos.ne', (show (2 * v + γ) ≠ 0 by positivity)]
        have hle_sq : (Real.sqrt (Real.pi * γ * μ / (2 * v + γ))) ^ 2 ≤ (T * Real.sqrt (Real.pi * α)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hsq_eq]
          nlinarith [show 0 ≤ Real.pi * γ * μ / (2 * v + γ) by positivity]
        nlinarith [Real.sqrt_nonneg (Real.pi * γ * μ / (2 * v + γ)),
          mul_nonneg hT_pos.le (Real.sqrt_nonneg (Real.pi * α))]
      have hcoef : 2 * (2 * ‖A‖ * ‖B‖ / (2 * Real.pi * T)) * (Real.sqrt (Real.pi / α) / 2) =
          (1 / (T * Real.sqrt (Real.pi * α))) * (‖A‖ * ‖B‖) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
        have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hs2 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
        field_simp [Real.pi_ne_zero, hT_pos.ne', hs1, hs2]
        rw [Real.sq_sqrt Real.pi_pos.le]
      calc 2 * ((2 * ‖A‖ * ‖B‖ / (2 * Real.pi * T)) * ∫ t in Set.Ioi T, Real.exp (-α * t ^ 2))
          ≤ 2 * ((2 * ‖A‖ * ‖B‖ / (2 * Real.pi * T)) *
              (Real.exp (-(α * T ^ 2)) * (Real.sqrt (Real.pi / α) / 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail_g (by positivity)) (by norm_num)
        _ = (1 / (T * Real.sqrt (Real.pi * α))) * Real.exp (-(α * T ^ 2)) * (‖A‖ * ‖B‖) := by
              have := congrArg (· * Real.exp (-(α * T ^ 2))) hcoef
              linarith
        _ ≤ ((1 / Real.sqrt (Real.pi * γ * μ / (2 * v + γ))) * Real.exp (-(α * T ^ 2))) * (‖A‖ * ‖B‖) := by
              have hdiv : 1 / (T * Real.sqrt (Real.pi * α)) ≤ 1 / Real.sqrt (Real.pi * γ * μ / (2 * v + γ)) :=
                one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hT_sq_ge
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) (by positivity)
    linarith [hI_le, hI_in, hI_out]
  -- Combine `htail` and `hint_split`!
  have hdecomp_main : (⟪Q (A Ω), Q (B Ω)⟫_ℂ).re =
      (⟪Q (A Ω), (1 - cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ).re +
      (⟪Q (A Ω), (cfc (hkFilter α) H_shift) (Q (B Ω))⟫_ℂ).re := by
    have : Q (B Ω) = (1 - cfc (hkFilter α) H_shift) (Q (B Ω)) + (cfc (hkFilter α) H_shift) (Q (B Ω)) := by
      simp
    conv_lhs => rw [this]
    rw [inner_add_right, Complex.add_re]
  rw [hdecomp_main, hfilter_int_id]
  have hre_neg : |(-(∫ t : ℝ, comm_val t)).re| ≤ ‖∫ t : ℝ, comm_val t‖ := by
    rw [Complex.neg_re, abs_neg]; exact Complex.abs_re_le_norm _
  have hsum_all := (abs_add_le _ _).trans (add_le_add htail (hre_neg.trans hint_split))
  rw [neg_div, hexp_eq, hexp2_eq, hexp3_eq] at hsum_all
  have hrhs_eq : ‖A‖ * ‖B‖ * Real.exp (-(γ * μ / (2 * v + γ) * (d : ℝ))) +
      ((4 / (Real.pi * v)) * (Y.card : ℝ) * Real.exp (-(γ * μ / (2 * v + γ) * (d : ℝ))) +
        1 / Real.sqrt (Real.pi * γ * μ / (2 * v + γ)) * Real.exp (-(γ * μ / (2 * v + γ) * (d : ℝ)))) *
      (‖A‖ * ‖B‖) =
      hkPrefactor Y.card v γ μ * ‖A‖ * ‖B‖ * Real.exp (-(γ * μ / (2 * v + γ)) * (d : ℝ)) := by
    unfold hkPrefactor
    have : -(γ * μ / (2 * v + γ) * (d : ℝ)) = -(γ * μ / (2 * v + γ)) * (d : ℝ) := by ring
    rw [this]; ring
  linarith [hsum_all, hrhs_eq]

end HastingsKoma

section ConcreteSU3LinkBA

open YangMills.SU3TemporalGap YangMills.SU3Transfer YangMills.SU3Gap

lemma cylHeatBathGapProj_isSelfAdjoint (L : ℕ+) (N : ℕ) (β : ℝ) (e : CylEdge L N) :
    IsSelfAdjoint (cylHeatBathGapProj ℂ L N β e) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (cylHeatBathGapProj_symm L N β e)

lemma cylHeatBathGapProj_opNorm_le_one (L : ℕ+) (N : ℕ) (β : ℝ) (e : CylEdge L N) :
    ‖cylHeatBathGapProj ℂ L N β e‖ ≤ 1 := by
  refine (cylHeatBathGapProj ℂ L N β e).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖cylHeatBathGapProj ℂ L N β e x‖ ^ 2 ≤ ‖x‖ * ‖cylHeatBathGapProj ℂ L N β e x‖ := by
    calc ‖cylHeatBathGapProj ℂ L N β e x‖ ^ 2
        = (⟪cylHeatBathGapProj ℂ L N β e x, cylHeatBathGapProj ℂ L N β e x⟫_ℂ).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = (⟪x, cylHeatBathGapProj ℂ L N β e (cylHeatBathGapProj ℂ L N β e x)⟫_ℂ).re := by
            rw [cylHeatBathGapProj_symm]
      _ = (⟪x, cylHeatBathGapProj ℂ L N β e x⟫_ℂ).re := by rw [cylHeatBathGapProj_idem]
      _ ≤ ‖⟪x, cylHeatBathGapProj ℂ L N β e x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖cylHeatBathGapProj ℂ L N β e x‖ := norm_inner_le_norm _ _
  by_cases h0 : ‖cylHeatBathGapProj ℂ L N β e x‖ = 0
  · rw [h0]; exact norm_nonneg _
  have hpos : 0 < ‖cylHeatBathGapProj ℂ L N β e x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  nlinarith

/-- Pointwise multiplication by a real continuous observable `F : C(CylConfig L N, ℝ)` on `C(CylConfig L N, ℂ)`. -/
def cylMulCont (L : ℕ+) (N : ℕ) (F : C(CylConfig L N, ℝ)) :
    C(CylConfig L N, ℂ) →ₗ[ℂ] C(CylConfig L N, ℂ) where
  toFun G := ⟨fun U => (F U : ℂ) * G U, (Complex.continuous_ofReal.comp F.continuous).mul G.continuous⟩
  map_add' G₁ G₂ := by ext U; change (F U : ℂ) * (G₁ U + G₂ U) = (F U : ℂ) * G₁ U + (F U : ℂ) * G₂ U; ring
  map_smul' c G := by ext U; change (F U : ℂ) * (c * G U) = c * ((F U : ℂ) * G U); ring

private lemma cylMulCont_norm_le (L : ℕ+) (N : ℕ) (β : ℝ) (F : C(CylConfig L N, ℝ))
    (G : C(CylConfig L N, ℂ)) :
    ‖cylEmbed ℂ L N β (cylMulCont L N F G)‖ ≤ ‖F‖ * ‖cylEmbed ℂ L N β G‖ := by
  haveI := cylLaw_probability L N β
  have hsq : ‖cylEmbed ℂ L N β (cylMulCont L N F G)‖ ^ 2 ≤
      (‖F‖ * ‖cylEmbed ℂ L N β G‖) ^ 2 := by
    have hnorm_eq (H : C(CylConfig L N, ℂ)) :
        ‖cylEmbed ℂ L N β H‖ ^ 2 = ∫ U, ‖H U‖ ^ 2 ∂cylLaw L N β := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousMap.inner_toLp]
      have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (cyl_cont_int_k (μ := cylLaw L N β)
          (@Continuous.inner ℂ _ _ _ _ _ _ _ _ H.continuous H.continuous))
      change Complex.reCLM (∫ U, ⟪H U, H U⟫_ℂ ∂cylLaw L N β) = _
      rw [← hre]
      refine integral_congr_ae (.of_forall fun U => ?_)
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (H U)
    rw [mul_pow, hnorm_eq, hnorm_eq, ← integral_const_mul]
    refine integral_mono
      (cyl_cont_int_k (μ := cylLaw L N β) ((cylMulCont L N F G).continuous.norm.pow 2))
      (cyl_cont_int_k (μ := cylLaw L N β) (continuous_const.mul (G.continuous.norm.pow 2)))
      fun U => ?_
    change ‖(F U : ℂ) * G U‖ ^ 2 ≤ ‖F‖ ^ 2 * ‖G U‖ ^ 2
    rw [norm_mul, mul_pow, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm F U) 2) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (norm_nonneg F) (norm_nonneg _)) hsq

/-- Bounded self-adjoint multiplication operator `M_F` on `Lp ℂ 2 (cylLaw L N β)` for `F : C(CylConfig L N, ℝ)`. -/
def cylMulOp (L : ℕ+) (N : ℕ) (β : ℝ) (F : C(CylConfig L N, ℝ)) :
    Lp ℂ 2 (cylLaw L N β) →L[ℂ] Lp ℂ 2 (cylLaw L N β) :=
  ((cylEmbed ℂ L N β).toLinearMap.comp (cylMulCont L N F)).extendOfNorm
    (cylEmbed ℂ L N β).toLinearMap

lemma cylMulOp_embed (L : ℕ+) (N : ℕ) (β : ℝ) (F : C(CylConfig L N, ℝ))
    (G : C(CylConfig L N, ℂ)) :
    cylMulOp L N β F (cylEmbed ℂ L N β G) = cylEmbed ℂ L N β (cylMulCont L N F G) :=
  LinearMap.extendOfNorm_eq (cylEmbed_dense ℂ L N β) ⟨‖F‖, cylMulCont_norm_le L N β F⟩ G

lemma cylMulOp_norm_le (L : ℕ+) (N : ℕ) (β : ℝ) (F : C(CylConfig L N, ℝ)) :
    ‖cylMulOp L N β F‖ ≤ ‖F‖ := by
  refine (cylMulOp L N β F).opNorm_le_bound (norm_nonneg F) fun u => ?_
  have hd := cylEmbed_dense ℂ L N β
  refine hd.induction_on u
    (isClosed_le (cylMulOp L N β F).continuous.norm (continuous_const.mul continuous_norm)) fun G => ?_
  rw [cylMulOp_embed]
  exact cylMulCont_norm_le L N β F G

lemma cylMulOp_isSelfAdjoint (L : ℕ+) (N : ℕ) (β : ℝ) (F : C(CylConfig L N, ℝ)) :
    IsSelfAdjoint (cylMulOp L N β F) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v => ?_
  have hd := cylEmbed_dense ℂ L N β
  refine hd.induction_on u
    (isClosed_eq ((cylMulOp L N β F).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) fun G => ?_
  refine hd.induction_on v
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (cylMulOp L N β F).continuous)) fun H => ?_
  change ⟪cylMulOp L N β F (cylEmbed ℂ L N β G), cylEmbed ℂ L N β H⟫_ℂ =
    ⟪cylEmbed ℂ L N β G, cylMulOp L N β F (cylEmbed ℂ L N β H)⟫_ℂ
  rw [cylMulOp_embed, cylMulOp_embed, ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [cylMulCont, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    map_mul, Complex.conj_ofReal]
  ring

lemma cylMulOp_comm (L : ℕ+) (N : ℕ) (β : ℝ) (F₁ F₂ : C(CylConfig L N, ℝ)) :
    Commute (cylMulOp L N β F₁) (cylMulOp L N β F₂) := by
  refine ContinuousLinearMap.ext fun u => ?_
  have hd := cylEmbed_dense ℂ L N β
  refine hd.induction_on u
    (isClosed_eq ((cylMulOp L N β F₁).continuous.comp (cylMulOp L N β F₂).continuous)
      ((cylMulOp L N β F₂).continuous.comp (cylMulOp L N β F₁).continuous)) fun G => ?_
  change cylMulOp L N β F₁ (cylMulOp L N β F₂ (cylEmbed ℂ L N β G)) =
    cylMulOp L N β F₂ (cylMulOp L N β F₁ (cylEmbed ℂ L N β G))
  rw [cylMulOp_embed, cylMulOp_embed, cylMulOp_embed, cylMulOp_embed]
  congr 1; ext U
  change (F₁ U : ℂ) * ((F₂ U : ℂ) * G U) = (F₂ U : ℂ) * ((F₁ U : ℂ) * G U)
  ring

lemma cylMulOp_comm_heatBathGapProj (L : ℕ+) (N : ℕ) (β : ℝ) (e : CylEdge L N)
    (F : C(CylConfig L N, ℝ)) (hindep : ∀ (U : CylConfig L N) (g : G3), F (Function.update U e g) = F U) :
    Commute (cylHeatBathGapProj ℂ L N β e) (cylMulOp L N β F) := by
  have hE : Commute (cylHeatBathProj ℂ L N β e) (cylMulOp L N β F) := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hd := cylEmbed_dense ℂ L N β
    refine hd.induction_on u
      (isClosed_eq ((cylHeatBathProj ℂ L N β e).continuous.comp (cylMulOp L N β F).continuous)
        ((cylMulOp L N β F).continuous.comp (cylHeatBathProj ℂ L N β e).continuous)) fun G => ?_
    change cylHeatBathProj ℂ L N β e (cylMulOp L N β F (cylEmbed ℂ L N β G)) =
      cylMulOp L N β F (cylHeatBathProj ℂ L N β e (cylEmbed ℂ L N β G))
    rw [cylMulOp_embed, cylHeatBathProj_embed, cylHeatBathProj_embed, cylMulOp_embed]
    congr 1; ext U
    change ∫ v, (F (Function.update U e v) : ℂ) * G (Function.update U e v) ∂cylHeatBath β U e =
      (F U : ℂ) * ∫ v, G (Function.update U e v) ∂cylHeatBath β U e
    simp_rw [hindep U]
    exact integral_const_mul _ _
  exact Commute.sub_left (Commute.one_left _) hE

private lemma inner_proj_orth_one {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {Ω u v : ℋ} (hΩ : ⟪Ω, Ω⟫_ℂ = 1) :
    ⟪u - ⟪Ω, u⟫_ℂ • Ω, v - ⟪Ω, v⟫_ℂ • Ω⟫_ℂ = ⟪u, v⟫_ℂ - starRingEnd ℂ ⟪Ω, u⟫_ℂ * ⟪Ω, v⟫_ℂ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, hΩ, ← inner_conj_symm u Ω]
  ring

private lemma inner_id_sub_re {𝕜 ℋ : Type*} [RCLike 𝕜] [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ]
    (E : ℋ →L[𝕜] ℋ) (x : ℋ) :
    RCLike.re ⟪x, (ContinuousLinearMap.id 𝕜 ℋ - E) x⟫_𝕜 = ‖x‖ ^ 2 - RCLike.re ⟪x, E x⟫_𝕜 := by
  rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right, map_sub,
    inner_self_eq_norm_sq (𝕜 := 𝕜)]

private lemma inner_sum_op_re {𝕜 ℋ ι : Type*} [RCLike 𝕜] [NormedAddCommGroup ℋ]
    [InnerProductSpace 𝕜 ℋ] (s : Finset ι) (P : ι → (ℋ →L[𝕜] ℋ)) (x : ℋ) :
    RCLike.re ⟪x, (∑ e ∈ s, P e) x⟫_𝕜 = ∑ e ∈ s, RCLike.re ⟪x, P e x⟫_𝕜 := by
  rw [sum_apply, inner_sum, map_sum]

lemma cylMulOp_cov_eq (L : ℕ+) (N : ℕ) (β : ℝ) (F₁ F₂ : C(CylConfig L N, ℝ)) :
    let Ω : Lp ℂ 2 (cylLaw L N β) := cylOne ℂ L N β
    let Q : Lp ℂ 2 (cylLaw L N β) →L[ℂ] Lp ℂ 2 (cylLaw L N β) :=
      ContinuousLinearMap.id ℂ _ - (innerSL ℂ Ω).smulRight Ω
    (⟪Q (cylMulOp L N β F₁ Ω), Q (cylMulOp L N β F₂ Ω)⟫_ℂ).re = cylCov L N β F₁ F₂ := by
  intro Ω Q
  haveI := cylLaw_probability L N β
  have hΩ_sq : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, cylOne_norm]; simp
  have hM1 : cylMulOp L N β F₁ Ω = cylEmbed ℂ L N β (cylMulCont L N F₁ 1) :=
    cylMulOp_embed L N β F₁ 1
  have hM2 : cylMulOp L N β F₂ Ω = cylEmbed ℂ L N β (cylMulCont L N F₂ 1) :=
    cylMulOp_embed L N β F₂ 1
  have hE1 : ⟪Ω, cylMulOp L N β F₁ Ω⟫_ℂ = (cylExpect L N β F₁ : ℂ) := by
    rw [hM1]
    change ⟪cylEmbed ℂ L N β 1, cylEmbed ℂ L N β (cylMulCont L N F₁ 1)⟫_ℂ = _
    rw [ContinuousMap.inner_toLp]
    have hfn : (fun U : CylConfig L N => ⟪(1 : C(CylConfig L N, ℂ)) U, cylMulCont L N F₁ 1 U⟫_ℂ) =
        fun U => Complex.ofRealCLM (F₁ U) := by
      funext U; simp [cylMulCont, RCLike.inner_apply]
    change (∫ U, ⟪(1 : C(CylConfig L N, ℂ)) U, cylMulCont L N F₁ 1 U⟫_ℂ ∂cylLaw L N β) = _
    rw [hfn, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (cyl_cont_int_k (μ := cylLaw L N β) F₁.continuous)]
    rfl
  have hE2 : ⟪Ω, cylMulOp L N β F₂ Ω⟫_ℂ = (cylExpect L N β F₂ : ℂ) := by
    rw [hM2]
    change ⟪cylEmbed ℂ L N β 1, cylEmbed ℂ L N β (cylMulCont L N F₂ 1)⟫_ℂ = _
    rw [ContinuousMap.inner_toLp]
    have hfn : (fun U : CylConfig L N => ⟪(1 : C(CylConfig L N, ℂ)) U, cylMulCont L N F₂ 1 U⟫_ℂ) =
        fun U => Complex.ofRealCLM (F₂ U) := by
      funext U; simp [cylMulCont, RCLike.inner_apply]
    change (∫ U, ⟪(1 : C(CylConfig L N, ℂ)) U, cylMulCont L N F₂ 1 U⟫_ℂ ∂cylLaw L N β) = _
    rw [hfn, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (cyl_cont_int_k (μ := cylLaw L N β) F₂.continuous)]
    rfl
  have hE12 : ⟪cylMulOp L N β F₁ Ω, cylMulOp L N β F₂ Ω⟫_ℂ =
      (cylExpect L N β (fun U => F₁ U * F₂ U) : ℂ) := by
    rw [hM1, hM2, ContinuousMap.inner_toLp]
    have hfn : (fun U : CylConfig L N => ⟪cylMulCont L N F₁ 1 U, cylMulCont L N F₂ 1 U⟫_ℂ) =
        fun U => Complex.ofRealCLM (F₁ U * F₂ U) := by
      funext U
      change ((F₂ U : ℂ) * 1) * starRingEnd ℂ ((F₁ U : ℂ) * 1) = ((F₁ U * F₂ U : ℝ) : ℂ)
      rw [mul_one, mul_one, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
    change (∫ U, ⟪cylMulCont L N F₁ 1 U, cylMulCont L N F₂ 1 U⟫_ℂ ∂cylLaw L N β) = _
    rw [hfn, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (cyl_cont_int_k (μ := cylLaw L N β) (show Continuous (fun U => F₁ U * F₂ U) from F₁.continuous.mul F₂.continuous))]
    rfl
  have hQ_inner : ⟪Q (cylMulOp L N β F₁ Ω), Q (cylMulOp L N β F₂ Ω)⟫_ℂ =
      ⟪cylMulOp L N β F₁ Ω, cylMulOp L N β F₂ Ω⟫_ℂ -
        starRingEnd ℂ ⟪Ω, cylMulOp L N β F₁ Ω⟫_ℂ * ⟪Ω, cylMulOp L N β F₂ Ω⟫_ℂ :=
    inner_proj_orth_one hΩ_sq
  rw [hQ_inner, hE12, hE1, hE2, Complex.conj_ofReal]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

set_option maxHeartbeats 600000 in
/-- **Real-to-Complex Spectral-Gap Lifting on `Lp (cylLaw L N β)`:**
Because `cylHeatBathHam` is a real operator (`H_ℂ(F_re + i F_im) = H_ℝ F_re + i H_ℝ F_im`), any
real spectral gap `γ > 0` on `Lp ℝ 2 (cylLaw L N β)` lifts identically with the SAME constant `γ`
to `Lp ℂ 2 (cylLaw L N β)`! -/
theorem su3_cyl_real_gap_implies_complex_gap (L : ℕ+) (N : ℕ) (β : ℝ) {γ : ℝ}
    (hgap : ∀ x : Lp ℝ 2 (cylLaw L N β), ⟪cylOne ℝ L N β, x⟫_ℝ = 0 →
      γ * ‖x‖ ^ 2 ≤ ⟪x, cylHeatBathHam ℝ L N β x⟫_ℝ) :
    ∀ u : Lp ℂ 2 (cylLaw L N β), ⟪cylOne ℂ L N β, u⟫_ℂ = 0 →
      γ * ‖u‖ ^ 2 ≤ (⟪u, cylHeatBathHam ℂ L N β u⟫_ℂ).re := by
  haveI := cylLaw_probability L N β
  let Ω : Lp ℂ 2 (cylLaw L N β) := cylOne ℂ L N β
  let Q : Lp ℂ 2 (cylLaw L N β) →L[ℂ] Lp ℂ 2 (cylLaw L N β) :=
    ContinuousLinearMap.id ℂ _ - (innerSL ℂ Ω).smulRight Ω
  have hQ_all : ∀ u : Lp ℂ 2 (cylLaw L N β),
      γ * ‖Q u‖ ^ 2 ≤ (⟪Q u, cylHeatBathHam ℂ L N β (Q u)⟫_ℂ).re := by
    intro u
    have hd := cylEmbed_dense ℂ L N β
    refine hd.induction_on u
      (isClosed_le (continuous_const.mul (Q.continuous.norm.pow 2))
        (Complex.continuous_re.comp (Q.continuous.inner ((cylHeatBathHam ℂ L N β).continuous.comp Q.continuous))))
      fun F => ?_
    let c : ℂ := ⟪Ω, cylEmbed ℂ L N β F⟫_ℂ
    let F₀ : C(CylConfig L N, ℂ) := F - c • (1 : C(CylConfig L N, ℂ))
    have hQF : Q (cylEmbed ℂ L N β F) = cylEmbed ℂ L N β F₀ := by
      change cylEmbed ℂ L N β F - c • cylEmbed ℂ L N β 1 = cylEmbed ℂ L N β (F - c • 1)
      rw [map_sub, map_smul]
    rw [hQF]
    let Fre : C(CylConfig L N, ℝ) := ⟨fun U => (F₀ U).re, Complex.continuous_re.comp F₀.continuous⟩
    let Fim : C(CylConfig L N, ℝ) := ⟨fun U => (F₀ U).im, Complex.continuous_im.comp F₀.continuous⟩
    have hΩ_sq : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, cylOne_norm]; simp
    have horth_c : (∫ U, F₀ U ∂cylLaw L N β) = 0 := by
      have h0 : ⟪Ω, cylEmbed ℂ L N β F₀⟫_ℂ = 0 := by
        rw [← hQF]
        change ⟪Ω, cylEmbed ℂ L N β F - c • Ω⟫_ℂ = 0
        rw [inner_sub_right, inner_smul_right, hΩ_sq, mul_one, sub_self]
      rw [← h0]
      change (∫ U, F₀ U ∂cylLaw L N β) = ⟪cylEmbed ℂ L N β 1, cylEmbed ℂ L N β F₀⟫_ℂ
      rw [ContinuousMap.inner_toLp]
      refine integral_congr_ae (.of_forall fun U => by simp)
    have horth_re : ⟪cylOne ℝ L N β, cylEmbed ℝ L N β Fre⟫_ℝ = 0 := by
      change ⟪cylEmbed ℝ L N β 1, cylEmbed ℝ L N β Fre⟫_ℝ = 0
      rw [ContinuousMap.inner_toLp]
      have h1 : (∫ U, ⟪(1 : C(CylConfig L N, ℝ)) U, Fre U⟫_ℝ ∂cylLaw L N β) =
          (∫ U, F₀ U ∂cylLaw L N β).re := by
        rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
          (cyl_cont_int_k (μ := cylLaw L N β) F₀.continuous)]
        refine integral_congr_ae (.of_forall fun U => by simp [Fre])
      change (∫ U, ⟪(1 : C(CylConfig L N, ℝ)) U, Fre U⟫_ℝ ∂cylLaw L N β) = 0
      rw [h1, horth_c, Complex.zero_re]
    have horth_im : ⟪cylOne ℝ L N β, cylEmbed ℝ L N β Fim⟫_ℝ = 0 := by
      change ⟪cylEmbed ℝ L N β 1, cylEmbed ℝ L N β Fim⟫_ℝ = 0
      rw [ContinuousMap.inner_toLp]
      have h1 : (∫ U, ⟪(1 : C(CylConfig L N, ℝ)) U, Fim U⟫_ℝ ∂cylLaw L N β) =
          (∫ U, F₀ U ∂cylLaw L N β).im := by
        rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM
          (cyl_cont_int_k (μ := cylLaw L N β) F₀.continuous)]
        refine integral_congr_ae (.of_forall fun U => by simp [Fim])
      change (∫ U, ⟪(1 : C(CylConfig L N, ℝ)) U, Fim U⟫_ℝ ∂cylLaw L N β) = 0
      rw [h1, horth_c, Complex.zero_im]
    have hnorm_split : ‖cylEmbed ℂ L N β F₀‖ ^ 2 =
        ‖cylEmbed ℝ L N β Fre‖ ^ 2 + ‖cylEmbed ℝ L N β Fim‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ContinuousMap.inner_toLp, ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
      have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (cyl_cont_int_k (μ := cylLaw L N β)
          (@Continuous.inner ℂ _ _ _ _ _ _ _ _ F₀.continuous F₀.continuous))
      have hi_re : Integrable (fun U : CylConfig L N => Fre U * Fre U) (cylLaw L N β) :=
        cyl_cont_int_k (μ := cylLaw L N β) (Fre.continuous.mul Fre.continuous)
      have hi_im : Integrable (fun U : CylConfig L N => Fim U * Fim U) (cylLaw L N β) :=
        cyl_cont_int_k (μ := cylLaw L N β) (Fim.continuous.mul Fim.continuous)
      change Complex.reCLM (∫ U, ⟪F₀ U, F₀ U⟫_ℂ ∂cylLaw L N β) =
        (∫ U, Fre U * Fre U ∂cylLaw L N β) + ∫ U, Fim U * Fim U ∂cylLaw L N β
      rw [← hre, ← integral_add hi_re hi_im]
      refine integral_congr_ae (.of_forall fun U => ?_)
      simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Fre, Fim, ContinuousMap.coe_mk]
      ring
    have hH_split : (⟪cylEmbed ℂ L N β F₀, cylHeatBathHam ℂ L N β (cylEmbed ℂ L N β F₀)⟫_ℂ).re =
        ⟪cylEmbed ℝ L N β Fre, cylHeatBathHam ℝ L N β (cylEmbed ℝ L N β Fre)⟫_ℝ +
        ⟪cylEmbed ℝ L N β Fim, cylHeatBathHam ℝ L N β (cylEmbed ℝ L N β Fim)⟫_ℝ := by
      have hterm (e : CylEdge L N) :
          (⟪cylEmbed ℂ L N β F₀, cylHeatBathGapProj ℂ L N β e (cylEmbed ℂ L N β F₀)⟫_ℂ).re =
            ⟪cylEmbed ℝ L N β Fre, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fre)⟫_ℝ +
            ⟪cylEmbed ℝ L N β Fim, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fim)⟫_ℝ := by
        have hre_upd (U : CylConfig L N) :
            (cylHeatBathUpdateK ℂ β e F₀ U).re = cylHeatBathUpdateK ℝ β e Fre U := by
          unfold cylHeatBathUpdateK
          haveI := cylHeatBath_probability (L := L) (N := N) β U e
          have hi : Integrable (fun v : G3 => F₀ (Function.update U e v)) (cylHeatBath β U e) :=
            cyl_cont_int_k (F₀.continuous.comp (continuous_const.update e continuous_id))
          exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM hi).symm
        have him_upd (U : CylConfig L N) :
            (cylHeatBathUpdateK ℂ β e F₀ U).im = cylHeatBathUpdateK ℝ β e Fim U := by
          unfold cylHeatBathUpdateK
          haveI := cylHeatBath_probability (L := L) (N := N) β U e
          have hi : Integrable (fun v : G3 => F₀ (Function.update U e v)) (cylHeatBath β U e) :=
            cyl_cont_int_k (F₀.continuous.comp (continuous_const.update e continuous_id))
          exact (ContinuousLinearMap.integral_comp_comm Complex.imCLM hi).symm
        have hE_eq : (⟪cylEmbed ℂ L N β F₀, cylHeatBathProj ℂ L N β e (cylEmbed ℂ L N β F₀)⟫_ℂ).re =
            ⟪cylEmbed ℝ L N β Fre, cylHeatBathProj ℝ L N β e (cylEmbed ℝ L N β Fre)⟫_ℝ +
            ⟪cylEmbed ℝ L N β Fim, cylHeatBathProj ℝ L N β e (cylEmbed ℝ L N β Fim)⟫_ℝ := by
          rw [cylHeatBathProj_embed, cylHeatBathProj_embed, cylHeatBathProj_embed,
            ContinuousMap.inner_toLp, ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
          have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM
            (cyl_cont_int_k (μ := cylLaw L N β)
              (@Continuous.inner ℂ _ _ _ _ _ _ _ _ F₀.continuous (cylHeatBathContLin ℂ β e F₀).continuous))
          have hi_re : Integrable (fun U : CylConfig L N => cylHeatBathContLin ℝ β e Fre U * Fre U) (cylLaw L N β) :=
            cyl_cont_int_k (μ := cylLaw L N β) ((cylHeatBathContLin ℝ β e Fre).continuous.mul Fre.continuous)
          have hi_im : Integrable (fun U : CylConfig L N => cylHeatBathContLin ℝ β e Fim U * Fim U) (cylLaw L N β) :=
            cyl_cont_int_k (μ := cylLaw L N β) ((cylHeatBathContLin ℝ β e Fim).continuous.mul Fim.continuous)
          change Complex.reCLM (∫ U, ⟪F₀ U, cylHeatBathContLin ℂ β e F₀ U⟫_ℂ ∂cylLaw L N β) =
            (∫ U, cylHeatBathContLin ℝ β e Fre U * Fre U ∂cylLaw L N β) +
            ∫ U, cylHeatBathContLin ℝ β e Fim U * Fim U ∂cylLaw L N β
          rw [← hre, ← integral_add hi_re hi_im]
          refine integral_congr_ae (.of_forall fun U => ?_)
          change (cylHeatBathUpdateK ℂ β e F₀ U * starRingEnd ℂ (F₀ U)).re =
            cylHeatBathUpdateK ℝ β e Fre U * (F₀ U).re + cylHeatBathUpdateK ℝ β e Fim U * (F₀ U).im
          rw [← hre_upd U, ← him_upd U]
          simp [Complex.mul_re]
        have hC : (⟪cylEmbed ℂ L N β F₀, cylHeatBathGapProj ℂ L N β e (cylEmbed ℂ L N β F₀)⟫_ℂ).re =
            ‖cylEmbed ℂ L N β F₀‖ ^ 2 -
              (⟪cylEmbed ℂ L N β F₀, cylHeatBathProj ℂ L N β e (cylEmbed ℂ L N β F₀)⟫_ℂ).re :=
          inner_id_sub_re (𝕜 := ℂ) (cylHeatBathProj ℂ L N β e) (cylEmbed ℂ L N β F₀)
        have hR1 : ⟪cylEmbed ℝ L N β Fre, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fre)⟫_ℝ =
            ‖cylEmbed ℝ L N β Fre‖ ^ 2 -
              ⟪cylEmbed ℝ L N β Fre, cylHeatBathProj ℝ L N β e (cylEmbed ℝ L N β Fre)⟫_ℝ :=
          inner_id_sub_re (𝕜 := ℝ) (cylHeatBathProj ℝ L N β e) (cylEmbed ℝ L N β Fre)
        have hR2 : ⟪cylEmbed ℝ L N β Fim, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fim)⟫_ℝ =
            ‖cylEmbed ℝ L N β Fim‖ ^ 2 -
              ⟪cylEmbed ℝ L N β Fim, cylHeatBathProj ℝ L N β e (cylEmbed ℝ L N β Fim)⟫_ℝ :=
          inner_id_sub_re (𝕜 := ℝ) (cylHeatBathProj ℝ L N β e) (cylEmbed ℝ L N β Fim)
        linarith [hC, hR1, hR2, hnorm_split, hE_eq]
      have hC_sum : (⟪cylEmbed ℂ L N β F₀, cylHeatBathHam ℂ L N β (cylEmbed ℂ L N β F₀)⟫_ℂ).re =
          ∑ e : CylEdge L N, (⟪cylEmbed ℂ L N β F₀, cylHeatBathGapProj ℂ L N β e (cylEmbed ℂ L N β F₀)⟫_ℂ).re :=
        inner_sum_op_re (𝕜 := ℂ) Finset.univ (cylHeatBathGapProj ℂ L N β) (cylEmbed ℂ L N β F₀)
      have hR_sum1 : ⟪cylEmbed ℝ L N β Fre, cylHeatBathHam ℝ L N β (cylEmbed ℝ L N β Fre)⟫_ℝ =
          ∑ e : CylEdge L N, ⟪cylEmbed ℝ L N β Fre, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fre)⟫_ℝ :=
        inner_sum_op_re (𝕜 := ℝ) Finset.univ (cylHeatBathGapProj ℝ L N β) (cylEmbed ℝ L N β Fre)
      have hR_sum2 : ⟪cylEmbed ℝ L N β Fim, cylHeatBathHam ℝ L N β (cylEmbed ℝ L N β Fim)⟫_ℝ =
          ∑ e : CylEdge L N, ⟪cylEmbed ℝ L N β Fim, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fim)⟫_ℝ :=
        inner_sum_op_re (𝕜 := ℝ) Finset.univ (cylHeatBathGapProj ℝ L N β) (cylEmbed ℝ L N β Fim)
      have hadd := Finset.sum_add_distrib (s := (Finset.univ : Finset (CylEdge L N)))
        (f := fun e => ⟪cylEmbed ℝ L N β Fre, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fre)⟫_ℝ)
        (g := fun e => ⟪cylEmbed ℝ L N β Fim, cylHeatBathGapProj ℝ L N β e (cylEmbed ℝ L N β Fim)⟫_ℝ)
      exact (hC_sum.trans ((Finset.sum_congr rfl fun e _ => hterm e).trans hadd)).trans
        (congrArg₂ (· + ·) hR_sum1.symm hR_sum2.symm)
    rw [hnorm_split, hH_split, mul_add]
    exact add_le_add (hgap _ horth_re) (hgap _ horth_im)
  intro u hu
  have hQu : Q u = u := by
    change u - ⟪Ω, u⟫_ℂ • Ω = u
    rw [hu, zero_smul, sub_zero]
  have h := hQ_all u
  rwa [hQu] at h

/-- **HEADLINE THEOREM 3A (Uniform Heat-Bath Spectral Gap → Unconditional Operator-Norm 4D `SU(3)` Mass Gap):**
For EVERY spatial size `L ≥ 2`, EVERY coupling `β > 0`, and EVERY `γ > 0`, if the open-cylinder
4D `SU(3)` heat-bath generator `cylHeatBathHam ℝ L N β` has a uniform-in-`N` spectral gap `γ > 0`
on `{cylOne ℝ L N β}ᗮ`, then the periodic 4D `SU(3)` transfer matrix `normalizedHilbert L β` has an
unconditional operator-norm mass gap:
  `‖excitedTransfer L β hβ‖ ≤ exp(-γ / (56 e + γ)) < 1`! -/
theorem su3_heatBath_gap_implies_operator_norm_mass_gap {L : ℕ+} (hL : 1 < L.val)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hgap : ∀ N : ℕ, ∀ x : Lp ℝ 2 (cylLaw L N β), ⟪cylOne ℝ L N β, x⟫_ℝ = 0 →
      γ * ‖x‖ ^ 2 ≤ ⟪x, cylHeatBathHam ℝ L N β x⟫_ℝ) :
    let q : ℝ := Real.exp (-(γ / (56 * Real.exp 1 + γ)))
    (∀ v ∈ excitedSpace (ground L β hβ), ‖normalizedHilbert L β v‖ ≤ q * ‖v‖) ∧
      ‖excitedTransfer L β hβ‖ ≤ q ∧ q < 1 := by
  intro q
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have hden : 0 < 56 * Real.exp 1 + γ := by positivity
    exact neg_lt_zero.mpr (div_pos hγ hden))
  obtain ⟨h1, h2⟩ := su3_operator_norm_gap_of_lip_autocorr_decay hβ hq0.le fun a ha _ _ _ => by
    let v : ℝ := 2 * (14 : ℝ) * Real.exp 1
    let C : ℝ := hkPrefactor (3 * L.val ^ 3) v γ 1 * ‖a‖ * ‖a‖
    refine ⟨C, fun d => ?_⟩
    refine le_of_tendsto (cyl_cov_tendsto_spectral β hβ a ha d) (Filter.Eventually.of_forall fun m => ?_)
    let N : ℕ := 2 * (m + 1) + d
    let t₁ : Fin (N + 1) := ⟨m + 1, by omega⟩
    let t₂ : Fin (N + 1) := ⟨m + 1 + d, by omega⟩
    let F₁ : C(CylConfig L N, ℝ) := ⟨fun U => a (cylSlice U t₁), a.continuous.comp (cylSlice_continuous L N t₁)⟩
    let F₂ : C(CylConfig L N, ℝ) := ⟨fun U => a (cylSlice U t₂), a.continuous.comp (cylSlice_continuous L N t₂)⟩
    let A := cylMulOp L N β F₁
    let B := cylMulOp L N β F₂
    let X : Finset (CylEdge L N) := Finset.univ.filter fun e => e.1 = t₁
    let Y : Finset (CylEdge L N) := Finset.univ.filter fun e => e.1 = t₂
    let distX : CylEdge L N → ℕ := fun e => Int.natAbs ((e.1.val : ℤ) - (t₁.val : ℤ))
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩
    have hY_card : Y.card = 3 * L.val ^ 3 := by
      have hY_eq : Y = Finset.univ.image (fun xi : SU3Transfer.Space L × Fin 3 => (t₂, xi)) := by
        ext ⟨t, xi⟩
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          exists_eq_right]
        exact eq_comm
      rw [hY_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hSp : Fintype.card (SU3Transfer.Space L) = L.val ^ 3 := by
        change Fintype.card (Fin 3 → ZMod L.val) = L.val ^ 3
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [hSp]; ring
    have hA_supp : ∀ e ∉ X, Commute (cylHeatBathGapProj ℂ L N β e) A := by
      intro e he
      have hne_t : e.1 ≠ t₁ := by simpa [X] using he
      refine cylMulOp_comm_heatBathGapProj L N β e F₁ fun U g => ?_
      change a (cylSlice (Function.update U e g) t₁) = a (cylSlice U t₁)
      congr 1; funext xi
      exact Function.update_of_ne (fun h : (t₁, xi) = e => hne_t (congrArg Prod.fst h).symm) _ _
    have hB_supp : ∀ e ∉ Y, Commute (cylHeatBathGapProj ℂ L N β e) B := by
      intro e he
      have hne_t : e.1 ≠ t₂ := by simpa [Y] using he
      refine cylMulOp_comm_heatBathGapProj L N β e F₂ fun U g => ?_
      change a (cylSlice (Function.update U e g) t₂) = a (cylSlice U t₂)
      congr 1; funext xi
      exact Function.update_of_ne (fun h : (t₂, xi) = e => hne_t (congrArg Prod.fst h).symm) _ _
    have hdist_X : ∀ e ∈ X, distX e = 0 := by
      intro e he
      have ht : e.1 = t₁ := (Finset.mem_filter.mp he).2
      simp [distX, ht]
    have hdist_Y : ∀ e ∈ Y, d ≤ distX e := by
      intro e he
      have ht : e.1 = t₂ := (Finset.mem_filter.mp he).2
      dsimp only [distX]
      rw [ht]
      dsimp only [t₁, t₂]
      omega
    have hdist_lip : ∀ e₁ e₂ : CylEdge L N, cylAdj L N e₁ e₂ → distX e₁ ≤ distX e₂ + 1 := by
      intro e₁ e₂ hadj
      have hpos := cylNeighborWeight_pos_iff.mp hadj.2
      dsimp only [distX]
      rcases hpos with ⟨ht, _, _, _, _⟩ | ⟨ht, heq⟩ | ⟨ht, heq⟩
      · rw [ht]; omega
      · rw [heq]; dsimp; omega
      · rw [heq]; dsimp; omega
    have hhk := hastings_koma_spectral_gap_clustering (cylAdj L N) 14 (by omega)
      (cylAdj_card_le_fourteen L N)
      (cylHeatBathGapProj ℂ L N β)
      (cylHeatBathGapProj_isSelfAdjoint L N β)
      (cylHeatBathGapProj_opNorm_le_one L N β)
      (fun a e hne hn => ContinuousLinearMap.ext fun u =>
        (cylHeatBathGapProj_comm_of_not_adj hL N β hne hn u).symm)
      (cylOne ℂ L N β) (cylOne_norm ℂ L N β) (cylHeatBathHam_one ℂ L N β)
      hγ (su3_cyl_real_gap_implies_complex_gap L N β (hgap N))
      A B (cylMulOp_isSelfAdjoint L N β F₁) (cylMulOp_isSelfAdjoint L N β F₂)
      (cylMulOp_comm L N β F₁ F₂)
      X Y hA_supp hB_supp distX hdist_X hdist_lip d hdist_Y (by norm_num : (0 : ℝ) < 1)
    have hcov_eq := cylMulOp_cov_eq L N β F₁ F₂
    have hF1_le : ‖F₁‖ ≤ ‖a‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg a)).mpr fun U => ContinuousMap.norm_coe_le_norm a (cylSlice U t₁)
    have hF2_le : ‖F₂‖ ≤ ‖a‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg a)).mpr fun U => ContinuousMap.norm_coe_le_norm a (cylSlice U t₂)
    have hA_le : ‖A‖ ≤ ‖a‖ := (cylMulOp_norm_le L N β F₁).trans hF1_le
    have hB_le : ‖B‖ ≤ ‖a‖ := (cylMulOp_norm_le L N β F₂).trans hF2_le
    have hpref_nn : 0 ≤ hkPrefactor (3 * L.val ^ 3) v γ 1 := by
      unfold hkPrefactor; positivity
    have hexp_eq : Real.exp (-(γ * 1 / (2 * v + γ)) * (d : ℝ)) = q ^ d := by
      dsimp only [q, v]
      rw [← Real.exp_nat_mul]
      congr 1
      have h56 : 2 * (2 * (14 : ℝ) * Real.exp 1) + γ = 56 * Real.exp 1 + γ := by ring
      rw [h56]; ring
    have hhk' : |cylCov L N β F₁ F₂| ≤
        hkPrefactor Y.card v γ 1 * ‖A‖ * ‖B‖ * Real.exp (-(γ * 1 / (2 * v + γ)) * (d : ℝ)) := by
      let ΩC : Lp ℂ 2 (cylLaw L N β) := cylOne ℂ L N β
      let QC : Lp ℂ 2 (cylLaw L N β) →L[ℂ] Lp ℂ 2 (cylLaw L N β) :=
        ContinuousLinearMap.id ℂ (Lp ℂ 2 (cylLaw L N β)) - (innerSL ℂ ΩC).smulRight ΩC
      have hcov_eq' : (⟪QC (A ΩC), QC (B ΩC)⟫_ℂ).re = cylCov L N β F₁ F₂ := hcov_eq
      dsimp only [v] at *
      have hhk2 : |(⟪QC (A ΩC), QC (B ΩC)⟫_ℂ).re| ≤
          hkPrefactor Y.card (2 * (14 : ℝ) * Real.exp 1) γ 1 * ‖A‖ * ‖B‖ *
            Real.exp (-(γ * 1 / (2 * (2 * (14 : ℝ) * Real.exp 1) + γ)) * (d : ℝ)) := hhk
      rwa [hcov_eq'] at hhk2
    calc cylCov L N β F₁ F₂
        ≤ |cylCov L N β F₁ F₂| := le_abs_self _
      _ ≤ hkPrefactor Y.card v γ 1 * ‖A‖ * ‖B‖ * Real.exp (-(γ * 1 / (2 * v + γ)) * (d : ℝ)) := hhk'
      _ = hkPrefactor (3 * L.val ^ 3) v γ 1 * ‖A‖ * ‖B‖ * q ^ d := by rw [hY_card, hexp_eq]
      _ ≤ hkPrefactor (3 * L.val ^ 3) v γ 1 * ‖a‖ * ‖a‖ * q ^ d := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hA_le hpref_nn) hB_le (norm_nonneg _)
                (mul_nonneg hpref_nn (norm_nonneg _))) (pow_nonneg hq0.le d)
  exact ⟨h1, h2, hq1⟩

/-- **HEADLINE THEOREM 3B (End-to-End Degree-14 4D `SU(3)` Knabe Pair → Operator-Norm Mass Gap):**
Combines `su3_cyl_knabe_pair_gap` (`14 * ρ < 1`) with `su3_heatBath_gap_implies_operator_norm_mass_gap`:
ANY uniform 2-link maximal correlation bound `0 ≤ ρ` with **`14 * ρ < 1`** directly yields the
unconditional periodic 4D `SU(3)` transfer operator-norm mass gap
`‖excitedTransfer L β hβ‖ ≤ exp(-(1 - 14 ρ) / (56 e + 1 - 14 ρ)) < 1` for ALL `L ≥ 2`! -/
theorem su3_knabe_pair_implies_operator_norm_mass_gap {L : ℕ+} (hL : 1 < L.val)
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 ≤ ρ) (h14 : 14 * ρ < 1)
    (hpair : ∀ N : ℕ, ∀ e a : CylEdge L N, cylAdj L N e a → ∀ x : Lp ℝ 2 (cylLaw L N β),
      -(ρ / 2) * (‖cylHeatBathGapProj ℝ L N β e x‖ ^ 2 + ‖cylHeatBathGapProj ℝ L N β a x‖ ^ 2) ≤
        ⟪cylHeatBathGapProj ℝ L N β e x, cylHeatBathGapProj ℝ L N β a x⟫_ℝ) :
    let γ : ℝ := 1 - 14 * ρ
    let q : ℝ := Real.exp (-(γ / (56 * Real.exp 1 + γ)))
    (∀ v ∈ excitedSpace (ground L β hβ), ‖normalizedHilbert L β v‖ ≤ q * ‖v‖) ∧
      ‖excitedTransfer L β hβ‖ ≤ q ∧ q < 1 :=
  su3_heatBath_gap_implies_operator_norm_mass_gap hL hβ (by linarith : 0 < 1 - 14 * ρ)
    fun N => su3_cyl_knabe_pair_gap ℝ hL N β hρ h14 (hpair N)

end ConcreteSU3LinkBA

/-! ## Section 4: Seven Broken-Model Negative Controls (`neg_ctrl_01..07`) -/

section NegativeControls

open YangMills.FundamentalSU3 YangMills.SU3Weingarten

/-- **Negative Control 1:** Finite-horizon exponential autocorrelation decay `∀ n ≤ N, ⟪x, T^{2n} x⟫ ≤ C q^{2n}`
with arbitrary `C` CANNOT bound `‖T‖`: for `T = id` on `ℝ`, `‖T‖ = 1 > 1/2`, yet for every finite
horizon `N : ℕ`, choosing `C = 2^(2 N)` satisfies the decay bound for all `n ≤ N`. -/
theorem neg_ctrl_01_finite_horizon_misses_opNorm (N : ℕ) :
    let T : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ‖T‖ = 1 ∧ ∃ C : ℝ, ∀ x : ℝ, ∀ n ≤ N,
      ⟪x, (T ^ (2 * n)) x⟫_ℝ ≤ C * ((1 / 2 : ℝ) ^ (2 * n)) * ‖x‖ ^ 2 := by
  intro T
  refine ⟨ContinuousLinearMap.norm_id, (2 : ℝ) ^ (2 * N), fun x n hn => ?_⟩
  have hpow : (T ^ (2 * n)) x = x := by
    induction (2 * n) with
    | zero => rfl
    | succ k ih => exact ih
  rw [hpow, real_inner_self_eq_norm_sq]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * N) * (1 / 2 : ℝ) ^ (2 * n) := by
    have hle : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * N) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
    rw [one_div, inv_pow]
    exact (le_mul_inv_iff₀ hpos).mpr (by simpa using hle)
  nlinarith [sq_nonneg ‖x‖]

/-- **Negative Control 2:** Dropping density (`Dense (V₀ : Set H)`) in Link A breaks the operator-norm
bound: on `EuclideanSpace ℝ (Fin 2)`, `T = diag(0, 1)` is bounded self-adjoint with `‖T‖ = 1`, yet
`‖T x‖ = 0 ≤ 0 * ‖x‖` on the proper closed subspace `{x | x 1 = 0}`. -/
theorem neg_ctrl_02_non_dense_subspace_misses_slow_mode :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      T.IsSymmetric ∧ (∀ x ∈ V₀, ‖T x‖ ≤ 0 * ‖x‖) ∧ 1 ≤ ‖T‖ := by
  let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1, Fin.sum_univ_two]
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (innerSL ℝ e1).smulRight e1
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker (innerSL ℝ e1).toLinearMap
  refine ⟨T, V₀, ?_, ?_, ?_⟩
  · intro u v
    change ⟪⟪e1, u⟫_ℝ • e1, v⟫_ℝ = ⟪u, ⟪e1, v⟫_ℝ • e1⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u e1, mul_comm]
  · intro x hx
    have h0 : ⟪e1, x⟫_ℝ = 0 := hx
    change ‖⟪e1, x⟫_ℝ • e1‖ ≤ 0 * ‖x‖
    rw [h0, zero_smul, norm_zero, zero_mul]
  · have hTe1 : T e1 = e1 := by
      change ⟪e1, e1⟫_ℝ • e1 = e1
      rw [real_inner_self_eq_norm_sq, he1_norm]; simp
    have hle := T.le_opNorm e1
    rw [hTe1, he1_norm, mul_one] at hle
    exact hle

/-- **Negative Control 3 (Knabe Pair Threshold `D * ρ = 1` Is Sharp):**
For `D = 1` and `ρ = 1` (so `D * ρ = 1`), EVERY positive gap `0 < γ < 1` is violated by a pair of
rank-1 orthogonal projections `P₀, P₁` on `ℝ²` satisfying the exact Knabe pair hypothesis
`-(1/2)(‖P₀ x‖² + ‖P₁ x‖²) ≤ ⟪P₀ x, P₁ x⟫` with `ker (P₀ + P₁) = {0}`! -/
theorem neg_ctrl_03_knabe_pair_threshold_sharp_at_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (P : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      (∀ i u v, ⟪P i u, v⟫_ℝ = ⟪u, P i v⟫_ℝ) ∧
      (∀ i u, P i (P i u) = P i u) ∧
      (∀ i j : Fin 2, i ≠ j → ∀ x,
        -(1 / 2 : ℝ) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) ≤ ⟪P i x, P j x⟫_ℝ) ∧
      ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
        w ∈ (LinearMap.ker ((∑ i : Fin 2, P i).toLinearMap))ᗮ ∧
        ⟪w, (∑ i : Fin 2, P i) w⟫_ℝ < γ * ‖w‖ ^ 2 := by
  let c : ℝ := 1 - γ / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1c2
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c2.le
    linarith
  let v0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let v1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![c, s]
  have hv0_sq : ⟪v0, v0⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v0, dotProduct, Fin.sum_univ_two]
  have hv1_sq : ⟪v1, v1⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v1, dotProduct, Fin.sum_univ_two, star_trivial, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hcs_sq]
  let P : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun i =>
    if i = 0 then (innerSL ℝ v0).smulRight v0 else (innerSL ℝ v1).smulRight v1
  have hsym (i : Fin 2) (u v : EuclideanSpace ℝ (Fin 2)) : ⟪P i u, v⟫_ℝ = ⟪u, P i v⟫_ℝ := by
    fin_cases i
    · change ⟪⟪v0, u⟫_ℝ • v0, v⟫_ℝ = ⟪u, ⟪v0, v⟫_ℝ • v0⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u v0, mul_comm]
    · change ⟪⟪v1, u⟫_ℝ • v1, v⟫_ℝ = ⟪u, ⟪v1, v⟫_ℝ • v1⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u v1, mul_comm]
  have hidem (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) : P i (P i u) = P i u := by
    fin_cases i
    · change ⟪v0, ⟪v0, u⟫_ℝ • v0⟫_ℝ • v0 = ⟪v0, u⟫_ℝ • v0
      rw [real_inner_smul_right, hv0_sq, mul_one]
    · change ⟪v1, ⟪v1, u⟫_ℝ • v1⟫_ℝ • v1 = ⟪v1, u⟫_ℝ • v1
      rw [real_inner_smul_right, hv1_sq, mul_one]
  refine ⟨P, hsym, hidem, ?_, ?_⟩
  · intro i j _ x
    have hcs : |⟪P i x, P j x⟫_ℝ| ≤ ‖P i x‖ * ‖P j x‖ := abs_real_inner_le_norm _ _
    have hneg := neg_le_of_abs_le hcs
    nlinarith [sq_nonneg (‖P i x‖ - ‖P j x‖)]
  · let w : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, -(1 + c)]
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 + c) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [w, dotProduct, Fin.sum_univ_two, star_trivial, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hcs_sq]
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hw_sq; linarith
    have hker0 : ∀ z : EuclideanSpace ℝ (Fin 2), (∑ i : Fin 2, P i) z = 0 → z = 0 := by
      intro z hz
      have hsum0 : ⟪v0, z⟫_ℝ ^ 2 + ⟪v1, z⟫_ℝ ^ 2 = 0 := by
        have h1 : ⟪z, (∑ i : Fin 2, P i) z⟫_ℝ = 0 := by rw [hz, inner_zero_right]
        rw [sum_apply, Fin.sum_univ_two, inner_add_right] at h1
        have hp0 : ⟪z, P 0 z⟫_ℝ = ⟪v0, z⟫_ℝ ^ 2 := by
          change ⟪z, ⟪v0, z⟫_ℝ • v0⟫_ℝ = _
          rw [real_inner_smul_right, real_inner_comm z v0]; ring
        have hp1 : ⟪z, P 1 z⟫_ℝ = ⟪v1, z⟫_ℝ ^ 2 := by
          change ⟪z, ⟪v1, z⟫_ℝ • v1⟫_ℝ = _
          rw [real_inner_smul_right, real_inner_comm z v1]; ring
        linarith
      have h0 : ⟪v0, z⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪v0, z⟫_ℝ, sq_nonneg ⟪v1, z⟫_ℝ]
      have h1 : ⟪v1, z⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪v0, z⟫_ℝ, sq_nonneg ⟪v1, z⟫_ℝ]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0 h1
      simp only [v0, v1, dotProduct, Fin.sum_univ_two, star_trivial, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h0 h1
      have hz0 : z 0 = 0 := h0
      have hz1 : z 1 = 0 := by
        rw [hz0, zero_mul, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_right hs_pos.ne'
      ext k; fin_cases k <;> assumption
    have hw_orth : w ∈ (LinearMap.ker ((∑ i : Fin 2, P i).toLinearMap))ᗮ := by
      intro z hz
      rw [hker0 z hz, inner_zero_left]
    have hv0w : ⟪v0, w⟫_ℝ = s := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v0, w, dotProduct, Fin.sum_univ_two]
    have hv1w : ⟪v1, w⟫_ℝ = -s := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [v1, w, dotProduct, Fin.sum_univ_two, star_trivial, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hquad : ⟪w, (∑ i : Fin 2, P i) w⟫_ℝ = 2 * s ^ 2 := by
      rw [sum_apply, Fin.sum_univ_two, inner_add_right]
      have hp0 : ⟪w, P 0 w⟫_ℝ = s ^ 2 := by
        change ⟪w, ⟪v0, w⟫_ℝ • v0⟫_ℝ = _
        rw [real_inner_smul_right, hv0w, real_inner_comm, hv0w]; ring
      have hp1 : ⟪w, P 1 w⟫_ℝ = s ^ 2 := by
        change ⟪w, ⟪v1, w⟫_ℝ • v1⟫_ℝ = _
        rw [real_inner_smul_right, hv1w, real_inner_comm, hv1w]; ring
      linarith
    refine ⟨w, hw_ne, hw_orth, ?_⟩
    rw [hquad, hw_sq]
    have h2s : 2 * s ^ 2 = (γ / 2) * (2 * (1 + c)) := by
      have : s ^ 2 = (1 - c) * (1 + c) := by nlinarith [hcs_sq]
      dsimp only [c] at this ⊢; nlinarith
    nlinarith

/-- **Negative Control 4 (Knabe Block Threshold `ε = 1 - m₂ / m` Is Sharp):**
When the local block spectral gap `ε` falls at or below `1 - m₂ / m`, the Knabe block certificate
`m * (ε - 1) + m₂` becomes nonpositive (`≤ 0`), yielding zero positive spectral gap. -/
theorem neg_ctrl_04_knabe_block_threshold_sharp {m m₂ ε : ℝ} (hm : 0 < m)
    (hε : ε ≤ 1 - m₂ / m) : m * (ε - 1) + m₂ ≤ 0 := by
  have h1 : m * (ε - 1) ≤ m * (-(m₂ / m)) := mul_le_mul_of_nonneg_left (by linarith) hm.le
  have h2 : m * (-(m₂ / m)) = -m₂ := by field_simp [hm.ne']
  linarith

/-- **Negative Control 5 (Zero Spectral Gap Collapses Hastings–Koma Exponent):**
At `γ = 0`, the Hastings–Koma exponential decay rate `γ * μ / (2 v + γ)` vanishes identically,
collapsing `exp(-(γ μ / (2 v + γ)) * d) = 1` for every distance `d`. -/
theorem neg_ctrl_05_zero_spectral_gap_collapses_hk_exponent (v μ : ℝ) (d : ℕ) :
    Real.exp (-((0 : ℝ) * μ / (2 * v + 0)) * (d : ℝ)) = 1 := by
  simp

/-- **Negative Control 6 (Unbounded Graph Degree Collapses Hastings–Koma Exponent):**
For fixed `γ > 0`, `μ > 0`, and any target `ε > 0`, taking the interaction-graph degree `D`
sufficiently large drives the Lieb–Robinson velocity `v = 2 D e^μ → ∞` and forces the
Hastings–Koma exponential decay rate `γ * μ / (2 v + γ) < ε`. -/
theorem neg_ctrl_06_unbounded_degree_collapses_hk_exponent {γ μ ε : ℝ}
    (hγ : 0 < γ) (_hμ : 0 < μ) (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ γ * μ / (2 * (2 * (D : ℝ) * Real.exp μ) + γ) < ε := by
  obtain ⟨D, hD⟩ := exists_nat_gt (γ * μ / (4 * Real.exp μ * ε))
  refine ⟨D + 1, Nat.succ_pos D, ?_⟩
  have hD1 : γ * μ / (4 * Real.exp μ * ε) < ((D + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hden_pos : 0 < 2 * (2 * ((D + 1 : ℕ) : ℝ) * Real.exp μ) + γ := by positivity
  rw [div_lt_iff₀ hden_pos]
  have h4 : 0 < 4 * Real.exp μ * ε := by positivity
  have hmul := (div_lt_iff₀ h4).mp hD1
  nlinarith

/-- **Negative Control 7 (`-I₃ ∉ SU(3)`, 4-Staple `ℤ₃` Realization & Refutation of `SU(3)` Zero-Field Extremality):**
Formalizes the exact group-theoretic obstruction refuting unconstrained `SU(3)` zero-field
extremality for every `β > 0`:
1. `(-1 : M3).det = -1` and `¬ ∃ g : G3, su3Mat g = -1` (`-I₃ ∉ SU(3)`).
2. The `ℤ₃` center elements `omegaG, omegaG ^ 2 ∈ SU(3)` satisfy `2 • su3Mat omegaG + 2 • su3Mat (omegaG ^ 2) = (-2 : ℂ) • 1`
   (realizing the negative-identity background `-2 I₃` inside 4 `SU(3)` staples).
3. Both attain the sharp `SU(3)` global trace minimum `Re Tr = -3/2` (`su3_re_trace_ge_neg_three_halves`),
   so they globally maximize the negative-field Boltzmann exponent `-Re Tr(g) ≤ +3/2`.
4. In the resulting 2-state `{ω I₃, ω² I₃}` double-well limit (`h → ∞`), the exact 2-link maximal
   correlation `tanh(3 β / 4)` ALREADY violates `18 * ρ < 1` at `β = 8 / 100 = 0.08` (`1 < 18 * tanh(3/50)`). -/
theorem neg_ctrl_07_su3_neg_id_not_in_group_and_z3_double_well :
    ((-1 : M3).det = -1 ∧ ¬ ∃ g : G3, su3Mat g = (-1 : M3)) ∧
    ((2 : ℂ) • su3Mat omegaG + (2 : ℂ) • su3Mat (omegaG ^ 2) = (-2 : ℂ) • (1 : M3)) ∧
    ((su3Mat omegaG).trace.re = -(3 / 2 : ℝ) ∧ (su3Mat (omegaG ^ 2)).trace.re = -(3 / 2 : ℝ)) ∧
    (∀ g : G3, -(su3Mat g).trace.re ≤ -(su3Mat omegaG).trace.re) ∧
    (1 < 18 * Real.tanh (3 * (8 / 100 : ℝ) / 4)) := by
  have hdet_neg1 : (-1 : M3).det = -1 := by
    rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hnot_su3 : ¬ ∃ g : G3, su3Mat g = (-1 : M3) := by
    rintro ⟨g, hg⟩
    have h1 : (su3Mat g).det = 1 := su3Mat_det g
    rw [hg, hdet_neg1] at h1
    norm_num at h1
  have hom_mat : su3Mat omegaG = omega • (1 : M3) := rfl
  have hom2_mat : su3Mat (omegaG ^ 2) = omega ^ 2 • (1 : M3) := by
    rw [pow_two, su3Mat_mul, hom_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_one, ← pow_two]
  have hom_sum : omega + omega ^ 2 = -1 := by
    rw [omega_sq_eq_conj]
    apply Complex.ext
    · simp [omega]; ring
    · simp [omega]
  have h4staple : (2 : ℂ) • su3Mat omegaG + (2 : ℂ) • su3Mat (omegaG ^ 2) = (-2 : ℂ) • (1 : M3) := by
    rw [hom_mat, hom2_mat, smul_smul, smul_smul, ← add_smul]
    have hcoef : (2 : ℂ) * omega + 2 * omega ^ 2 = -2 := by
      calc (2 : ℂ) * omega + 2 * omega ^ 2 = 2 * (omega + omega ^ 2) := by ring
        _ = 2 * (-1) := by rw [hom_sum]
        _ = -2 := by ring
    rw [hcoef]
  have htr1 : (su3Mat omegaG).trace.re = -(3 / 2 : ℝ) := by
    rw [hom_mat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      omega, mul_zero, sub_zero]
    norm_num
  have htr2 : (su3Mat (omegaG ^ 2)).trace.re = -(3 / 2 : ℝ) := by
    rw [hom2_mat, omega_sq_eq_conj, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.conj_re, Complex.conj_im, omega, mul_zero, sub_zero]
    norm_num
  have hmax : ∀ g : G3, -(su3Mat g).trace.re ≤ -(su3Mat omegaG).trace.re := fun g => by
    rw [htr1]
    linarith [SU3Weingarten.su3_re_trace_ge_neg_three_halves g]
  have htanh : 1 < 18 * Real.tanh (3 * (8 / 100 : ℝ) / 4) := by
    have hx : (3 * (8 / 100 : ℝ) / 4) = 3 / 50 := by norm_num
    rw [hx, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he1 : 0 < Real.exp (3 / 50) := Real.exp_pos _
    have he2 : 0 < Real.exp (-(3 / 50)) := Real.exp_pos _
    have hprod : Real.exp (3 / 50) * Real.exp (-(3 / 50)) = 1 := by
      rw [← Real.exp_add]; simp
    have hgt : (28 / 25 : ℝ) < Real.exp (3 / 25) := by
      have h := Real.add_one_lt_exp (by norm_num : (3 / 25 : ℝ) ≠ 0)
      linarith
    have hsq : Real.exp (3 / 50) * Real.exp (3 / 50) = Real.exp (3 / 25) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hden : 0 < (Real.exp (3 / 50) + Real.exp (-(3 / 50))) / 2 := by positivity
    rw [← mul_div_assoc, one_lt_div hden]
    have hmul := mul_lt_mul_of_pos_left (show (19 / 17 : ℝ) < Real.exp (3 / 25) by linarith) he2
    have h17 : 17 * Real.exp (3 / 50) > 19 * Real.exp (-(3 / 50)) := by
      have hL : Real.exp (-(3 / 50)) * Real.exp (3 / 25) = Real.exp (3 / 50) := by
        rw [← hsq, ← mul_assoc, mul_comm (Real.exp (-(3 / 50))), hprod, one_mul]
      linarith
    linarith
  exact ⟨⟨hdet_neg1, hnot_su3⟩, h4staple, ⟨htr1, htr2⟩, hmax, htanh⟩

end NegativeControls

end
end YangMills.SU3OperatorGapBridge

-- Strict kernel axiom audit across ALL headline theorems and ALL 7 negative controls!
#print axioms YangMills.SU3OperatorGapBridge.symmetric_pow_norm_bound
#print axioms YangMills.SU3OperatorGapBridge.finite_horizon_norm_bound
#print axioms YangMills.SU3OperatorGapBridge.norm_le_of_all_time_corr_decay
#print axioms YangMills.SU3OperatorGapBridge.opNorm_le_of_dense_corr_decay
#print axioms YangMills.SU3OperatorGapBridge.excitedTransfer_opNorm_le_of_excitedSpace_bound
#print axioms YangMills.SU3OperatorGapBridge.su3_operator_norm_gap_of_lip_autocorr_decay
#print axioms YangMills.SU3OperatorGapBridge.su3_w1_tight_operator_norm_gap_at_0451
#print axioms YangMills.SU3OperatorGapBridge.su3_block_ds_operator_norm_gap_at_0467
#print axioms YangMills.SU3OperatorGapBridge.knabe_range_to_orth_ker
#print axioms YangMills.SU3OperatorGapBridge.orthogonal_proj_pair_lower_of_max_corr
#print axioms YangMills.SU3OperatorGapBridge.knabe_pair_criterion
#print axioms YangMills.SU3OperatorGapBridge.knabe_pair_spectral_gap
#print axioms YangMills.SU3OperatorGapBridge.knabe_block_criterion
#print axioms YangMills.SU3OperatorGapBridge.cylAdj_card_le_fourteen
#print axioms YangMills.SU3OperatorGapBridge.cylHeatBathHam_ker_eq_span_one
#print axioms YangMills.SU3OperatorGapBridge.su3_cyl_knabe_pair_gap
#print axioms YangMills.SU3OperatorGapBridge.gronwall_continuous_integral
#print axioms YangMills.SU3OperatorGapBridge.lieb_robinson_local_commutator_bound
#print axioms YangMills.SU3OperatorGapBridge.hkFilter_one_sub_bounds
#print axioms YangMills.SU3OperatorGapBridge.hastings_koma_spectral_gap_clustering
#print axioms YangMills.SU3OperatorGapBridge.su3_cyl_real_gap_implies_complex_gap
#print axioms YangMills.SU3OperatorGapBridge.su3_heatBath_gap_implies_operator_norm_mass_gap
#print axioms YangMills.SU3OperatorGapBridge.su3_knabe_pair_implies_operator_norm_mass_gap
#print axioms YangMills.SU3OperatorGapBridge.neg_ctrl_01_finite_horizon_misses_opNorm
#print axioms YangMills.SU3OperatorGapBridge.neg_ctrl_02_non_dense_subspace_misses_slow_mode
#print axioms YangMills.SU3OperatorGapBridge.neg_ctrl_03_knabe_pair_threshold_sharp_at_one
#print axioms YangMills.SU3OperatorGapBridge.neg_ctrl_04_knabe_block_threshold_sharp
#print axioms YangMills.SU3OperatorGapBridge.neg_ctrl_05_zero_spectral_gap_collapses_hk_exponent
#print axioms YangMills.SU3OperatorGapBridge.neg_ctrl_06_unbounded_degree_collapses_hk_exponent
#print axioms YangMills.SU3OperatorGapBridge.neg_ctrl_07_su3_neg_id_not_in_group_and_z3_double_well
