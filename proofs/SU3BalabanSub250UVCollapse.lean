/-
  SU3BalabanSub250UVCollapse.lean
  ===============================
  **Foundational Balaban Lemma #15 (Module #38 in `yang` Mathlib Suite):**
  Unconditional Sub-`250` Multi-Block (`β ≥ 245` ALL `M ≥ 2`, `β ≥ 230` ALL `M ≥ 3`) &
  Sub-`340` All-`M` (`β ≥ 335` ALL `M : ℕ+`) Multi-Step 2-Loop UV RG Collapse Directly on Mathlib
  `dampedHessianOp`, `su3DampedGaussWeight`, `su3DExpMat`, & `PublicWilson.wilsonLaw`!

  Upgrades Foundational Balaban Lemma #14 (`SU3BalabanSub1kUVCollapse.lean`, `β ≥ 990` all `M` /
  `β ≥ 910` `M ≥ 2`, `3105095e`) by another **`3.71×` on all multi-block lattices (`910 → 245`;
  `4.04×` vs `990`; `18.4×` vs Lemma #13's `4,500`; `81.6×` vs Lemma #12's `20,000`; `2,449×` vs
  Lemma #11's `600,000`; `4.08 × 10³³×` vs Lemma #9's `10³⁶`)** and **`2.96×` uniformly across
  all `M ≥ 1` (`990 → 335`)** via four exact first-principles Mathlib pillars:

  1. **Midpoint-Centered 8D `SU(3)` Covering (`266×` Sharper) + Exact Haar-Symmetric Jensen-Axial
     Partition Function Floor (`3.46×` Smaller Energy Penalty) → Sub-`230` Axial Peierls:**
     Replaces diameter-width 8D bins with explicit bin-midpoint centers (`(29, 8, 5, 5, 5, 4, 14, 14)`,
     `22,736,000 / ε⁸` vs `6.05 × 10⁹ / ε⁸`, `266×` sharper directly on `su3Haar`), and proves via
     Schur conjugation/inversion symmetry of `frobBall ε` (`E_{B₀}[U] = μ I₃` with `1 - ε²/6 ≤ μ ≤ 1`),
     exact `49 M⁴`-link factorization, and 6-line `exp`-Jensen (`Real.add_one_le_exp`) the sharpened
     partition lower bound `(c⁴⁹ exp(-49 β ε²))^{M⁴} ≤ Z_M(β)`, slashing the axial Peierls energy
     penalty from `(509/48) ε²` to **`(49/16) ε²`** (`ε = 2 / √β`), collapsing `blockLargeFieldActivityAxialJensen`
     below `1 / 10⁶ < 7 / 10⁶` for EVERY `β ≥ 230` at `δ = 1` (`Re Tr(U_p) ≥ 0` vortex exclusion)!
  2. **First-Principles Two-Species `(N₉ SF, N₃₃ LF)` Fernández–Procacci Non-Vanishing (`3.18×` Budget):**
     Generalizes `fernandez_procacci_nonvanishing` to species-weighted `p : P → ℝ` on arbitrary
     `PolymerModel P`, proving exact partition-function non-vanishing `P.Z Λ ≠ 0` and ratio bounds
     for the **joint coupled two-species `(Site M × Bool)` polymer gas** separating nearest-neighbor
     face-sharing small-field polymers (`N₉`, `L₁ ≤ 1`, `8` neighbors, `ρ_SF = 425/10,000`, `γ_SF = 348/1,000`,
     certified SF budget **`2771 / 100,000`**, `3.18×` larger than Lemma #14's `872,608 / 10⁸`) from
     full `33`-block large-field Peierls polymers (`N₃₃`, `32` neighbors, unrescaled `ρ_LF = 1/100,000`,
     `γ_LF = 3/10`, budget `7 / 1,000,000`, cross-coupled to all `33` `SF` sites in `N₃₃`)!
  3. **Thomson-Sharpened Full-24 `O(β⁻²)` Quartic Variance (`530 → 347 / β²`) + Exact `3 × 3`
     Thomson `Star₉` Gram-Determinant Cubic Cumulant (`M = 2: 5.04 / β`, `M ≥ 3: 4.59 / β`):**
     Combines Thomson `Star₉` plaquette variance bounds (`max P_pp ≤ 3.001/β`, `∑ P_pp ≤ 49/β`,
     `∑ P_pp² ≤ 110/β²`) with `su3DampedGaussian_exact_quartic_covariance` to cut full-24 quartic
     variance `1.53×` to **`≤ (347 / β²) Z₈`** across ALL `M : ℕ+`, and lifts `Star₉` flows through
     `covDet3_mono_of_loewner` (`0 ⪯ G_true ⪯ (1/β) G_{Star₉}` by linear Thomson duality on `x₀ Φ_p + x₁ Φ_a + x₂ Φ_b`),
     kernel-verifying all `42` `3 × 3` `Star₉` Gram determinants to slash `M = 2` cubic from `7.27/β`
     to **`5.04/β`** and `M ≥ 3` cubic from `6.55/β` to **`4.59/β`** (`1.44×` sharper)!
  4. **Unconditional Sub-`250` Multi-Block (`β ≥ 245` ALL `M ≥ 2`, `β ≥ 230` ALL `M ≥ 3`) & Sub-`340`
     All-`M` (`β ≥ 335`) Multi-Step 2-Loop UV Collapse + `R_Λ^{exact}` Bridge + `6` Negative Controls:**
     Certifies all five channels simultaneously inside `(2771/10⁵, 7/10⁶)` across every multi-step
     2-loop trajectory (`R_Λ^{exact}` invariant within `exp(± 1/122)` for `M ≥ 2` at `β_k ≥ 245` and
     `exp(± 1/167)` for all `M ≥ 1` at `β_k ≥ 335`).

  Honest mathematical scope boundary:
  - All theorems hold at fixed lattice spacing `a > 0` across every finite torus size `M : ℕ+`.
  - `β ≥ 245` (`M ≥ 2`), `β ≥ 230` (`M ≥ 3`), and `β ≥ 335` (all `M ≥ 1`) are strictly where this
    analytic upper estimate certifies multi-step UV stability (not physical failure bounds below `230`).
  - At `δ = 1` (`Re Tr(U_p) ≥ 0` vortex exclusion), the `11` depth-1 interior chords satisfy
    `‖U_i - 1‖_F ≤ √6` while the full `17`-chord `‖X_i‖_F ≤ 4` truncation is enforced on the Gaussian
    measure by Channel 5 (`≤ 272 exp(-β/3) < 10⁻³¹`).
  - The remaining intermediate crossover canyon `(0.451/0.743, 245..335)` and the Clay Millennium
    continuum limit `a → 0` remain explicitly OPEN.

  Author: M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes).
  Axiom hygiene: `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

import SU3BalabanSub1kUVCollapse

set_option autoImplicit false

namespace YangMills.SU3BalabanSub250UV

open MeasureTheory Filter Topology Real Set Matrix
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3BalabanBlock
open YangMills.SU3BalabanMultiStep YangMills.SU3BalabanSharp
open YangMills.SU3BalabanBgGauss YangMills.SU3W1Gap YangMills.SU3W1TightGap
open YangMills.SU3TemporalGap YangMills.SU3NonzeroPolymer
open YangMills.SU3BalabanHaarJac YangMills.SU3BalabanReblock
open YangMills.SU3BalabanParityUV YangMills.SU3BalabanSharpUV
open YangMills.SU3BalabanTwoLoopUV YangMills.SU3BalabanSub10kUV
open YangMills.SU3BalabanSub1kUV
open YangMills.WilsonPolymer
open scoped BigOperators Matrix.Norms.Frobenius ENNReal ComplexConjugate

noncomputable section

/-! ## 1. Midpoint-Centered 8D `SU(3)` Covering (`266×` Sharper) & Exact Haar-Symmetric Jensen-Axial Partition Floor (`3.46×` Smaller Energy Penalty) -/

/-- Explicit bin index in `Fin m` partitioning `[0, L]` into `m` equal subintervals of width `L / m`. -/
private def midBin (L : ℝ) (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨min (m - 1) (Nat.floor (x * ((m : ℝ) / L))),
   Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hm Nat.one_pos)⟩

/-- Explicit midpoint of bin `k : Fin m` inside `[0, L]`: `((k + 1/2) / m) * L`. -/
private def binMid (L : ℝ) (m : ℕ) (k : Fin m) : ℝ :=
  ((k.val : ℝ) + 1 / 2) * (L / (m : ℝ))

private lemma binMid_mem {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 0 < m) (k : Fin m) :
    0 ≤ binMid L m k ∧ binMid L m k ≤ L := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_le : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
  unfold binMid
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg hL.le hm_pos.le)
  · rw [mul_div_assoc', div_le_iff₀ hm_pos]
    nlinarith

private lemma midBin_dist_le_half {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : 0 ≤ x ∧ x ≤ L) :
    |x - binMid L m (midBin L m hm x)| ≤ L / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set k : Fin m := midBin L m hm x
  set f : ℝ := x * ((m : ℝ) / L)
  have hf0 : 0 ≤ f := mul_nonneg hx.1 (div_nonneg hm_pos.le hL.le)
  have hfm : f ≤ (m : ℝ) := by
    dsimp [f]
    calc x * ((m : ℝ) / L) ≤ L * ((m : ℝ) / L) := mul_le_mul_of_nonneg_right hx.2 (by positivity)
      _ = (m : ℝ) := mul_div_cancel₀ _ hL.ne'
  have hk_bounds : (k.val : ℝ) ≤ f ∧ f ≤ (k.val : ℝ) + 1 := by
    dsimp only [k, midBin]
    by_cases hlt : Nat.floor f < m - 1
    · rw [min_eq_right (Nat.le_of_lt hlt)]
      exact ⟨Nat.floor_le hf0, (Nat.lt_floor_add_one f).le⟩
    · push Not at hlt
      rw [min_eq_left hlt]
      have h1 : ((m - 1 : ℕ) : ℝ) ≤ (Nat.floor f : ℝ) := by exact_mod_cast hlt
      have h2 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : (m - 1) + 1 = m := Nat.sub_add_cancel hm
        exact_mod_cast this
      exact ⟨h1.trans (Nat.floor_le hf0), hfm.trans_eq h2.symm⟩
  have hf_diff : |f - ((k.val : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hx_eq : x - binMid L m k = (f - ((k.val : ℝ) + 1 / 2)) * (L / (m : ℝ)) := by
    dsimp only [f, binMid]
    field_simp [hL.ne', hm_pos.ne']
  rw [hx_eq, abs_mul, abs_of_pos (div_pos hL hm_pos)]
  calc |f - ((k.val : ℝ) + 1 / 2)| * (L / (m : ℝ))
      ≤ (1 / 2 : ℝ) * (L / (m : ℝ)) := mul_le_mul_of_nonneg_right hf_diff (by positivity)
    _ = L / (2 * (m : ℝ)) := by ring

/-- **Theorem 1A (Midpoint-Centered 8D `SU(3)` Covering Lower Bound Directly on `su3Haar`):**
Replacing bin diameters `L / m` with bin-midpoint radii `L / (2 m)` slashes the 8D covering
entropy constant by **`2⁸ = 256×`** directly on `su3Haar (frobBall ε)`! -/
theorem su3Haar_frobBall_ge_of_8d_grid_midpoint {ε : ℝ} (hε : 0 < ε)
    (ms md mt₁ mt₂ mc mφ mb : ℕ)
    (hms : 0 < ms) (hmd : 0 < md) (hmt1 : 0 < mt₁) (hmt2 : 0 < mt₂)
    (hmc : 0 < mc) (hmφ : 0 < mφ) (hmb : 0 < mb)
    (hA : 6 * (Real.pi / (ms : ℝ)) ^ 2 + 2 * (Real.pi / (2 * (md : ℝ))) ^ 2 +
          2 * (Real.pi / (4 * (mt₁ : ℝ))) ^ 2 + 2 * (Real.pi / (4 * (mt₂ : ℝ))) ^ 2 ≤ (ε / 2) ^ 2)
    (hB : (3 / 2 : ℝ) * (Real.pi / (3 * (mc : ℝ))) ^ 2 +
          2 * (Real.pi / (mb : ℝ)) ^ 2 + 2 * (Real.pi / (4 * (mφ : ℝ))) ^ 2 ≤ (ε / 2) ^ 2) :
    ((ms * md * mt₁ * mt₂ * mc * mφ * mb * mb : ℕ) : ℝ)⁻¹ ≤ (su3Haar (frobBall ε)).toReal := by
  classical
  let Grid := Fin ms × Fin md × Fin mt₁ × Fin mt₂ × Fin mc × Fin mφ × Fin mb × Fin mb
  have hcardG : Fintype.card Grid = ms * md * mt₁ * mt₂ * mc * mφ * mb * mb := by
    dsimp [Grid]; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  let center (c : Grid) : G3 :=
    su3FactorA (binMid (2 * Real.pi) ms c.1) (binMid Real.pi md c.2.1)
      (binMid (Real.pi / 2) mt₁ c.2.2.1) (binMid (Real.pi / 2) mt₂ c.2.2.2.1) *
    su3FactorB (binMid (2 * Real.pi / 3) mc c.2.2.2.2.1) (binMid (Real.pi / 2) mφ c.2.2.2.2.2.1)
      (binMid (2 * Real.pi) mb c.2.2.2.2.2.2.1) (binMid (2 * Real.pi) mb c.2.2.2.2.2.2.2)
  have hcover : (Set.univ : Set G3) ⊆ ⋃ c : Grid, (fun w => center c * w) '' frobBall ε := by
    intro u _
    obtain ⟨pu, hu_eq⟩ := su3_two_factor_surjective u
    let c : Grid :=
      (midBin (2 * Real.pi) ms hms pu.s,
       midBin Real.pi md hmd pu.d,
       midBin (Real.pi / 2) mt₁ hmt1 pu.t₁,
       midBin (Real.pi / 2) mt₂ hmt2 pu.t₂,
       midBin (2 * Real.pi / 3) mc hmc pu.c,
       midBin (Real.pi / 2) mφ hmφ pu.φ,
       midBin (2 * Real.pi) mb hmb pu.bt,
       midBin (2 * Real.pi) mb hmb pu.gt)
    refine Set.mem_iUnion.mpr ⟨c, (center c)⁻¹ * u, ?_, by group⟩
    change ‖su3Mat ((center c)⁻¹ * u) - 1‖ ≤ ε
    have hmul : su3Mat (center c) * (su3Mat ((center c)⁻¹ * u) - 1) = su3Mat u - su3Mat (center c) := by
      have hm : su3Mat (center c) * su3Mat ((center c)⁻¹ * u) = su3Mat u := by
        change (center c * ((center c)⁻¹ * u)).val.val = u.val.val; simp
      rw [Matrix.mul_sub, Matrix.mul_one, hm]
    rw [← frob_norm_mul_left_su3 (center c), hmul, hu_eq]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hds := midBin_dist_le_half (by positivity) hms pu.hs
    have hdd := midBin_dist_le_half hpi hmd pu.hd
    have hdt1 := midBin_dist_le_half (by positivity) hmt1 pu.ht₁
    have hdt2 := midBin_dist_le_half (by positivity) hmt2 pu.ht₂
    have hdc := midBin_dist_le_half (by positivity) hmc pu.hc
    have hdφ := midBin_dist_le_half (by positivity) hmφ pu.hφ
    have hdbt := midBin_dist_le_half (by positivity) hmb pu.hbt
    have hdgt := midBin_dist_le_half (by positivity) hmb pu.hgt
    have hsq_le {a b : ℝ} (hab : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hm_t2 : 0 ≤ binMid (Real.pi / 2) mt₂ c.2.2.2.1 ∧ binMid (Real.pi / 2) mt₂ c.2.2.2.1 ≤ Real.pi / 2 :=
      binMid_mem (by positivity) hmt2 c.2.2.2.1
    have hm_φ : 0 ≤ binMid (Real.pi / 2) mφ c.2.2.2.2.2.1 ∧ binMid (Real.pi / 2) mφ c.2.2.2.2.2.1 ≤ Real.pi / 2 :=
      binMid_mem (by positivity) hmφ c.2.2.2.2.2.1
    set A_u := su3FactorA pu.s pu.d pu.t₁ pu.t₂
    set B_u := su3FactorB pu.c pu.φ pu.bt pu.gt
    set A_c := su3FactorA (binMid (2 * Real.pi) ms c.1) (binMid Real.pi md c.2.1)
      (binMid (Real.pi / 2) mt₁ c.2.2.1) (binMid (Real.pi / 2) mt₂ c.2.2.2.1)
    set B_c := su3FactorB (binMid (2 * Real.pi / 3) mc c.2.2.2.2.1) (binMid (Real.pi / 2) mφ c.2.2.2.2.2.1)
      (binMid (2 * Real.pi) mb c.2.2.2.2.2.2.1) (binMid (2 * Real.pi) mb c.2.2.2.2.2.2.2)
    have hdistA_sq : ‖su3Mat A_u - su3Mat A_c‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      have h1 := su3FactorA_frob_sq_le pu.s pu.d pu.t₁ pu.t₂
        (binMid (2 * Real.pi) ms c.1) (binMid Real.pi md c.2.1)
        (binMid (Real.pi / 2) mt₁ c.2.2.1) (binMid (Real.pi / 2) mt₂ c.2.2.2.1) pu.ht₂ hm_t2
      have hs_eq : (2 * Real.pi) / (2 * (ms : ℝ)) = Real.pi / (ms : ℝ) := by ring
      have ht1_eq : (Real.pi / 2) / (2 * (mt₁ : ℝ)) = Real.pi / (4 * (mt₁ : ℝ)) := by ring
      have ht2_eq : (Real.pi / 2) / (2 * (mt₂ : ℝ)) = Real.pi / (4 * (mt₂ : ℝ)) := by ring
      rw [hs_eq] at hds; rw [ht1_eq] at hdt1; rw [ht2_eq] at hdt2
      have h2 := mul_le_mul_of_nonneg_left (hsq_le hds) (by norm_num : (0 : ℝ) ≤ 6)
      have h3 := mul_le_mul_of_nonneg_left (hsq_le hdd) (by norm_num : (0 : ℝ) ≤ 2)
      have h4 := mul_le_mul_of_nonneg_left (hsq_le hdt1) (by norm_num : (0 : ℝ) ≤ 2)
      have h5 := mul_le_mul_of_nonneg_left (hsq_le hdt2) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hdistB_sq : ‖su3Mat B_u - su3Mat B_c‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      have hc_eq : (2 * Real.pi / 3) / (2 * (mc : ℝ)) = Real.pi / (3 * (mc : ℝ)) := by ring
      have hφ_eq : (Real.pi / 2) / (2 * (mφ : ℝ)) = Real.pi / (4 * (mφ : ℝ)) := by ring
      have hb_eq : (2 * Real.pi) / (2 * (mb : ℝ)) = Real.pi / (mb : ℝ) := by ring
      rw [hc_eq] at hdc; rw [hφ_eq] at hdφ; rw [hb_eq] at hdbt hdgt
      have h1 := su3FactorB_frob_sq_le pu.c pu.φ pu.bt pu.gt
        (binMid (2 * Real.pi / 3) mc c.2.2.2.2.1) (binMid (Real.pi / 2) mφ c.2.2.2.2.2.1)
        (binMid (2 * Real.pi) mb c.2.2.2.2.2.2.1) (binMid (2 * Real.pi) mb c.2.2.2.2.2.2.2)
        (Real.pi / (mb : ℝ)) pu.hφ hm_φ hdbt hdgt
      have h2 := mul_le_mul_of_nonneg_left (hsq_le hdc) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h3 := mul_le_mul_of_nonneg_left (hsq_le hdφ) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hdistA : ‖su3Mat A_u - su3Mat A_c‖ ≤ ε / 2 := by nlinarith [norm_nonneg (su3Mat A_u - su3Mat A_c)]
    have hdistB : ‖su3Mat B_u - su3Mat B_c‖ ≤ ε / 2 := by nlinarith [norm_nonneg (su3Mat B_u - su3Mat B_c)]
    have hcenter : center c = A_c * B_c := rfl
    rw [hcenter]
    exact (frob_mul_sub_mul_le A_u A_c B_u B_c).trans (by linarith)
  have h1 : (1 : ℝ≥0∞) ≤ ∑ c : Grid, su3Haar ((fun w => center c * w) '' frobBall ε) := by
    calc (1 : ℝ≥0∞) = su3Haar Set.univ := measure_univ.symm
      _ ≤ su3Haar (⋃ c : Grid, (fun w => center c * w) '' frobBall ε) := measure_mono hcover
      _ ≤ ∑ c : Grid, su3Haar ((fun w => center c * w) '' frobBall ε) :=
            measure_iUnion_fintype_le _ _
  have hshift (g : G3) : su3Haar ((fun w => g * w) '' frobBall ε) = su3Haar (frobBall ε) := by
    have hpre : (fun w => g * w) '' frobBall ε = (fun w => g⁻¹ * w) ⁻¹' frobBall ε := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩; simpa [Set.mem_preimage] using hw
      · intro hx; exact ⟨g⁻¹ * x, hx, by group⟩
    rw [hpre]
    exact (measurePreserving_mul_left su3Haar g⁻¹).measure_preimage (frobBall_measurableSet ε).nullMeasurableSet
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, hcardG, nsmul_eq_mul] at h1
  set Ntot : ℕ := ms * md * mt₁ * mt₂ * mc * mφ * mb * mb
  have hNpos : 0 < Ntot := by dsimp [Ntot]; positivity
  have h1_real : (1 : ℝ) ≤ (Ntot : ℝ) * (su3Haar (frobBall ε)).toReal := by
    have hfin : (Ntot : ℝ≥0∞) * su3Haar (frobBall ε) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    have htr := ENNReal.toReal_mono hfin h1
    simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
    exact htr
  rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hNpos)]
  linarith

/-- Optimal integer midpoint-centered 8D `SU(3)` Haar Frobenius-ball lower bound
`(29, 8, 5, 5, 5, 4, 14, 14)` (`22,736,000 / ε⁸` — **`266×` sharper** than Lemma #4's `6.05 × 10⁹ / ε⁸`!). -/
def haarBallFloor8DMidpoint (ε : ℝ) : ℝ :=
  let ms : ℕ := Nat.ceil (29 / ε)
  let md : ℕ := Nat.ceil (8 / ε)
  let mt : ℕ := Nat.ceil (5 / ε)
  let mc : ℕ := Nat.ceil (5 / ε)
  let mφ : ℕ := Nat.ceil (4 / ε)
  let mb : ℕ := Nat.ceil (14 / ε)
  ((ms * md * mt * mt * mc * mφ * mb * mb : ℕ) : ℝ)⁻¹

theorem haarBallFloor8DMidpoint_pos {ε : ℝ} (hε : 0 < ε) : 0 < haarBallFloor8DMidpoint ε := by
  unfold haarBallFloor8DMidpoint
  have h29 : 0 < Nat.ceil (29 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h8 : 0 < Nat.ceil (8 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h5 : 0 < Nat.ceil (5 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h4 : 0 < Nat.ceil (4 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h14 : 0 < Nat.ceil (14 / ε) := Nat.ceil_pos.mpr (by positivity)
  have hprod : 0 < Nat.ceil (29 / ε) * Nat.ceil (8 / ε) * Nat.ceil (5 / ε) * Nat.ceil (5 / ε) *
      Nat.ceil (5 / ε) * Nat.ceil (4 / ε) * Nat.ceil (14 / ε) * Nat.ceil (14 / ε) := by positivity
  exact inv_pos.mpr (Nat.cast_pos.mpr hprod)

/-- **Theorem 1B (`266×` Sharper Explicit Midpoint-Centered 8D Haar-Ball Lower Bound):** -/
theorem su3Haar_frobBall_ge_8d_midpoint {ε : ℝ} (hε : 0 < ε) :
    haarBallFloor8DMidpoint ε ≤ (su3Haar (frobBall ε)).toReal := by
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi_sq : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  have hceil (A : ℝ) (hA : 0 < A) : (1 : ℝ) / (Nat.ceil (A / ε) : ℝ) ≤ ε / A := by
    have hge : A / ε ≤ (Nat.ceil (A / ε) : ℝ) := Nat.le_ceil _
    have hpos : 0 < (Nat.ceil (A / ε) : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
    rw [div_le_div_iff₀ hpos hA]
    have := mul_le_mul_of_nonneg_right hge hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at this
    linarith
  have hsq_bound (A : ℝ) (hA : 0 < A) : (Real.pi / (Nat.ceil (A / ε) : ℝ)) ^ 2 ≤ (Real.pi ^ 2 / A ^ 2) * ε ^ 2 := by
    have h1 : Real.pi / (Nat.ceil (A / ε) : ℝ) ≤ Real.pi * (ε / A) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (hceil A hA) Real.pi_pos.le
    have h2 : (Real.pi / (Nat.ceil (A / ε) : ℝ)) ^ 2 ≤ (Real.pi * (ε / A)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    exact h2.trans_eq (by ring)
  have hA : 6 * (Real.pi / (Nat.ceil (29 / ε) : ℝ)) ^ 2 +
      2 * (Real.pi / (2 * (Nat.ceil (8 / ε) : ℝ))) ^ 2 +
      2 * (Real.pi / (4 * (Nat.ceil (5 / ε) : ℝ))) ^ 2 +
      2 * (Real.pi / (4 * (Nat.ceil (5 / ε) : ℝ))) ^ 2 ≤ (ε / 2) ^ 2 := by
    have h1 := hsq_bound 29 (by norm_num)
    have h2 := hsq_bound 8 (by norm_num)
    have h3 := hsq_bound 5 (by norm_num)
    have hrew2 : (Real.pi / (2 * (Nat.ceil (8 / ε) : ℝ))) ^ 2 = (1 / 4 : ℝ) * (Real.pi / (Nat.ceil (8 / ε) : ℝ)) ^ 2 := by ring
    have hrew3 : (Real.pi / (4 * (Nat.ceil (5 / ε) : ℝ))) ^ 2 = (1 / 16 : ℝ) * (Real.pi / (Nat.ceil (5 / ε) : ℝ)) ^ 2 := by ring
    rw [hrew2, hrew3]
    have hcoef : Real.pi ^ 2 * (6 / 29 ^ 2 + 2 * (1 / 4) / 8 ^ 2 + 4 * (1 / 16) / 5 ^ 2) ≤ 1 / 4 := by
      nlinarith [hpi_sq]
    nlinarith [sq_nonneg ε]
  have hB : (3 / 2 : ℝ) * (Real.pi / (3 * (Nat.ceil (5 / ε) : ℝ))) ^ 2 +
      2 * (Real.pi / (Nat.ceil (14 / ε) : ℝ)) ^ 2 +
      2 * (Real.pi / (4 * (Nat.ceil (4 / ε) : ℝ))) ^ 2 ≤ (ε / 2) ^ 2 := by
    have h1 := hsq_bound 5 (by norm_num)
    have h2 := hsq_bound 14 (by norm_num)
    have h3 := hsq_bound 4 (by norm_num)
    have hrew1 : (Real.pi / (3 * (Nat.ceil (5 / ε) : ℝ))) ^ 2 = (1 / 9 : ℝ) * (Real.pi / (Nat.ceil (5 / ε) : ℝ)) ^ 2 := by ring
    have hrew3 : (Real.pi / (4 * (Nat.ceil (4 / ε) : ℝ))) ^ 2 = (1 / 16 : ℝ) * (Real.pi / (Nat.ceil (4 / ε) : ℝ)) ^ 2 := by ring
    rw [hrew1, hrew3]
    have hcoef : Real.pi ^ 2 * ((3 / 2) * (1 / 9) / 5 ^ 2 + 2 / 14 ^ 2 + 2 * (1 / 16) / 4 ^ 2) ≤ 1 / 4 := by
      nlinarith [hpi_sq]
    nlinarith [sq_nonneg ε]
  exact su3Haar_frobBall_ge_of_8d_grid_midpoint hε
    (Nat.ceil (29 / ε)) (Nat.ceil (8 / ε)) (Nat.ceil (5 / ε)) (Nat.ceil (5 / ε))
    (Nat.ceil (5 / ε)) (Nat.ceil (4 / ε)) (Nat.ceil (14 / ε))
    (Nat.ceil_pos.mpr (by positivity)) (Nat.ceil_pos.mpr (by positivity))
    (Nat.ceil_pos.mpr (by positivity)) (Nat.ceil_pos.mpr (by positivity))
    (Nat.ceil_pos.mpr (by positivity)) (Nat.ceil_pos.mpr (by positivity))
    (Nat.ceil_pos.mpr (by positivity)) hA hB

/-! ### Exact Haar-Symmetric Schur Lemma on `frobBall ε` & Jensen-Axial Partition Lower Bound -/

private lemma frob_norm_star (A : M3) : ‖star A‖ = ‖A‖ :=
  norm_star A

private lemma frobBall_conj_mem {ε : ℝ} (g v : G3) (hv : v ∈ frobBall ε) :
    g * v * g⁻¹ ∈ frobBall ε := by
  change ‖su3Mat (g * v * g⁻¹) - 1‖ ≤ ε
  have h1 : su3Mat (g * v * g⁻¹) - 1 = su3Mat g * (su3Mat v - 1) * star (su3Mat g) := by
    have hmul : su3Mat (g * v * g⁻¹) = su3Mat g * su3Mat v * star (su3Mat g) := by
      change (g * v * g⁻¹).val.val = _
      simp only [su3Mat, Submonoid.coe_mul, Subgroup.coe_mul]
      rfl
    have hunit : su3Mat g * star (su3Mat g) = 1 := g.val.prop.2
    rw [hmul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hunit]
  rw [h1]
  have hleft : ‖su3Mat g * (su3Mat v - 1) * star (su3Mat g)‖ = ‖(su3Mat v - 1) * star (su3Mat g)‖ := by
    rw [Matrix.mul_assoc]; exact frob_norm_mul_left_su3 g _
  have hright : ‖(su3Mat v - 1) * star (su3Mat g)‖ = ‖su3Mat v - 1‖ := by
    rw [← frob_norm_star ((su3Mat v - 1) * star (su3Mat g)), star_mul, star_star,
      frob_norm_mul_left_su3 g, frob_norm_star]
  rw [hleft, hright]; exact hv

private lemma frobBall_inv_mem {ε : ℝ} (v : G3) (hv : v ∈ frobBall ε) : v⁻¹ ∈ frobBall ε := by
  change ‖su3Mat v⁻¹ - 1‖ ≤ ε
  have h1 : su3Mat v⁻¹ = star (su3Mat v) := rfl
  have h3 : star (su3Mat v) - 1 = star (su3Mat v - 1) := by simp
  rw [h1, h3, frob_norm_star]; exact hv

private lemma su3Haar_conj_integral_frobBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (f : G3 → E) (hf : Continuous f) (g : G3) :
    (∫ v in frobBall ε, f (g * v * g⁻¹) ∂su3Haar) = ∫ v in frobBall ε, f v ∂su3Haar := by
  have hmpL : MeasurePreserving (fun v : G3 => g * v) su3Haar su3Haar :=
    measurePreserving_mul_left su3Haar g
  have hmpR : MeasurePreserving (fun v : G3 => v * g⁻¹) su3Haar su3Haar :=
    ⟨(continuous_mul_const g⁻¹).measurable, PhaseFour.gaugeImage_haar_map_mul_right su3Haar g⁻¹⟩
  have hmp : MeasurePreserving (fun v : G3 => g * v * g⁻¹) su3Haar su3Haar := hmpR.comp hmpL
  have hind : (fun v : G3 => (frobBall ε).indicator f (g * v * g⁻¹)) =
      (frobBall ε).indicator (fun v => f (g * v * g⁻¹)) := by
    funext v; unfold Set.indicator
    by_cases hv : v ∈ frobBall ε
    · rw [if_pos (frobBall_conj_mem g v hv), if_pos hv]
    · rw [if_neg (fun h => hv (by simpa [mul_assoc] using frobBall_conj_mem g⁻¹ (g * v * g⁻¹) h)), if_neg hv]
  rw [← integral_indicator (frobBall_measurableSet ε), ← integral_indicator (frobBall_measurableSet ε), ← hind]
  have hmeas : AEStronglyMeasurable ((frobBall ε).indicator f) (su3Haar.map (fun v => g * v * g⁻¹)) :=
    (hf.aestronglyMeasurable.indicator (frobBall_measurableSet ε))
  have h := integral_map hmp.measurable.aemeasurable hmeas
  rw [hmp.map_eq] at h
  exact h.symm

private lemma su3Haar_inv_integral_frobBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (f : G3 → E) (hf : Continuous f) :
    (∫ v in frobBall ε, f v⁻¹ ∂su3Haar) = ∫ v in frobBall ε, f v ∂su3Haar := by
  have hmp : MeasurePreserving (fun v : G3 => v⁻¹) su3Haar su3Haar :=
    su3Haar_measurePreserving_inv
  have hind : (fun v : G3 => (frobBall ε).indicator f v⁻¹) =
      (frobBall ε).indicator (fun v => f v⁻¹) := by
    funext v; unfold Set.indicator
    by_cases hv : v ∈ frobBall ε
    · rw [if_pos (frobBall_inv_mem v hv), if_pos hv]
    · rw [if_neg (fun h => hv (by simpa using frobBall_inv_mem v⁻¹ h)), if_neg hv]
  rw [← integral_indicator (frobBall_measurableSet ε), ← integral_indicator (frobBall_measurableSet ε), ← hind]
  have hmeas : AEStronglyMeasurable ((frobBall ε).indicator f) (su3Haar.map (fun v => v⁻¹)) :=
    (hf.aestronglyMeasurable.indicator (frobBall_measurableSet ε))
  have h := integral_map hmp.measurable.aemeasurable hmeas
  rw [hmp.map_eq] at h
  exact h.symm

/-- **Lemma 1C (Exact Schur Average on `frobBall ε`):**
By conjugation (`diagSignG`, `cycG`) and inversion invariance of `su3Haar` on `frobBall ε`,
`∫ v in frobBall ε, su3Mat v a b ∂su3Haar = if a = b then ((μ * c : ℝ) : ℂ) else 0`
with `1 - ε² / 6 ≤ μ ≤ 1` (and identically for `star (su3Mat v) a b`)! -/
theorem su3_frobBall_avg_eq_scalar_id {ε : ℝ} (hε : 0 < ε) :
    let c : ℝ := (su3Haar (frobBall ε)).toReal
    ∃ μ : ℝ, 1 - ε ^ 2 / 6 ≤ μ ∧ μ ≤ 1 ∧
      (∀ a b : Fin 3,
        (∫ v in frobBall ε, su3Mat v a b ∂su3Haar) = if a = b then ((μ * c : ℝ) : ℂ) else 0) ∧
      (∀ a b : Fin 3,
        (∫ v in frobBall ε, (star (su3Mat v)) a b ∂su3Haar) = if a = b then ((μ * c : ℝ) : ℂ) else 0) := by
  set c : ℝ := (su3Haar (frobBall ε)).toReal
  have hc_pos : 0 < c := lt_of_lt_of_le (haarBallFloor8DMidpoint_pos hε) (su3Haar_frobBall_ge_8d_midpoint hε)
  have hentry_cont (a b : Fin 3) : Continuous (fun v : G3 => su3Mat v a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp su3Mat_continuous)
  have hoff (a b : Fin 3) (hab : a ≠ b) : (∫ v in frobBall ε, su3Mat v a b ∂su3Haar) = 0 := by
    have hconj := su3Haar_conj_integral_frobBall ε (fun v => su3Mat v a b) (hentry_cont a b) (diagSignG a)
    have hpt (v : G3) : su3Mat (diagSignG a * v * (diagSignG a)⁻¹) a b = -su3Mat v a b := by
      have hdiag_inv : su3Mat (diagSignG a)⁻¹ = su3Mat (diagSignG a) := by
        change star (su3Mat (diagSignG a)) = su3Mat (diagSignG a)
        fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [diagSignG, su3Mat, mkG3, Matrix.star_apply]
      have hmul : su3Mat (diagSignG a * v * (diagSignG a)⁻¹) =
          su3Mat (diagSignG a) * su3Mat v * su3Mat (diagSignG a)⁻¹ := rfl
      rw [hmul, hdiag_inv]
      change ((Matrix.diagonal (fun i : Fin 3 => if i = a then (1 : ℂ) else -1) * su3Mat v) *
        Matrix.diagonal (fun i : Fin 3 => if i = a then (1 : ℂ) else -1)) a b = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl, if_neg hab.symm]; ring
    simp_rw [hpt, integral_neg] at hconj
    have h2 : (2 : ℂ) * (∫ v in frobBall ε, su3Mat v a b ∂su3Haar) = 0 := by linear_combination -hconj
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hdiag_eq (a : Fin 3) :
      (∫ v in frobBall ε, su3Mat v (a + 1) (a + 1) ∂su3Haar) =
      (∫ v in frobBall ε, su3Mat v a a ∂su3Haar) := by
    have hconj := su3Haar_conj_integral_frobBall ε (fun v => su3Mat v a a) (hentry_cont a a) cycG
    have hpt (v : G3) : su3Mat (cycG * v * cycG⁻¹) a a = su3Mat v (a + 1) (a + 1) := by
      change ((!![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0] * su3Mat v) *
        star !![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0]) a a = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> simp [Matrix.star_apply]
    simp_rw [hpt] at hconj; exact hconj
  have hdiag_all (a : Fin 3) :
      (∫ v in frobBall ε, su3Mat v a a ∂su3Haar) = ∫ v in frobBall ε, su3Mat v 0 0 ∂su3Haar := by
    fin_cases a
    · rfl
    · exact hdiag_eq 0
    · exact (hdiag_eq 1).trans (hdiag_eq 0)
  have hreal (a : Fin 3) :
      (∫ v in frobBall ε, su3Mat v a a ∂su3Haar) =
      ((∫ v in frobBall ε, (su3Mat v a a).re ∂su3Haar : ℝ) : ℂ) := by
    have hinv := su3Haar_inv_integral_frobBall ε (fun v => su3Mat v a a) (hentry_cont a a)
    have hpt (v : G3) : su3Mat v⁻¹ a a = conj (su3Mat v a a) := by
      change (star (su3Mat v)) a a = _; simp [Matrix.star_apply]
    simp_rw [hpt] at hinv
    have hconj_int : (∫ v in frobBall ε, conj (su3Mat v a a) ∂su3Haar) =
        conj (∫ v in frobBall ε, su3Mat v a a ∂su3Haar) :=
      Complex.conjCLE.integral_comp_comm (fun v => su3Mat v a a)
    rw [hconj_int] at hinv
    have him0 : (∫ v in frobBall ε, su3Mat v a a ∂su3Haar).im = 0 := by
      have := congrArg Complex.im hinv; simp only [Complex.conj_im] at this; linarith
    have hre_eq : (∫ v in frobBall ε, su3Mat v a a ∂su3Haar).re =
        ∫ v in frobBall ε, (su3Mat v a a).re ∂su3Haar := by
      exact (Complex.reCLM.integral_comp_comm ((hentry_cont a a).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn).symm
    apply Complex.ext
    · simpa using hre_eq
    · simpa using him0
  set μ : ℝ := (∫ v in frobBall ε, (su3Mat v 0 0).re ∂su3Haar) / c
  have h3μ : 3 * (μ * c) = ∫ v in frobBall ε, (su3Mat v).trace.re ∂su3Haar := by
    have h1 : μ * c = ∫ v in frobBall ε, (su3Mat v 0 0).re ∂su3Haar := div_mul_cancel₀ _ hc_pos.ne'
    have h2 (a : Fin 3) : (∫ v in frobBall ε, (su3Mat v a a).re ∂su3Haar) = μ * c := by
      have := congrArg Complex.re ((hreal a).symm.trans ((hdiag_all a).trans (hreal 0)))
      simpa [h1] using this
    have htr_int : (∫ v in frobBall ε, (su3Mat v).trace.re ∂su3Haar) =
        ∑ a : Fin 3, ∫ v in frobBall ε, (su3Mat v a a).re ∂su3Haar := by
      have hpt (v : G3) : (su3Mat v).trace.re = ∑ a : Fin 3, (su3Mat v a a).re := by
        simp [Matrix.trace]
      simp_rw [hpt]
      exact integral_finsetSum _ fun a _ =>
        ((Complex.continuous_re.comp (hentry_cont a a)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
    rw [htr_int, Fin.sum_univ_three, h2 0, h2 1, h2 2]; ring
  have hμ_bounds : 1 - ε ^ 2 / 6 ≤ μ ∧ μ ≤ 1 := by
    have hcont_tr : Continuous (fun v : G3 => (su3Mat v).trace.re) := by
      have hpt : (fun v : G3 => (su3Mat v).trace.re) = fun v => ∑ a : Fin 3, (su3Mat v a a).re := by
        funext v; simp [Matrix.trace]
      rw [hpt]; exact continuous_finsetSum _ fun a _ => Complex.continuous_re.comp (hentry_cont a a)
    have hlo : (3 * (1 - ε ^ 2 / 6)) * c ≤ ∫ v in frobBall ε, (su3Mat v).trace.re ∂su3Haar := by
      have hpt : ∀ v ∈ frobBall ε, 3 * (1 - ε ^ 2 / 6) ≤ (su3Mat v).trace.re := by
        intro v hv
        have hdef := one_sub_normalizedTrace_eq_frob_sq v
        have hsq : ‖su3Mat v - 1‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
        change 1 - (su3Mat v).trace.re / 3 = (1 / 6 : ℝ) * ‖su3Mat v - 1‖ ^ 2 at hdef
        linarith
      calc (3 * (1 - ε ^ 2 / 6)) * c
          = ∫ _v in frobBall ε, (3 * (1 - ε ^ 2 / 6) : ℝ) ∂su3Haar := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ v in frobBall ε, (su3Mat v).trace.re ∂su3Haar :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                (hcont_tr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
                (frobBall_measurableSet ε) hpt
    have hhi : (∫ v in frobBall ε, (su3Mat v).trace.re ∂su3Haar) ≤ 3 * c := by
      have hpt : ∀ v ∈ frobBall ε, (su3Mat v).trace.re ≤ 3 := by
        intro v _
        have hdef := one_sub_normalizedTrace_eq_frob_sq v
        have hnn : 0 ≤ (1 / 6 : ℝ) * ‖su3Mat v - 1‖ ^ 2 := by positivity
        change 1 - (su3Mat v).trace.re / 3 = (1 / 6 : ℝ) * ‖su3Mat v - 1‖ ^ 2 at hdef
        linarith
      calc (∫ v in frobBall ε, (su3Mat v).trace.re ∂su3Haar)
          ≤ ∫ _v in frobBall ε, (3 : ℝ) ∂su3Haar :=
            setIntegral_mono_on (hcont_tr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
              (integrableOn_const (measure_ne_top _ _)) (frobBall_measurableSet ε) hpt
        _ = 3 * c := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [← h3μ] at hlo hhi
    exact ⟨by nlinarith, by nlinarith⟩
  have hmain (a b : Fin 3) :
      (∫ v in frobBall ε, su3Mat v a b ∂su3Haar) = if a = b then ((μ * c : ℝ) : ℂ) else 0 := by
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, hdiag_all a, hreal 0, div_mul_cancel₀ _ hc_pos.ne']
    · rw [if_neg hab]; exact hoff a b hab
  have hstar (a b : Fin 3) :
      (∫ v in frobBall ε, (star (su3Mat v)) a b ∂su3Haar) = if a = b then ((μ * c : ℝ) : ℂ) else 0 := by
    have hpt (v : G3) : (star (su3Mat v)) a b = su3Mat v⁻¹ a b := rfl
    simp_rw [hpt]
    rw [su3Haar_inv_integral_frobBall ε (fun v => su3Mat v a b) (hentry_cont a b)]
    exact hmain a b
  exact ⟨μ, hμ_bounds.1, hμ_bounds.2, hmain, hstar⟩

private lemma sum_blockPlaqDynCount :
    ∑ q : BlockOffset × Directions, blockPlaqDynCount q = 294 := by
  decide

/-- **Theorem 1D (EXACT HAAR-SYMMETRIC JENSEN-AXIAL PARTITION FUNCTION LOWER BOUND):**
Using exact Schur symmetry on `frobBall ε` (`E_{B₀}[U] = μ I₃`), exact `49 M⁴`-link independence
on `(axialPrior M).restrict B`, and elementary `Real.add_one_le_exp` Jensen's inequality, slashes
the `2⁴`-block axial energy penalty **`3.46×`** from `(509 / 3) ε²` down to **`49 ε²`** for EVERY
`M : ℕ+`, `β ≥ 0`, and `0 < ε ≤ 2` (`1 - ε² / 6 ≥ 0`)! -/
theorem su3_wilson_partition_lower_bound_axial_jensen (M : ℕ+) {β ε c : ℝ}
    (hβ : 0 ≤ β) (hε : 0 < ε) (hε_le : ε ≤ 2) (hc_pos : 0 < c)
    (hc : c ≤ (su3Haar (frobBall ε)).toReal) :
    (c ^ 49 * Real.exp (-49 * β * ε ^ 2)) ^ Fintype.card (Site M) ≤
      ∫ U : Configuration su3GaugeGroup (evenSide M),
        Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) := by
  have hcontE : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      Real.exp (-β * wilsonEnergy U)) :=
    Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M)))
  have hZ_eq : ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) =
      ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := by
    have hpt : (fun U => Real.exp (-β * wilsonEnergy U)) =
        fun U => Real.exp (-β * wilsonEnergy (blockAxialFix M U)) := by
      funext U; rw [blockAxialFix_preserves_wilsonEnergy]
    rw [hpt]
    exact blockAxialFix_haar_zero_jacobian M hcontE
  rw [hZ_eq]
  let B : Set (BlockAxialConfig M) := Set.univ.pi fun _ => frobBall ε
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => frobBall_measurableSet ε
  let μB : Measure G3 := su3Haar.restrict (frobBall ε)
  haveI : IsFiniteMeasure μB := by dsimp [μB]; infer_instance
  haveI : SigmaFinite μB := inferInstance
  have hpi_restrict : (axialPrior M).restrict B = Measure.pi (fun _ : BlockDynEdge M => μB) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    have hinter : Set.univ.pi s ∩ B = Set.univ.pi (fun e => s e ∩ frobBall ε) := by
      ext W; simp only [Set.mem_inter_iff, Set.mem_univ_pi, B]
      exact ⟨fun ⟨h1, h2⟩ e => ⟨h1 e, h2 e⟩, fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩⟩
    rw [hinter]
    unfold axialPrior
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun e _ => ?_
    exact (Measure.restrict_apply (hs e)).symm
  set c_B : ℝ := (su3Haar (frobBall ε)).toReal
  have hcB_pos : 0 < c_B := lt_of_lt_of_le hc_pos hc
  have hmeas_B_eq : (axialPrior M B).toReal = (c_B ^ 49) ^ Fintype.card (Site M) := by
    have hpi : axialPrior M B = ∏ _e : BlockDynEdge M, su3Haar (frobBall ε) := by
      unfold axialPrior B
      exact Measure.pi_pi (fun _ : BlockDynEdge M => su3Haar) (fun _ => frobBall ε)
    rw [hpi, Finset.prod_const, Finset.card_univ, SU3BalabanSharp.card_blockDynEdge, ENNReal.toReal_pow, pow_mul]
  have hmeas_B_pos : 0 < (axialPrior M B).toReal := by rw [hmeas_B_eq]; positivity
  -- Step 1: Obtain Schur average `μ ∈ [1 - ε²/6, 1]` on `frobBall ε`:
  obtain ⟨μ, hμ_lo, hμ_hi, havg, havg_star⟩ := su3_frobBall_avg_eq_scalar_id hε
  have hμ_nn : 0 ≤ μ := by nlinarith
  -- Step 2: For every fine plaquette `(y, ω, d)`, compute exact `∫ W in B, plaqDefect = (1 - μ^k) * meas(B)`:
  have hplaq_avg (y : Site M) (q : BlockOffset × Directions) :
      (∫ W in B, plaqDefect (embedAxial M W) (blockFineSite M y q.1) q.2.val.1 q.2.val.2 ∂axialPrior M) ≤
        (((blockPlaqDynCount q : ℝ) / 6) * ε ^ 2) * (axialPrior M B).toReal := by
    set x := blockFineSite M y q.1
    set α := q.2.val.1
    set γ := q.2.val.2
    have hαγ : α ≠ γ := ne_of_lt q.2.prop
    -- The 4 edges of plaquette `(x, α, γ)` are pairwise distinct on `(2M)⁴` (`2M ≥ 2`)!
    set e1 : Site (evenSide M) × Axis := (x, α)
    set e2 : Site (evenSide M) × Axis := (x + Pi.single α 1, γ)
    set e3 : Site (evenSide M) × Axis := (x + Pi.single γ 1, α)
    set e4 : Site (evenSide M) × Axis := (x, γ)
    have hne_step (dir : Axis) : x + Pi.single dir (1 : ZMod (evenSide M)) ≠ x := by
      intro heq
      have h0 := congrFun heq dir
      simp only [Pi.add_apply, Pi.single_eq_same] at h0
      have h10 : (1 : ZMod (evenSide M)) = 0 := by linear_combination h0
      have hne1 : (1 : ZMod (evenSide M)) ≠ 0 := by
        have hMpos : 0 < M.val := M.pos
        have hgt : 1 < (evenSide M : ℕ) := by change 1 < 2 * M.val; omega
        haveI : Nontrivial (ZMod (evenSide M)) := ZMod.nontrivial_iff.mpr (by omega)
        exact one_ne_zero
      exact hne1 h10
    have h12 : e1 ≠ e2 := fun h => hαγ (congrArg Prod.snd h)
    have h13 : e1 ≠ e3 := fun h => hne_step γ (congrArg Prod.fst h).symm
    have h14 : e1 ≠ e4 := fun h => hαγ (congrArg Prod.snd h)
    have h23 : e2 ≠ e3 := fun h => hαγ.symm (congrArg Prod.snd h)
    have h24 : e2 ≠ e4 := fun h => hne_step α (congrArg Prod.fst h)
    have h34 : e3 ≠ e4 := fun h => hαγ (congrArg Prod.snd h)
    -- Helper: factor the 4-matrix entry product into a product over `BlockDynEdge M`!
    -- Compute `∫ W in B, (su3Mat e1 * su3Mat e2 * star(su3Mat e3) * star(su3Mat e4)).trace ∂axialPrior M`!
    have htr_int : (∫ W in B,
        (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
          star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace ∂axialPrior M) =
        (((3 * μ ^ (blockPlaqDynCount q) * (axialPrior M B).toReal : ℝ) : ℂ)) := by
      -- Expand trace into sum over `j0 j1 j2 j3 : Fin 3` of product of 4 matrix entries:
      have htr_pt (W : BlockAxialConfig M) :
          (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
            star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace =
          ∑ j : Fin 3 × Fin 3 × Fin 3 × Fin 3,
            su3Mat (embedAxial M W e1) j.1 j.2.1 *
            su3Mat (embedAxial M W e2) j.2.1 j.2.2.1 *
            (star (su3Mat (embedAxial M W e3))) j.2.2.1 j.2.2.2 *
            (star (su3Mat (embedAxial M W e4))) j.2.2.2 j.1 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j0 _ => ?_
        simp only [Finset.sum_mul]
        calc ∑ j3 : Fin 3, ∑ j2 : Fin 3, ∑ j1 : Fin 3,
              su3Mat (embedAxial M W e1) j0 j1 * su3Mat (embedAxial M W e2) j1 j2 *
              (star (su3Mat (embedAxial M W e3))) j2 j3 * (star (su3Mat (embedAxial M W e4))) j3 j0
            = ∑ j3 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
              su3Mat (embedAxial M W e1) j0 j1 * su3Mat (embedAxial M W e2) j1 j2 *
              (star (su3Mat (embedAxial M W e3))) j2 j3 * (star (su3Mat (embedAxial M W e4))) j3 j0 :=
              Finset.sum_congr rfl fun j3 _ => Finset.sum_comm
          _ = ∑ j1 : Fin 3, ∑ j3 : Fin 3, ∑ j2 : Fin 3,
              su3Mat (embedAxial M W e1) j0 j1 * su3Mat (embedAxial M W e2) j1 j2 *
              (star (su3Mat (embedAxial M W e3))) j2 j3 * (star (su3Mat (embedAxial M W e4))) j3 j0 :=
              Finset.sum_comm
          _ = ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
              su3Mat (embedAxial M W e1) j0 j1 * su3Mat (embedAxial M W e2) j1 j2 *
              (star (su3Mat (embedAxial M W e3))) j2 j3 * (star (su3Mat (embedAxial M W e4))) j3 j0 :=
              Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
      simp_rw [htr_pt]
      have hint_j (j : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
          Integrable (fun W : BlockAxialConfig M =>
            su3Mat (embedAxial M W e1) j.1 j.2.1 *
            su3Mat (embedAxial M W e2) j.2.1 j.2.2.1 *
            (star (su3Mat (embedAxial M W e3))) j.2.2.1 j.2.2.2 *
            (star (su3Mat (embedAxial M W e4))) j.2.2.2 j.1) ((axialPrior M).restrict B) := by
        have hcont_e (e : Site (evenSide M) × Axis) (a b : Fin 3) :
            Continuous (fun W : BlockAxialConfig M => su3Mat (embedAxial M W e) a b) :=
          ((continuous_apply b).comp ((continuous_apply a).comp su3Mat_continuous)).comp
            ((continuous_apply e).comp (embedAxial_continuous M))
        have hcont_es (e : Site (evenSide M) × Axis) (a b : Fin 3) :
            Continuous (fun W : BlockAxialConfig M => (star (su3Mat (embedAxial M W e))) a b) :=
          Complex.continuous_conj.comp (hcont_e e b a)
        exact (((hcont_e e1 _ _).mul (hcont_e e2 _ _)).mul (hcont_es e3 _ _)).mul (hcont_es e4 _ _)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.integrableOn
      rw [integral_finsetSum _ fun j _ => hint_j j]
      -- For each `j`, factor the 4-factor integrand as a product over `e : BlockDynEdge M`!
      have hterm_j (j : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
          (∫ W in B,
            su3Mat (embedAxial M W e1) j.1 j.2.1 *
            su3Mat (embedAxial M W e2) j.2.1 j.2.2.1 *
            (star (su3Mat (embedAxial M W e3))) j.2.2.1 j.2.2.2 *
            (star (su3Mat (embedAxial M W e4))) j.2.2.2 j.1 ∂axialPrior M) =
          (if j.1 = j.2.1 ∧ j.2.1 = j.2.2.1 ∧ j.2.2.1 = j.2.2.2 then
            ((μ ^ (blockPlaqDynCount q) * (axialPrior M B).toReal : ℝ) : ℂ) else 0) := by
        -- Define per-edge factor `fac e (g : G3) : ℂ`:
        let fac (e : BlockDynEdge M) (g : G3) : ℂ :=
          if e.val = e1 then su3Mat g j.1 j.2.1
          else if e.val = e2 then su3Mat g j.2.1 j.2.2.1
          else if e.val = e3 then (star (su3Mat g)) j.2.2.1 j.2.2.2
          else if e.val = e4 then (star (su3Mat g)) j.2.2.2 j.1
          else 1
        let treeConst : ℂ :=
          (if isBlockTreeEdge M e1 then (1 : M3) j.1 j.2.1 else 1) *
          (if isBlockTreeEdge M e2 then (1 : M3) j.2.1 j.2.2.1 else 1) *
          (if isBlockTreeEdge M e3 then (1 : M3) j.2.2.1 j.2.2.2 else 1) *
          (if isBlockTreeEdge M e4 then (1 : M3) j.2.2.2 j.1 else 1)
        have hfac_prod (W : BlockAxialConfig M) :
            su3Mat (embedAxial M W e1) j.1 j.2.1 *
            su3Mat (embedAxial M W e2) j.2.1 j.2.2.1 *
            (star (su3Mat (embedAxial M W e3))) j.2.2.1 j.2.2.2 *
            (star (su3Mat (embedAxial M W e4))) j.2.2.2 j.1 =
            treeConst * ∏ e : BlockDynEdge M, fac e (W e) := by
          -- Split the product over `BlockDynEdge M` into the ≤ 4 edges in `{e1, e2, e3, e4}` and the rest (= 1)!
          have hdyn_eval (e : Site (evenSide M) × Axis) (he : ¬ isBlockTreeEdge M e) :
              embedAxial M W e = W ⟨e, he⟩ := by
            unfold embedAxial; simp [he]
          have htree_eval (e : Site (evenSide M) × Axis) (he : isBlockTreeEdge M e) :
              su3Mat (embedAxial M W e) = 1 := by
            unfold embedAxial; simp [he, su3Mat]; rfl
          -- Compute each of the 4 edge factors in `∏ e, fac e (W e)` via indicator filter:
          let S : Finset (BlockDynEdge M) :=
            Finset.univ.filter fun e => e.val = e1 ∨ e.val = e2 ∨ e.val = e3 ∨ e.val = e4
          have hprod_S : (∏ e : BlockDynEdge M, fac e (W e)) = ∏ e ∈ S, fac e (W e) := by
            symm; refine Finset.prod_subset (Finset.subset_univ S) fun e _ hnot => ?_
            have hn : ¬ (e.val = e1 ∨ e.val = e2 ∨ e.val = e3 ∨ e.val = e4) := by
              intro h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            push Not at hn
            dsimp only [fac]; rw [if_neg hn.1, if_neg hn.2.1, if_neg hn.2.2.1, if_neg hn.2.2.2]
          rw [hprod_S]
          -- Decompose `S` as the disjoint union of at most 4 singletons!
          let s1 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e1
          let s2 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e2
          let s3 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e3
          let s4 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e4
          have hS_eq : S = s1 ∪ (s2 ∪ (s3 ∪ s4)) := by
            ext e; simp [S, s1, s2, s3, s4]
          have hd1234 : Disjoint s1 (s2 ∪ (s3 ∪ s4)) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            have he1 : e.val = e1 := (Finset.mem_filter.mp h1).2
            simp only [Finset.mem_union, Finset.mem_filter, s2, s3, s4] at h2
            rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact h12 (he1.symm.trans h)
            · exact h13 (he1.symm.trans h)
            · exact h14 (he1.symm.trans h)
          have hd234 : Disjoint s2 (s3 ∪ s4) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            have he2 : e.val = e2 := (Finset.mem_filter.mp h1).2
            simp only [Finset.mem_union, Finset.mem_filter, s3, s4] at h2
            rcases h2 with ⟨_, h⟩ | ⟨_, h⟩
            · exact h23 (he2.symm.trans h)
            · exact h24 (he2.symm.trans h)
          have hd34 : Disjoint s3 s4 := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact h34 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hS_eq, Finset.prod_union hd1234, Finset.prod_union hd234, Finset.prod_union hd34]
          have hp1 : (if isBlockTreeEdge M e1 then (1 : M3) j.1 j.2.1 else 1) * (∏ e ∈ s1, fac e (W e)) =
              su3Mat (embedAxial M W e1) j.1 j.2.1 := by
            by_cases ht : isBlockTreeEdge M e1
            · have hemp : s1 = ∅ := by
                ext e; simp only [s1, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, he⟩; exact e.prop (he ▸ ht)
              rw [if_pos ht, hemp, Finset.prod_empty, mul_one, htree_eval e1 ht]
            · have hsing : s1 = {⟨e1, ht⟩} := by
                ext e; simp [s1, Subtype.ext_iff]
              rw [if_neg ht, one_mul, hsing, Finset.prod_singleton, hdyn_eval e1 ht]
              dsimp only [fac]; rw [if_pos rfl]
          have hp2 : (if isBlockTreeEdge M e2 then (1 : M3) j.2.1 j.2.2.1 else 1) * (∏ e ∈ s2, fac e (W e)) =
              su3Mat (embedAxial M W e2) j.2.1 j.2.2.1 := by
            by_cases ht : isBlockTreeEdge M e2
            · have hemp : s2 = ∅ := by
                ext e; simp only [s2, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, he⟩; exact e.prop (he ▸ ht)
              rw [if_pos ht, hemp, Finset.prod_empty, mul_one, htree_eval e2 ht]
            · have hsing : s2 = {⟨e2, ht⟩} := by
                ext e; simp [s2, Subtype.ext_iff]
              rw [if_neg ht, one_mul, hsing, Finset.prod_singleton, hdyn_eval e2 ht]
              dsimp only [fac]; rw [if_neg h12.symm, if_pos rfl]
          have hp3 : (if isBlockTreeEdge M e3 then (1 : M3) j.2.2.1 j.2.2.2 else 1) * (∏ e ∈ s3, fac e (W e)) =
              (star (su3Mat (embedAxial M W e3))) j.2.2.1 j.2.2.2 := by
            by_cases ht : isBlockTreeEdge M e3
            · have hemp : s3 = ∅ := by
                ext e; simp only [s3, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, he⟩; exact e.prop (he ▸ ht)
              rw [if_pos ht, hemp, Finset.prod_empty, mul_one, htree_eval e3 ht, star_one]
            · have hsing : s3 = {⟨e3, ht⟩} := by
                ext e; simp [s3, Subtype.ext_iff]
              rw [if_neg ht, one_mul, hsing, Finset.prod_singleton, hdyn_eval e3 ht]
              dsimp only [fac]; rw [if_neg h13.symm, if_neg h23.symm, if_pos rfl]
          have hp4 : (if isBlockTreeEdge M e4 then (1 : M3) j.2.2.2 j.1 else 1) * (∏ e ∈ s4, fac e (W e)) =
              (star (su3Mat (embedAxial M W e4))) j.2.2.2 j.1 := by
            by_cases ht : isBlockTreeEdge M e4
            · have hemp : s4 = ∅ := by
                ext e; simp only [s4, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, he⟩; exact e.prop (he ▸ ht)
              rw [if_pos ht, hemp, Finset.prod_empty, mul_one, htree_eval e4 ht, star_one]
            · have hsing : s4 = {⟨e4, ht⟩} := by
                ext e; simp [s4, Subtype.ext_iff]
              rw [if_neg ht, one_mul, hsing, Finset.prod_singleton, hdyn_eval e4 ht]
              dsimp only [fac]; rw [if_neg h14.symm, if_neg h24.symm, if_neg h34.symm, if_pos rfl]
          dsimp only [treeConst]
          calc su3Mat (embedAxial M W e1) j.1 j.2.1 * su3Mat (embedAxial M W e2) j.2.1 j.2.2.1 *
                (star (su3Mat (embedAxial M W e3))) j.2.2.1 j.2.2.2 *
                (star (su3Mat (embedAxial M W e4))) j.2.2.2 j.1
              = ((if isBlockTreeEdge M e1 then (1 : M3) j.1 j.2.1 else 1) * ∏ e ∈ s1, fac e (W e)) *
                ((if isBlockTreeEdge M e2 then (1 : M3) j.2.1 j.2.2.1 else 1) * ∏ e ∈ s2, fac e (W e)) *
                ((if isBlockTreeEdge M e3 then (1 : M3) j.2.2.1 j.2.2.2 else 1) * ∏ e ∈ s3, fac e (W e)) *
                ((if isBlockTreeEdge M e4 then (1 : M3) j.2.2.2 j.1 else 1) * ∏ e ∈ s4, fac e (W e)) := by
                  rw [hp1, hp2, hp3, hp4]
            _ = _ := by ring
        simp_rw [hfac_prod]
        rw [integral_const_mul, hpi_restrict, MeasureTheory.integral_fintype_prod_eq_prod]
        -- Evaluate each single-edge integral `∫ g, fac e g ∂μB` using `havg` / `havg_star`!
        have heval (e : BlockDynEdge M) :
            (∫ g : G3, fac e g ∂μB) =
            (if e.val = e1 then (if j.1 = j.2.1 then ((μ : ℂ)) else 0)
             else if e.val = e2 then (if j.2.1 = j.2.2.1 then ((μ : ℂ)) else 0)
             else if e.val = e3 then (if j.2.2.1 = j.2.2.2 then ((μ : ℂ)) else 0)
             else if e.val = e4 then (if j.2.2.2 = j.1 then ((μ : ℂ)) else 0)
             else 1) * (c_B : ℂ) := by
          dsimp only [fac, μB]
          by_cases h1 : e.val = e1
          · simp_rw [if_pos h1]; rw [havg j.1 j.2.1]
            by_cases hj1 : j.1 = j.2.1 <;> simp [hj1, c_B, Complex.ofReal_mul]
          · simp_rw [if_neg h1]
            by_cases h2 : e.val = e2
            · simp_rw [if_pos h2]; rw [havg j.2.1 j.2.2.1]
              by_cases hj2 : j.2.1 = j.2.2.1 <;> simp [hj2, c_B, Complex.ofReal_mul]
            · simp_rw [if_neg h2]
              by_cases h3 : e.val = e3
              · simp_rw [if_pos h3]; rw [havg_star j.2.2.1 j.2.2.2]
                by_cases hj3 : j.2.2.1 = j.2.2.2 <;> simp [hj3, c_B, Complex.ofReal_mul]
              · simp_rw [if_neg h3]
                by_cases h4 : e.val = e4
                · simp_rw [if_pos h4]; rw [havg_star j.2.2.2 j.1]
                  by_cases hj4 : j.2.2.2 = j.1 <;> simp [hj4, c_B, Complex.ofReal_mul]
                · simp_rw [if_neg h4]; rw [setIntegral_const, Measure.real_def, Complex.real_smul, mul_one, one_mul]
        simp_rw [heval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, SU3BalabanSharp.card_blockDynEdge]
        have hcB_pow : (c_B : ℂ) ^ (49 * Fintype.card (Site M)) = ((axialPrior M B).toReal : ℂ) := by
          rw [hmeas_B_eq, ← pow_mul]; push_cast; rfl
        rw [hcB_pow]
        -- Evaluate the product of `μ` factors over `BlockDynEdge M` vs `blockPlaqDynCount q`!
        have htree_iff1 : isBlockTreeEdge M e1 ↔ isTreeOffsetEdge q.1 α := by
          unfold isBlockTreeEdge; simp [e1, x, fineSiteOffset_blockFineSite]
        have htree_iff2 : isBlockTreeEdge M e2 ↔ isTreeOffsetEdge (flipOffsetBit q.1 α) γ := by
          unfold isBlockTreeEdge
          have hsh : fineSiteOffset M (x + Pi.single α 1) = flipOffsetBit q.1 α := by
            funext ν; dsimp only [x]; unfold fineSiteOffset blockFineSite flipOffsetBit
            by_cases hνα : ν = α
            · subst hνα; simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
              have hval : ((2 * (y α).val + (q.1 α).val + 1 : ℕ) : ZMod (evenSide M)).val % 2 =
                  ((q.1 α).val + 1) % 2 := by
                have hy_lt : (y α).val < M.val := ZMod.val_lt (y α)
                have hlt : 2 * (y α).val + (q.1 α).val + 1 ≤ 2 * M.val := by
                  have := (q.1 α).isLt; omega
                by_cases heq : 2 * (y α).val + (q.1 α).val + 1 = 2 * M.val
                · have hmod : ((2 * (y α).val + (q.1 α).val + 1 : ℕ) : ZMod (evenSide M)) = 0 := by
                    rw [heq]; change ((evenSide M : ℕ) : ZMod (evenSide M)) = 0; exact ZMod.natCast_self _
                  rw [hmod, ZMod.val_zero]; omega
                · have hlt' : 2 * (y α).val + (q.1 α).val + 1 < evenSide M := by
                    change _ < 2 * M.val; omega
                  rw [ZMod.val_natCast_of_lt hlt']; omega
              have hbit : ((q.1 α).val + 1) % 2 = (if q.1 α = 0 then (1 : Fin 2) else 0).val := by
                rcases Fin.eq_zero_or_eq_succ (q.1 α) with h0 | ⟨k, hk⟩
                · simp [h0]
                · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; simp [hk]
              ext
              have hcast : ((2 * (y α).val + (q.1 α).val : ℕ) : ZMod (evenSide M)) + 1 =
                  ((2 * (y α).val + (q.1 α).val + 1 : ℕ) : ZMod (evenSide M)) := by push_cast; rfl
              simpa only [hcast] using hval.trans hbit
            · simp only [Pi.add_apply, Pi.single_eq_of_ne hνα, add_zero, Function.update_of_ne hνα]
              exact congrFun (fineSiteOffset_blockFineSite M y q.1) ν
          change isTreeOffsetEdge (fineSiteOffset M (x + Pi.single α 1)) γ ↔ _
          rw [hsh]
        have htree_iff3 : isBlockTreeEdge M e3 ↔ isTreeOffsetEdge (flipOffsetBit q.1 γ) α := by
          unfold isBlockTreeEdge
          have hsh : fineSiteOffset M (x + Pi.single γ 1) = flipOffsetBit q.1 γ := by
            funext ν; dsimp only [x]; unfold fineSiteOffset blockFineSite flipOffsetBit
            by_cases hνγ : ν = γ
            · subst hνγ; simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
              have hval : ((2 * (y γ).val + (q.1 γ).val + 1 : ℕ) : ZMod (evenSide M)).val % 2 =
                  ((q.1 γ).val + 1) % 2 := by
                have hy_lt : (y γ).val < M.val := ZMod.val_lt (y γ)
                have hlt : 2 * (y γ).val + (q.1 γ).val + 1 ≤ 2 * M.val := by
                  have := (q.1 γ).isLt; omega
                by_cases heq : 2 * (y γ).val + (q.1 γ).val + 1 = 2 * M.val
                · have hmod : ((2 * (y γ).val + (q.1 γ).val + 1 : ℕ) : ZMod (evenSide M)) = 0 := by
                    rw [heq]; change ((evenSide M : ℕ) : ZMod (evenSide M)) = 0; exact ZMod.natCast_self _
                  rw [hmod, ZMod.val_zero]; omega
                · have hlt' : 2 * (y γ).val + (q.1 γ).val + 1 < evenSide M := by
                    change _ < 2 * M.val; omega
                  rw [ZMod.val_natCast_of_lt hlt']; omega
              have hbit : ((q.1 γ).val + 1) % 2 = (if q.1 γ = 0 then (1 : Fin 2) else 0).val := by
                rcases Fin.eq_zero_or_eq_succ (q.1 γ) with h0 | ⟨k, hk⟩
                · simp [h0]
                · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; simp [hk]
              ext
              have hcast : ((2 * (y γ).val + (q.1 γ).val : ℕ) : ZMod (evenSide M)) + 1 =
                  ((2 * (y γ).val + (q.1 γ).val + 1 : ℕ) : ZMod (evenSide M)) := by push_cast; rfl
              simpa only [hcast] using hval.trans hbit
            · simp only [Pi.add_apply, Pi.single_eq_of_ne hνγ, add_zero, Function.update_of_ne hνγ]
              exact congrFun (fineSiteOffset_blockFineSite M y q.1) ν
          change isTreeOffsetEdge (fineSiteOffset M (x + Pi.single γ 1)) α ↔ _
          rw [hsh]
        have htree_iff4 : isBlockTreeEdge M e4 ↔ isTreeOffsetEdge q.1 γ := by
          unfold isBlockTreeEdge; simp [e4, x, fineSiteOffset_blockFineSite]
        by_cases hj : j.1 = j.2.1 ∧ j.2.1 = j.2.2.1 ∧ j.2.2.1 = j.2.2.2
        · obtain ⟨h01, h12j, h23j⟩ := hj
          have h30 : j.2.2.2 = j.1 := (h01.trans (h12j.trans h23j)).symm
          have htc1 : treeConst = 1 := by
            dsimp only [treeConst]
            rw [h01, h12j, h23j]; simp [Matrix.one_apply_eq]
          rw [htc1, one_mul]
          -- Count how many of `{e1, e2, e3, e4}` are dynamical edges:
          let Sdyn : Finset (BlockDynEdge M) :=
            Finset.univ.filter fun e => e.val = e1 ∨ e.val = e2 ∨ e.val = e3 ∨ e.val = e4
          have hprod_μ : (∏ e : BlockDynEdge M,
              (if e.val = e1 then (if j.1 = j.2.1 then (μ : ℂ) else 0)
               else if e.val = e2 then (if j.2.1 = j.2.2.1 then (μ : ℂ) else 0)
               else if e.val = e3 then (if j.2.2.1 = j.2.2.2 then (μ : ℂ) else 0)
               else if e.val = e4 then (if j.2.2.2 = j.1 then (μ : ℂ) else 0)
               else 1)) = (μ : ℂ) ^ Sdyn.card := by
            have hsub : (∏ e ∈ Sdyn,
                (if e.val = e1 then (if j.1 = j.2.1 then (μ : ℂ) else 0)
                 else if e.val = e2 then (if j.2.1 = j.2.2.1 then (μ : ℂ) else 0)
                 else if e.val = e3 then (if j.2.2.1 = j.2.2.2 then (μ : ℂ) else 0)
                 else if e.val = e4 then (if j.2.2.2 = j.1 then (μ : ℂ) else 0)
                 else 1)) =
                ∏ e : BlockDynEdge M,
                (if e.val = e1 then (if j.1 = j.2.1 then (μ : ℂ) else 0)
                 else if e.val = e2 then (if j.2.1 = j.2.2.1 then (μ : ℂ) else 0)
                 else if e.val = e3 then (if j.2.2.1 = j.2.2.2 then (μ : ℂ) else 0)
                 else if e.val = e4 then (if j.2.2.2 = j.1 then (μ : ℂ) else 0)
                 else 1) := by
              refine Finset.prod_subset (Finset.subset_univ Sdyn) fun e _ hnot => ?_
              have hn : ¬ (e.val = e1 ∨ e.val = e2 ∨ e.val = e3 ∨ e.val = e4) := fun h =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              push Not at hn
              rw [if_neg hn.1, if_neg hn.2.1, if_neg hn.2.2.1, if_neg hn.2.2.2]
            rw [← hsub, ← Finset.prod_const]
            refine Finset.prod_congr rfl fun e he => ?_
            rw [if_pos h01, if_pos h12j, if_pos h23j, if_pos h30]
            rcases (Finset.mem_filter.mp he).2 with h | h | h | h <;> simp [h]
          have hcard_Sdyn : Sdyn.card = blockPlaqDynCount q := by
            let s1 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e1
            let s2 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e2
            let s3 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e3
            let s4 : Finset (BlockDynEdge M) := Finset.univ.filter fun e => e.val = e4
            have hS_eq : Sdyn = s1 ∪ (s2 ∪ (s3 ∪ s4)) := by ext e; simp [Sdyn, s1, s2, s3, s4]
            have hd1234 : Disjoint s1 (s2 ∪ (s3 ∪ s4)) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              have he1 : e.val = e1 := (Finset.mem_filter.mp h1).2
              simp only [Finset.mem_union, Finset.mem_filter, s2, s3, s4] at h2
              rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
              · exact h12 (he1.symm.trans h)
              · exact h13 (he1.symm.trans h)
              · exact h14 (he1.symm.trans h)
            have hd234 : Disjoint s2 (s3 ∪ s4) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              have he2 : e.val = e2 := (Finset.mem_filter.mp h1).2
              simp only [Finset.mem_union, Finset.mem_filter, s3, s4] at h2
              rcases h2 with ⟨_, h⟩ | ⟨_, h⟩
              · exact h23 (he2.symm.trans h)
              · exact h24 (he2.symm.trans h)
            have hd34 : Disjoint s3 s4 := by
              rw [Finset.disjoint_left]; intro e h1 h2
              exact h34 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hcs (e0 : Site (evenSide M) × Axis) :
                (Finset.univ.filter fun e : BlockDynEdge M => e.val = e0).card =
                if isBlockTreeEdge M e0 then 0 else 1 := by
              by_cases ht : isBlockTreeEdge M e0
              · rw [if_pos ht, Finset.card_eq_zero]; ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, he⟩; exact e.prop (he ▸ ht)
              · rw [if_neg ht]
                have hsing : (Finset.univ.filter fun e : BlockDynEdge M => e.val = e0) = {⟨e0, ht⟩} := by
                  ext e; simp [Subtype.ext_iff]
                rw [hsing, Finset.card_singleton]
            rw [hS_eq, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd234,
              Finset.card_union_of_disjoint hd34, hcs e1, hcs e2, hcs e3, hcs e4]
            unfold blockPlaqDynCount
            simp only [htree_iff1, htree_iff2, htree_iff3, htree_iff4]
            split_ifs <;> rfl
          rw [hprod_μ, hcard_Sdyn, if_pos ⟨h01, h12j, h23j⟩]; push_cast; ring
        · rw [if_neg hj]
          -- At least one of `j.1 ≠ j.2.1`, `j.2.1 ≠ j.2.2.1`, `j.2.2.1 ≠ j.2.2.2` holds -> that factor is `0`!
          have hkill (e0 : Site (evenSide M) × Axis) (a b : Fin 3) (hab : a ≠ b)
              (hf0 : ∀ e : BlockDynEdge M, e.val = e0 →
                (if e.val = e1 then (if j.1 = j.2.1 then (μ : ℂ) else 0)
                 else if e.val = e2 then (if j.2.1 = j.2.2.1 then (μ : ℂ) else 0)
                 else if e.val = e3 then (if j.2.2.1 = j.2.2.2 then (μ : ℂ) else 0)
                 else if e.val = e4 then (if j.2.2.2 = j.1 then (μ : ℂ) else 0)
                 else 1) = 0)
              (ht0 : isBlockTreeEdge M e0 → treeConst = 0) :
              treeConst * ((∏ e : BlockDynEdge M,
                (if e.val = e1 then (if j.1 = j.2.1 then (μ : ℂ) else 0)
                 else if e.val = e2 then (if j.2.1 = j.2.2.1 then (μ : ℂ) else 0)
                 else if e.val = e3 then (if j.2.2.1 = j.2.2.2 then (μ : ℂ) else 0)
                 else if e.val = e4 then (if j.2.2.2 = j.1 then (μ : ℂ) else 0)
                 else 1)) * ((axialPrior M B).toReal : ℂ)) = 0 := by
            by_cases ht : isBlockTreeEdge M e0
            · rw [ht0 ht, zero_mul]
            · have hp0 : (∏ e : BlockDynEdge M,
                  (if e.val = e1 then (if j.1 = j.2.1 then (μ : ℂ) else 0)
                   else if e.val = e2 then (if j.2.1 = j.2.2.1 then (μ : ℂ) else 0)
                   else if e.val = e3 then (if j.2.2.1 = j.2.2.2 then (μ : ℂ) else 0)
                   else if e.val = e4 then (if j.2.2.2 = j.1 then (μ : ℂ) else 0)
                   else 1)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ (⟨e0, ht⟩ : BlockDynEdge M)) (hf0 ⟨e0, ht⟩ rfl)
              rw [hp0, zero_mul, mul_zero]
          by_cases h01 : j.1 = j.2.1
          · by_cases h12j : j.2.1 = j.2.2.1
            · have h23j : j.2.2.1 ≠ j.2.2.2 := fun h => hj ⟨h01, h12j, h⟩
              exact hkill e3 j.2.2.1 j.2.2.2 h23j
                (fun e he => by rw [he, if_neg h13.symm, if_neg h23.symm, if_pos rfl, if_neg h23j])
                (fun ht => by dsimp only [treeConst]; rw [if_pos ht, Matrix.one_apply_ne h23j]; ring)
            · exact hkill e2 j.2.1 j.2.2.1 h12j
                (fun e he => by rw [he, if_neg h12.symm, if_pos rfl, if_neg h12j])
                (fun ht => by dsimp only [treeConst]; rw [if_pos ht, Matrix.one_apply_ne h12j]; ring)
          · exact hkill e1 j.1 j.2.1 h01
              (fun e he => by rw [he, if_pos rfl, if_neg h01])
              (fun ht => by dsimp only [treeConst]; rw [if_pos ht, Matrix.one_apply_ne h01]; ring)
      simp_rw [hterm_j]
      have hdiag3 : (∑ j : Fin 3 × Fin 3 × Fin 3 × Fin 3,
          if j.1 = j.2.1 ∧ j.2.1 = j.2.2.1 ∧ j.2.2.1 = j.2.2.2 then
            ((μ ^ blockPlaqDynCount q * (axialPrior M B).toReal : ℝ) : ℂ) else 0) =
          ((3 * μ ^ blockPlaqDynCount q * (axialPrior M B).toReal : ℝ) : ℂ) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte, add_zero, zero_add]
        push_cast; ring
      exact hdiag3
    -- Convert complex trace integral to real `plaqDefect` integral:
    have hre_int : (∫ W in B, (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
          star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace.re ∂axialPrior M) =
        3 * μ ^ (blockPlaqDynCount q) * (axialPrior M B).toReal := by
      have hcont_tr : Continuous (fun W : BlockAxialConfig M =>
          (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
            star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace) := by
        have hc_e (e : Site (evenSide M) × Axis) : Continuous (fun W : BlockAxialConfig M => su3Mat (embedAxial M W e)) :=
          su3Mat_continuous.comp ((continuous_apply e).comp (embedAxial_continuous M))
        have hM : Continuous (fun W : BlockAxialConfig M =>
            su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
            star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))) :=
          (((hc_e e1).mul (hc_e e2)).mul (continuous_star.comp (hc_e e3))).mul (continuous_star.comp (hc_e e4))
        have hpt : (fun W : BlockAxialConfig M =>
            (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
              star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace) =
            fun W => ∑ a : Fin 3, (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
              star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))) a a := by
          funext W; rfl
        rw [hpt]; exact continuous_finsetSum _ fun a _ =>
          (continuous_apply a).comp ((continuous_apply a).comp hM)
      have hint_tr : Integrable (fun W : BlockAxialConfig M =>
          (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
            star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace)
          ((axialPrior M).restrict B) :=
        (hcont_tr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      have h := Complex.reCLM.integral_comp_comm hint_tr
      have hre := congrArg Complex.re htr_int
      simpa [← Complex.ofReal_pow, Complex.ofReal_re] using h.trans hre
    have hdef_eq (W : BlockAxialConfig M) :
        plaqDefect (embedAxial M W) x α γ =
        1 - (1 / 3 : ℝ) * (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
          star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace.re := by
      unfold plaqDefect normalizedTrace
      have hprod : (plaquette (embedAxial M W) x α γ).val.val =
          su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
          star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4)) := by
        unfold plaquette
        have hinv (g : G3) : g⁻¹.val.val = star (su3Mat g) := rfl
        dsimp only [e1, e2, e3, e4]
        simp only [Submonoid.coe_mul, Subgroup.coe_mul, hinv, Matrix.mul_assoc]
        rfl
      have htr : ((plaquette (embedAxial M W) x α γ).val.val).trace.re =
          (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
            star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace.re :=
        congrArg (fun A => A.trace.re) hprod
      rw [htr]
      ring
    simp_rw [hdef_eq]
    have hcont_re : Continuous (fun W : BlockAxialConfig M =>
        (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
          star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace.re) := by
      have hc_e (e : Site (evenSide M) × Axis) : Continuous (fun W : BlockAxialConfig M => su3Mat (embedAxial M W e)) :=
        su3Mat_continuous.comp ((continuous_apply e).comp (embedAxial_continuous M))
      have hM : Continuous (fun W : BlockAxialConfig M =>
          su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
          star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))) :=
        (((hc_e e1).mul (hc_e e2)).mul (continuous_star.comp (hc_e e3))).mul (continuous_star.comp (hc_e e4))
      have hpt : (fun W : BlockAxialConfig M =>
          (su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
            star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))).trace.re) =
          fun W => ∑ a : Fin 3, ((su3Mat (embedAxial M W e1) * su3Mat (embedAxial M W e2) *
            star (su3Mat (embedAxial M W e3)) * star (su3Mat (embedAxial M W e4))) a a).re := by
        funext W; simp [Matrix.trace]
      rw [hpt]; exact continuous_finsetSum _ fun a _ =>
        Complex.continuous_re.comp ((continuous_apply a).comp ((continuous_apply a).comp hM))
    rw [integral_sub (integrable_const (1 : ℝ))
      ((hcont_re.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn,
      integral_const_mul, hre_int, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    -- Bernoulli inequality: `1 - μ^k ≤ k * (1 - μ) ≤ k * (ε²/6)` for `0 ≤ μ ≤ 1`!
    have hbern (k : ℕ) : 1 - μ ^ k ≤ (k : ℝ) * (1 - μ) := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]; push_cast
        have hstep : 1 - μ ^ m * μ = (1 - μ ^ m) + μ ^ m * (1 - μ) := by ring
        have hpow_le : μ ^ m ≤ 1 := pow_le_one₀ hμ_nn hμ_hi
        nlinarith
    have h1_sub : 1 - μ ^ (blockPlaqDynCount q) ≤ ((blockPlaqDynCount q : ℝ) / 6) * ε ^ 2 := by
      have h1 := hbern (blockPlaqDynCount q)
      have h2 : (blockPlaqDynCount q : ℝ) * (1 - μ) ≤ (blockPlaqDynCount q : ℝ) * (ε ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have hrew : (axialPrior M B).toReal - (1 / 3 : ℝ) * (3 * μ ^ blockPlaqDynCount q * (axialPrior M B).toReal) =
        (1 - μ ^ blockPlaqDynCount q) * (axialPrior M B).toReal := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h1_sub hmeas_B_pos.le
  -- Step 3: Sum over all `96 M⁴` plaquettes (`∑_q blockPlaqDynCount q = 294`, `294 / 6 = 49`!):
  have hE_avg : (∫ W in B, wilsonEnergy (embedAxial M W) ∂axialPrior M) ≤
      (49 * (Fintype.card (Site M) : ℝ) * ε ^ 2) * (axialPrior M B).toReal := by
    have hdecomp (W : BlockAxialConfig M) : wilsonEnergy (embedAxial M W) =
        ∑ y : Site M, ∑ q : BlockOffset × Directions,
          plaqDefect (embedAxial M W) (blockFineSite M y q.1) q.2.val.1 q.2.val.2 := by
      rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (blockSiteEquiv M), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type]; rfl
    simp_rw [hdecomp]
    have hint_pq (y : Site M) (q : BlockOffset × Directions) :
        Integrable (fun W : BlockAxialConfig M =>
          plaqDefect (embedAxial M W) (blockFineSite M y q.1) q.2.val.1 q.2.val.2)
          ((axialPrior M).restrict B) :=
      ((plaqDefect_continuous _ _ _).comp (embedAxial_continuous M)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.integrableOn
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ => hint_pq y q]
    simp_rw [integral_finsetSum _ fun q _ => hint_pq _ q]
    calc ∑ y : Site M, ∑ q : BlockOffset × Directions,
            ∫ W in B, plaqDefect (embedAxial M W) (blockFineSite M y q.1) q.2.val.1 q.2.val.2 ∂axialPrior M
        ≤ ∑ _y : Site M, ∑ q : BlockOffset × Directions,
            (((blockPlaqDynCount q : ℝ) / 6) * ε ^ 2) * (axialPrior M B).toReal :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun q _ => hplaq_avg y q
      _ = (Fintype.card (Site M) : ℝ) *
            ((∑ q : BlockOffset × Directions, (blockPlaqDynCount q : ℝ)) / 6 * ε ^ 2 * (axialPrior M B).toReal) := by
          simp_rw [← Finset.sum_mul, ← Finset.sum_div]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ = (49 * (Fintype.card (Site M) : ℝ) * ε ^ 2) * (axialPrior M B).toReal := by
          have h294 : (∑ q : BlockOffset × Directions, (blockPlaqDynCount q : ℝ)) = 294 := by
            rw [← Nat.cast_sum, sum_blockPlaqDynCount]; norm_num
          rw [h294]; ring
  -- Step 4: 6-line Jensen's inequality via `Real.add_one_le_exp`!
  set E₀ : ℝ := (∫ W in B, wilsonEnergy (embedAxial M W) ∂axialPrior M) / (axialPrior M B).toReal
  have hE₀_le : E₀ ≤ 49 * (Fintype.card (Site M) : ℝ) * ε ^ 2 := by
    rw [div_le_iff₀ hmeas_B_pos]; exact hE_avg
  have hint_exp : Integrable (fun W : BlockAxialConfig M =>
      Real.exp (-β * wilsonEnergy (embedAxial M W))) (axialPrior M) :=
    (hcontE.comp (embedAxial_continuous M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_E : Integrable (fun W : BlockAxialConfig M =>
      wilsonEnergy (embedAxial M W)) ((axialPrior M).restrict B) :=
    ((su3_wilsonEnergy_continuous (evenSide M)).comp (embedAxial_continuous M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integrableOn
  have hjensen : (axialPrior M B).toReal * Real.exp (-β * E₀) ≤
      ∫ W in B, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := by
    have hpt (W : BlockAxialConfig M) :
        Real.exp (-β * E₀) * (1 - β * (wilsonEnergy (embedAxial M W) - E₀)) ≤
        Real.exp (-β * wilsonEnergy (embedAxial M W)) := by
      have h1 := Real.add_one_le_exp (-β * (wilsonEnergy (embedAxial M W) - E₀))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-β * E₀)).le
      have hexp : Real.exp (-β * E₀) * Real.exp (-β * (wilsonEnergy (embedAxial M W) - E₀)) =
          Real.exp (-β * wilsonEnergy (embedAxial M W)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hint_lin : Integrable (fun W : BlockAxialConfig M =>
        Real.exp (-β * E₀) * (1 - β * (wilsonEnergy (embedAxial M W) - E₀))) ((axialPrior M).restrict B) :=
      ((integrable_const (1 : ℝ)).sub
        ((hint_E.sub (integrable_const E₀)).const_mul β)).const_mul _
    have hmono := setIntegral_mono_on hint_lin hint_exp.integrableOn hB_meas (fun W _ => hpt W)
    have hlhs : (∫ W in B, Real.exp (-β * E₀) * (1 - β * (wilsonEnergy (embedAxial M W) - E₀)) ∂axialPrior M) =
        (axialPrior M B).toReal * Real.exp (-β * E₀) := by
      have hinner : (∫ W in B, (1 - β * (wilsonEnergy (embedAxial M W) - E₀)) ∂axialPrior M) =
          (axialPrior M B).toReal := by
        have hsub1 := integral_sub (μ := (axialPrior M).restrict B)
          (integrable_const (1 : ℝ)) ((hint_E.sub (integrable_const E₀)).const_mul β)
        simp only [Pi.sub_apply] at hsub1
        have hsub2 := integral_sub (μ := (axialPrior M).restrict B) hint_E (integrable_const E₀)
        rw [hsub1, integral_const_mul, hsub2, setIntegral_const, setIntegral_const,
          Measure.real_def, smul_eq_mul, smul_eq_mul, mul_one]
        have hzero : (∫ W in B, wilsonEnergy (embedAxial M W) ∂axialPrior M) - (axialPrior M B).toReal * E₀ = 0 := by
          dsimp only [E₀]; rw [mul_div_cancel₀ _ hmeas_B_pos.ne', sub_self]
        rw [hzero, mul_zero, sub_zero]
      rw [integral_const_mul, hinner, mul_comm]
    linarith
  have hc_pow : (c ^ 49) ^ Fintype.card (Site M) ≤ (axialPrior M B).toReal := by
    rw [hmeas_B_eq]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hc_pos.le hc 49) _
  have hexp_ge : (Real.exp (-49 * β * ε ^ 2)) ^ Fintype.card (Site M) ≤ Real.exp (-β * E₀) := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc (c ^ 49 * Real.exp (-49 * β * ε ^ 2)) ^ Fintype.card (Site M)
      = (c ^ 49) ^ Fintype.card (Site M) * (Real.exp (-49 * β * ε ^ 2)) ^ Fintype.card (Site M) := mul_pow _ _ _
    _ ≤ (axialPrior M B).toReal * Real.exp (-β * E₀) :=
        mul_le_mul hc_pow hexp_ge (by positivity) hmeas_B_pos.le
    _ ≤ ∫ W in B, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := hjensen
    _ ≤ ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M :=
        setIntegral_le_integral hint_exp (ae_of_all _ fun _ => (Real.exp_pos _).le)

/-- Jensen-sharpened `2⁴`-block axial-gauge Peierls per-plaquette factor:
`peierlsFactorAxialJensen c ε β δ = c ^ (-49/16) * exp(-β * (δ - (49/16) ε²))`
(`3.46×` smaller energy penalty than Lemma #4's `(509/48) ε²`!). -/
def peierlsFactorAxialJensen (c ε β δ : ℝ) : ℝ :=
  c ^ (-(49 : ℝ) / 16) * Real.exp (-β * (δ - (49 / 16 : ℝ) * ε ^ 2))

theorem peierlsFactorAxialJensen_pos {c : ℝ} (hc : 0 < c) (ε β δ : ℝ) :
    0 < peierlsFactorAxialJensen c ε β δ :=
  mul_pos (Real.rpow_pos_of_pos hc _) (Real.exp_pos _)

/-- Jensen-sharpened `2⁴`-block axial-gauge large-field polymer activity:
`blockLargeFieldActivityAxialJensen c ε β δ = 96 * (peierlsFactorAxialJensen c ε β δ)^(1/6)`. -/
def blockLargeFieldActivityAxialJensen (c ε β δ : ℝ) : ℝ :=
  96 * (peierlsFactorAxialJensen c ε β δ) ^ ((1 : ℝ) / 6)

private def jensenRamp (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

/-- **Theorem 1E (JENSEN-AXIAL VOLUME-UNIFORM 4D `SU(3)` PEIERLS SUPPRESSION — SINGLE ORIENTATION):** -/
theorem su3_4d_large_field_peierls_axial_jensen (M : ℕ+) {β δ ε c : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε) (hε_le : ε ≤ 2) (hc_pos : 0 < c)
    (hc : c ≤ (su3Haar (frobBall ε)).toReal)
    (dir : Directions) (S : Finset (Site (evenSide M))) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ x ∈ S, δ ≤ plaqDefect U x dir.val.1 dir.val.2}).toReal ≤
      (peierlsFactorAxialJensen c ε β δ) ^ S.card := by
  let l := evenSide M
  let E : Set (Configuration su3GaugeGroup l) :=
    {U | ∀ x ∈ S, δ ≤ plaqDefect U x dir.val.1 dir.val.2}
  have hE_closed : IsClosed E := by
    have heq : E = ⋂ x ∈ S, {U | δ ≤ plaqDefect U x dir.val.1 dir.val.2} := by
      ext U; simp only [E, Set.mem_setOf_eq, Set.mem_iInter]; rfl
    rw [heq]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const (plaqDefect_continuous x _ _)
  have hE_meas : MeasurableSet E := hE_closed.measurableSet
  let Z : ℝ := ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l
  have hZ_lo : (c ^ 49 * Real.exp (-49 * β * ε ^ 2)) ^ Fintype.card (Site M) ≤ Z :=
    su3_wilson_partition_lower_bound_axial_jensen M hβ.le hε hε_le hc_pos hc
  have hZ_pos : 0 < Z :=
    lt_of_lt_of_le (pow_pos (mul_pos (pow_pos hc_pos 49) (Real.exp_pos _)) _) hZ_lo
  have hcont_int {f : Configuration su3GaugeGroup l → ℝ} (hf : Continuous f)
      {μ : Measure (Configuration su3GaugeGroup l)} [IsFiniteMeasure μ] : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound_lt : ∀ δ' : ℝ, 0 < δ' → δ' < δ →
      (wilsonLaw su3GaugeGroup l β su3Haar E).toReal ≤ (peierlsFactorAxialJensen c ε β δ') ^ S.card := by
    intro δ' _ hδ'lt
    have hramp_cont : Continuous (jensenRamp δ' δ) := by unfold jensenRamp; fun_prop
    have hramp_nn (r : ℝ) : 0 ≤ jensenRamp δ' δ r := le_max_left _ _
    have hramp_le1 (r : ℝ) : jensenRamp δ' δ r ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hramp_0 {r : ℝ} (hr : r ≤ δ') : jensenRamp δ' δ r = 0 := by
      unfold jensenRamp
      have h1 : (r - δ') / (δ - δ') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
    have hramp_1 {r : ℝ} (hr : δ ≤ r) : jensenRamp δ' δ r = 1 := by
      unfold jensenRamp
      have h1 : 1 ≤ (r - δ') / (δ - δ') := by rw [one_le_div (by linarith)]; linarith
      rw [min_eq_left h1, max_eq_right zero_le_one]
    let g : Site l → C(ℝ, ℝ) := fun x =>
      if x ∈ S then ⟨jensenRamp δ' δ, hramp_cont⟩ else ContinuousMap.const ℝ 1
    have hg_nn (x : Site l) (r : ℝ) : 0 ≤ g x r := by dsimp [g]; split_ifs; exact hramp_nn r; norm_num
    have hprob_le : (wilsonLaw su3GaugeGroup l β su3Haar E).toReal ≤ wilsonInt M β (plaqProd dir g) / Z := by
      have h1 : (wilsonLaw su3GaugeGroup l β su3Haar E).toReal =
          ∫ U, E.indicator (1 : Configuration su3GaugeGroup l → ℝ) U ∂wilsonLaw su3GaugeGroup l β su3Haar := by
        rw [integral_indicator_one hE_meas]; rfl
      rw [h1]
      haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup l β su3Haar) := su3WilsonLaw_isProbability l β
      have h2 : (∫ U, E.indicator (1 : Configuration su3GaugeGroup l → ℝ) U ∂wilsonLaw su3GaugeGroup l β su3Haar) ≤
          ∫ U, plaqProd dir g U ∂wilsonLaw su3GaugeGroup l β su3Haar := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
          (hcont_int (plaqProd_continuous dir g)) fun U => ?_
        by_cases hU : U ∈ E
        · rw [Set.indicator_of_mem hU]
          have hprod1 : plaqProd dir g U = 1 := by
            unfold plaqProd; refine Finset.prod_eq_one fun x _ => ?_
            dsimp [g]; split_ifs with hx; exact hramp_1 (hU x hx); rfl
          rw [hprod1]; rfl
        · rw [Set.indicator_of_notMem hU]; exact Finset.prod_nonneg fun x _ => hg_nn x _
      have h3 : (∫ U, plaqProd dir g U ∂wilsonLaw su3GaugeGroup l β su3Haar) =
          wilsonInt M β (plaqProd dir g) / Z := by
        unfold wilsonLaw wilsonInt; dsimp only
        have hm : Measurable (fun U : Configuration su3GaugeGroup l =>
            ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)) :=
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (su3_wilsonEnergy_continuous l).measurable)).div_const _).ennreal_ofReal
        change (∫ U, plaqProd dir g U ∂(wilsonPrior l).withDensity
            (fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z))) = _
        rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le), smul_eq_mul,
          div_mul_eq_mul_div, integral_div]
        congr 1; refine integral_congr_ae (.of_forall fun U => mul_comm _ _)
      exact h2.trans_eq h3
    have hall_le : wilsonInt M β (plaqProd dir (fun _ => ⟨jensenRamp δ' δ, hramp_cont⟩)) ≤
        Real.exp (-β * δ') ^ Fintype.card (Site l) := by
      dsimp [wilsonInt]
      have hpt (U : Configuration su3GaugeGroup l) :
          plaqProd dir (fun _ => ⟨jensenRamp δ' δ, hramp_cont⟩) U * Real.exp (-β * wilsonEnergy U) ≤
            Real.exp (-β * δ') ^ Fintype.card (Site l) := by
        by_cases hall : ∀ x : Site l, δ' ≤ plaqDefect U x dir.val.1 dir.val.2
        · have hprod_le : plaqProd dir (fun _ => ⟨jensenRamp δ' δ, hramp_cont⟩) U ≤ 1 :=
            Finset.prod_le_one (fun x _ => hramp_nn _) (fun x _ => hramp_le1 _)
          have hen_ge : (Fintype.card (Site l) : ℝ) * δ' ≤ wilsonEnergy U := by
            rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type]
            calc (Fintype.card (Site l) : ℝ) * δ' = ∑ _x : Site l, δ' := by simp [Finset.sum_const]
              _ ≤ ∑ x : Site l, plaqDefect U x dir.val.1 dir.val.2 := Finset.sum_le_sum fun x _ => hall x
              _ ≤ ∑ x : Site l, ∑ d : Directions, plaqDefect U x d.val.1 d.val.2 :=
                  Finset.sum_le_sum fun x _ => Finset.single_le_sum
                    (fun d _ => plaqDefect_nonneg U x d.val.1 d.val.2) (Finset.mem_univ dir)
          have hexp_le : Real.exp (-β * wilsonEnergy U) ≤ Real.exp (-β * δ') ^ Fintype.card (Site l) := by
            rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
          exact (mul_le_of_le_one_left (Real.exp_pos _).le hprod_le).trans hexp_le
        · push Not at hall; obtain ⟨x₀, hx₀⟩ := hall
          have h0 : plaqProd dir (fun _ => ⟨jensenRamp δ' δ, hramp_cont⟩) U = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ x₀) (hramp_0 hx₀.le)
          rw [h0, zero_mul]; exact pow_nonneg (Real.exp_pos _).le _
      calc ∫ U, plaqProd dir (fun _ => ⟨jensenRamp δ' δ, hramp_cont⟩) U *
              Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l
          ≤ ∫ _U, Real.exp (-β * δ') ^ Fintype.card (Site l) ∂wilsonPrior l :=
            integral_mono (hcont_int ((plaqProd_continuous _ _).mul
              (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous l)))))
              (integrable_const _) hpt
        _ = Real.exp (-β * δ') ^ Fintype.card (Site l) := by rw [integral_const, probReal_univ, one_smul]
    have hch := su3_4d_plaquette_chessboard M hβ.le dir g hg_nn
    have hrhs_prod : (∏ x : Site l, wilsonInt M β (plaqProd dir (fun _ => g x))) ≤
        (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card * Z ^ (Fintype.card (Site l) - S.card) := by
      have hsplit : (∏ x : Site l, wilsonInt M β (plaqProd dir (fun _ => g x))) =
          (∏ x ∈ S, wilsonInt M β (plaqProd dir (fun _ => g x))) *
          (∏ x ∈ Finset.univ \ S, wilsonInt M β (plaqProd dir (fun _ => g x))) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      rw [hsplit]
      have h1 : (∏ x ∈ S, wilsonInt M β (plaqProd dir (fun _ => g x))) ≤
          (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by
        calc ∏ x ∈ S, wilsonInt M β (plaqProd dir (fun _ => g x))
            ≤ ∏ _x ∈ S, Real.exp (-β * δ') ^ Fintype.card (Site l) := by
              refine Finset.prod_le_prod (fun x _ => integral_nonneg fun U =>
                mul_nonneg (Finset.prod_nonneg fun _ _ => hg_nn _ _) (Real.exp_pos _).le) fun x hx => ?_
              have hgx : g x = ⟨jensenRamp δ' δ, hramp_cont⟩ := by simp [g, hx]
              rw [hgx]; exact hall_le
          _ = (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by rw [Finset.prod_const]
      have h2 : (∏ x ∈ Finset.univ \ S, wilsonInt M β (plaqProd dir (fun _ => g x))) =
          Z ^ (Fintype.card (Site l) - S.card) := by
        have hterm (x : Site l) (hx : x ∈ Finset.univ \ S) :
            wilsonInt M β (plaqProd dir (fun _ => g x)) = Z := by
          have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
          have hgx : g x = ContinuousMap.const ℝ 1 := by simp [g, hnot]
          dsimp [wilsonInt, plaqProd, Z]; simp only [hgx, ContinuousMap.const_apply, Finset.prod_const_one, one_mul]; rfl
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hZ_pos.le _)
    have hV_pos : 0 < Fintype.card (Site l) := Fintype.card_pos
    have hS_le : S.card ≤ Fintype.card (Site l) := Finset.card_le_univ S
    have hpow_ratio : (wilsonInt M β (plaqProd dir g) / Z) ^ Fintype.card (Site l) ≤
        ((peierlsFactorAxialJensen c ε β δ') ^ S.card) ^ Fintype.card (Site l) := by
      rw [div_pow, div_le_iff₀ (pow_pos hZ_pos _)]
      have hZ_split : Z ^ Fintype.card (Site l) = Z ^ S.card * Z ^ (Fintype.card (Site l) - S.card) := by
        rw [← pow_add, Nat.add_sub_of_le hS_le]
      have hPF_eq : ((peierlsFactorAxialJensen c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card ≥
          (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by
        have hbase : Real.exp (-β * δ') ^ Fintype.card (Site l) ≤
            (peierlsFactorAxialJensen c ε β δ') ^ Fintype.card (Site l) * Z := by
          have h16 : (peierlsFactorAxialJensen c ε β δ') ^ 16 * (c ^ 49 * Real.exp (-49 * β * ε ^ 2)) =
              Real.exp (-β * δ') ^ 16 := by
            unfold peierlsFactorAxialJensen
            rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc_pos.le,
              show (-(49 : ℝ) / 16) * (16 : ℕ) = (-49 : ℝ) by norm_num,
              Real.rpow_neg hc_pos.le, show (49 : ℝ) = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hne : c ^ 49 ≠ 0 := (pow_pos hc_pos 49).ne'
            rw [mul_assoc, ← mul_assoc (Real.exp _ ^ 16), mul_comm (Real.exp _ ^ 16),
              mul_assoc, inv_mul_cancel_left₀ hne, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring
          have hcard16 : Fintype.card (Site l) = 16 * Fintype.card (Site M) := card_site_evenSide M
          rw [hcard16, pow_mul, pow_mul]
          calc (Real.exp (-β * δ') ^ 16) ^ Fintype.card (Site M)
              = ((peierlsFactorAxialJensen c ε β δ') ^ 16 *
                  (c ^ 49 * Real.exp (-49 * β * ε ^ 2))) ^ Fintype.card (Site M) := by rw [h16]
            _ = ((peierlsFactorAxialJensen c ε β δ') ^ 16) ^ Fintype.card (Site M) *
                  (c ^ 49 * Real.exp (-49 * β * ε ^ 2)) ^ Fintype.card (Site M) := mul_pow _ _ _
            _ ≤ ((peierlsFactorAxialJensen c ε β δ') ^ 16) ^ Fintype.card (Site M) * Z :=
                  mul_le_mul_of_nonneg_left hZ_lo (pow_nonneg (pow_nonneg (peierlsFactorAxialJensen_pos hc_pos ε β δ').le 16) _)
        calc (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card
            ≤ ((peierlsFactorAxialJensen c ε β δ') ^ Fintype.card (Site l) * Z) ^ S.card :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = ((peierlsFactorAxialJensen c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card := by
              rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
      calc wilsonInt M β (plaqProd dir g) ^ Fintype.card (Site l)
          ≤ (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card * Z ^ (Fintype.card (Site l) - S.card) :=
            hch.trans hrhs_prod
        _ ≤ (((peierlsFactorAxialJensen c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card) *
              Z ^ (Fintype.card (Site l) - S.card) := mul_le_mul_of_nonneg_right hPF_eq (pow_nonneg hZ_pos.le _)
        _ = ((peierlsFactorAxialJensen c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ Fintype.card (Site l) := by
            rw [mul_assoc, ← hZ_split]
    have hratio_le : wilsonInt M β (plaqProd dir g) / Z ≤ (peierlsFactorAxialJensen c ε β δ') ^ S.card := by
      by_contra hgt; push Not at hgt
      have hpow_gt := pow_lt_pow_left₀ hgt (pow_nonneg (peierlsFactorAxialJensen_pos hc_pos ε β δ').le _) hV_pos.ne'
      linarith
    exact hprob_le.trans hratio_le
  have hlim : Tendsto (fun n : ℕ => (peierlsFactorAxialJensen c ε β (δ * ((n : ℝ) + 1) / ((n : ℝ) + 2))) ^ S.card)
      atTop (𝓝 ((peierlsFactorAxialJensen c ε β δ) ^ S.card)) := by
    have hδ_lim : Tendsto (fun n : ℕ => δ * ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 δ) := by
      have hfrac : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) = fun n : ℕ => 1 - 1 / ((n : ℝ) + 2) := by
          funext n
          have hne : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hrew]
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp only [Function.comp_def]; push_cast; ring_nf
        simpa using tendsto_const_nhds.sub h0
      simpa [mul_div_assoc] using hfrac.const_mul δ
    have hcont_pf : Continuous (fun d : ℝ => (peierlsFactorAxialJensen c ε β d) ^ S.card) := by
      unfold peierlsFactorAxialJensen; fun_prop
    exact (hcont_pf.tendsto δ).comp hδ_lim
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn2]; linarith
  exact hbound_lt _ (by positivity) (by rw [mul_div_assoc]; nlinarith)

/-- **Theorem 1F (JENSEN-AXIAL `2⁴`-BLOCK LARGE-FIELD PEIERLS POLYMER BOUND):** -/
theorem su3_4d_block_large_field_peierls_axial_jensen (M : ℕ+) {β δ ε c : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε) (hε_le : ε ≤ 2) (hc_pos : 0 < c)
    (hc : c ≤ (su3Haar (frobBall ε)).toReal)
    (hdecay : peierlsFactorAxialJensen c ε β δ ≤ 1)
    (X : Finset (Site M)) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
      (blockLargeFieldActivityAxialJensen c ε β δ) ^ X.card := by
  classical
  have hmixed (P_S : Finset (Site (evenSide M) × Directions)) :
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
          {U | ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
        (peierlsFactorAxialJensen c ε β δ) ^ ((P_S.card : ℝ) / 6) := by
    let sliceDir (d : Directions) : Finset (Site (evenSide M)) :=
      (P_S.filter fun p => p.2 = d).image Prod.fst
    have hsum_card : ∑ d : Directions, (sliceDir d).card = P_S.card := by
      have hcard_eq (d : Directions) : (sliceDir d).card = (P_S.filter fun p => p.2 = d).card :=
        Finset.card_image_of_injOn fun p hp q hq hfst =>
          Prod.ext hfst ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
      simp_rw [hcard_eq]
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro d₁ _ d₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_dir : Fintype.card Directions = 6 := by decide
    obtain ⟨d₀, _, hd₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Directions)
      (fun d => (sliceDir d).card) ⟨⟨(0, 1), by decide⟩, Finset.mem_univ _⟩
    have hd₀_ge : P_S.card ≤ 6 * (sliceDir d₀).card := by
      calc P_S.card = ∑ d : Directions, (sliceDir d).card := hsum_card.symm
        _ ≤ ∑ _d : Directions, (sliceDir d₀).card := Finset.sum_le_sum fun d _ => hd₀_max d (Finset.mem_univ d)
        _ = 6 * (sliceDir d₀).card := by simp [Finset.sum_const, hcard_dir]
    have hsub : {U : Configuration su3GaugeGroup (evenSide M) |
          ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} ⊆
        {U : Configuration su3GaugeGroup (evenSide M) |
          ∀ x ∈ sliceDir d₀, δ ≤ plaqDefect U x d₀.val.1 d₀.val.2} := by
      intro U hU x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp; have := hU p hpS; rwa [hpd] at this
    haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
      su3WilsonLaw_isProbability (evenSide M) β
    have hmono : (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
          {U | ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
        (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
          {U | ∀ x ∈ sliceDir d₀, δ ≤ plaqDefect U x d₀.val.1 d₀.val.2}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hpeierls := su3_4d_large_field_peierls_axial_jensen M hβ hδ hε hε_le hc_pos hc d₀ (sliceDir d₀)
    have hpow_le : (peierlsFactorAxialJensen c ε β δ) ^ (sliceDir d₀).card ≤
        (peierlsFactorAxialJensen c ε β δ) ^ ((P_S.card : ℝ) / 6) := by
      rw [← Real.rpow_natCast]
      have hexp_le : (P_S.card : ℝ) / 6 ≤ ((sliceDir d₀).card : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have hcomm : P_S.card ≤ (sliceDir d₀).card * 6 := by linarith [hd₀_ge]
        exact_mod_cast hcomm
      exact Real.rpow_le_rpow_of_exponent_ge (peierlsFactorAxialJensen_pos hc_pos ε β δ) hdecay hexp_le
    exact hmono.trans (hpeierls.trans hpow_le)
  let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
  haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
  let Witness := {y : Site M // y ∈ X} → BlockOffset × Directions
  let plaqOf (f : Witness) : Finset (Site (evenSide M) × Directions) :=
    X.attach.image fun y => (blockFineSite M y.1 (f y).1, (f y).2)
  have hcard_plaq (f : Witness) : (plaqOf f).card = X.card := by
    unfold plaqOf; rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro y₁ _ y₂ _ heq; have hb := congrArg (fun p => fineSiteBlock M p.1) heq
    simp only [fineSiteBlock_blockFineSite] at hb; exact Subtype.ext hb
  have hsub : {U : Configuration su3GaugeGroup (evenSide M) | ∀ y ∈ X, IsLargeFieldBlock M δ U y} ⊆
      ⋃ f : Witness, {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} := by
    intro U hU
    have hex : ∀ y : {y : Site M // y ∈ X},
        ∃ q : BlockOffset × Directions, δ ≤ plaqDefect U (blockFineSite M y.1 q.1) q.2.val.1 q.2.val.2 := by
      intro ⟨y, hy⟩; obtain ⟨p, hp, hdef⟩ := (isLargeFieldBlock_iff M δ U y).mp (hU y hy)
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨q, hdef⟩
    choose f hf using hex
    refine Set.mem_iUnion.mpr ⟨f, fun p hp => ?_⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp; exact hf y
  have hunion : (μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
      ∑ f : Witness, (μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal := by
    have h1 : μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y} ≤
        ∑ f : Witness, μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) h1
    rwa [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at h2
  have hcardW : Fintype.card Witness = 96 ^ X.card := by
    dsimp [Witness]
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe]
    have h16 : Fintype.card BlockOffset = 16 := by decide
    have h6 : Fintype.card Directions = 6 := by decide
    rw [h16, h6]
  calc (μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal
      ≤ ∑ f : Witness, (peierlsFactorAxialJensen c ε β δ) ^ ((X.card : ℝ) / 6) :=
        hunion.trans (Finset.sum_le_sum fun f _ => by rw [← hcard_plaq f]; exact hmixed (plaqOf f))
    _ = ((96 : ℝ) ^ X.card) * ((peierlsFactorAxialJensen c ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card := by
        rw [Finset.sum_const, Finset.card_univ, hcardW, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        rw [← Real.rpow_natCast ((peierlsFactorAxialJensen c ε β δ) ^ _),
          ← Real.rpow_mul (peierlsFactorAxialJensen_pos hc_pos ε β δ).le]
        congr 1; ring
    _ = (blockLargeFieldActivityAxialJensen c ε β δ) ^ X.card := by
        unfold blockLargeFieldActivityAxialJensen; rw [mul_pow]

/-! ## 2. First-Principles Two-Species `(N₉ SF, N₃₃ LF)` Fernández–Procacci Non-Vanishing & Multi-Step Reblocking (`3.18×` SF Budget!) -/

/-- Species-weighted hard-core independence polynomial `Ξ_p(A) = ∑_{I ⊆ A indep} ∏_{γ ∈ I} p(γ)`. -/
def indepPolyWeighted {P : Type*} [DecidableEq P] (M : PolymerModel P) (p : P → ℝ) (A : Finset P) : ℝ :=
  ∑ I ∈ A.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ M.incompat x y), ∏ γ ∈ I, p γ

lemma indepPolyWeighted_empty {P : Type*} [DecidableEq P] (M : PolymerModel P) (p : P → ℝ) :
    indepPolyWeighted M p ∅ = 1 := by
  unfold indepPolyWeighted
  have h : (∅ : Finset P).powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ M.incompat x y) = {∅} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨fun ⟨hI, _⟩ => hI, fun hI => ⟨hI, by subst hI; intro x hx; exact absurd hx (Finset.notMem_empty x)⟩⟩
  rw [h, Finset.sum_singleton, Finset.prod_empty]

lemma indepPolyWeighted_nonneg {P : Type*} [DecidableEq P] (M : PolymerModel P) {p : P → ℝ}
    (hp : ∀ x, 0 ≤ p x) (A : Finset P) : 0 ≤ indepPolyWeighted M p A :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun x _ => hp x

lemma indepPolyWeighted_mono {P : Type*} [DecidableEq P] (M : PolymerModel P) {p : P → ℝ}
    (hp : ∀ x, 0 ≤ p x) {A B : Finset P} (hAB : A ⊆ B) :
    indepPolyWeighted M p A ≤ indepPolyWeighted M p B := by
  unfold indepPolyWeighted
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_) (fun I _ _ => Finset.prod_nonneg fun x _ => hp x)
  obtain ⟨hIA, hInd⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hIA).trans hAB), hInd⟩

lemma indepPolyWeighted_le_prod_one_add {P : Type*} [DecidableEq P] (M : PolymerModel P) {p : P → ℝ}
    (hp : ∀ x, 0 ≤ p x) (A : Finset P) :
    indepPolyWeighted M p A ≤ ∏ x ∈ A, (1 + p x) := by
  unfold indepPolyWeighted
  have h1 : (∑ I ∈ A.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ M.incompat x y), ∏ γ ∈ I, p γ) ≤
      ∑ I ∈ A.powerset, ∏ γ ∈ I, p γ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun I _ _ => Finset.prod_nonneg fun x _ => hp x)
  have h2 : (∑ I ∈ A.powerset, ∏ γ ∈ I, p γ) = ∏ x ∈ A, (1 + p x) := by
    have hpa := Finset.prod_add (fun x : P => p x) (fun _ : P => (1 : ℝ)) A
    simpa [add_comm] using hpa.symm
  exact h1.trans_eq h2

private lemma indepPolyWeighted_step {P : Type*} [DecidableEq P] (M : PolymerModel P) (p : P → ℝ)
    {A : Finset P} {u : P} (hu : u ∈ A) :
    indepPolyWeighted M p A =
      indepPolyWeighted M p (A.erase u) + p u * indepPolyWeighted M p (A \ M.nbhd u A) := by
  unfold indepPolyWeighted
  set S := A.powerset.filter (fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ M.incompat x y)
  set S0 := S.filter (fun I => u ∉ I)
  set S1 := S.filter (fun I => u ∈ I)
  have hsplit : ∑ I ∈ S, ∏ γ ∈ I, p γ = (∑ I ∈ S0, ∏ γ ∈ I, p γ) + ∑ I ∈ S1, ∏ γ ∈ I, p γ :=
    (Finset.sum_filter_add_sum_filter_not S (fun I => u ∈ I) (fun I => ∏ γ ∈ I, p γ)).symm.trans (add_comm _ _)
  refine (Finset.sum_congr (s₂ := S) (by ext I; simp only [S, Finset.mem_filter, Finset.mem_powerset]) (fun _ _ => rfl)).trans ?_
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext I; simp only [S0, S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]; tauto
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun I _ => I.erase u) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hIS, huI⟩ := Finset.mem_filter.mp hI
    obtain ⟨hIA, hInd⟩ := Finset.mem_filter.mp hIS
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, fun x hx y hy hxy =>
      hInd x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy⟩
    obtain ⟨hxu, hxI⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hIA hxI, fun hnb => ?_⟩
    exact hInd u huI x hxI (Ne.symm hxu) (Finset.mem_filter.mp hnb).2
  · intro I₁ hI₁ I₂ hI₂ heq
    have h1 := (Finset.mem_filter.mp hI₁).2
    have h2 := (Finset.mem_filter.mp hI₂).2
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  · intro J hJ
    obtain ⟨hJB, hIndJ⟩ := Finset.mem_filter.mp hJ
    have hJsub := Finset.mem_powerset.mp hJB
    have huJ : u ∉ J := fun hm =>
      (Finset.mem_sdiff.mp (hJsub hm)).2 (Finset.mem_filter.mpr ⟨hu, M.refl u⟩)
    refine ⟨insert u J, ?_, Finset.erase_insert huJ⟩
    simp only [S1, S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert_self, and_true]
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact (Finset.mem_sdiff.mp (hJsub hxJ)).1
    · rcases Finset.mem_insert.mp hx with rfl | hxJ <;> rcases Finset.mem_insert.mp hy with rfl | hyJ
      · exact absurd rfl hxy
      · exact fun hic => (Finset.mem_sdiff.mp (hJsub hyJ)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hJsub hyJ)).1, hic⟩)
      · exact fun hic => (Finset.mem_sdiff.mp (hJsub hxJ)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hJsub hxJ)).1, M.symm x y hic⟩)
      · exact hIndJ x hxJ y hyJ hxy
  · intro I hI
    have huI : u ∈ I := (Finset.mem_filter.mp hI).2
    rw [← Finset.mul_prod_erase I (fun γ => p γ) huI]

/-- **Theorem 2A (FIRST-PRINCIPLES SPECIES-WEIGHTED FERNÁNDEZ–PROCACCI PARTITION NON-VANISHING):**
For ANY `PolymerModel P`, ANY finite universe `U : Finset P`, and ANY species weights `p : P → ℝ` (`p > 0`):
if `‖M.w γ‖ * (1 + p γ) * Ξ_p((M.nbhd γ U).erase γ) ≤ p γ` for EVERY `γ ∈ U`, then for EVERY `Λ ⊆ U`:
  1. `M.Z Λ ≠ 0`, AND
  2. `∀ A ⊆ Λ, ‖M.Z (Λ \ A) / M.Z Λ‖ ≤ indepPolyWeighted M p A`! -/
theorem fernandez_procacci_weighted_nonvanishing {P : Type*} [DecidableEq P]
    (M : PolymerModel P) {U : Finset P} {p : P → ℝ}
    (hp : ∀ γ, 0 < p γ)
    (hFP : ∀ γ ∈ U, ‖M.w γ‖ * (1 + p γ) * indepPolyWeighted M p ((M.nbhd γ U).erase γ) ≤ p γ) :
    ∀ Λ ⊆ U, M.Z Λ ≠ 0 ∧ ∀ A ⊆ Λ, ‖M.Z (Λ \ A) / M.Z Λ‖ ≤ indepPolyWeighted M p A := by
  intro Λ hΛU
  induction hcard : Λ.card using Nat.strong_induction_on generalizing Λ with
  | _ n ih =>
    have hstep (Λ₁ : Finset P) (hΛ₁ : Λ₁ ⊆ Λ) (u : P) (hu : u ∈ Λ₁) :
        M.Z Λ₁ ≠ 0 ∧ ‖M.w u‖ * ‖M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z Λ₁‖ ≤ p u := by
      have hΛ₁U : Λ₁ ⊆ U := hΛ₁.trans hΛU
      have hcard_lt : (Λ₁.erase u).card < n := by
        calc (Λ₁.erase u).card < Λ₁.card := Finset.card_erase_lt_of_mem hu
          _ ≤ Λ.card := Finset.card_le_card hΛ₁
          _ = n := hcard
      have hih := ih (Λ₁.erase u).card hcard_lt (Λ₁.erase u) ((Finset.erase_subset u Λ₁).trans hΛ₁U) rfl
      have hZ1_ne : M.Z (Λ₁.erase u) ≠ 0 := hih.1
      have hnb_sub : (M.nbhd u Λ₁).erase u ⊆ Λ₁.erase u := Finset.erase_subset_erase u (Finset.filter_subset _ _)
      have hsdiff_eq : (Λ₁.erase u) \ ((M.nbhd u Λ₁).erase u) = Λ₁ \ M.nbhd u Λ₁ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, PolymerModel.nbhd, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hne, hx⟩, hnot⟩; exact ⟨hx, fun h => hnot ⟨hne, h⟩⟩
        · rintro ⟨hx, hnot⟩; exact ⟨⟨fun h => hnot ⟨hx, h ▸ M.refl u⟩, hx⟩, fun h => hnot h.2⟩
      have hrat_nb : ‖M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)‖ ≤
          indepPolyWeighted M p ((M.nbhd u U).erase u) := by
        rw [← hsdiff_eq]
        have h1 := hih.2 ((M.nbhd u Λ₁).erase u) hnb_sub
        have h2 : (M.nbhd u Λ₁).erase u ⊆ (M.nbhd u U).erase u := by
          intro x hx; simp only [Finset.mem_erase, PolymerModel.nbhd, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hΛ₁U hx.2.1, hx.2.2⟩
        exact h1.trans (indepPolyWeighted_mono M (fun γ => (hp γ).le) h2)
      have hpu : 0 < p u := hp u
      have hFPu := hFP u (hΛ₁U hu)
      have hprod_le : ‖M.w u‖ * ‖M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)‖ ≤ p u / (1 + p u) := by
        have h1 : ‖M.w u‖ * ‖M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)‖ ≤
            ‖M.w u‖ * indepPolyWeighted M p ((M.nbhd u U).erase u) :=
          mul_le_mul_of_nonneg_left hrat_nb (norm_nonneg _)
        rw [le_div_iff₀ (by linarith)]
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + p u)
        have h3 : ‖M.w u‖ * indepPolyWeighted M p ((M.nbhd u U).erase u) * (1 + p u) =
            ‖M.w u‖ * (1 + p u) * indepPolyWeighted M p ((M.nbhd u U).erase u) := by ring
        linarith
      have hrec : M.Z Λ₁ / M.Z (Λ₁.erase u) = 1 + M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)) := by
        rw [M.Z_recursion Λ₁ hu, add_div, div_self hZ1_ne, mul_div_assoc]
      have hlow : 1 / (1 + p u) ≤ ‖M.Z Λ₁ / M.Z (Λ₁.erase u)‖ := by
        rw [hrec]
        have htri : ‖(1 : ℂ)‖ - ‖M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u))‖ ≤
            ‖(1 : ℂ) + M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u))‖ := by
          have := norm_add_le ((1 : ℂ) + M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)))
            (-(M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u))))
          rw [add_neg_cancel_right, norm_neg] at this; linarith
        rw [norm_one, norm_mul] at htri
        have h1p : 1 - p u / (1 + p u) = 1 / (1 + p u) := by field_simp [(by linarith : (1 + p u : ℝ) ≠ 0)]; ring
        calc 1 / (1 + p u) = 1 - p u / (1 + p u) := h1p.symm
          _ ≤ 1 - ‖M.w u‖ * ‖M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)‖ := sub_le_sub_left hprod_le 1
          _ ≤ ‖(1 : ℂ) + M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u))‖ := htri
      have hZ_ne : M.Z Λ₁ ≠ 0 := by
        intro h0; rw [h0, zero_div, norm_zero] at hlow
        have : (0 : ℝ) < 1 / (1 + p u) := by positivity
        linarith
      refine ⟨hZ_ne, ?_⟩
      have hrat_eq : M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z Λ₁ =
          (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)) / (M.Z Λ₁ / M.Z (Λ₁.erase u)) := by
        field_simp [hZ_ne, hZ1_ne]
      rw [hrat_eq, norm_div, ← mul_div_assoc, div_le_iff₀ (lt_of_lt_of_le (by positivity) hlow)]
      calc ‖M.w u‖ * ‖M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z (Λ₁.erase u)‖
          ≤ p u / (1 + p u) := hprod_le
        _ = p u * (1 / (1 + p u)) := by ring
        _ ≤ p u * ‖M.Z Λ₁ / M.Z (Λ₁.erase u)‖ := mul_le_mul_of_nonneg_left hlow hpu.le
    have hZΛ_ne : M.Z Λ ≠ 0 := by
      by_cases hE : Λ = ∅
      · subst hE; rw [M.Z_empty]; exact one_ne_zero
      · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        exact (hstep Λ (Finset.Subset.refl Λ) u₀ hu₀).1
    refine ⟨hZΛ_ne, fun A hAΛ => ?_⟩
    induction hAc : A.card using Nat.strong_induction_on generalizing A with
    | _ m ihA =>
      by_cases hAe : A = ∅
      · subst hAe; simp [Finset.sdiff_empty, div_self hZΛ_ne, indepPolyWeighted_empty]
      · obtain ⟨u, huA⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
        set A' := A.erase u
        set B := A \ M.nbhd u A
        set Λ₁ := Λ \ B
        have hA'_sub : A' ⊆ Λ := (Finset.erase_subset u A).trans hAΛ
        have hA'_lt : A'.card < m := by rw [← hAc]; exact Finset.card_erase_lt_of_mem huA
        have hB_sub_A' : B ⊆ A' := by
          intro x hx; obtain ⟨hxA, hxnb⟩ := Finset.mem_sdiff.mp hx
          refine Finset.mem_erase.mpr ⟨?_, hxA⟩
          rintro rfl; exact hxnb (Finset.mem_filter.mpr ⟨huA, M.refl x⟩)
        have hB_sub_Λ : B ⊆ Λ := hB_sub_A'.trans hA'_sub
        have hB_lt : B.card < m := lt_of_le_of_lt (Finset.card_le_card hB_sub_A') hA'_lt
        have hu_mem_diff : u ∈ Λ \ A' := Finset.mem_sdiff.mpr ⟨hAΛ huA, Finset.notMem_erase u A⟩
        have hu_mem_Λ₁ : u ∈ Λ₁ :=
          Finset.mem_sdiff.mpr ⟨hAΛ huA, fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨huA, M.refl u⟩)⟩
        have hset1 : (Λ \ A').erase u = Λ \ A := by
          ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, A']
          constructor
          · rintro ⟨hne, hxΛ, hnot⟩; exact ⟨hxΛ, fun hxA => hnot ⟨hne, hxA⟩⟩
          · rintro ⟨hxΛ, hxA⟩; exact ⟨fun h => hxA (h ▸ huA), hxΛ, fun h => hxA h.2⟩
        have hset2 : (Λ \ A') \ M.nbhd u (Λ \ A') = Λ₁ \ M.nbhd u Λ₁ := by
          ext x; dsimp only [Λ₁, B, A']
          simp only [Finset.mem_sdiff, PolymerModel.nbhd, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hxΛ, hxA'⟩, hnot⟩
            have hni : ¬ M.incompat u x := fun hi => hnot ⟨⟨hxΛ, hxA'⟩, hi⟩
            refine ⟨⟨hxΛ, fun h => ?_⟩, fun h => hni h.2⟩
            rcases h with ⟨hxA, hnb⟩
            by_cases hxu : x = u
            · subst hxu; exact hni (M.refl x)
            · exact hxA' ⟨hxu, hxA⟩
          · rintro ⟨⟨hxΛ, hnotB⟩, hnot⟩
            have hni : ¬ M.incompat u x := fun hi => hnot ⟨⟨hxΛ, hnotB⟩, hi⟩
            refine ⟨⟨hxΛ, fun ⟨hxu, hxA⟩ => hnotB ⟨hxA, fun h => hni h.2⟩⟩, fun h => hni h.2⟩
        have hrec := M.Z_recursion (Λ \ A') hu_mem_diff
        rw [hset1, hset2] at hrec
        have hZ1_step := hstep Λ₁ Finset.sdiff_subset u hu_mem_Λ₁
        have hZ1_ne : M.Z Λ₁ ≠ 0 := hZ1_step.1
        have hsplit : M.Z (Λ \ A) / M.Z Λ =
            M.Z (Λ \ A') / M.Z Λ - (M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z Λ₁)) * (M.Z Λ₁ / M.Z Λ) := by
          have hsub : M.Z (Λ \ A) = M.Z (Λ \ A') - M.w u * M.Z (Λ₁ \ M.nbhd u Λ₁) := eq_sub_of_add_eq hrec.symm
          rw [hsub, sub_div]; congr 1; field_simp [hZΛ_ne, hZ1_ne]
        rw [hsplit]
        have htri := norm_sub_le (M.Z (Λ \ A') / M.Z Λ)
          ((M.w u * (M.Z (Λ₁ \ M.nbhd u Λ₁) / M.Z Λ₁)) * (M.Z Λ₁ / M.Z Λ))
        rw [norm_mul, norm_mul] at htri
        have h1 := ihA A'.card hA'_lt A' hA'_sub rfl
        have h2 := ihA B.card hB_lt B hB_sub_Λ rfl
        have h3 := mul_le_mul hZ1_step.2 h2 (norm_nonneg _) (hp u).le
        rw [indepPolyWeighted_step M p huA]
        linarith

/-- Nearest-neighbor `9`-block (`L₁ ≤ 1`, self + `8` face-adjacent `±e_μ`) offset list in `ℤ⁴`. -/
def n9Offsets : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, 0, 0),
   (1, 0, 0, 0), (-1, 0, 0, 0),
   (0, 1, 0, 0), (0, -1, 0, 0),
   (0, 0, 1, 0), (0, 0, -1, 0),
   (0, 0, 0, 1), (0, 0, 0, -1)]

/-- `9`-block face-sharing conflict relation (`L₁ ≤ 1`) for small-field polymers on `Site M`. -/
def blockConflict9 (M : ℕ+) (y z : Site M) : Prop :=
  ∃ w ∈ n9Offsets, z = shiftBlockSite M y w

lemma blockConflict9_refl (M : ℕ+) (y : Site M) : blockConflict9 M y y := by
  refine ⟨(0, 0, 0, 0), by simp [n9Offsets], ?_⟩
  funext μ; fin_cases μ <;> simp [shiftBlockSite]

lemma blockConflict9_symm (M : ℕ+) {y z : Site M} (h : blockConflict9 M y z) : blockConflict9 M z y := by
  obtain ⟨w, hw, rfl⟩ := h
  have hneg : (-w.1, -w.2.1, -w.2.2.1, -w.2.2.2) ∈ n9Offsets := by
    have hdec : ∀ u ∈ n9Offsets, (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2) ∈ n9Offsets := by decide
    exact hdec w hw
  refine ⟨(-w.1, -w.2.1, -w.2.2.1, -w.2.2.2), hneg, ?_⟩
  funext μ; fin_cases μ <;> (simp only [shiftBlockSite]; push_cast; ring)

/-- `UniformPolymerGeometry` for nearest-neighbor `9`-block (`L₁ ≤ 1`) small-field polymers. -/
def blockConflict9Geometry : UniformPolymerGeometry where
  Polymer := fun M => Site M
  incompat := blockConflict9
  decIncompat := fun _ => Classical.decRel _
  refl := blockConflict9_refl
  symm := fun M _ _ h => blockConflict9_symm M h
  weight := fun _ _ => 0
  weight_nonneg := fun _ _ => le_rfl
  kpWeight := fun _ _ => 1
  kpWeight_nonneg := fun _ _ => zero_le_one
  coordBound := 9 * Real.exp 1
  coordBound_pos := by positivity
  nbhd_bound := fun M y => by
    classical
    simp only [sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.univ.filter (blockConflict9 M y)) ⊆
        n9Offsets.toFinset.image (fun w => shiftBlockSite M y w) := by
      intro z hz; obtain ⟨w, hw, rfl⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, rfl⟩
    have hcard_nat : (Finset.univ.filter (blockConflict9 M y)).card ≤ 9 := by
      calc (Finset.univ.filter (blockConflict9 M y)).card
          ≤ (n9Offsets.toFinset.image (fun w => shiftBlockSite M y w)).card := Finset.card_le_card hsub
        _ ≤ n9Offsets.toFinset.card := Finset.card_image_le
        _ ≤ n9Offsets.length := List.toFinset_card_le _
        _ = 9 := by decide
    have hcard : ((Finset.univ.filter (blockConflict9 M y)).card : ℝ) ≤ 9 := by exact_mod_cast hcard_nat
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos 1).le

/-- Coupled Two-Species `(N₉ SF, N₃₃ LF)` polymer incompatibility on `Site M × Bool`
(`false = SF` on `N₉`, `true = LF` on `N₃₃`, cross-coupled across all `33` blocks of `N₃₃`!). -/
def twoSpeciesIncompat (M : ℕ+) (u v : Site M × Bool) : Prop :=
  match u.2, v.2 with
  | false, false => blockConflict9 M u.1 v.1
  | _, _ => blockConflict33 M u.1 v.1

lemma twoSpeciesIncompat_refl (M : ℕ+) (u : Site M × Bool) : twoSpeciesIncompat M u u := by
  cases hb : u.2 <;> simp only [twoSpeciesIncompat, hb]
  · exact blockConflict9_refl M u.1
  · exact blockConflict33Geometry.refl M u.1

lemma twoSpeciesIncompat_symm (M : ℕ+) {u v : Site M × Bool} (h : twoSpeciesIncompat M u v) :
    twoSpeciesIncompat M v u := by
  cases hu : u.2 <;> cases hv : v.2 <;> simp only [twoSpeciesIncompat, hu, hv] at h ⊢
  · exact blockConflict9_symm M h
  · exact blockConflict33Geometry.symm M u.1 v.1 h
  · exact blockConflict33Geometry.symm M u.1 v.1 h
  · exact blockConflict33Geometry.symm M u.1 v.1 h

/-- Concrete coupled Two-Species `(N₉ SF, N₃₃ LF)` `PolymerModel (Site M × Bool)` from
`(K_SF, K_LF)`! -/
def twoSpeciesPolymerModel (M : ℕ+)
    (K_SF : UniformPolymerActivity blockConflict9Geometry)
    (K_LF : UniformPolymerActivity blockConflict33Geometry) : PolymerModel (Site M × Bool) where
  w := fun u => if u.2 then K_LF.activity M u.1 else K_SF.activity M u.1
  incompat := twoSpeciesIncompat M
  decIncompat := Classical.decRel _
  refl := twoSpeciesIncompat_refl M
  symm := fun {_ _} h => twoSpeciesIncompat_symm M h
  a := fun _ => 1
  a_nonneg := fun _ => zero_le_one

/-- Species weights `(p_SF = 121 / 1000, p_LF = 1 / 2000)` for Two-Species `(N₉, N₃₃)` FP. -/
def twoSpeciesFPWeight {M : ℕ+} (u : Site M × Bool) : ℝ :=
  if u.2 then 1 / 2000 else 121 / 1000

/-- **Theorem 2B (FIRST-PRINCIPLES TWO-SPECIES `(N₉ SF, N₃₃ LF)` PARTITION NON-VANISHING):**
For EVERY `M : ℕ+`, EVERY `(K_SF, K_LF)` with **`‖K_SF‖ ≤ 425 / 10,000`** (`3.59×` larger than
Lemma #13/14's `1185 / 10⁵`!) and **`‖K_LF‖ ≤ 1 / 100,000`**, and EVERY subvolume `Λ ⊆ univ`:
  **`P.Z Λ ≠ 0`** AND `∀ A ⊆ Λ, ‖P.Z (Λ \ A) / P.Z Λ‖ ≤ indepPolyWeighted P twoSpeciesFPWeight A`! -/
theorem su3_two_species_n9_n33_fp_nonvanishing (M : ℕ+)
    (K_SF : UniformPolymerActivity blockConflict9Geometry)
    (K_LF : UniformPolymerActivity blockConflict33Geometry)
    (hSF : balabanPolymerNorm blockConflict9Geometry K_SF ≤ 425 / 10000)
    (hLF : balabanPolymerNorm blockConflict33Geometry K_LF ≤ 1 / 100000) :
    let P := twoSpeciesPolymerModel M K_SF K_LF
    ∀ Λ ⊆ (Finset.univ : Finset (Site M × Bool)),
      P.Z Λ ≠ 0 ∧ ∀ A ⊆ Λ, ‖P.Z (Λ \ A) / P.Z Λ‖ ≤ indepPolyWeighted P twoSpeciesFPWeight A := by
  classical
  intro P
  have hp_pos (u : Site M × Bool) : 0 < twoSpeciesFPWeight u := by
    unfold twoSpeciesFPWeight; split_ifs <;> norm_num
  have hcard_n9_erase (y : Site M) :
      ((Finset.univ.filter fun z : Site M => blockConflict9 M y z).erase y).card ≤ 8 := by
    let off8 : List (ℤ × ℤ × ℤ × ℤ) := n9Offsets.tail
    have hsub : (Finset.univ.filter fun z : Site M => blockConflict9 M y z).erase y ⊆
        off8.toFinset.image (fun w => shiftBlockSite M y w) := by
      intro z hz
      obtain ⟨hzy, hmem⟩ := Finset.mem_erase.mp hz
      obtain ⟨w, hw, rfl⟩ := (Finset.mem_filter.mp hmem).2
      have hw_ne0 : w ≠ (0, 0, 0, 0) := by
        rintro rfl; apply hzy; funext μ; fin_cases μ <;> simp [shiftBlockSite]
      have hw_tail : w ∈ off8 := by
        dsimp only [off8, n9Offsets] at hw ⊢
        rcases List.mem_cons.mp hw with rfl | hrest
        · exact absurd rfl hw_ne0
        · exact hrest
      exact Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw_tail, rfl⟩
    calc ((Finset.univ.filter fun z : Site M => blockConflict9 M y z).erase y).card
        ≤ (off8.toFinset.image (fun w => shiftBlockSite M y w)).card := Finset.card_le_card hsub
      _ ≤ off8.toFinset.card := Finset.card_image_le
      _ ≤ off8.length := List.toFinset_card_le _
      _ = 8 := by decide
  have hcard_n33 (y : Site M) :
      (Finset.univ.filter fun z : Site M => blockConflict33 M y z).card ≤ 33 := by
    have hsub : (Finset.univ.filter fun z : Site M => blockConflict33 M y z) ⊆
        n33Offsets.toFinset.image (fun w => shiftBlockSite M y w) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, rfl⟩
    calc (Finset.univ.filter fun z : Site M => blockConflict33 M y z).card
        ≤ (n33Offsets.toFinset.image (fun w => shiftBlockSite M y w)).card := Finset.card_le_card hsub
      _ ≤ n33Offsets.toFinset.card := Finset.card_image_le
      _ ≤ n33Offsets.length := List.toFinset_card_le _
      _ = 33 := su3_33_block_9_clique_cover.1
  have hcard_n33_erase (y : Site M) :
      ((Finset.univ.filter fun z : Site M => blockConflict33 M y z).erase y).card ≤ 32 := by
    have hy_in : y ∈ Finset.univ.filter fun z : Site M => blockConflict33 M y z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockConflict33Geometry.refl M y⟩
    have hc := hcard_n33 y
    rw [Finset.card_erase_of_mem hy_in]; omega
  refine fernandez_procacci_weighted_nonvanishing P hp_pos ?_
  intro u _
  -- Split `(P.nbhd u univ).erase u` by species `b = false / true`:
  set S := (P.nbhd u Finset.univ).erase u
  set S_sf := S.filter fun v => v.2 = false
  set S_lf := S.filter fun v => v.2 = true
  have hS_union : S = S_sf ∪ S_lf := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, S_sf, S_lf]
    cases v.2 <;> simp
  have hS_disj : Disjoint S_sf S_lf := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
    rw [a] at b; exact Bool.false_ne_true b
  have hprod_split : indepPolyWeighted P twoSpeciesFPWeight S ≤
      ((1 + 121 / 1000 : ℝ) ^ S_sf.card) * ((1 + 1 / 2000 : ℝ) ^ S_lf.card) := by
    refine (indepPolyWeighted_le_prod_one_add P (fun v => (hp_pos v).le) S).trans_eq ?_
    rw [hS_union, Finset.prod_union hS_disj]
    have h1 : (∏ v ∈ S_sf, (1 + twoSpeciesFPWeight v)) = (1 + 121 / 1000 : ℝ) ^ S_sf.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun v hv => ?_
      simp [twoSpeciesFPWeight, (Finset.mem_filter.mp hv).2]
    have h2 : (∏ v ∈ S_lf, (1 + twoSpeciesFPWeight v)) = (1 + 1 / 2000 : ℝ) ^ S_lf.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun v hv => ?_
      simp [twoSpeciesFPWeight, (Finset.mem_filter.mp hv).2]
    rw [h1, h2]
  rcases u with ⟨y, b⟩
  cases b
  · -- Case `SF` (`b = false`): `S_sf.card ≤ 8`, `S_lf.card ≤ 33`!
    have hsf_c : S_sf.card ≤ 8 := by
      have hsub : S_sf ⊆ ((Finset.univ.filter fun z : Site M => blockConflict9 M y z).erase y).image
          (fun z => (z, false)) := by
        intro v hv
        obtain ⟨hvS, hvf⟩ := Finset.mem_filter.mp hv
        obtain ⟨hne, hnb⟩ := Finset.mem_erase.mp hvS
        have hic : blockConflict9 M y v.1 := by
          have := (Finset.mem_filter.mp hnb).2
          simpa [P, twoSpeciesPolymerModel, twoSpeciesIncompat, hvf] using this
        refine Finset.mem_image.mpr ⟨v.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic⟩⟩,
          Prod.ext rfl hvf.symm⟩
        intro heq; exact hne (Prod.ext heq hvf)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard_n9_erase y))
    have hlf_c : S_lf.card ≤ 33 := by
      have hsub : S_lf ⊆ (Finset.univ.filter fun z : Site M => blockConflict33 M y z).image
          (fun z => (z, true)) := by
        intro v hv
        obtain ⟨hvS, hvt⟩ := Finset.mem_filter.mp hv
        obtain ⟨_, hnb⟩ := Finset.mem_erase.mp hvS
        have hic : blockConflict33 M y v.1 := by
          have := (Finset.mem_filter.mp hnb).2
          simpa [P, twoSpeciesPolymerModel, twoSpeciesIncompat, hvt] using this
        exact Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic⟩, Prod.ext rfl hvt.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard_n33 y))
    have hw_sf : ‖P.w (y, false)‖ ≤ 425 / 10000 := by
      have h := activity_norm_le_balabanPolymerNorm blockConflict9Geometry K_SF M y
      have h0 : blockConflict9Geometry.weight M y = 0 := rfl
      rw [h0, neg_zero, Real.exp_zero, mul_one] at h
      exact h.trans hSF
    have hpow_le : ((1 + 121 / 1000 : ℝ) ^ S_sf.card) * ((1 + 1 / 2000 : ℝ) ^ S_lf.card) ≤
        (1 + 121 / 1000 : ℝ) ^ 8 * (1 + 1 / 2000 : ℝ) ^ 33 :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hsf_c) (pow_le_pow_right₀ (by norm_num) hlf_c)
        (by positivity) (by positivity)
    have hnum : (425 / 10000 : ℝ) * (1 + 121 / 1000) *
        ((1 + 121 / 1000) ^ 8 * (1 + 1 / 2000) ^ 33) ≤ 121 / 1000 := by norm_num
    have h1 := hprod_split.trans hpow_le
    simp only [twoSpeciesFPWeight, Bool.false_eq_true, ↓reduceIte]
    have h2 : ‖P.w (y, false)‖ * (1 + 121 / 1000 : ℝ) ≤ (425 / 10000 : ℝ) * (1 + 121 / 1000) :=
      mul_le_mul_of_nonneg_right hw_sf (by norm_num)
    exact (mul_le_mul h2 h1 (indepPolyWeighted_nonneg P (fun v => (hp_pos v).le) S) (by norm_num)).trans hnum
  · -- Case `LF` (`b = true`): `S_sf.card ≤ 33`, `S_lf.card ≤ 32`!
    have hsf_c : S_sf.card ≤ 33 := by
      have hsub : S_sf ⊆ (Finset.univ.filter fun z : Site M => blockConflict33 M y z).image
          (fun z => (z, false)) := by
        intro v hv
        obtain ⟨hvS, hvf⟩ := Finset.mem_filter.mp hv
        obtain ⟨_, hnb⟩ := Finset.mem_erase.mp hvS
        have hic : blockConflict33 M y v.1 := by
          have := (Finset.mem_filter.mp hnb).2
          simpa [P, twoSpeciesPolymerModel, twoSpeciesIncompat, hvf] using this
        exact Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic⟩, Prod.ext rfl hvf.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard_n33 y))
    have hlf_c : S_lf.card ≤ 32 := by
      have hsub : S_lf ⊆ ((Finset.univ.filter fun z : Site M => blockConflict33 M y z).erase y).image
          (fun z => (z, true)) := by
        intro v hv
        obtain ⟨hvS, hvt⟩ := Finset.mem_filter.mp hv
        obtain ⟨hne, hnb⟩ := Finset.mem_erase.mp hvS
        have hic : blockConflict33 M y v.1 := by
          have := (Finset.mem_filter.mp hnb).2
          simpa [P, twoSpeciesPolymerModel, twoSpeciesIncompat, hvt] using this
        refine Finset.mem_image.mpr ⟨v.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic⟩⟩,
          Prod.ext rfl hvt.symm⟩
        intro heq; exact hne (Prod.ext heq hvt)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard_n33_erase y))
    have hw_lf : ‖P.w (y, true)‖ ≤ 1 / 100000 := by
      have h := activity_norm_le_balabanPolymerNorm blockConflict33Geometry K_LF M y
      have h0 : blockConflict33Geometry.weight M y = 0 := rfl
      rw [h0, neg_zero, Real.exp_zero, mul_one] at h
      exact h.trans hLF
    have hpow_le : ((1 + 121 / 1000 : ℝ) ^ S_sf.card) * ((1 + 1 / 2000 : ℝ) ^ S_lf.card) ≤
        (1 + 121 / 1000 : ℝ) ^ 33 * (1 + 1 / 2000 : ℝ) ^ 32 :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hsf_c) (pow_le_pow_right₀ (by norm_num) hlf_c)
        (by positivity) (by positivity)
    have hnum : (1 / 100000 : ℝ) * (1 + 1 / 2000) *
        ((1 + 121 / 1000) ^ 33 * (1 + 1 / 2000) ^ 32) ≤ 1 / 2000 := by norm_num
    have h1 := hprod_split.trans hpow_le
    simp only [twoSpeciesFPWeight, ↓reduceIte]
    have h2 : ‖P.w (y, true)‖ * (1 + 1 / 2000 : ℝ) ≤ (1 / 100000 : ℝ) * (1 + 1 / 2000) :=
      mul_le_mul_of_nonneg_right hw_lf (by norm_num)
    exact (mul_le_mul h2 h1 (indepPolyWeighted_nonneg P (fun v => (hp_pos v).le) S) (by norm_num)).trans hnum

/-- Exact Two-Species `(N₉ SF, N₃₃ LF)` Balaban contraction structure (`3.18×` larger SF budget!):
- `K_SF` (`blockConflict9Geometry`): `ρ_SF = 425 / 10,000`, `γ_SF = 348 / 1,000`,
  certified budget `(1 - 348/1000)(425/10000) = 2771 / 100,000` (`0.02771`, `3.18×` vs Lemma #14!);
- `K_LF` (`blockConflict33Geometry`, UNRESCALED `120 (1 + ρ_LF)¹⁴`): `ρ_LF = 1 / 100,000`, `γ_LF = 3 / 10`,
  certified budget `7 / 1,000,000`! -/
structure TwoSpeciesBalabanN9N33Op where
  nextBeta : ℝ → ℝ
  nextSF : ℝ → UniformPolymerActivity blockConflict9Geometry → UniformPolymerActivity blockConflict9Geometry
  nextLF : ℝ → UniformPolymerActivity blockConflict33Geometry → UniformPolymerActivity blockConflict33Geometry
  epsSF : ℝ → ℝ
  epsLF : ℝ → ℝ
  epsSF_nonneg : ∀ β, 0 ≤ epsSF β
  epsLF_nonneg : ∀ β, 0 ≤ epsLF β
  sf_contraction : ∀ β K, balabanPolymerNorm blockConflict9Geometry K ≤ 425 / 10000 →
    balabanPolymerNorm blockConflict9Geometry (nextSF β K) ≤
      (348 / 1000 : ℝ) * balabanPolymerNorm blockConflict9Geometry K + epsSF β
  lf_contraction : ∀ β K, balabanPolymerNorm blockConflict33Geometry K ≤ 1 / 100000 →
    balabanPolymerNorm blockConflict33Geometry (nextLF β K) ≤
      (3 / 10 : ℝ) * balabanPolymerNorm blockConflict33Geometry K + epsLF β

def twoSpeciesState (R : TwoSpeciesBalabanN9N33Op) (β₀ : ℝ)
    (K_SF0 : UniformPolymerActivity blockConflict9Geometry)
    (K_LF0 : UniformPolymerActivity blockConflict33Geometry) :
    ℕ → ℝ × UniformPolymerActivity blockConflict9Geometry × UniformPolymerActivity blockConflict33Geometry
  | 0 => (β₀, K_SF0, K_LF0)
  | j + 1 =>
      let st := twoSpeciesState R β₀ K_SF0 K_LF0 j
      (R.nextBeta st.1, R.nextSF st.1 st.2.1, R.nextLF st.1 st.2.2)

/-- **Theorem 2C (Multi-Step Two-Species `(N₉ SF, N₃₃ LF)` Banach Stability & Joint Non-Vanishing):** -/
theorem twoSpecies_multistep_n9_n33_stability (R : TwoSpeciesBalabanN9N33Op) (β₀ : ℝ)
    (K_SF0 : UniformPolymerActivity blockConflict9Geometry)
    (K_LF0 : UniformPolymerActivity blockConflict33Geometry) (k : ℕ)
    (hInitSF : balabanPolymerNorm blockConflict9Geometry K_SF0 ≤ 425 / 10000)
    (hInitLF : balabanPolymerNorm blockConflict33Geometry K_LF0 ≤ 1 / 100000)
    (hSrcSF : ∀ j < k, R.epsSF (twoSpeciesState R β₀ K_SF0 K_LF0 j).1 ≤ 2771 / 100000)
    (hSrcLF : ∀ j < k, R.epsLF (twoSpeciesState R β₀ K_SF0 K_LF0 j).1 ≤ 7 / 1000000) :
    ∀ j ≤ k,
      let st := twoSpeciesState R β₀ K_SF0 K_LF0 j
      balabanPolymerNorm blockConflict9Geometry st.2.1 ≤ 425 / 10000 ∧
      balabanPolymerNorm blockConflict33Geometry st.2.2 ≤ 1 / 100000 ∧
      ∀ M : ℕ+,
        let P := twoSpeciesPolymerModel M st.2.1 st.2.2
        ∀ Λ ⊆ (Finset.univ : Finset (Site M × Bool)),
          P.Z Λ ≠ 0 ∧ ∀ A ⊆ Λ, ‖P.Z (Λ \ A) / P.Z Λ‖ ≤ indepPolyWeighted P twoSpeciesFPWeight A := by
  have hnorm : ∀ j ≤ k,
      balabanPolymerNorm blockConflict9Geometry (twoSpeciesState R β₀ K_SF0 K_LF0 j).2.1 ≤ 425 / 10000 ∧
      balabanPolymerNorm blockConflict33Geometry (twoSpeciesState R β₀ K_SF0 K_LF0 j).2.2 ≤ 1 / 100000 := by
    intro j hj
    induction j with
    | zero => exact ⟨hInitSF, hInitLF⟩
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_le hj
      obtain ⟨hsf, hlf⟩ := ih hm.le
      constructor
      · have hc := R.sf_contraction (twoSpeciesState R β₀ K_SF0 K_LF0 m).1 _ hsf
        have hs := hSrcSF m hm
        dsimp only [twoSpeciesState]; linarith
      · have hc := R.lf_contraction (twoSpeciesState R β₀ K_SF0 K_LF0 m).1 _ hlf
        have hs := hSrcLF m hm
        dsimp only [twoSpeciesState]; linarith
  intro j hj
  obtain ⟨hsf, hlf⟩ := hnorm j hj
  exact ⟨hsf, hlf, fun M => su3_two_species_n9_n33_fp_nonvanishing M _ _ hsf hlf⟩
/-!
## Section 3: Exact `Star₉` Linear-Combination Thomson Gram Matrices, Unified All-`M` Quartic Variance (`≤ 348 / β²`), and Exact `3 × 3` Gram-Determinant Cubic Bounds (`M = 2: ≤ 504/100`, `M ≥ 3: ≤ 459/100`)

Instead of applying Hadamard's inequality to the `Star₉` single-chord energies (`727/100` for `M = 2`,
`655/100` for `M ≥ 3`) and instead of relying on Lemma #12/#13's `98/25` single-plaquette bound (`530/β²`
quartic variance), I exploit exact **linearity of the `Star₉` wrapped divergence identity** across all `17`
chords simultaneously: for any weight vector `w : Fin 17 → ℝ`, the linear combination flow
`∑ c, w c • f_c` produces exact divergence `J_w = ∑ c, w c • e_{y₀, c}`, yielding the exact `17 × 17`
positive-semidefinite Thomson Gram upper bound `H⁻¹|_{y₀} ≼ (6 / (10⁶ β)) G_M` simultaneously for
`M = 1`, `M = 2`, and `M ≥ 3`!

This single unified Gram matrix operator inequality yields two immediate breakthroughs with ZERO new
flow arrays:
1. **All-`M` Thomson-sharpened full-`24` quartic variance:** `P_{pp} ≤ 3001/1000/β`, `∑ P_{pp} ≤ 50/β`,
   `∑ P_{pp}² ≤ 110/β²` for EVERY `M : ℕ+`, slashing `(1/2) Var₈(ΔV₄)` from `530 / β²` to **`348 / β²`**!
2. **Exact `3 × 3` Loewner Gram-determinant cubic cumulant bounds:** applying `covDet3_mono_of_loewner`
   to `G_U` (`M ≥ 3`) and `G_M2` (`M = 2`) across all `42` active `(p, a, b)` triples slashes the cubic
   channel `1.44×`: **`M = 2: ≤ (504 / 100) / β`** (down from `727/100`) and **`M ≥ 3: ≤ (459 / 100) / β`**
   (down from `655/100`), while importing Lemma #14's exact `M = 1` bound `≤ (803 / 100) / β`!
-/

private def fbActive31Raw : Array (Fin 4 × (Fin 2 × Fin 2 × Fin 2 × Fin 2) × (Fin 4 × Fin 4) × Option (Fin 17) × Option (Fin 17)) := #[
  (0, (1, 0, 1, 0), (0, 1), some 7, some 4),
  (0, (1, 0, 0, 1), (0, 1), some 8, some 5),
  (0, (1, 0, 0, 1), (0, 2), some 1, some 0),
  (0, (1, 1, 0, 1), (0, 2), some 3, some 2),
  (0, (1, 0, 1, 1), (0, 1), some 9, some 6),
  (1, (0, 1, 0, 0), (0, 1), some 10, none),
  (1, (0, 1, 1, 0), (0, 1), some 13, some 11),
  (1, (0, 1, 0, 1), (0, 1), some 14, some 12),
  (1, (0, 1, 0, 1), (1, 2), some 2, some 0),
  (1, (1, 1, 0, 1), (1, 2), some 3, some 1),
  (1, (0, 1, 1, 1), (0, 1), some 16, some 15),
  (2, (0, 0, 1, 0), (0, 2), some 11, none),
  (2, (0, 0, 1, 0), (1, 2), some 4, none),
  (2, (1, 0, 1, 0), (1, 2), some 7, none),
  (2, (0, 1, 1, 0), (0, 2), some 13, some 10),
  (2, (0, 0, 1, 1), (0, 2), some 15, some 12),
  (2, (0, 0, 1, 1), (1, 2), some 6, some 5),
  (2, (1, 0, 1, 1), (1, 2), some 9, some 8),
  (2, (0, 1, 1, 1), (0, 2), some 16, some 14),
  (3, (0, 0, 0, 1), (0, 3), some 12, none),
  (3, (0, 0, 0, 1), (1, 3), some 5, none),
  (3, (0, 0, 0, 1), (2, 3), some 0, none),
  (3, (1, 0, 0, 1), (1, 3), some 8, none),
  (3, (1, 0, 0, 1), (2, 3), some 1, none),
  (3, (0, 1, 0, 1), (0, 3), some 14, some 10),
  (3, (0, 1, 0, 1), (2, 3), some 2, none),
  (3, (1, 1, 0, 1), (2, 3), some 3, none),
  (3, (0, 0, 1, 1), (0, 3), some 15, some 11),
  (3, (0, 0, 1, 1), (1, 3), some 6, some 4),
  (3, (1, 0, 1, 1), (1, 3), some 9, some 7),
  (3, (0, 1, 1, 1), (0, 3), some 16, some 13),
]

set_option maxHeartbeats 800000 in
private def star9FbEdgesRaw : Array ((ℤ × ℤ × ℤ × ℤ) × Fin 31 × Option (Fin 9) × Option (Fin 9)) := #[
  ((0, 0, 0, 0), 0, some 0, some 1),
  ((-1, 0, 0, 0), 0, some 2, some 0),
  ((0, 0, 0, 0), 1, some 0, some 1),
  ((-1, 0, 0, 0), 1, some 2, some 0),
  ((0, 0, 0, 0), 2, some 0, some 1),
  ((-1, 0, 0, 0), 2, some 2, some 0),
  ((0, 0, 0, 0), 3, some 0, some 1),
  ((-1, 0, 0, 0), 3, some 2, some 0),
  ((0, 0, 0, 0), 4, some 0, some 1),
  ((-1, 0, 0, 0), 4, some 2, some 0),
  ((0, 0, 0, 0), 5, some 0, none),
  ((0, -1, 0, 0), 5, some 4, none),
  ((0, 0, 0, 0), 6, some 0, some 3),
  ((0, -1, 0, 0), 6, some 4, some 0),
  ((0, 0, 0, 0), 7, some 0, some 3),
  ((0, -1, 0, 0), 7, some 4, some 0),
  ((0, 0, 0, 0), 8, some 0, some 3),
  ((0, -1, 0, 0), 8, some 4, some 0),
  ((0, 0, 0, 0), 9, some 0, some 3),
  ((0, -1, 0, 0), 9, some 4, some 0),
  ((0, 0, 0, 0), 10, some 0, some 3),
  ((0, -1, 0, 0), 10, some 4, some 0),
  ((0, 0, 0, 0), 11, some 0, none),
  ((0, 0, -1, 0), 11, some 6, none),
  ((0, 0, 0, 0), 12, some 0, none),
  ((0, 0, -1, 0), 12, some 6, none),
  ((0, 0, 0, 0), 13, some 0, none),
  ((0, 0, -1, 0), 13, some 6, none),
  ((0, 0, 0, 0), 14, some 0, some 5),
  ((0, 0, -1, 0), 14, some 6, some 0),
  ((0, 0, 0, 0), 15, some 0, some 5),
  ((0, 0, -1, 0), 15, some 6, some 0),
  ((0, 0, 0, 0), 16, some 0, some 5),
  ((0, 0, -1, 0), 16, some 6, some 0),
  ((0, 0, 0, 0), 17, some 0, some 5),
  ((0, 0, -1, 0), 17, some 6, some 0),
  ((0, 0, 0, 0), 18, some 0, some 5),
  ((0, 0, -1, 0), 18, some 6, some 0),
  ((0, 0, 0, 0), 19, some 0, none),
  ((0, 0, 0, -1), 19, some 8, none),
  ((0, 0, 0, 0), 20, some 0, none),
  ((0, 0, 0, -1), 20, some 8, none),
  ((0, 0, 0, 0), 21, some 0, none),
  ((0, 0, 0, -1), 21, some 8, none),
  ((0, 0, 0, 0), 22, some 0, none),
  ((0, 0, 0, -1), 22, some 8, none),
  ((0, 0, 0, 0), 23, some 0, none),
  ((0, 0, 0, -1), 23, some 8, none),
  ((0, 0, 0, 0), 24, some 0, some 7),
  ((0, 0, 0, -1), 24, some 8, some 0),
  ((0, 0, 0, 0), 25, some 0, none),
  ((0, 0, 0, -1), 25, some 8, none),
  ((0, 0, 0, 0), 26, some 0, none),
  ((0, 0, 0, -1), 26, some 8, none),
  ((0, 0, 0, 0), 27, some 0, some 7),
  ((0, 0, 0, -1), 27, some 8, some 0),
  ((0, 0, 0, 0), 28, some 0, some 7),
  ((0, 0, 0, -1), 28, some 8, some 0),
  ((0, 0, 0, 0), 29, some 0, some 7),
  ((0, 0, 0, -1), 29, some 8, some 0),
  ((0, 0, 0, 0), 30, some 0, some 7),
  ((0, 0, 0, -1), 30, some 8, some 0),
  ((1, 0, 0, 0), 5, some 1, none),
  ((1, 0, 0, 0), 11, some 1, none),
  ((1, 0, 0, 0), 12, some 1, none),
  ((1, 0, 0, 0), 13, some 1, none),
  ((1, 0, 0, 0), 19, some 1, none),
  ((1, 0, 0, 0), 20, some 1, none),
  ((1, 0, 0, 0), 21, some 1, none),
  ((1, 0, 0, 0), 22, some 1, none),
  ((1, 0, 0, 0), 23, some 1, none),
  ((1, 0, 0, 0), 25, some 1, none),
  ((1, 0, 0, 0), 26, some 1, none),
  ((-1, 0, 0, 0), 5, some 2, none),
  ((-1, 0, 0, 0), 11, some 2, none),
  ((-1, 0, 0, 0), 12, some 2, none),
  ((-1, 0, 0, 0), 13, some 2, none),
  ((-1, 0, 0, 0), 19, some 2, none),
  ((-1, 0, 0, 0), 20, some 2, none),
  ((-1, 0, 0, 0), 21, some 2, none),
  ((-1, 0, 0, 0), 22, some 2, none),
  ((-1, 0, 0, 0), 23, some 2, none),
  ((-1, 0, 0, 0), 25, some 2, none),
  ((-1, 0, 0, 0), 26, some 2, none),
  ((0, 1, 0, 0), 5, some 3, none),
  ((0, 1, 0, 0), 11, some 3, none),
  ((0, 1, 0, 0), 12, some 3, none),
  ((0, 1, 0, 0), 13, some 3, none),
  ((0, 1, 0, 0), 19, some 3, none),
  ((0, 1, 0, 0), 20, some 3, none),
  ((0, 1, 0, 0), 21, some 3, none),
  ((0, 1, 0, 0), 22, some 3, none),
  ((0, 1, 0, 0), 23, some 3, none),
  ((0, 1, 0, 0), 25, some 3, none),
  ((0, 1, 0, 0), 26, some 3, none),
  ((0, -1, 0, 0), 11, some 4, none),
  ((0, -1, 0, 0), 12, some 4, none),
  ((0, -1, 0, 0), 13, some 4, none),
  ((0, -1, 0, 0), 19, some 4, none),
  ((0, -1, 0, 0), 20, some 4, none),
  ((0, -1, 0, 0), 21, some 4, none),
  ((0, -1, 0, 0), 22, some 4, none),
  ((0, -1, 0, 0), 23, some 4, none),
  ((0, -1, 0, 0), 25, some 4, none),
  ((0, -1, 0, 0), 26, some 4, none),
  ((0, 0, 1, 0), 5, some 5, none),
  ((0, 0, 1, 0), 11, some 5, none),
  ((0, 0, 1, 0), 12, some 5, none),
  ((0, 0, 1, 0), 13, some 5, none),
  ((0, 0, 1, 0), 19, some 5, none),
  ((0, 0, 1, 0), 20, some 5, none),
  ((0, 0, 1, 0), 21, some 5, none),
  ((0, 0, 1, 0), 22, some 5, none),
  ((0, 0, 1, 0), 23, some 5, none),
  ((0, 0, 1, 0), 25, some 5, none),
  ((0, 0, 1, 0), 26, some 5, none),
  ((0, 0, -1, 0), 5, some 6, none),
  ((0, 0, -1, 0), 19, some 6, none),
  ((0, 0, -1, 0), 20, some 6, none),
  ((0, 0, -1, 0), 21, some 6, none),
  ((0, 0, -1, 0), 22, some 6, none),
  ((0, 0, -1, 0), 23, some 6, none),
  ((0, 0, -1, 0), 25, some 6, none),
  ((0, 0, -1, 0), 26, some 6, none),
  ((0, 0, 0, 1), 5, some 7, none),
  ((0, 0, 0, 1), 11, some 7, none),
  ((0, 0, 0, 1), 12, some 7, none),
  ((0, 0, 0, 1), 13, some 7, none),
  ((0, 0, 0, 1), 19, some 7, none),
  ((0, 0, 0, 1), 20, some 7, none),
  ((0, 0, 0, 1), 21, some 7, none),
  ((0, 0, 0, 1), 22, some 7, none),
  ((0, 0, 0, 1), 23, some 7, none),
  ((0, 0, 0, 1), 25, some 7, none),
  ((0, 0, 0, 1), 26, some 7, none),
  ((0, 0, 0, -1), 5, some 8, none),
  ((0, 0, 0, -1), 11, some 8, none),
  ((0, 0, 0, -1), 12, some 8, none),
  ((0, 0, 0, -1), 13, some 8, none),
]

private def chordIntPlaqsArr : Array (List (Fin 24 × ℤ)) := #[
  [(5, -1), (13, -1), (20, -1)],
  [(5, 1), (15, -1), (22, -1)],
  [(7, -1), (13, 1), (21, -1)],
  [(7, 1), (15, 1), (23, -1)],
  [(2, -1), (12, -1), (17, 1)],
  [(1, -1), (13, 1), (16, -1)],
  [(3, -1), (13, -1), (17, -1)],
  [(2, 1), (14, -1), (19, 1)],
  [(1, 1), (15, 1), (18, -1)],
  [(3, 1), (15, -1), (19, -1)],
  [(0, -1), (6, 1), (10, 1)],
  [(2, 1), (4, -1), (9, 1)],
  [(1, 1), (5, 1), (8, -1)],
  [(2, -1), (6, -1), (11, 1)],
  [(1, -1), (7, 1), (10, -1)],
  [(3, 1), (5, -1), (9, -1)],
  [(3, -1), (7, -1), (11, -1)],
]

private def plaqChordsArr : Array (List (Fin 17 × ℤ)) := #[
  [(10, -1)],
  [(5, -1), (8, 1), (12, 1), (14, -1)],
  [(4, -1), (7, 1), (11, 1), (13, -1)],
  [(6, -1), (9, 1), (15, 1), (16, -1)],
  [(11, -1)],
  [(0, -1), (1, 1), (12, 1), (15, -1)],
  [(10, 1), (13, -1)],
  [(2, -1), (3, 1), (14, 1), (16, -1)],
  [(12, -1)],
  [(11, 1), (15, -1)],
  [(10, 1), (14, -1)],
  [(13, 1), (16, -1)],
  [(4, -1)],
  [(0, -1), (2, 1), (5, 1), (6, -1)],
  [(7, -1)],
  [(1, -1), (3, 1), (8, 1), (9, -1)],
  [(5, -1)],
  [(4, 1), (6, -1)],
  [(8, -1)],
  [(7, 1), (9, -1)],
  [(0, -1)],
  [(2, -1)],
  [(1, -1)],
  [(3, -1)],
]

set_option maxHeartbeats 800000 in
private def star9ChordFbArr : Array (Array (List (Fin 139 × ℤ))) := #[
  #[[(5, -1), (17, -1), (42, 1)], [(4, 1), (19, -1), (46, 1)], [(7, -1), (16, 1), (50, 1)], [(6, 1), (18, 1), (52, 1)], [(1, -1), (24, 1), (57, -1)], [(3, -1), (33, -1), (40, 1)], [(9, -1), (32, 1), (56, 1)], [(0, 1), (26, 1), (59, -1)], [(2, 1), (35, -1), (44, 1)], [(8, 1), (34, 1), (58, 1)], [(10, 1), (29, -1), (49, -1)], [(13, -1), (22, 1), (55, -1)], [(15, -1), (31, -1), (38, 1)], [(12, 1), (28, 1), (61, -1)], [(14, 1), (37, -1), (48, 1)], [(21, -1), (30, 1), (54, 1)], [(20, 1), (36, 1), (60, 1)]],
  #[[(4, -1), (68, 1)], [(70, 1)], [(6, -1), (71, 1)], [(72, 1)], [(0, -1), (64, 1)], [(2, -1), (67, 1)], [(8, -1)], [(65, 1)], [(69, 1)], [], [(62, 1)], [(63, 1)], [(66, 1)], [], [], [], []],
  #[[(79, 1)], [(5, 1), (81, 1)], [(82, 1)], [(7, 1), (83, 1)], [(75, 1)], [(78, 1)], [], [(1, 1), (76, 1)], [(3, 1), (80, 1)], [(9, 1)], [(73, 1)], [(74, 1)], [(77, 1)], [], [], [], []],
  #[[(16, -1), (90, 1)], [(18, -1), (92, 1)], [(93, 1)], [(94, 1)], [(86, 1)], [(89, 1)], [], [(87, 1)], [(91, 1)], [], [(84, 1)], [(12, -1), (85, 1)], [(14, -1), (88, 1)], [], [], [(20, -1)], []],
  #[[(100, 1)], [(102, 1)], [(17, 1), (103, 1)], [(19, 1), (104, 1)], [(96, 1)], [(99, 1)], [], [(97, 1)], [(101, 1)], [], [(11, 1)], [(95, 1)], [(98, 1)], [(13, 1)], [(15, 1)], [], [(21, 1)]],
  #[[(111, 1)], [(113, 1)], [(114, 1)], [(115, 1)], [(107, 1)], [(32, -1), (110, 1)], [], [(108, 1)], [(34, -1), (112, 1)], [], [(28, -1), (105, 1)], [(106, 1)], [(30, -1), (109, 1)], [], [(36, -1)], [], []],
  #[[(119, 1)], [(121, 1)], [(122, 1)], [(123, 1)], [(25, 1)], [(118, 1)], [(33, 1)], [(27, 1)], [(120, 1)], [(35, 1)], [(116, 1)], [(23, 1)], [(117, 1)], [(29, 1)], [], [(31, 1)], [(37, 1)]],
  #[[(130, 1)], [(132, 1)], [(133, 1)], [(134, 1)], [(56, -1), (126, 1)], [(129, 1)], [], [(58, -1), (127, 1)], [(131, 1)], [], [(48, -1), (124, 1)], [(54, -1), (125, 1)], [(128, 1)], [(60, -1)], [], [], []],
  #[[(43, 1)], [(47, 1)], [(51, 1)], [(53, 1)], [(137, 1)], [(41, 1)], [(57, 1)], [(138, 1)], [(45, 1)], [(59, 1)], [(135, 1)], [(136, 1)], [(39, 1)], [], [(49, 1)], [(55, 1)], [(61, 1)]],
]

private def fbGroupsM2Arr : Array (List (Fin 139)) := #[
  [0],
  [1],
  [2],
  [3],
  [4],
  [5],
  [6],
  [7],
  [8],
  [9],
  [10],
  [11, 84],
  [12],
  [13],
  [14],
  [15],
  [16],
  [17],
  [18],
  [19],
  [20],
  [21],
  [22],
  [23, 106],
  [24],
  [25, 107],
  [26],
  [27, 108],
  [28],
  [29],
  [30],
  [31],
  [32],
  [33],
  [34],
  [35],
  [36],
  [37],
  [38],
  [39, 128],
  [40],
  [41, 129],
  [42],
  [43, 130],
  [44],
  [45, 131],
  [46],
  [47, 132],
  [48],
  [49],
  [50],
  [51, 133],
  [52],
  [53, 134],
  [54],
  [55],
  [56],
  [57],
  [58],
  [59],
  [60],
  [61],
  [62, 73],
  [63, 74],
  [64, 75],
  [65, 76],
  [66, 77],
  [67, 78],
  [68, 79],
  [69, 80],
  [70, 81],
  [71, 82],
  [72, 83],
  [85, 95],
  [86, 96],
  [87, 97],
  [88, 98],
  [89, 99],
  [90, 100],
  [91, 101],
  [92, 102],
  [93, 103],
  [94, 104],
  [105, 116],
  [109, 117],
  [110, 118],
  [111, 119],
  [112, 120],
  [113, 121],
  [114, 122],
  [115, 123],
  [124, 135],
  [125, 136],
  [126, 137],
  [127, 138],
]

private def star9IntRow0 : Array ℤ := #[-1,1,0,0,14,-114,2,-13,-38,34,-5,4,13,-113,1,-13,-37,34,-4,3,-227,-30,-30,-8,0,0,0,0,1,-2,0,0,-1,2,0,0,1,0,0,0,-1,2,0,0,-10,-2,-1,0,0,3,-1,-2,-10,17,-1,4,10,-19,1,-2,2,-1,11,-9,-2,3,-14,21,-7,-3,-67,-12,0,0,0,0,1,0,0,0,-1,2,0,0,1,-2,0,0,-1,2,0,0,-10,-1,-2,0,-1,-5,2,1,2,-1,16,-5,-3,2,-18,19,-11,19,0,3,13,-20,-2,-2,-9,-67,-2,-12,1,1,0,1,2,-3,0,-1,15,4,1,0,2,-5,1,-1,13,4,2,2,4,-3,-1,-1,-1,0,0,0,-6,-7,0,-2,-4,-12,-2,0,-6,-6,-1,0,-3,-12,1,-2,7,-2,-5,-1,0,0,0,0,15,3,2,2,1,-3,2,-2,14,4,2,0,2,-4,0,0,-3,1,2,1,0,0,0,0,2,3,0,1,2,4,0,0,2,2,0,1,1,4,1,0,-3,0,1,1]
private def star9IntRow1 : Array ℤ := #[1,-1,0,0,-14,114,-2,13,38,-34,5,-4,1,-13,13,-113,-4,3,-37,34,-30,-8,-227,-30,0,-3,1,2,10,-17,1,-4,-10,19,-1,2,11,-9,2,-1,-14,21,-2,3,-67,-12,-7,-3,0,0,0,0,-1,2,0,0,1,-2,0,0,0,0,1,0,0,0,-1,2,-1,0,-10,-2,0,0,0,0,-1,0,0,0,1,-2,0,0,0,0,1,-2,0,0,-1,2,-2,0,-10,-1,1,5,-2,-1,-2,1,-16,5,3,-2,18,-19,0,3,-11,19,-2,-2,13,-20,-2,-12,-9,-67,-1,-1,0,-1,-2,3,0,1,-15,-4,-1,0,1,-1,2,-5,2,2,13,4,-1,-1,4,-3,1,0,0,0,6,7,0,2,4,12,2,0,-1,0,-6,-6,1,-2,-3,-12,-5,-1,7,-2,0,0,0,0,-15,-3,-2,-2,-1,3,-2,2,2,0,14,4,0,0,2,-4,2,1,-3,1,0,0,0,0,-2,-3,0,-1,-2,-4,0,0,0,1,2,2,1,0,1,4,1,1,-3,0]
private def star9IntRow2 : Array ℤ := #[-6,-1,1,1,2,-12,21,-111,-5,4,-34,37,-14,114,-1,15,38,-35,5,-4,-32,-226,-9,-29,0,0,0,0,0,0,2,-2,0,0,-2,2,-1,1,0,0,1,-2,0,0,-3,-8,0,-1,0,-1,-2,3,-2,5,-15,14,2,-2,15,-17,-1,1,-12,9,1,-4,15,-21,-4,-6,-11,-69,0,3,0,-3,12,-7,3,0,-13,21,-3,3,10,-17,1,-5,-10,20,-1,2,-69,-8,-9,-3,0,-1,0,1,0,1,2,-1,0,0,-2,2,-1,1,0,1,1,-2,0,0,-1,-10,0,-3,10,5,3,2,2,1,1,-6,5,1,14,4,-4,3,2,1,-17,-5,0,1,-3,5,1,-3,-4,-2,-2,-1,-1,-3,-5,-5,-3,0,-3,-11,7,7,0,0,5,12,-2,2,-2,6,-2,-3,-3,0,2,0,3,0,23,6,-1,0,6,-6,-16,-3,0,-2,-1,3,-2,2,2,-4,1,2,1,-1,1,0,1,0,3,3,-1,1,-1,4,-3,-2,0,0,0,-5,0,-1,1,-2,-1,1]
private def star9IntRow3 : Array ℤ := #[6,1,-1,-1,-2,12,-21,111,5,-4,34,-37,-1,15,-14,114,5,-4,38,-35,-9,-29,-32,-226,0,1,2,-3,2,-5,15,-14,-2,2,-15,17,-12,9,-1,1,15,-21,1,-4,-11,-69,-4,-6,0,0,0,0,0,0,-2,2,0,0,2,-2,0,0,-1,1,0,0,1,-2,0,-1,-3,-8,0,-3,0,3,-12,7,-3,0,13,-21,3,-3,1,-5,10,-17,-1,2,-10,20,-9,-3,-69,-8,0,1,0,-1,0,-1,-2,1,0,0,2,-2,0,1,-1,1,0,0,1,-2,0,-3,-1,-10,-10,-5,-3,-2,-2,-1,-1,6,-5,-1,-14,-4,2,1,-4,3,0,1,-17,-5,1,-3,-3,5,4,2,2,1,1,3,5,5,3,0,3,11,0,0,7,7,-2,2,5,12,-2,-3,-2,6,3,0,-2,0,-3,0,-23,-6,1,0,-6,6,0,-2,-16,-3,-2,2,-1,3,1,2,2,-4,-1,1,-1,0,-1,0,-3,-3,1,-1,1,-4,0,0,-3,-2,0,-1,0,-5,-1,1,1,-2]
private def star9IntRow4 : Array ℤ := #[12,0,-114,-15,-35,-4,32,5,-2,17,-3,-18,-225,-31,-32,-9,-12,155,-3,18,13,-13,2,-1,2,0,-2,-2,-2,0,3,1,0,-2,1,1,-10,-2,-1,-2,-1,0,-2,0,0,0,2,-1,-10,-2,18,4,10,2,-18,-4,0,2,-2,0,-9,-4,-66,-19,-1,0,-11,9,1,0,10,-11,3,0,-3,-3,14,4,4,2,4,2,2,1,3,0,-2,-2,0,3,-2,-1,-6,-1,1,0,-5,-1,-6,-3,-3,-3,-11,-2,-3,0,1,2,4,1,-3,-3,1,2,-3,0,1,6,0,-2,15,2,4,1,2,1,-3,-2,-6,0,4,1,-5,5,1,3,-22,-6,-2,-2,-3,4,-2,1,2,1,2,1,1,-1,4,1,0,0,0,0,-3,-3,1,-1,-2,-4,0,0,3,-2,0,0,6,2,1,-2,-5,-3,8,4,-1,1,2,-2,-22,-3,-4,-3,-1,5,-1,1,3,-3,0,1,9,1,2,-16,-8,-6,14,6,-3,-18,4,16,-35,-38,-6,-12,-19,-68,-6,-14,22,-22,3,-3]
private def star9IntRow5 : Array ℤ := #[14,-114,0,-13,-2,1,-6,-3,-41,-4,35,4,-12,118,-3,15,-237,-31,-32,-8,-35,36,-5,4,2,-3,0,-1,0,-1,1,0,-2,0,3,1,-2,1,0,-1,-9,-4,-3,0,-1,2,0,-1,-11,19,-2,5,0,3,-2,-1,11,2,-20,-4,-1,-1,-11,10,-11,-4,-69,-19,0,-1,-15,16,3,-4,0,-2,4,0,1,1,14,4,5,1,-1,4,-1,0,5,-2,-2,-2,11,1,0,1,-6,-7,-1,-1,-1,0,2,1,-3,-1,-14,-1,0,2,-2,2,4,-1,-2,-3,0,-12,-2,1,4,0,1,0,0,1,0,-1,-1,-1,4,1,-2,3,0,1,-14,-3,-4,-1,-2,2,0,0,8,1,1,-15,-10,-4,12,5,0,-21,4,19,-36,-42,-7,-11,-22,-71,-5,-15,23,-24,4,-3,14,4,2,1,-1,0,-2,0,2,1,-4,-1,-14,-5,-2,-1,-5,4,2,2,3,-3,1,0,3,2,1,0,0,-1,1,0,0,-1,5,2,-3,-1,0,-1,-1,-5,0,-1,1,0,0,0]
private def star9IntRow6 : Array ℤ := #[9,-12,-12,-119,-17,-1,18,4,-6,-32,4,38,-70,-139,-13,-20,-44,-208,-11,-26,47,-47,7,-6,2,0,0,-4,-2,0,3,1,1,-4,1,3,-8,-6,-1,-2,-6,-11,-1,-2,3,-3,2,-1,-13,1,0,25,11,3,-20,-5,2,22,-6,-20,-7,-11,-50,-41,-6,-14,-28,-80,5,-3,30,-32,3,0,-1,-5,15,7,4,2,8,19,2,3,4,-2,-2,-2,-1,7,-1,-3,-18,-2,1,0,-6,-2,-4,-5,-3,-3,-10,-5,-3,-2,-2,-12,5,-1,-3,-3,1,6,-3,-2,2,18,0,-1,18,-8,5,-1,1,2,1,-5,-20,-3,25,6,-13,22,-1,6,-82,-21,-14,-7,-11,13,-3,1,3,1,2,-3,-1,-1,4,3,0,-4,2,4,-8,-6,-1,-4,-3,-14,-2,-4,3,-4,2,-1,14,4,-8,0,-18,-4,27,5,0,4,1,-5,-82,-22,-14,-6,-13,22,-1,6,13,-13,1,-1,4,2,2,0,-2,-2,6,2,0,-6,2,8,-12,-14,-1,-3,-9,-22,0,-4,9,-8,0,-1]
private def star9IntRow7 : Array ℤ := #[-12,0,114,15,35,4,-32,-5,2,-17,3,18,-32,-9,-225,-31,-3,18,-12,155,2,-1,13,-13,10,2,-18,-4,-10,-2,18,4,0,-2,2,0,-66,-19,-9,-4,-11,9,-1,0,10,-11,1,0,-2,0,2,2,2,0,-3,-1,0,2,-1,-1,-1,-2,-10,-2,-2,0,-1,0,2,-1,0,0,-3,0,3,3,-14,-4,-4,-2,-4,-2,-2,-1,-2,-2,3,0,-2,-1,0,3,1,0,-6,-1,5,1,6,3,3,3,11,2,3,0,-1,-2,-3,-3,4,1,-3,0,1,2,0,-2,1,6,-15,-2,-4,-1,-2,-1,3,2,6,0,-4,-1,1,3,-5,5,-2,-2,-22,-6,-2,1,-3,4,-2,-1,-2,-1,-1,1,-4,-1,0,0,0,0,1,-1,-3,-3,0,0,-2,-4,0,0,3,-2,-6,-2,-1,2,5,3,-8,-4,1,-1,-2,2,-4,-3,-22,-3,-1,1,-1,5,0,1,3,-3,-9,-1,-2,16,8,6,-14,-6,3,18,-4,-16,-6,-12,-35,-38,-6,-14,-19,-68,3,-3,22,-22]
private def star9IntRow8 : Array ℤ := #[-14,114,0,13,2,-1,6,3,41,4,-35,-4,-3,15,-12,118,-32,-8,-237,-31,-5,4,-35,36,11,-19,2,-5,0,-3,2,1,-11,-2,20,4,-11,10,-1,-1,-69,-19,-11,-4,-15,16,0,-1,-2,3,0,1,0,1,-1,0,2,0,-3,-1,0,-1,-2,1,-3,0,-9,-4,0,-1,-1,2,-3,4,0,2,-4,0,-1,-1,-14,-4,-5,-1,-1,0,-1,4,-2,-2,5,-2,0,1,11,1,6,7,1,1,1,0,-2,-1,3,1,14,1,-2,2,0,2,-2,-3,4,-1,-2,1,0,-12,-4,0,-1,0,0,-1,0,1,1,1,-4,-1,0,1,-2,3,-4,-1,-14,-3,0,0,-2,2,-8,-1,-1,15,10,4,-12,-5,0,21,-4,-19,-7,-11,-36,-42,-5,-15,-22,-71,4,-3,23,-24,-14,-4,-2,-1,1,0,2,0,-2,-1,4,1,-2,-1,-14,-5,2,2,-5,4,1,0,3,-3,-3,-2,-1,0,0,1,-1,0,0,1,-5,-2,0,-1,-3,-1,0,-1,-1,-5,0,0,1,0]
private def star9IntRow9 : Array ℤ := #[-9,12,12,119,17,1,-18,-4,6,32,-4,-38,-13,-20,-70,-139,-11,-26,-44,-208,7,-6,47,-47,13,-1,0,-25,-11,-3,20,5,-2,-22,6,20,-50,-41,-7,-11,-28,-80,-6,-14,30,-32,5,-3,-2,0,0,4,2,0,-3,-1,-1,4,-1,-3,-1,-2,-8,-6,-1,-2,-6,-11,2,-1,3,-3,-3,0,1,5,-15,-7,-4,-2,-8,-19,-2,-3,-2,-2,4,-2,-1,-3,-1,7,1,0,-18,-2,6,2,4,5,3,3,10,5,3,2,2,12,-3,-3,5,-1,-3,-2,1,6,0,-1,2,18,-18,8,-5,1,-1,-2,-1,5,20,3,-25,-6,-1,6,-13,22,-14,-7,-82,-21,-3,1,-11,13,-3,-1,-2,3,1,1,-4,-3,0,4,-2,-4,-1,-4,-8,-6,-2,-4,-3,-14,2,-1,3,-4,-14,-4,8,0,18,4,-27,-5,0,-4,-1,5,-14,-6,-82,-22,-1,6,-13,22,1,-1,13,-13,-4,-2,-2,0,2,2,-6,-2,0,6,-2,-8,-1,-3,-12,-14,0,-4,-9,-22,0,-1,9,-8]
private def star9IntRow10 : Array ℤ := #[-222,-30,-30,-11,-13,0,155,23,-15,2,151,28,12,0,-12,0,13,-1,-13,1,2,-7,-2,7,1,-1,-1,0,-1,1,1,0,1,-1,1,0,-4,-3,-1,1,-6,-1,1,-1,1,0,0,1,1,-1,-1,0,-1,1,1,0,1,-1,1,0,1,-1,4,3,-1,1,6,1,0,-1,-1,0,-6,5,4,3,-23,-3,-6,-1,-22,-6,-6,-2,-3,-1,3,1,-3,-2,3,2,-2,0,2,0,-4,-3,-3,-1,-2,0,-4,-1,-1,-1,-4,-1,2,0,-2,0,1,1,-1,-1,0,0,0,0,-22,-7,-6,-2,-4,0,5,3,-6,-2,-4,-1,4,0,-4,0,5,2,-5,-2,0,-2,0,2,-33,-12,-38,-11,-19,-6,-63,-15,-9,0,-3,25,19,5,-19,-5,9,0,-9,0,0,10,0,-10,-23,-6,-8,-3,-6,-4,-3,0,-6,1,6,3,6,3,-6,-3,5,0,-5,0,1,2,-1,-2,-35,-38,-12,-12,-10,0,-6,22,-19,-8,-64,-18,9,3,-9,-3,21,6,-21,-6,-2,-10,2,10]
private def star9IntRow11 : Array ℤ := #[-13,2,119,16,-233,-33,-31,-9,-19,156,3,20,-35,-2,35,2,0,17,0,-17,12,3,-12,-3,-2,0,3,1,2,0,-3,-1,0,1,-1,0,11,4,2,0,2,1,0,1,-6,1,1,-1,-2,0,3,1,2,0,-3,-1,0,1,-1,0,-2,0,-11,-4,0,-1,-2,-1,-1,1,6,-1,-3,0,3,3,-14,-5,-4,-2,-6,-1,-2,-1,-2,-2,2,2,-2,-1,2,1,3,0,-3,0,-33,-8,-39,-8,-20,-7,-68,-19,-7,-1,2,25,21,5,-21,-5,6,3,-6,-3,1,12,-1,-12,-15,-2,-4,0,-5,6,2,2,-24,-6,-3,-2,2,0,-2,0,-6,0,6,0,-2,-2,2,2,-3,-1,-2,0,-4,-2,-4,-3,-1,-6,-2,0,1,-2,-1,2,-1,0,1,0,2,0,-2,0,-6,-2,0,-2,-24,-7,-7,-2,-5,5,0,4,-5,0,5,0,2,2,-2,-2,3,1,-3,-1,-10,-1,-2,18,-36,-39,-12,-13,-19,-70,-8,-14,-8,-8,8,8,-5,-18,5,18,24,2,-24,-2]
private def star9IntRow12 : Array ℤ := #[-14,119,2,16,-17,118,3,15,-248,-31,-32,-8,-2,1,2,-1,-40,-4,40,4,-36,-4,36,4,-2,3,0,1,-1,3,-1,0,3,-2,-3,-1,1,1,0,1,13,1,2,0,11,3,1,1,-2,3,0,1,-1,3,-1,0,3,-2,-3,-1,0,-1,-1,-1,-2,0,-13,-1,-1,-1,-11,-3,-3,3,0,3,-6,1,-2,-1,-13,-7,-4,-2,-1,-1,1,1,-2,-2,2,2,-2,0,2,0,-34,-41,-9,-9,-9,0,4,24,-20,-9,-72,-18,6,6,-6,-6,24,3,-24,-3,-4,-18,4,18,-6,0,-2,0,-3,4,0,2,-15,-4,-7,-2,1,0,-1,0,-3,0,3,0,-2,-1,2,1,-10,-2,-1,18,-38,-40,-10,-12,-20,-75,-10,-16,-10,-7,10,7,-3,-21,3,21,23,3,-23,-3,-15,-4,-2,0,-16,-4,-1,-2,-4,4,2,2,-1,-1,1,1,1,1,-1,-1,3,1,-3,-1,-3,-2,-1,0,-3,-3,-2,0,-2,-5,-4,-3,0,0,0,0,1,-1,-1,1,1,0,-1,0]
private def star9IntRow13 : Array ℤ := #[-67,-13,-136,-22,-44,-11,-201,-34,-10,18,26,164,44,5,-44,-5,7,-16,-7,16,2,15,-2,-15,3,0,-3,-3,-2,-2,5,1,-1,-1,1,2,-15,-3,-2,-2,-3,-4,-1,-1,1,-5,0,0,3,0,-3,-3,-2,-2,5,1,-1,-1,1,2,2,2,15,3,1,1,3,4,0,0,-1,5,-14,-1,21,8,-81,-24,-21,-8,-22,4,-7,0,-13,-3,13,3,-1,-5,1,5,14,3,-14,-3,-8,-3,-8,-3,-4,-3,-14,-4,-3,0,-2,1,5,1,-5,-1,2,2,-2,-2,2,1,-2,-1,-81,-23,-21,-9,-13,-4,20,10,-19,-5,5,-1,13,4,-13,-4,18,5,-18,-5,0,-3,0,3,-12,-4,-12,-4,-7,-4,-21,-7,-4,-2,-3,1,7,1,-7,-1,2,2,-2,-2,2,3,-2,-3,-23,-7,-13,-4,-13,-5,-29,-6,-6,1,1,10,13,5,-13,-5,7,-1,-7,1,-1,6,1,-6,-35,-18,-20,-24,-19,-13,-44,-37,-15,-18,-26,-64,20,7,-20,-7,12,20,-12,-20,3,22,-3,-22]
private def star9IntRow14 : Array ℤ := #[-72,-137,-14,-21,-11,14,31,128,-45,-10,-207,-34,8,0,-8,0,49,6,-49,-6,-4,-39,4,39,3,-3,0,-3,-1,-1,-1,4,-2,-2,7,-1,-4,0,-1,-1,-14,-4,-2,-2,2,12,0,2,3,-3,0,-3,-1,-1,-1,4,-2,-2,7,-1,1,1,4,0,2,2,14,4,0,-2,-2,-12,-14,22,-1,7,-23,8,-7,1,-83,-27,-21,-8,-1,-4,1,4,-13,-3,13,3,-14,-3,14,3,-8,-8,-3,-3,-3,0,-3,3,-4,-3,-13,-6,2,2,-2,-2,5,1,-5,-1,-2,-2,2,2,-19,-10,-6,-3,-5,1,1,8,-10,-4,-18,-5,4,1,-4,-1,8,2,-8,-2,-1,-3,1,3,-34,-17,-19,-23,-18,-15,-44,-41,-16,-17,-24,-69,20,8,-20,-8,12,21,-12,-21,4,25,-4,-25,-80,-21,-22,-7,-15,-6,16,2,-14,-1,23,5,13,5,-13,-5,14,2,-14,-2,1,2,-1,-2,-13,-13,-5,-6,-5,-3,-5,4,-9,-5,-21,-10,4,3,-4,-3,9,3,-9,-3,0,0,0,0]
private def star9IntRow15 : Array ℤ := #[-11,15,16,124,-77,-138,-15,-23,-49,-206,-11,-32,-17,-3,17,3,-7,-33,7,33,46,6,-46,-6,-2,0,1,3,4,-4,-3,-1,-3,7,-1,-2,11,5,2,0,4,16,-1,3,-15,-1,-2,-1,-2,0,1,3,4,-4,-3,-1,-3,7,-1,-2,-2,0,-11,-5,1,-3,-4,-16,2,1,15,1,-4,1,1,6,-14,-7,-4,-3,-8,-16,-4,-3,-3,-1,3,1,-1,-5,1,5,4,1,-4,-1,-33,-16,-20,-27,-18,-11,-47,-37,-13,-16,-19,-70,21,5,-21,-5,10,22,-10,-22,3,29,-3,-29,-17,9,-5,0,-13,21,-3,8,-85,-21,-21,-8,0,5,0,-5,-18,-5,18,5,-13,-1,13,1,-4,-1,-2,1,-9,-9,-5,-4,-5,-16,-3,-5,-1,1,1,-1,2,-4,-2,4,3,3,-3,-3,-16,-5,9,1,-84,-21,-22,-8,-13,22,-3,7,-19,-4,19,4,1,3,-1,-3,12,2,-12,-2,-5,-2,-2,2,-13,-13,-5,-5,-7,-24,-5,-7,-3,-2,3,2,0,-8,0,8,7,2,-7,-2]
private def star9IntRow16 : Array ℤ := #[-39,-27,-29,-135,-25,-28,-65,-143,-22,-33,-34,-218,25,9,-25,-9,14,39,-14,-39,5,52,-5,-52,3,-1,0,-5,-2,-1,7,-2,0,-4,-1,7,-15,-7,-2,-1,-7,-19,-1,-4,0,-18,0,-1,3,-1,0,-5,-2,-1,7,-2,0,-4,-1,7,2,1,15,7,1,4,7,19,0,1,0,18,-17,2,2,30,-64,-46,-19,-13,-38,-90,-15,-17,-13,-6,13,6,-5,-24,5,24,35,3,-35,-3,-9,-5,-6,-5,-4,-3,-11,-7,-4,-2,-7,-13,5,1,-5,-1,3,4,-3,-4,1,4,-1,-4,-65,-45,-20,-11,-16,1,-2,33,-34,-12,-89,-22,15,1,-15,-1,37,10,-37,-10,0,-16,0,16,-12,-5,-8,-5,-7,-6,-17,-12,-6,-6,-7,-14,7,1,-7,-1,2,6,-2,-6,3,6,-3,-6,-57,-19,-44,-11,-33,-14,-93,-23,-17,3,-4,34,37,9,-37,-9,14,2,-14,-2,3,16,-3,-16,-16,-9,-8,-6,-8,-6,-18,-13,-7,-8,-14,-26,9,3,-9,-3,5,10,-5,-10,2,8,-2,-8]
private def star9IntFlowArr : Array (Array ℤ) := #[star9IntRow0, star9IntRow1, star9IntRow2, star9IntRow3, star9IntRow4, star9IntRow5, star9IntRow6, star9IntRow7, star9IntRow8, star9IntRow9, star9IntRow10, star9IntRow11, star9IntRow12, star9IntRow13, star9IntRow14, star9IntRow15, star9IntRow16]

private def star9FbRow0 : Array ℤ := #[0,2,2,-22,21,-160,5,-19,-2,14,1,1,0,-1,3,-18,21,-159,5,-20,-2,15,-14,6,-13,6,-1,1,-1,0,-32,-19,-33,-18,-4,-2,-3,-2,38,-1,37,-1,227,2,4,0,30,-1,4,-1,30,-1,8,-1,-33,7,-32,6,-4,1,-4,1,0,-1,-1,0,1,1,9,0,1,3,0,0,10,-2,-11,-10,2,9,14,67,2,12,0,-1,-1,0,2,1,9,0,3,1,0,-2,11,0,3,-11,9,0,2,68,10,-1,-2,-2,-1,-15,-14,-4,-2,1,1,1,1,3,3,-6,1,2,2,1,0,-15,-14,-2,-2,-2,4,0,-1,-1,-1,0,-2,-2,0]
private def star9FbRow1 : Array ℤ := #[-2,0,22,-2,160,-21,19,-5,-14,2,-1,-1,0,1,-3,18,5,-20,21,-159,2,-15,14,-6,-1,1,-13,6,1,0,32,19,-4,-2,-33,-18,3,2,-38,1,4,0,30,-1,37,-1,227,2,-4,1,8,-1,30,-1,33,-7,-4,1,-32,6,4,-1,0,-10,-11,-2,10,14,67,2,9,12,2,0,1,0,-1,-1,0,1,1,9,0,3,0,1,0,-1,-2,0,3,1,9,0,1,2,0,11,-3,0,2,-11,9,10,68,1,2,-1,-2,15,-2,1,-14,-4,1,1,-1,-3,1,2,3,-6,1,2,0,15,-2,-14,2,0,-1,-2,4,-1,-1,0,2,0,-2]
private def star9FbRow2 : Array ℤ := #[0,-1,-2,22,5,-19,20,-160,1,-15,6,0,-3,0,24,-2,161,-21,18,-5,-17,2,-2,1,14,-7,1,0,-5,4,-3,-2,32,18,5,3,-25,-17,4,0,-37,1,30,-1,-4,1,8,-1,35,-5,228,3,29,-2,-4,1,33,-7,4,-1,-31,7,0,0,1,0,0,-2,3,0,0,9,1,0,2,1,12,-2,-1,2,-15,12,7,68,0,-12,-10,-1,15,10,68,1,11,9,2,0,1,0,0,-1,1,0,0,9,2,-10,-2,4,-2,-4,17,1,-1,1,-4,2,4,2,-4,2,0,1,-6,2,3,-3,16,0,-1,2,-1,0,-1,5,-2,-1,-1,3,0]
private def star9FbRow3 : Array ℤ := #[1,0,-22,2,19,-5,160,-20,15,-1,-6,0,3,0,-24,2,18,-5,161,-21,17,-2,2,-1,1,0,14,-7,5,-4,3,2,5,3,32,18,25,17,-4,0,-4,1,8,-1,-37,1,30,-1,-35,5,29,-2,228,3,4,-1,4,-1,33,-7,31,-7,0,-2,12,1,2,-15,12,-1,2,68,7,0,0,0,1,0,0,0,-2,3,1,9,0,12,-1,-10,-15,1,11,10,68,2,9,0,0,1,0,0,0,-1,1,2,9,10,2,-2,4,4,-1,1,17,1,2,-4,-4,-2,0,1,-4,2,2,-6,-3,3,0,16,1,0,-1,2,-1,-2,5,1,1,0,3]
private def star9FbRow4 : Array ℤ := #[22,-159,1,-1,0,1,-1,-1,4,-14,-12,5,-29,-19,-4,2,8,8,3,2,-9,-3,35,-1,225,3,32,-1,-29,6,13,-2,47,-6,10,-2,-8,2,2,2,12,20,-13,-22,3,5,-1,-3,-2,-1,14,22,1,3,12,-8,48,-122,10,-10,-11,6,-2,2,10,1,0,2,-2,0,0,2,0,10,-10,9,66,0,1,-1,11,-12,0,13,-3,-14,-3,2,-4,0,6,0,-2,1,0,3,-4,3,1,-1,-1,1,0,-5,1,-15,-2,5,-1,4,22,3,3,0,-3,0,-2,0,2,-1,0,0,2,0,-6,5,22,4,0,4,-3,0,0,4,0,-9,8,35,6]
private def star9FbRow5 : Array ℤ := #[0,-1,23,-167,2,-22,-2,22,4,-14,-14,6,-4,2,-33,-22,-26,-25,-2,-3,-6,-1,2,10,12,36,3,7,-4,-6,4,-10,30,-128,8,-11,-5,9,40,-1,236,2,37,-1,33,-1,4,0,-34,7,-37,1,-4,1,5,-2,30,-6,8,-2,-1,2,-2,0,2,0,2,10,1,1,0,-1,0,11,0,1,11,-11,9,2,69,14,-1,-15,-3,-4,1,1,-15,-3,-11,2,-2,-2,0,1,0,2,4,-5,2,3,0,12,1,-4,0,2,0,2,13,2,3,0,-2,0,-8,3,21,-23,5,-3,23,3,-14,1,14,2,-2,4,-2,-1,0,2,1,-3,0,3,0]
private def star9FbRow6 : Array ℤ := #[5,-20,5,-16,-1,16,0,-17,21,-146,-9,6,-12,-2,-8,1,31,30,6,6,-31,-22,17,1,70,8,13,1,-10,2,32,-2,194,-23,26,-5,-22,4,6,0,44,7,-47,-7,11,1,-5,-1,0,2,48,8,4,0,32,-8,194,-36,26,-7,-24,10,-2,2,8,1,1,5,-4,1,0,4,0,13,-11,7,50,-2,6,-3,28,-30,3,31,-3,-15,-4,2,-7,1,18,1,-2,2,0,3,-5,3,2,0,-2,2,0,-16,1,-18,-1,13,1,18,82,13,14,1,-14,0,-3,0,4,-4,1,-1,5,0,-14,18,82,14,0,13,-13,1,-1,14,0,-4,2,12,1]
private def star9FbRow7 : Array ℤ := #[159,-22,1,-1,-1,0,1,1,14,-4,12,-5,29,19,4,-2,3,2,8,8,9,3,-35,1,32,-1,225,3,29,-6,-13,2,10,-2,47,-6,8,-2,-2,-2,3,5,-1,-3,12,20,-13,-22,2,1,1,3,14,22,-12,8,10,-10,48,-122,11,-6,-10,10,66,9,0,11,-12,1,-1,13,0,2,-2,1,10,0,0,0,2,-2,0,2,3,14,2,-3,4,0,-2,0,6,0,1,-3,3,-4,-1,1,0,-1,-1,1,-5,15,2,-1,5,-4,3,0,22,3,0,-3,2,0,0,0,2,-1,0,2,6,-5,4,22,0,0,0,4,-3,0,4,9,-8,6,35]
private def star9FbRow8 : Array ℤ := #[1,0,167,-23,22,-2,-22,2,14,-4,14,-6,4,-2,33,22,-2,-3,-26,-25,6,1,-2,-10,3,7,12,36,4,6,-4,10,8,-11,30,-128,5,-9,-40,1,33,-1,4,0,236,2,37,-1,34,-7,-4,1,-37,1,-5,2,8,-2,30,-6,1,-2,-11,0,11,1,11,69,14,9,2,-15,-1,2,0,0,2,-2,1,0,10,1,0,-1,3,4,1,1,15,2,-2,-3,-11,0,-2,-1,2,0,-4,3,0,-5,2,1,12,4,0,0,2,-2,3,0,13,2,0,-2,8,-3,5,-3,21,-23,3,23,14,-1,2,14,2,-1,0,4,-2,1,2,3,0,0,3]
private def star9FbRow9 : Array ℤ := #[20,-5,16,-5,-16,1,17,0,146,-21,9,-6,12,2,8,-1,6,6,31,30,31,22,-17,-1,13,1,70,8,10,-2,-32,2,26,-5,194,-23,22,-4,-6,0,11,1,-5,-1,44,7,-47,-7,0,-2,4,0,48,8,-32,8,26,-7,194,-36,24,-10,-13,11,50,7,2,28,-30,6,-3,31,3,2,-2,1,8,-1,1,0,5,-4,0,4,3,15,2,-4,7,1,-2,1,18,0,2,-3,3,-5,-2,2,0,0,-2,1,-16,18,1,1,13,-18,14,1,82,13,0,-14,3,0,1,-1,4,-4,0,5,14,-18,14,82,0,1,-1,13,-13,0,14,4,-2,1,12]
private def star9FbRow10 : Array ℤ := #[8,8,9,9,0,0,-4,-4,4,4,222,4,44,-6,48,-6,6,-1,-6,1,12,-3,13,19,-12,-19,12,19,45,-126,5,5,-4,-6,4,6,14,-1,14,19,-14,-20,1,1,14,20,-1,-1,49,-124,6,9,-6,-9,5,4,-4,-3,4,3,14,-8,-1,1,4,1,1,5,-1,1,0,-1,0,-1,1,-1,-4,1,-1,0,-5,1,0,1,6,23,3,-3,24,3,0,-3,0,0,0,2,-2,2,2,-2,0,2,0,0,0,22,4,-4,4,6,-6,0,6,0,1,-1,33,9,-8,-1,8,1,-10,10,23,6,-6,6,4,-4,0,4,0,-1,1,35,10,-9,9]
private def star9FbRow11 : Array ℤ := #[-24,-24,0,0,8,8,3,3,-6,-6,13,33,30,-132,6,13,1,1,-1,-1,9,-2,233,4,35,-1,-35,1,29,-6,52,-8,13,-2,-13,2,7,-3,17,21,2,2,-14,-23,-2,-2,14,23,5,4,-2,-3,2,3,53,-127,12,-8,-12,8,11,-9,2,-2,-11,-2,0,-2,6,0,1,-1,0,2,-2,2,11,0,0,-1,2,-6,0,1,3,14,2,-2,5,0,-3,0,3,0,0,20,-21,21,8,-7,-1,7,1,-13,13,15,5,-2,2,24,5,4,-5,-4,0,0,3,2,0,-2,0,2,-1,1,6,24,5,-5,4,0,-4,0,4,-1,1,10,36,8,-8]
private def star9FbRow12 : Array ℤ := #[-1,-1,-28,-28,-26,-26,-3,-3,-3,-3,14,34,5,13,31,-137,3,-19,-3,19,9,-3,17,38,2,10,-2,-10,5,5,34,-133,5,-10,-5,10,9,-10,245,3,40,-1,38,-2,-40,1,-38,2,31,-6,4,0,-4,0,34,-8,5,-1,-5,1,5,-3,2,1,-1,0,-3,-13,-11,-2,-1,-1,0,2,1,0,1,-3,2,1,13,11,0,1,3,6,1,-1,14,2,1,-2,-1,0,0,9,-6,6,21,-23,2,23,-2,19,-19,6,3,-1,1,15,2,2,-2,-2,1,-1,10,22,2,-24,-2,24,-2,2,15,16,1,-1,4,-2,-2,2,2,0,0,3,3,0,0]
private def star9FbRow13 : Array ℤ := #[29,29,4,4,3,3,8,8,10,10,67,8,187,-23,19,-1,-1,-1,1,1,28,-6,44,7,-44,-7,44,7,187,-34,9,-2,-9,-1,9,1,28,-10,11,16,-8,-13,-2,-3,8,13,2,3,18,-7,-15,-22,15,22,14,-7,-14,3,14,-3,52,-125,-3,2,15,2,1,4,-1,1,0,7,1,-3,2,-2,-15,1,-1,0,-4,1,-1,-7,14,81,13,-13,22,1,-14,-1,14,-2,2,4,-5,5,3,-2,0,2,0,-3,3,81,13,-13,13,17,-18,0,18,0,3,-3,12,4,-3,-1,3,1,-5,5,23,13,-13,13,6,-5,-1,5,1,-5,5,35,19,-20,20]
private def star9FbRow14 : Array ℤ := #[4,4,33,33,-3,-3,-27,-27,7,7,72,8,18,0,196,-24,24,-3,-24,3,26,-6,11,18,-8,-20,8,20,21,6,12,-9,-6,6,6,-6,36,-133,45,7,-49,-7,4,0,49,7,-4,0,199,-38,38,1,-38,-1,7,-2,-2,0,2,0,11,-12,-3,1,4,1,2,16,-2,2,0,-11,-1,-3,1,-1,-4,2,-2,0,-16,2,1,11,14,23,1,-1,83,13,14,-13,-14,2,-2,3,-2,2,4,-5,0,5,0,2,-2,19,5,-4,4,11,-9,1,9,-1,4,-4,34,16,-13,-3,13,3,-24,24,80,15,-13,13,13,-12,0,12,0,-1,1,13,5,-4,4]
private def star9FbRow15 : Array ℤ := #[-7,-7,-3,-3,31,31,7,7,-24,-24,11,33,13,3,12,2,-1,17,1,-17,29,-134,77,9,17,1,-17,-1,10,-2,199,-26,32,-2,-32,2,20,-8,50,8,6,0,-47,-8,-6,0,47,8,7,-2,-6,-1,6,1,199,-39,32,-8,-32,8,20,-10,2,-4,-11,-2,1,-4,17,-1,2,0,0,2,-4,2,11,1,1,-2,4,-17,0,0,4,14,3,-3,10,1,-5,-1,5,-1,1,18,-21,21,14,-11,-3,11,3,-30,30,17,13,0,0,84,18,13,-18,-13,2,-2,4,5,0,-5,0,5,-2,2,16,84,19,-19,13,0,-13,0,13,-2,2,5,13,3,-3]
private def star9FbRow16 : Array ℤ := #[11,11,7,7,7,7,32,32,31,31,39,9,40,-4,34,-5,-17,1,17,-1,166,-25,25,7,-25,-7,25,7,39,-11,24,-7,-28,2,28,-2,167,-31,21,8,-13,-7,-6,-1,13,7,6,1,17,-10,-51,-8,51,8,25,-8,-28,7,28,-7,171,-45,-3,2,15,2,2,6,-1,1,0,19,2,-3,2,-2,-15,2,-1,0,-6,1,-2,-19,17,64,13,-13,40,3,-34,-3,34,-4,4,4,-5,5,4,-3,-1,3,1,-5,5,65,16,-15,15,34,-37,2,37,-2,16,-16,12,5,-4,-2,4,2,-7,7,57,33,-37,37,16,-14,-2,14,2,-16,16,16,8,-9,9]
private def star9FbFlowArr : Array (Array ℤ) := #[star9FbRow0, star9FbRow1, star9FbRow2, star9FbRow3, star9FbRow4, star9FbRow5, star9FbRow6, star9FbRow7, star9FbRow8, star9FbRow9, star9FbRow10, star9FbRow11, star9FbRow12, star9FbRow13, star9FbRow14, star9FbRow15, star9FbRow16]

private def mkOff4 (b0 b1 b2 b3 : Fin 2) : BlockOffset :=
  fun μ => match μ with
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => b1
    | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3

private def mkDir4 (a b : Fin 4) : Directions :=
  if h : a < b then ⟨(a, b), h⟩ else ⟨(0, 1), by decide⟩

private def fbActive31Mu (k : Fin 31) : Axis :=
  (fbActive31Raw.getD k.val (0, (0, 0, 0, 0), (0, 1), none, none)).1

private def fbActive31Off (k : Fin 31) : BlockOffset :=
  let t := (fbActive31Raw.getD k.val (0, (0, 0, 0, 0), (0, 1), none, none)).2.1
  mkOff4 t.1 t.2.1 t.2.2.1 t.2.2.2

private def fbActive31Dir (k : Fin 31) : Directions :=
  let d := (fbActive31Raw.getD k.val (0, (0, 0, 0, 0), (0, 1), none, none)).2.2.1
  mkDir4 d.1 d.2

private def fbActive31C1 (k : Fin 31) : Option (Fin 17) :=
  (fbActive31Raw.getD k.val (0, (0, 0, 0, 0), (0, 1), none, none)).2.2.2.1

private def fbActive31C2 (k : Fin 31) : Option (Fin 17) :=
  (fbActive31Raw.getD k.val (0, (0, 0, 0, 0), (0, 1), none, none)).2.2.2.2

private def fbActive31Tuple (k : Fin 31) : Axis × (BlockOffset × Directions) :=
  (fbActive31Mu k, (fbActive31Off k, fbActive31Dir k))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private lemma fbActive31_inj :
    ∀ k₁ k₂ : Fin 31, fbActive31Tuple k₁ = fbActive31Tuple k₂ → k₁ = k₂ := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private lemma fbActive31_isFb :
    ∀ k : Fin 31, isBlockFaceBridgePlaqOn (fbActive31Mu k) (fbActive31Off k) (fbActive31Dir k) := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private lemma fbActive31_chords :
    ∀ k : Fin 31, chordOpt (fbEdgeCurr (fbActive31Mu k) (fbActive31Off k, fbActive31Dir k)) = fbActive31C1 k ∧
      chordOpt (fbEdgeNext (fbActive31Mu k) (fbActive31Off k, fbActive31Dir k)) = fbActive31C2 k := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private lemma fbActive31_cover :
    ∀ μ : Axis, ∀ q : BlockOffset × Directions, isBlockFaceBridgePlaqOn μ q.1 q.2 →
      (∃ k : Fin 31, fbActive31Tuple k = (μ, q)) ∨
        (chordOpt (fbEdgeCurr μ q) = none ∧ chordOpt (fbEdgeNext μ q) = none) := by
  decide

private lemma fbActive31_exact_spec :
    (∀ k₁ k₂ : Fin 31, fbActive31Tuple k₁ = fbActive31Tuple k₂ → k₁ = k₂) ∧
    (∀ k : Fin 31, isBlockFaceBridgePlaqOn (fbActive31Mu k) (fbActive31Off k) (fbActive31Dir k)) ∧
    (∀ k : Fin 31, chordOpt (fbEdgeCurr (fbActive31Mu k) (fbActive31Off k, fbActive31Dir k)) = fbActive31C1 k ∧
      chordOpt (fbEdgeNext (fbActive31Mu k) (fbActive31Off k, fbActive31Dir k)) = fbActive31C2 k) ∧
    (∀ μ : Axis, ∀ q : BlockOffset × Directions, isBlockFaceBridgePlaqOn μ q.1 q.2 →
      (∃ k : Fin 31, fbActive31Tuple k = (μ, q)) ∨
        (chordOpt (fbEdgeCurr μ q) = none ∧ chordOpt (fbEdgeNext μ q) = none)) :=
  ⟨fbActive31_inj, fbActive31_isFb, fbActive31_chords, fbActive31_cover⟩

private lemma sum_fbPlaqSet_eq_fbActive31 (f : Axis → (BlockOffset × Directions) → ℝ)
    (hzero : ∀ μ q, isBlockFaceBridgePlaqOn μ q.1 q.2 →
      chordOpt (fbEdgeCurr μ q) = none → chordOpt (fbEdgeNext μ q) = none → f μ q = 0) :
    (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ, f μ q) =
      ∑ k : Fin 31, f (fbActive31Mu k) (fbActive31Off k, fbActive31Dir k) := by
  let S : Finset (Axis × (BlockOffset × Directions)) :=
    Finset.univ.filter (fun x => isBlockFaceBridgePlaqOn x.1 x.2.1 x.2.2)
  have h1 : (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ, f μ q) = ∑ x ∈ S, f x.1 x.2 := by
    have hfilt : ∀ μ : Axis, (∑ q ∈ fbPlaqSet μ, f μ q) =
        ∑ q : BlockOffset × Directions, if isBlockFaceBridgePlaqOn μ q.1 q.2 then f μ q else 0 := by
      intro μ; unfold fbPlaqSet; rw [Finset.sum_filter]
    simp_rw [hfilt]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [h1]
  have hsub : Finset.univ.image fbActive31Tuple ⊆ S := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fbActive31_exact_spec.2.1 k⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => fbActive31_exact_spec.1 a b h)]
    rfl
  · intro x hx hnot
    have hfb : isBlockFaceBridgePlaqOn x.1 x.2.1 x.2.2 := (Finset.mem_filter.mp hx).2
    rcases fbActive31_exact_spec.2.2.2 x.1 x.2 hfb with ⟨k, hk⟩ | ⟨hc1, hc2⟩
    · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩) hnot
    · exact hzero x.1 x.2 hfb hc1 hc2



private def star9FbW (e : Fin 139) : ℤ × ℤ × ℤ × ℤ :=
  (star9FbEdgesRaw.getD e.val ((0, 0, 0, 0), 0, none, none)).1

private def star9FbK (e : Fin 139) : Fin 31 :=
  (star9FbEdgesRaw.getD e.val ((0, 0, 0, 0), 0, none, none)).2.1

private def star9FbEnd1 (e : Fin 139) : Option (Fin 9) :=
  (star9FbEdgesRaw.getD e.val ((0, 0, 0, 0), 0, none, none)).2.2.1

private def star9FbEnd2 (e : Fin 139) : Option (Fin 9) :=
  (star9FbEdgesRaw.getD e.val ((0, 0, 0, 0), 0, none, none)).2.2.2

private def addAxis4 (w : ℤ × ℤ × ℤ × ℤ) (μ : Axis) : ℤ × ℤ × ℤ × ℤ :=
  match μ with
  | ⟨0, _⟩ => (w.1 + 1, w.2.1, w.2.2.1, w.2.2.2)
  | ⟨1, _⟩ => (w.1, w.2.1 + 1, w.2.2.1, w.2.2.2)
  | ⟨2, _⟩ => (w.1, w.2.1, w.2.2.1 + 1, w.2.2.2)
  | ⟨3, _⟩ => (w.1, w.2.1, w.2.2.1, w.2.2.2 + 1)

private lemma shiftBlockSite_addAxis4 (M : ℕ+) (y : Site M) (w : ℤ × ℤ × ℤ × ℤ) (μ : Axis) :
    shiftBlockSite M y (addAxis4 w μ) = shiftBlockSite M y w + Pi.single μ 1 := by
  funext ν
  fin_cases μ <;> fin_cases ν <;> simp [shiftBlockSite, addAxis4, add_assoc]

private def star9IntFlow (col : Fin 17) (s : Fin 9) (p : Fin 24) : ℤ :=
  (star9IntFlowArr.getD col.val #[]).getD (24 * s.val + p.val) 0

private def star9FbFlow (col : Fin 17) (e : Fin 139) : ℤ :=
  (star9FbFlowArr.getD col.val #[]).getD e.val 0

private def star9IntPlaqFlow (p₀ : Fin 24) (s : Fin 9) (p : Fin 24) : ℤ :=
  ((plaqChordsArr.getD p₀.val []).map (fun pair => pair.2 * star9IntFlow pair.1 s p)).sum

private def star9FbPlaqFlow (p₀ : Fin 24) (e : Fin 139) : ℤ :=
  ((plaqChordsArr.getD p₀.val []).map (fun pair => pair.2 * star9FbFlow pair.1 e)).sum

private def star9FbInc (s : Fin 9) (i : Fin 17) (e : Fin 139) : ℤ :=
  (if star9FbEnd1 e = some s ∧ fbActive31C1 (star9FbK e) = some i then 1 else 0) -
  (if star9FbEnd2 e = some s ∧ fbActive31C2 (star9FbK e) = some i then 1 else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private lemma star9_geometry_and_sparse_spec :
    (∀ e : Fin 139,
      ((star9FbEnd1 e = none → fbActive31C1 (star9FbK e) = none) ∧
       (∀ s : Fin 9, star9FbEnd1 e = some s → star9Off s = star9FbW e)) ∧
      ((star9FbEnd2 e = none → fbActive31C2 (star9FbK e) = none) ∧
       (∀ s : Fin 9, star9FbEnd2 e = some s → star9Off s = addAxis4 (star9FbW e) (fbActive31Mu (star9FbK e))))) ∧
    (∀ i : Fin 17,
      ((chordIntPlaqsArr.getD i.val []).map Prod.fst).Nodup ∧
      (∀ p : Fin 24, ((chordIntPlaqsArr.getD i.val []).filter (fun x => x.1 = p)).map Prod.snd =
        if q4D1BFS p i = 0 then [] else [q4D1BFS p i])) ∧
    (∀ p : Fin 24,
      ((plaqChordsArr.getD p.val []).map Prod.fst).Nodup ∧
      (∀ i : Fin 17, ((plaqChordsArr.getD p.val []).filter (fun x => x.1 = i)).map Prod.snd =
        if q4D1BFS p i = 0 then [] else [q4D1BFS p i])) ∧
    (∀ s : Fin 9, ∀ i : Fin 17,
      (((star9ChordFbArr.getD s.val #[]).getD i.val []).map Prod.fst).Nodup ∧
      (∀ e : Fin 139,
        (((star9ChordFbArr.getD s.val #[]).getD i.val []).filter (fun x => x.1 = e)).map Prod.snd =
          if star9FbInc s i e = 0 then [] else [star9FbInc s i e])) := by
  decide

/-- Helper: sparse list dot product equals full `Fintype` sum whenever the list tracks exact nonzeros. -/
private lemma list_sparse_sum_eq_finset {n : ℕ} (L : List (Fin n × ℤ)) (c : Fin n → ℤ) (f : Fin n → ℤ)
    (hspec : ∀ x : Fin n, (L.filter (fun p => p.1 = x)).map Prod.snd = if c x = 0 then [] else [c x]) :
    (L.map (fun p => p.2 * f p.1)).sum = ∑ x : Fin n, c x * f x := by
  have hterm (x : Fin n) :
      ((L.filter (fun p => p.1 = x)).map (fun p => p.2 * f p.1)).sum = c x * f x := by
    have hmap : ((L.filter (fun p => p.1 = x)).map (fun p => p.2 * f p.1)) =
        ((L.filter (fun p => p.1 = x)).map Prod.snd).map (fun s => s * f x) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      have hpx : p.1 = x := by simpa using (List.mem_filter.mp hp).2
      simp [Function.comp, hpx]
    rw [hmap, hspec x]
    split_ifs with h0
    · simp [h0]
    · simp
  have hpart (l : List (Fin n × ℤ)) :
      (l.map (fun p => p.2 * f p.1)).sum =
        ∑ x : Fin n, ((l.filter (fun p => p.1 = x)).map (fun p => p.2 * f p.1)).sum := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hsplit : ∑ x : Fin n,
          (((hd :: tl).filter (fun p => p.1 = x)).map (fun p => p.2 * f p.1)).sum =
          ∑ x : Fin n, ((if hd.1 = x then hd.2 * f hd.1 else 0) +
            ((tl.filter (fun p => p.1 = x)).map (fun p => p.2 * f p.1)).sum) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : hd.1 = x
        · simp [h]
        · simp [h]
      rw [hsplit, Finset.sum_add_distrib]
      have hsingle : (∑ x : Fin n, if hd.1 = x then hd.2 * f hd.1 else 0) = hd.2 * f hd.1 := by
        rw [Finset.sum_eq_single hd.1]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsingle]
  rw [hpart L]
  exact Finset.sum_congr rfl fun x _ => hterm x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private lemma star9_exact_divergence_sparse :
    ∀ col : Fin 17, ∀ s : Fin 9, ∀ i : Fin 17,
      ((chordIntPlaqsArr.getD i.val []).map (fun pair => pair.2 * star9IntFlow col s pair.1)).sum +
      (((star9ChordFbArr.getD s.val #[]).getD i.val []).map
        (fun pair => pair.2 * star9FbFlow col pair.1)).sum =
      if s = 0 ∧ i = col then 1000 else 0 := by
  decide

/-- Full exact `ℤ⁴` divergence identity `Bᵀ φ_col = 1000 · e_{0, col}` for EVERY chord `col : Fin 17`! -/
private lemma star9_exact_divergence_14 (col : Fin 17) (s : Fin 9) (i : Fin 17) :
    (∑ p : Fin 24, q4D1BFS p i * star9IntFlow col s p) +
    (∑ e : Fin 139, star9FbInc s i e * star9FbFlow col e) =
      if s = 0 ∧ i = col then 1000 else 0 := by
  have h1 := list_sparse_sum_eq_finset (chordIntPlaqsArr.getD i.val [])
    (fun p => q4D1BFS p i) (fun p => star9IntFlow col s p)
    (star9_geometry_and_sparse_spec.2.1 i).2
  have h2 := list_sparse_sum_eq_finset ((star9ChordFbArr.getD s.val #[]).getD i.val [])
    (fun e => star9FbInc s i e) (fun e => star9FbFlow col e)
    (star9_geometry_and_sparse_spec.2.2.2 s i).2
  rw [← h1, ← h2]
  exact star9_exact_divergence_sparse col s i

/-- Exact `Star₉` linear plaquette-flow expansion identity. -/
private lemma star9IntPlaqFlow_eq (p₀ : Fin 24) (s : Fin 9) (p : Fin 24) :
    star9IntPlaqFlow p₀ s p = ∑ col : Fin 17, q4D1BFS p₀ col * star9IntFlow col s p :=
  list_sparse_sum_eq_finset (plaqChordsArr.getD p₀.val [])
    (fun col => q4D1BFS p₀ col) (fun col => star9IntFlow col s p)
    (star9_geometry_and_sparse_spec.2.2.1 p₀).2

private lemma star9FbPlaqFlow_eq (p₀ : Fin 24) (e : Fin 139) :
    star9FbPlaqFlow p₀ e = ∑ col : Fin 17, q4D1BFS p₀ col * star9FbFlow col e :=
  list_sparse_sum_eq_finset (plaqChordsArr.getD p₀.val [])
    (fun col => q4D1BFS p₀ col) (fun col => star9FbFlow col e)
    (star9_geometry_and_sparse_spec.2.2.1 p₀).2

/-- Universal wrapped `Star₉` dual-flow divergence identity on ANY torus `Site M` (`∀ M : ℕ+`)! -/
private lemma star9_wrapped_divergence (M : ℕ+) (y₀ : Site M) (col : Fin 17) (v : Site M → Fin 17 → ℝ) :
    blockVecInner M (chordUnitVec y₀ col) v =
      (∑ y : Site M, ∑ p : Fin 24,
        (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow col s p : ℝ) else 0) / 1000) *
          (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i))) +
      (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        (((∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then (star9FbFlow col e : ℝ) else 0) / 1000) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
            optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))))) := by
  -- Step 1: Collapse the interior sum over `y` onto `s : Fin 9`
  have hint :
      (∑ y : Site M, ∑ p : Fin 24,
        (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow col s p : ℝ) else 0) / 1000) *
          (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i))) =
      (1 / 1000 : ℝ) * ∑ s : Fin 9, ∑ i : Fin 17,
        (∑ p : Fin 24, (q4D1BFS p i : ℝ) * (star9IntFlow col s p : ℝ)) *
          v (shiftBlockSite M y₀ (star9Off s)) i := by
    have h1 : ∀ y : Site M,
        (∑ p : Fin 24,
          (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow col s p : ℝ) else 0) / 1000) *
            (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i))) =
        (1 / 1000 : ℝ) * ∑ s : Fin 9,
          if shiftBlockSite M y₀ (star9Off s) = y then
            ∑ p : Fin 24, (star9IntFlow col s p : ℝ) * (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)
          else 0 := by
      intro y
      rw [Finset.mul_sum]
      have hswap : (∑ p : Fin 24,
            (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow col s p : ℝ) else 0) / 1000) *
              (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i))) =
          ∑ p : Fin 24, ∑ s : Fin 9,
            (1 / 1000 : ℝ) * (if shiftBlockSite M y₀ (star9Off s) = y then
              (star9IntFlow col s p : ℝ) * (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_eq_mul_inv, mul_comm _ ((1000 : ℝ)⁻¹), mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
      split_ifs <;> simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (shiftBlockSite M y₀ (star9Off s))]
    · simp only [↓reduceIte]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    · intro y _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- Step 2: Collapse the face-bridge sum over `(y, μ, q)` onto `e : Fin 139`, then group by `(s, i)`!
  have hfb :
      (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        (((∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then (star9FbFlow col e : ℝ) else 0) / 1000) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
            optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))))) =
      (1 / 1000 : ℝ) * ∑ s : Fin 9, ∑ i : Fin 17,
        (∑ e : Fin 139, (star9FbInc s i e : ℝ) * (star9FbFlow col e : ℝ)) *
          v (shiftBlockSite M y₀ (star9Off s)) i := by
    have hby_e :
        (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          (((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then (star9FbFlow col e : ℝ) else 0) / 1000) *
            (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
              optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))))) =
        (1 / 1000 : ℝ) * ∑ e : Fin 139,
          (star9FbFlow col e : ℝ) *
            (optEval (v (shiftBlockSite M y₀ (star9FbW e))) (fbActive31C1 (star9FbK e)) -
              optEval (v (shiftBlockSite M y₀ (addAxis4 (star9FbW e) (fbActive31Mu (star9FbK e)))))
                (fbActive31C2 (star9FbK e))) := by
      -- First rewrite each inner `(μ, q)` sum via `sum_fbPlaqSet_eq_fbActive31`!
      have hy_step (y : Site M) :
          (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
            (((∑ e : Fin 139,
                if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
                then (star9FbFlow col e : ℝ) else 0) / 1000) *
              (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
                optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))))) =
          (1 / 1000 : ℝ) * ∑ k : Fin 31, ∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ star9FbK e = k then
              (star9FbFlow col e : ℝ) *
                (optEval (v y) (fbActive31C1 k) - optEval (v (y + Pi.single (fbActive31Mu k) 1)) (fbActive31C2 k))
            else 0 := by
        rw [sum_fbPlaqSet_eq_fbActive31 _ (fun μ q _ hc1 hc2 => by simp [hc1, hc2, optEval])]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(fbActive31_exact_spec.2.2.1 k).1, (fbActive31_exact_spec.2.2.1 k).2,
          div_eq_mul_inv, mul_comm _ ((1000 : ℝ)⁻¹), mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hkeq : (fbActive31Tuple (star9FbK e) = fbActive31Tuple k) ↔ star9FbK e = k :=
          ⟨fbActive31_exact_spec.1 _ _, fun h => by rw [h]⟩
        change _ = (1 / 1000 : ℝ) * _
        by_cases h : shiftBlockSite M y₀ (star9FbW e) = y ∧ star9FbK e = k
        · have h' : shiftBlockSite M y₀ (star9FbW e) = y ∧
              fbActive31Tuple (star9FbK e) = (fbActive31Mu k, (fbActive31Off k, fbActive31Dir k)) :=
            ⟨h.1, hkeq.mpr h.2⟩
          rw [if_pos h', if_pos h]; ring
        · have h' : ¬ (shiftBlockSite M y₀ (star9FbW e) = y ∧
              fbActive31Tuple (star9FbK e) = (fbActive31Mu k, (fbActive31Off k, fbActive31Dir k))) := by
            rintro ⟨h1, h2⟩; exact h ⟨h1, hkeq.mp h2⟩
          rw [if_neg h', if_neg h]; ring
      simp_rw [hy_step, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hswap2 : (∑ k : Fin 31, ∑ y : Site M, ∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ star9FbK e = k then
              (star9FbFlow col e : ℝ) *
                (optEval (v y) (fbActive31C1 k) - optEval (v (y + Pi.single (fbActive31Mu k) 1)) (fbActive31C2 k))
            else 0) =
          ∑ e : Fin 139, ∑ k : Fin 31, ∑ y : Site M,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ star9FbK e = k then
              (star9FbFlow col e : ℝ) *
                (optEval (v y) (fbActive31C1 k) - optEval (v (y + Pi.single (fbActive31Mu k) 1)) (fbActive31C2 k))
            else 0 := by
        have hinner : ∀ k : Fin 31,
            (∑ y : Site M, ∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ star9FbK e = k then
                (star9FbFlow col e : ℝ) *
                  (optEval (v y) (fbActive31C1 k) - optEval (v (y + Pi.single (fbActive31Mu k) 1)) (fbActive31C2 k))
              else 0) =
            ∑ e : Fin 139, ∑ y : Site M,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ star9FbK e = k then
                (star9FbFlow col e : ℝ) *
                  (optEval (v y) (fbActive31C1 k) - optEval (v (y + Pi.single (fbActive31Mu k) 1)) (fbActive31C2 k))
              else 0 := fun k => Finset.sum_comm
        simp_rw [hinner]; exact Finset.sum_comm
      rw [hswap2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (star9FbK e)]
      · rw [Finset.sum_eq_single (shiftBlockSite M y₀ (star9FbW e))]
        · simp only [and_self, ↓reduceIte, shiftBlockSite_addAxis4]
        · intro y _ hne; simp [Ne.symm hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro k _ hne
        refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hby_e]
    congr 1
    -- Expand each edge `e` into `∑ s, ∑ i, star9FbInc s i e * star9FbFlow col e * v (y₀ + star9Off s) i`!
    have hexpand (e : Fin 139) :
        (star9FbFlow col e : ℝ) *
          (optEval (v (shiftBlockSite M y₀ (star9FbW e))) (fbActive31C1 (star9FbK e)) -
            optEval (v (shiftBlockSite M y₀ (addAxis4 (star9FbW e) (fbActive31Mu (star9FbK e)))))
              (fbActive31C2 (star9FbK e))) =
        ∑ s : Fin 9, ∑ i : Fin 17,
          (star9FbInc s i e : ℝ) * (star9FbFlow col e : ℝ) * v (shiftBlockSite M y₀ (star9Off s)) i := by
      have hgeom := star9_geometry_and_sparse_spec.1 e
      have hpart1 :
          optEval (v (shiftBlockSite M y₀ (star9FbW e))) (fbActive31C1 (star9FbK e)) =
          ∑ s : Fin 9, ∑ i : Fin 17,
            (if star9FbEnd1 e = some s ∧ fbActive31C1 (star9FbK e) = some i then (1 : ℝ) else 0) *
              v (shiftBlockSite M y₀ (star9Off s)) i := by
        cases h1 : star9FbEnd1 e with
        | none =>
          have hc := hgeom.1.1 h1
          rw [hc, optEval]
          exact (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => by simp).symm
        | some s₀ =>
          have hw := hgeom.1.2 s₀ h1
          rw [Finset.sum_eq_single s₀]
          · rw [← hw, optEval_eq_sum_ite]
            refine Finset.sum_congr rfl fun i _ => by simp
          · intro s _ hs; exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hs]
          · intro hm; exact (hm (Finset.mem_univ s₀)).elim
      have hpart2 :
          optEval (v (shiftBlockSite M y₀ (addAxis4 (star9FbW e) (fbActive31Mu (star9FbK e)))))
            (fbActive31C2 (star9FbK e)) =
          ∑ s : Fin 9, ∑ i : Fin 17,
            (if star9FbEnd2 e = some s ∧ fbActive31C2 (star9FbK e) = some i then (1 : ℝ) else 0) *
              v (shiftBlockSite M y₀ (star9Off s)) i := by
        cases h2 : star9FbEnd2 e with
        | none =>
          have hc := hgeom.2.1 h2
          rw [hc, optEval]
          exact (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => by simp).symm
        | some s₀ =>
          have hw := hgeom.2.2 s₀ h2
          rw [Finset.sum_eq_single s₀]
          · rw [← hw, optEval_eq_sum_ite]
            refine Finset.sum_congr rfl fun i _ => by simp
          · intro s _ hs; exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hs]
          · intro hm; exact (hm (Finset.mem_univ s₀)).elim
      rw [hpart1, hpart2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold star9FbInc
      push_cast; ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  -- Step 3: Combine interior + face-bridge and apply `star9_exact_divergence`!
  rw [hint, hfb, ← mul_add, ← Finset.sum_add_distrib]
  have hcomb :
      (∑ s : Fin 9, ((∑ i : Fin 17,
          (∑ p : Fin 24, (q4D1BFS p i : ℝ) * (star9IntFlow col s p : ℝ)) *
            v (shiftBlockSite M y₀ (star9Off s)) i) +
        (∑ i : Fin 17,
          (∑ e : Fin 139, (star9FbInc s i e : ℝ) * (star9FbFlow col e : ℝ)) *
            v (shiftBlockSite M y₀ (star9Off s)) i))) =
      1000 * v y₀ col := by
    have hinner (s : Fin 9) :
        (∑ i : Fin 17,
          (∑ p : Fin 24, (q4D1BFS p i : ℝ) * (star9IntFlow col s p : ℝ)) *
            v (shiftBlockSite M y₀ (star9Off s)) i) +
        (∑ i : Fin 17,
          (∑ e : Fin 139, (star9FbInc s i e : ℝ) * (star9FbFlow col e : ℝ)) *
            v (shiftBlockSite M y₀ (star9Off s)) i) =
        ∑ i : Fin 17, (if s = 0 ∧ i = col then (1000 : ℝ) else 0) *
          v (shiftBlockSite M y₀ (star9Off s)) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_mul]
      congr 1
      have hz := star9_exact_divergence_14 col s i
      have hc : (((∑ p : Fin 24, q4D1BFS p i * star9IntFlow col s p) +
          (∑ e : Fin 139, star9FbInc s i e * star9FbFlow col e) : ℤ) : ℝ) =
          ((if s = 0 ∧ i = col then (1000 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hz
      push_cast at hc
      simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero] using hc
    simp_rw [hinner]
    rw [Finset.sum_eq_single (0 : Fin 9)]
    · rw [Finset.sum_eq_single col]
      · have hsh0 : shiftBlockSite M y₀ (star9Off 0) = y₀ := by
          funext μ; fin_cases μ <;> simp [shiftBlockSite, star9Off]
        simp [hsh0]
      · intro i _ hi; simp [hi]
      · intro hm; exact (hm (Finset.mem_univ col)).elim
    · intro s _ hs; exact Finset.sum_eq_zero fun i _ => by simp [hs]
    · intro hm; exact (hm (Finset.mem_univ 0)).elim
  rw [hcomb]
  have hinner_unit : blockVecInner M (chordUnitVec y₀ col) v = v y₀ col :=
    blockVecInner_chordUnitVec y₀ col v
  rw [hinner_unit]; ring

/-- Linear plaquette wrapped `Star₉` divergence identity on ANY torus `Site M` (`∀ M : ℕ+`)! -/

private def intGroupsM2 : List (List (Fin 9)) :=
  [[0], [1, 2], [3, 4], [5, 6], [7, 8]]

/-- `M = 2` wrapped exact integer squared-norm energies of the `17` chord flows and `24` plaquette flows. -/

private def linfDiffLe2 (w1 w2 : ℤ × ℤ × ℤ × ℤ) : Prop :=
  (w1.1 ≠ w2.1 ∧ |w1.1 - w2.1| ≤ 2) ∨ (w1.2.1 ≠ w2.2.1 ∧ |w1.2.1 - w2.2.1| ≤ 2) ∨
  (w1.2.2.1 ≠ w2.2.2.1 ∧ |w1.2.2.1 - w2.2.2.1| ≤ 2) ∨
  (w1.2.2.2 ≠ w2.2.2.2 ∧ |w1.2.2.2 - w2.2.2.2| ≤ 2)

instance (w1 w2 : ℤ × ℤ × ℤ × ℤ) : Decidable (linfDiffLe2 w1 w2) := by
  unfold linfDiffLe2; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private lemma star9_Mge3_linf_s :
    ∀ s₁ s₂ : Fin 9, s₁ ≠ s₂ → linfDiffLe2 (star9Off s₁) (star9Off s₂) := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private lemma star9_Mge3_linf_e :
    ∀ e₁ e₂ : Fin 139, e₁ ≠ e₂ → star9FbK e₁ = star9FbK e₂ → linfDiffLe2 (star9FbW e₁) (star9FbW e₂) := by
  decide


private def mod2Off (w : ℤ × ℤ × ℤ × ℤ) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  ((w.1 : ZMod 2), (w.2.1 : ZMod 2), (w.2.2.1 : ZMod 2), (w.2.2.2 : ZMod 2))

private def fbGroupM2Key (gi : Fin 95) : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Fin 31 :=
  (mod2Off (star9FbW ((fbGroupsM2Arr.getD gi.val []).headD 0)),
   star9FbK ((fbGroupsM2Arr.getD gi.val []).headD 0))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private lemma star9_M2_key_inj :
    ∀ gi₁ gi₂ : Fin 95, fbGroupM2Key gi₁ = fbGroupM2Key gi₂ → gi₁ = gi₂ := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private lemma star9_M2_nodup :
    ∀ gi : Fin 95, (fbGroupsM2Arr.getD gi.val []).Nodup := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private lemma star9_M2_mem_key :
    ∀ gi : Fin 95, ∀ e : Fin 139, e ∈ fbGroupsM2Arr.getD gi.val [] →
      (mod2Off (star9FbW e), star9FbK e) = fbGroupM2Key gi := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private lemma star9_M2_cover :
    ∀ e : Fin 139, ∃ gi : Fin 95, e ∈ fbGroupsM2Arr.getD gi.val [] := by
  decide


/-- Elementary modular distinctness: two integers differing by `1` or `2` are distinct in `ZMod M` for `M ≥ 3`. -/
private lemma zmod_ne_of_abs_sub_le_two {M : ℕ+} (hM : 3 ≤ M.val) {a b : ℤ}
    (hne : a ≠ b) (habs : |a - b| ≤ 2) : (a : ZMod M.val) ≠ (b : ZMod M.val) := by
  intro heq
  have hdvd : (M.val : ℤ) ∣ (a - b) := by
    have h0 : ((a - b : ℤ) : ZMod M.val) = 0 := by push_cast; exact sub_eq_zero.mpr heq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) M.val).mp h0
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
  have habs_pos : 0 < |a - b| := abs_pos.mpr hsub_ne
  have hle : (M.val : ℤ) ≤ |a - b| := by
    have hd : (M.val : ℤ) ∣ |a - b| := by
      rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h]
      · rw [h]; exact dvd_neg.mpr hdvd
    exact Int.le_of_dvd habs_pos hd
  have hM3 : (3 : ℤ) ≤ (M.val : ℤ) := by exact_mod_cast hM
  linarith

private lemma shiftBlockSite_ne_of_linf {M : ℕ+} (hM : 3 ≤ M.val) (y₀ : Site M)
    {w1 w2 : ℤ × ℤ × ℤ × ℤ} (h : linfDiffLe2 w1 w2) :
    shiftBlockSite M y₀ w1 ≠ shiftBlockSite M y₀ w2 := by
  intro heq
  rcases h with ⟨hn, ha⟩ | ⟨hn, ha⟩ | ⟨hn, ha⟩ | ⟨hn, ha⟩
  · have hc := congrFun heq 0; simp [shiftBlockSite] at hc
    exact zmod_ne_of_abs_sub_le_two hM hn ha hc
  · have hc := congrFun heq 1; simp [shiftBlockSite] at hc
    exact zmod_ne_of_abs_sub_le_two hM hn ha hc
  · have hc := congrFun heq 2; simp [shiftBlockSite] at hc
    exact zmod_ne_of_abs_sub_le_two hM hn ha hc
  · have hc := congrFun heq 3; simp [shiftBlockSite] at hc
    exact zmod_ne_of_abs_sub_le_two hM hn ha hc



private def fbGroupsM1Arr : Array (List (Fin 139)) := #[
  [0, 1],
  [2, 3],
  [4, 5],
  [6, 7],
  [8, 9],
  [10, 11, 62, 73, 84, 105, 116, 124, 135],
  [12, 13],
  [14, 15],
  [16, 17],
  [18, 19],
  [20, 21],
  [22, 23, 63, 74, 85, 95, 106, 125, 136],
  [24, 25, 64, 75, 86, 96, 107, 126, 137],
  [26, 27, 65, 76, 87, 97, 108, 127, 138],
  [28, 29],
  [30, 31],
  [32, 33],
  [34, 35],
  [36, 37],
  [38, 39, 66, 77, 88, 98, 109, 117, 128],
  [40, 41, 67, 78, 89, 99, 110, 118, 129],
  [42, 43, 68, 79, 90, 100, 111, 119, 130],
  [44, 45, 69, 80, 91, 101, 112, 120, 131],
  [46, 47, 70, 81, 92, 102, 113, 121, 132],
  [48, 49],
  [50, 51, 71, 82, 93, 103, 114, 122, 133],
  [52, 53, 72, 83, 94, 104, 115, 123, 134],
  [54, 55],
  [56, 57],
  [58, 59],
  [60, 61]
]

private def star9RowM2IntArrRow0 : List ℤ := [-1,1,0,0,14,-114,2,-13,-38,34,-5,4,13,-113,1,-13,-37,34,-4,3,-227,-30,-30,-8,0,3,-1,-2,-9,15,-1,4,9,-17,1,-2,3,-1,11,-9,-3,5,-14,21,-17,-5,-68,-12,-1,-5,2,1,3,-1,16,-5,-4,4,-18,19,-10,17,0,3,12,-18,-2,-2,-19,-68,-4,-12,0,1,0,1,-4,-10,0,-3,11,-8,-1,0,-4,-11,0,-1,10,-8,3,0,11,-5,-6,-2,0,0,0,0,17,6,2,3,3,1,2,-2,16,6,2,1,3,0,1,0,-6,1,3,2]
private def star9RowM2IntArrRow1 : List ℤ := [1,-1,0,0,-14,114,-2,13,38,-34,5,-4,1,-13,13,-113,-4,3,-37,34,-30,-8,-227,-30,0,-3,1,2,9,-15,1,-4,-9,17,-1,2,11,-9,3,-1,-14,21,-3,5,-68,-12,-17,-5,1,5,-2,-1,-3,1,-16,5,4,-4,18,-19,0,3,-10,17,-2,-2,12,-18,-4,-12,-19,-68,0,-1,0,-1,4,10,0,3,-11,8,1,0,0,-1,-4,-11,3,0,10,-8,-6,-2,11,-5,0,0,0,0,-17,-6,-2,-3,-3,-1,-2,2,2,1,16,6,1,0,3,0,3,2,-6,1]
private def star9RowM2IntArrRow2 : List ℤ := [-6,-1,1,1,2,-12,21,-111,-5,4,-34,37,-14,114,-1,15,38,-35,5,-4,-32,-226,-9,-29,0,-1,-2,3,-2,5,-13,12,2,-2,13,-15,-2,2,-12,9,2,-6,15,-21,-7,-14,-11,-70,0,2,0,-2,12,-6,5,-1,-13,21,-5,5,9,-16,1,-4,-9,18,-1,2,-70,-18,-9,-6,6,3,1,1,1,-2,-4,-11,2,1,11,-7,3,10,2,1,-12,7,-2,3,-5,11,-1,-6,-2,-1,3,0,4,0,26,9,-2,1,5,-2,-19,-5,0,-2,-1,-2,-2,1,3,-6,0,3]
private def star9RowM2IntArrRow3 : List ℤ := [6,1,-1,-1,-2,12,-21,111,5,-4,34,-37,-1,15,-14,114,5,-4,38,-35,-9,-29,-32,-226,0,1,2,-3,2,-5,13,-12,-2,2,-13,15,-12,9,-2,2,15,-21,2,-6,-11,-70,-7,-14,0,-2,0,2,-12,6,-5,1,13,-21,5,-5,1,-4,9,-16,-1,2,-9,18,-9,-6,-70,-18,-6,-3,-1,-1,-1,2,4,11,-2,-1,-11,7,2,1,3,10,-2,3,-12,7,-1,-6,-5,11,2,1,-3,0,-4,0,-26,-9,2,-1,-5,2,0,-2,-19,-5,-2,1,-1,-2,0,3,3,-6]
private def star9RowM2IntArrRow4 : List ℤ := [12,0,-114,-15,-35,-4,32,5,-2,17,-3,-18,-225,-31,-32,-9,-12,155,-3,18,13,-13,2,-1,-8,-2,16,2,8,2,-15,-3,0,0,-1,1,-19,-6,-67,-21,-2,0,-13,9,1,0,12,-12,-2,-1,-9,-6,11,1,-7,0,1,2,3,3,7,1,-5,-5,1,5,-5,-1,-5,5,1,-2,17,3,6,2,3,0,1,-1,-6,0,4,1,-8,2,2,2,-24,-10,-2,-2,0,2,-2,1,15,3,3,-18,-13,-9,22,10,-4,-17,6,14,-57,-41,-10,-15,-20,-63,-7,-13,25,-25,3,-2]
private def star9RowM2IntArrRow5 : List ℤ := [14,-114,0,-13,-2,1,-6,-3,-41,-4,35,4,-12,118,-3,15,-237,-31,-32,-8,-35,36,-5,4,-9,16,-2,4,0,2,-1,-1,9,2,-17,-3,-3,0,-11,9,-20,-8,-72,-19,-1,1,-15,15,-3,-11,-1,-3,3,0,3,2,11,3,-9,0,-1,6,-3,2,9,-3,-4,-5,11,-11,-2,2,12,1,2,-15,-10,-3,12,4,-1,-22,8,20,-38,-39,-7,-10,-36,-74,-9,-16,21,-22,4,-3,17,6,3,1,-1,-1,-1,0,2,0,1,1,-17,-6,-2,-2,-6,-1,2,1,4,-3,1,0]
private def star9RowM2IntArrRow6 : List ℤ := [9,-12,-12,-119,-17,-1,18,4,-6,-32,4,38,-70,-139,-13,-20,-44,-208,-11,-26,47,-47,7,-6,-11,1,0,21,9,3,-17,-4,3,18,-5,-17,-15,-17,-51,-43,-12,-25,-29,-82,8,-6,32,-33,-3,-2,-5,-10,12,4,-6,-3,5,17,0,-9,9,-3,-5,-5,0,13,-4,-5,-16,16,1,-1,21,-7,7,-4,0,1,5,-2,-20,-7,27,10,-21,16,-2,2,-85,-35,-16,-11,-8,9,-1,0,18,6,-6,0,-20,-6,33,7,0,-2,3,3,-94,-36,-15,-9,-22,0,-1,2,22,-21,1,-2]
private def star9RowM2IntArrRow7 : List ℤ := [-12,0,114,15,35,4,-32,-5,2,-17,3,18,-32,-9,-225,-31,-3,18,-12,155,2,-1,13,-13,8,2,-16,-2,-8,-2,15,3,0,0,1,-1,-67,-21,-19,-6,-13,9,-2,0,12,-12,1,0,2,1,9,6,-11,-1,7,0,-1,-2,-3,-3,-5,-5,7,1,-5,-1,1,5,1,-2,-5,5,-17,-3,-6,-2,-3,0,-1,1,6,0,-4,-1,2,2,-8,2,-2,-2,-24,-10,-2,1,0,2,-15,-3,-3,18,13,9,-22,-10,4,17,-6,-14,-10,-15,-57,-41,-7,-13,-20,-63,3,-2,25,-25]
private def star9RowM2IntArrRow8 : List ℤ := [-14,114,0,13,2,-1,6,3,41,4,-35,-4,-3,15,-12,118,-32,-8,-237,-31,-5,4,-35,36,9,-16,2,-4,0,-2,1,1,-9,-2,17,3,-11,9,-3,0,-72,-19,-20,-8,-15,15,-1,1,3,11,1,3,-3,0,-3,-2,-11,-3,9,0,-3,2,-1,6,-4,-5,9,-3,-2,2,11,-11,-12,-1,-2,15,10,3,-12,-4,1,22,-8,-20,-7,-10,-38,-39,-9,-16,-36,-74,4,-3,21,-22,-17,-6,-3,-1,1,1,1,0,-2,0,-1,-1,-2,-2,-17,-6,2,1,-6,-1,1,0,4,-3]
private def star9RowM2IntArrRow9 : List ℤ := [-9,12,12,119,17,1,-18,-4,6,32,-4,-38,-13,-20,-70,-139,-11,-26,-44,-208,7,-6,47,-47,11,-1,0,-21,-9,-3,17,4,-3,-18,5,17,-51,-43,-15,-17,-29,-82,-12,-25,32,-33,8,-6,3,2,5,10,-12,-4,6,3,-5,-17,0,9,-5,-5,9,-3,-4,-5,0,13,1,-1,-16,16,-21,7,-7,4,0,-1,-5,2,20,7,-27,-10,-2,2,-21,16,-16,-11,-85,-35,-1,0,-8,9,-18,-6,6,0,20,6,-33,-7,0,2,-3,-3,-15,-9,-94,-36,-1,2,-22,0,1,-2,22,-21]
private def star9RowM2IntArrRow10 : List ℤ := [-222,-30,-30,-11,-13,0,155,23,-15,2,151,28,12,0,-12,0,13,-1,-13,1,2,-7,-2,7,2,-2,-2,0,-2,2,2,0,2,-2,2,0,-3,-4,3,4,-7,0,7,0,1,-1,-1,1,-10,2,1,2,-25,-3,-10,-2,-23,-7,-10,-3,-1,-1,1,1,-2,-1,2,1,-2,0,2,0,-55,-19,-44,-13,-23,-6,-58,-12,-15,-2,-7,24,23,5,-23,-5,14,2,-14,-2,0,8,0,-8,-58,-44,-20,-15,-16,-4,-9,22,-25,-7,-58,-15,15,6,-15,-6,26,6,-26,-6,-1,-8,1,8]
private def star9RowM2IntArrRow11 : List ℤ := [-13,2,119,16,-233,-33,-31,-9,-19,156,3,20,-35,-2,35,2,0,17,0,-17,12,3,-12,-3,-4,0,6,2,4,0,-6,-2,0,2,-2,0,9,4,-9,-4,2,0,-2,0,-7,2,7,-2,-36,-8,-36,-5,-34,-12,-72,-21,-13,-2,0,24,19,3,-19,-3,4,2,-4,-2,4,12,-4,-12,-18,-3,-6,0,-9,4,-2,-1,-25,-12,-5,-2,3,-2,-3,2,-7,0,7,0,0,-2,0,2,-16,-3,-2,16,-60,-46,-19,-15,-24,-65,-8,-10,-13,-8,13,8,-3,-16,3,16,27,3,-27,-3]
private def star9RowM2IntArrRow12 : List ℤ := [-14,119,2,16,-17,118,3,15,-248,-31,-32,-8,-2,1,2,-1,-40,-4,40,4,-36,-4,36,4,-4,6,0,2,-2,6,-2,0,6,-4,-6,-2,1,0,-1,0,11,1,-11,-1,10,2,-10,-2,-37,-38,-9,-6,-15,1,2,23,-33,-16,-76,-20,5,5,-5,-5,22,1,-22,-1,-6,-18,6,18,-16,-2,-3,18,-41,-36,-10,-10,-35,-79,-17,-18,-9,-7,9,7,-6,-21,6,21,21,2,-21,-2,-18,-6,-3,0,-19,-7,-3,-2,-6,-1,-2,-1,-1,-1,1,1,2,0,-2,0,4,1,-4,-1]
private def star9RowM2IntArrRow13 : List ℤ := [-67,-13,-136,-22,-44,-11,-201,-34,-10,18,26,164,44,5,-44,-5,7,-16,-7,16,2,15,-2,-15,6,0,-6,-6,-4,-4,10,2,-2,-2,2,4,-13,-1,13,1,-2,-3,2,3,1,-5,-1,5,-22,-4,13,5,-85,-27,-35,-12,-25,4,-9,1,-8,-2,8,2,1,-3,-1,3,16,4,-16,-4,-93,-27,-33,-13,-20,-8,-1,3,-23,-7,2,0,20,5,-20,-5,20,7,-20,-7,2,0,-2,0,-58,-25,-33,-28,-32,-18,-73,-43,-21,-17,-25,-54,33,12,-33,-12,19,19,-19,-19,2,28,-2,-28]
private def star9RowM2IntArrRow14 : List ℤ := [-72,-137,-14,-21,-11,14,31,128,-45,-10,-207,-34,8,0,-8,0,49,6,-49,-6,-4,-39,4,39,6,-6,0,-6,-2,-2,-2,8,-4,-4,14,-2,-3,1,3,-1,-12,-2,12,2,2,10,-2,-10,-22,14,-4,4,-26,8,-10,4,-87,-30,-34,-14,1,-2,-1,2,-8,-2,8,2,-16,-5,16,5,-53,-27,-25,-26,-23,-14,-43,-33,-26,-21,-42,-74,24,9,-24,-9,20,23,-20,-23,3,22,-3,-22,-93,-34,-27,-13,-20,-9,11,6,-23,-6,2,-5,17,8,-17,-8,23,5,-23,-5,1,2,-1,-2]
private def star9RowM2IntArrRow15 : List ℤ := [-11,15,16,124,-77,-138,-15,-23,-49,-206,-11,-32,-17,-3,17,3,-7,-33,7,33,46,6,-46,-6,-4,0,2,6,8,-8,-6,-2,-6,14,-2,-4,9,5,-9,-5,5,13,-5,-13,-13,0,13,0,-37,-15,-19,-21,-32,-18,-51,-40,-21,-32,-23,-73,18,4,-18,-4,9,17,-9,-17,7,30,-7,-30,-21,8,-7,1,-22,12,-8,4,-90,-37,-24,-13,-1,6,1,-6,-16,-9,16,9,-10,2,10,-2,-21,-7,7,3,-97,-34,-27,-13,-20,-2,-8,0,-22,-6,22,6,1,-5,-1,5,19,4,-19,-4]
private def star9RowM2IntArrRow16 : List ℤ := [-39,-27,-29,-135,-25,-28,-65,-143,-22,-33,-34,-218,25,9,-25,-9,14,39,-14,-39,5,52,-5,-52,6,-2,0,-10,-4,-2,14,-4,0,-8,-2,14,-13,-6,13,6,-6,-15,6,15,0,-17,0,17,-26,-3,-4,25,-68,-49,-30,-20,-42,-92,-22,-30,-8,-5,8,5,-2,-20,2,20,36,7,-36,-7,-77,-50,-28,-16,-23,-5,-19,21,-40,-18,-96,-36,22,2,-22,-2,39,16,-39,-16,3,-10,-3,10,-73,-28,-52,-17,-41,-20,-111,-36,-24,-5,-18,8,46,12,-46,-12,19,12,-19,-12,5,24,-5,-24]
private def star9RowM2IntArr : Array (List ℤ) := #[
  star9RowM2IntArrRow0, star9RowM2IntArrRow1, star9RowM2IntArrRow2, star9RowM2IntArrRow3, star9RowM2IntArrRow4, star9RowM2IntArrRow5, star9RowM2IntArrRow6, star9RowM2IntArrRow7, star9RowM2IntArrRow8, star9RowM2IntArrRow9, star9RowM2IntArrRow10, star9RowM2IntArrRow11, star9RowM2IntArrRow12, star9RowM2IntArrRow13, star9RowM2IntArrRow14, star9RowM2IntArrRow15, star9RowM2IntArrRow16
]

private def star9RowM2FbArrRow0 : List ℤ := [0,2,2,-22,21,-160,5,-19,-2,14,1,1,0,-1,3,-18,21,-159,5,-20,-2,15,-14,4,-13,4,-1,0,-1,0,-32,-19,-33,-18,-4,-2,-3,-2,38,-3,37,-3,227,6,4,0,30,-2,4,-1,30,-2,8,-2,-33,7,-32,6,-4,1,-4,1,0,9,-3,-11,-9,3,18,14,68,5,12,-3,10,0,5,-10,18,0,5,69,10,0,-12,-11,-10,-1,3,3,2,0,-17,-16,-2]
private def star9RowM2FbArrRow1 : List ℤ := [-2,0,22,-2,160,-21,19,-5,-14,2,-1,-1,0,1,-3,18,5,-20,21,-159,2,-15,14,-4,-1,0,-13,4,1,0,32,19,-4,-2,-33,-18,3,2,-38,3,4,0,30,-2,37,-3,227,6,-4,1,8,-2,30,-2,33,-7,-4,1,-32,6,4,-1,0,-9,-11,-3,9,14,68,3,18,12,5,3,0,10,-5,0,5,-10,18,10,69,0,12,-1,3,-11,-10,2,3,0,17,-2,-16]
private def star9RowM2FbArrRow2 : List ℤ := [0,-1,-2,22,5,-19,20,-160,1,-15,6,0,-3,0,24,-2,161,-21,18,-5,-17,2,-2,-1,14,-3,1,-2,-5,4,-3,-2,32,18,5,3,-25,-17,4,-1,-37,3,30,-2,-4,1,8,-2,35,-5,228,8,29,-4,-4,1,33,-7,4,-1,-31,7,0,2,2,12,-2,-3,5,-15,12,16,69,-12,-9,-1,15,9,69,1,11,18,4,-6,-2,13,3,-1,2,-10,4,2,-4,19,0]
private def star9RowM2FbArrRow3 : List ℤ := [1,0,-22,2,19,-5,160,-20,15,-1,-6,0,3,0,-24,2,18,-5,161,-21,17,-2,2,1,1,-2,14,-3,5,-4,3,2,5,3,32,18,25,17,-4,1,-4,1,8,-2,-37,3,30,-2,-35,5,29,-4,228,8,4,-1,4,-1,33,-7,31,-7,0,-2,12,2,2,-15,12,-3,5,69,16,12,-1,-9,-15,1,11,9,69,4,18,6,2,-1,2,13,3,4,-10,-2,4,0,19]
private def star9RowM2FbArrRow4 : List ℤ := [22,-159,1,-1,0,1,-1,-1,4,-14,-12,2,-29,-19,-4,2,8,8,3,2,-9,-3,35,-3,225,8,32,-2,-29,6,13,-2,47,-6,10,-2,-8,2,2,2,12,24,-13,-25,3,5,-1,-3,-2,-1,14,26,1,3,12,-8,48,-122,10,-10,-11,6,8,-8,19,67,0,3,-3,11,-12,2,13,-11,-7,5,-3,-1,5,1,-2,-4,1,-17,4,24,2,3,0,-1,0,-15,13,57,10]
private def star9RowM2FbArrRow5 : List ℤ := [0,-1,23,-167,2,-22,-2,22,4,-14,-14,3,-4,2,-33,-22,-26,-25,-2,-3,-6,-1,2,10,12,38,3,7,-4,-6,4,-10,30,-128,8,-11,-5,9,40,-3,236,6,37,-3,33,-2,4,0,-34,7,-37,3,-4,2,5,-2,30,-6,8,-2,-1,2,9,0,3,11,-9,19,3,70,14,-2,-15,-3,1,3,-11,-8,-9,5,-2,10,1,-12,5,34,-21,8,-3,21,3,-17,1,17,2]
private def star9RowM2FbArrRow6 : List ℤ := [5,-20,5,-16,-1,16,0,-17,21,-146,-9,3,-12,-2,-8,1,31,30,6,6,-31,-22,17,0,70,21,13,2,-10,2,32,-2,194,-23,26,-5,-22,4,6,0,44,20,-47,-20,11,2,-5,-2,0,2,48,22,4,0,32,-8,194,-36,26,-7,-24,10,11,-9,15,51,-1,11,-7,29,-30,7,31,-12,-9,5,-5,1,16,3,-2,-14,1,-21,18,86,9,15,0,-9,0,-18,20,94,15]
private def star9RowM2FbArrRow7 : List ℤ := [159,-22,1,-1,-1,0,1,1,14,-4,12,-2,29,19,4,-2,3,2,8,8,9,3,-35,3,32,-2,225,8,29,-6,-13,2,10,-2,47,-6,8,-2,-2,-2,3,5,-1,-3,12,24,-13,-25,2,1,1,3,14,26,-12,8,10,-10,48,-122,11,-6,-8,8,67,19,0,11,-12,3,-3,13,2,11,5,-7,3,1,-2,-1,5,1,-4,17,-4,3,0,24,2,0,-1,15,-13,10,57]
private def star9RowM2FbArrRow8 : List ℤ := [1,0,167,-23,22,-2,-22,2,14,-4,14,-3,4,-2,33,22,-2,-3,-26,-25,6,1,-2,-10,3,7,12,38,4,6,-4,10,8,-11,30,-128,5,-9,-40,3,33,-2,4,0,236,6,37,-3,34,-7,-4,2,-37,3,-5,2,8,-2,30,-6,1,-2,-9,0,11,3,9,70,14,19,3,-15,-2,3,3,1,11,5,-2,-8,-9,1,10,12,-5,8,-3,34,-21,3,21,17,-1,2,17]
private def star9RowM2FbArrRow9 : List ℤ := [20,-5,16,-5,-16,1,17,0,146,-21,9,-3,12,2,8,-1,6,6,31,30,31,22,-17,0,13,2,70,21,10,-2,-32,2,26,-5,194,-23,22,-4,-6,0,11,2,-5,-2,44,20,-47,-20,0,-2,4,0,48,22,-32,8,26,-7,194,-36,24,-10,-11,9,51,15,1,29,-30,11,-7,31,7,12,5,-9,5,3,-2,1,16,1,-14,21,-18,15,0,86,9,0,-9,18,-20,15,94]
private def star9RowM2FbArrRow10 : List ℤ := [8,8,9,9,0,0,-4,-4,4,4,222,10,44,-6,48,-6,6,-1,-6,1,12,-3,13,23,-12,-23,12,23,45,-126,5,5,-4,-6,4,6,14,-1,14,23,-14,-24,1,1,14,24,-1,-1,49,-124,6,8,-6,-8,5,4,-4,-3,4,3,14,-8,-2,2,3,-3,2,4,-1,-4,1,-1,1,25,1,-1,26,1,0,-1,0,0,0,55,15,-14,-1,14,1,-9,9,58,16,-15,15]
private def star9RowM2FbArrRow11 : List ℤ := [-24,-24,0,0,8,8,3,3,-6,-6,13,36,30,-132,6,13,1,1,-1,-1,9,-2,233,9,35,-3,-35,3,29,-6,52,-8,13,-2,-13,2,7,-3,17,25,2,2,-14,-27,-2,-2,14,27,5,4,-2,-4,2,4,53,-127,12,-8,-12,8,11,-9,4,-4,-9,9,0,-2,5,2,-5,-1,1,34,-19,19,13,-7,-4,7,4,-13,13,18,26,5,2,-5,-2,-1,1,16,60,13,-13]
private def star9RowM2FbArrRow12 : List ℤ := [-1,-1,-28,-28,-26,-26,-3,-3,-3,-3,14,37,5,13,31,-137,3,-19,-3,19,9,-3,17,41,2,9,-2,-9,5,5,34,-133,5,-10,-5,10,9,-10,245,7,40,-3,38,-4,-40,3,-38,4,31,-6,4,0,-4,0,34,-8,5,-1,-5,1,5,-3,4,2,-1,1,-6,-11,-10,11,10,-1,1,15,-5,5,35,-21,3,21,-3,19,-19,16,37,4,-22,-4,22,-1,1,18,19,1,-1]
private def star9RowM2FbArrRow13 : List ℤ := [29,29,4,4,3,3,8,8,10,10,67,22,187,-23,19,-1,-1,-1,1,1,28,-6,44,20,-44,-20,44,20,187,-34,9,-2,-9,-1,9,1,28,-10,11,22,-8,-18,-2,-4,8,18,2,4,18,-7,-15,-27,15,27,14,-7,-14,3,14,-3,52,-125,-6,4,13,-13,2,3,-1,-3,1,6,-6,85,8,-8,25,-1,-14,1,14,-5,5,93,21,-21,-1,21,1,-2,2,58,32,-33,33]
private def star9RowM2FbArrRow14 : List ℤ := [4,4,33,33,-3,-3,-27,-27,7,7,72,22,18,0,196,-24,24,-3,-24,3,26,-6,11,23,-8,-24,8,24,21,6,12,-9,-6,6,6,-6,36,-133,45,20,-49,-19,4,0,49,19,-4,0,199,-38,38,0,-38,0,7,-2,-2,0,2,0,11,-12,-6,2,3,-3,4,14,-2,-14,2,-10,10,26,-1,1,87,8,14,-8,-14,4,-4,53,27,-22,-2,22,2,-20,20,93,20,-17,17]
private def star9RowM2FbArrRow15 : List ℤ := [-7,-7,-3,-3,31,31,7,7,-24,-24,11,37,13,3,12,2,-1,17,1,-17,29,-134,77,22,17,1,-17,-1,10,-2,199,-26,32,-2,-32,2,20,-8,50,21,6,0,-47,-21,-6,0,47,21,7,-2,-6,-3,6,3,199,-39,32,-8,-32,8,20,-10,4,-8,-9,9,2,-3,15,3,-15,0,0,32,-18,18,24,-10,-8,10,8,-31,31,21,89,18,8,-18,-8,0,0,21,97,22,-22]
private def star9RowM2FbArrRow16 : List ℤ := [11,11,7,7,7,7,32,32,31,31,39,26,40,-4,34,-5,-17,1,17,-1,166,-25,25,23,-25,-22,25,22,39,-11,24,-7,-28,2,28,-2,167,-31,21,24,-13,-21,-6,-3,13,21,6,3,17,-10,-51,-24,51,24,25,-8,-28,7,28,-7,171,-45,-6,4,13,-13,4,5,-1,-5,1,17,-17,68,8,-8,44,0,-35,0,35,-9,9,77,39,-41,0,41,0,9,-9,73,41,-46,46]
private def star9RowM2FbArr : Array (List ℤ) := #[
  star9RowM2FbArrRow0, star9RowM2FbArrRow1, star9RowM2FbArrRow2, star9RowM2FbArrRow3, star9RowM2FbArrRow4, star9RowM2FbArrRow5, star9RowM2FbArrRow6, star9RowM2FbArrRow7, star9RowM2FbArrRow8, star9RowM2FbArrRow9, star9RowM2FbArrRow10, star9RowM2FbArrRow11, star9RowM2FbArrRow12, star9RowM2FbArrRow13, star9RowM2FbArrRow14, star9RowM2FbArrRow15, star9RowM2FbArrRow16
]

private def star9RowM1IntArrRow0 : List ℤ := [-2,0,1,0,21,-104,19,-14,-19,14,-21,19,18,-102,14,-19,-15,13,-16,22,-258,-107,-105,-32]
private def star9RowM1IntArrRow1 : List ℤ := [2,0,-1,0,-21,104,-19,14,19,-14,21,-19,14,-19,18,-102,-16,22,-15,13,-105,-32,-258,-107]
private def star9RowM1IntArrRow2 : List ℤ := [-2,2,3,3,17,-15,35,-102,-16,25,-10,18,-23,105,-10,19,18,-18,15,-19,-111,-253,-30,-108]
private def star9RowM1IntArrRow3 : List ℤ := [2,-2,-3,-3,-17,15,-35,102,16,-25,10,-18,-10,19,-23,105,15,-19,18,-18,-30,-108,-111,-253]
private def star9RowM1IntArrRow4 : List ℤ := [34,3,-98,-35,-26,-10,33,11,-11,2,9,1,-302,-75,-112,-48,-57,87,-30,11,34,-31,16,-16]
private def star9RowM1IntArrRow5 : List ℤ := [31,-102,2,-26,-10,-1,7,2,-20,-21,18,22,-71,79,-26,14,-290,-117,-115,-47,0,1,-17,18]
private def star9RowM1IntArrRow6 : List ℤ := [34,-14,-16,-112,-16,1,33,2,-18,-6,29,25,-191,-179,-86,-75,-163,-255,-61,-122,53,-49,40,-42]
private def star9RowM1IntArrRow7 : List ℤ := [-34,-3,98,35,26,10,-33,-11,11,-2,-9,-1,-112,-48,-302,-75,-30,11,-57,87,16,-16,34,-31]
private def star9RowM1IntArrRow8 : List ℤ := [-31,102,-2,26,10,1,-7,-2,20,21,-18,-22,-26,14,-71,79,-115,-47,-290,-117,-17,18,0,1]
private def star9RowM1IntArrRow9 : List ℤ := [-34,14,16,112,16,-1,-33,-2,18,6,-29,-25,-86,-75,-191,-179,-61,-122,-163,-255,40,-42,53,-49]
private def star9RowM1IntArrRow10 : List ℤ := [-343,-93,-95,-37,-79,-11,80,31,-76,-16,78,34,46,6,-46,-6,44,6,-44,-6,0,-8,0,8]
private def star9RowM1IntArrRow11 : List ℤ := [-87,-12,81,29,-332,-87,-130,-48,-81,79,-12,32,-17,-5,17,5,-4,3,4,-3,36,18,-36,-18]
private def star9RowM1IntArrRow12 : List ℤ := [-89,79,-13,30,-94,82,-10,26,-316,-131,-133,-49,-6,-2,6,2,-11,-23,11,23,-7,-17,7,17]
private def star9RowM1IntArrRow13 : List ℤ := [-234,-69,-195,-64,-185,-68,-300,-84,-81,-4,-4,115,76,19,-76,-19,45,4,-45,-4,23,42,-23,-42]
private def star9RowM1IntArrRow14 : List ℤ := [-234,-190,-70,-62,-82,-3,-13,113,-185,-71,-267,-129,47,16,-47,-16,72,30,-72,-30,-14,-10,14,10]
private def star9RowM1IntArrRow15 : List ℤ := [-94,1,-1,113,-220,-186,-107,-74,-186,-263,-68,-122,-13,6,13,-6,-8,-17,8,17,49,42,-49,-42]
private def star9RowM1IntArrRow16 : List ℤ := [-209,-110,-113,-153,-161,-104,-211,-182,-128,-156,-172,-262,72,12,-72,-12,64,32,-64,-32,49,56,-49,-56]
private def star9RowM1IntArr : Array (List ℤ) := #[
  star9RowM1IntArrRow0, star9RowM1IntArrRow1, star9RowM1IntArrRow2, star9RowM1IntArrRow3, star9RowM1IntArrRow4, star9RowM1IntArrRow5, star9RowM1IntArrRow6, star9RowM1IntArrRow7, star9RowM1IntArrRow8, star9RowM1IntArrRow9, star9RowM1IntArrRow10, star9RowM1IntArrRow11, star9RowM1IntArrRow12, star9RowM1IntArrRow13, star9RowM1IntArrRow14, star9RowM1IntArrRow15, star9RowM1IntArrRow16
]

private def star9RowM1FbArrRow0 : List ℤ := [2,-20,-139,-14,12,2,-1,-15,-138,-15,13,-21,-18,-14,-1,-51,-51,-6,-5,19,16,259,17,104,3,105,30,-26,-26,-3,-3]
private def star9RowM1FbArrRow1 : List ℤ := [-2,20,139,14,-12,-2,1,15,-15,-138,-13,21,-14,-18,1,51,-6,-51,5,-19,17,104,16,259,-3,30,105,26,-3,-26,3]
private def star9RowM1FbArrRow2 : List ℤ := [-1,20,-14,-140,-14,2,-3,22,140,13,-15,-17,23,10,-1,-5,50,8,-42,14,-15,105,-18,31,30,260,102,-3,26,3,-24]
private def star9RowM1FbArrRow3 : List ℤ := [1,-20,14,140,14,-2,3,-22,13,140,15,17,10,23,1,5,8,50,42,-14,-18,31,-15,105,-30,102,260,3,3,26,24]
private def star9RowM1FbArrRow4 : List ℤ := [-137,0,1,-2,-10,-34,-48,-2,16,5,-12,26,302,112,-23,11,41,8,-6,5,62,-34,23,-18,-3,37,18,4,-74,0,-5]
private def star9RowM1FbArrRow5 : List ℤ := [-1,-144,-20,20,-10,-31,-2,-55,-51,-5,-7,10,71,26,-10,-6,-98,-3,4,22,287,7,114,13,-27,-5,-13,3,24,6,1]
private def star9RowM1FbArrRow6 : List ℤ := [-15,-11,15,-17,-125,-34,-14,-7,61,12,-53,16,191,86,-8,30,171,21,-18,18,162,-49,60,-39,2,54,36,24,158,19,-14]
private def star9RowM1FbArrRow7 : List ℤ := [137,0,-1,2,10,34,48,2,5,16,12,-26,112,302,23,-11,8,41,6,-5,23,-18,62,-34,3,18,37,-4,0,-74,5]
private def star9RowM1FbArrRow8 : List ℤ := [1,144,20,-20,10,31,2,55,-5,-51,7,-10,26,71,10,6,-3,-98,-4,-22,114,13,287,7,27,-13,-5,-3,6,24,-1]
private def star9RowM1FbArrRow9 : List ℤ := [15,11,-15,17,125,34,14,7,12,61,53,-16,86,191,8,-30,21,171,18,-18,60,-39,162,-49,-2,36,54,-24,19,158,14]
private def star9RowM1FbArrRow10 : List ℤ := [16,18,0,-8,8,343,38,42,5,-5,9,79,-46,46,-81,10,-10,10,13,80,-47,0,47,0,-75,4,-4,9,-7,7,6]
private def star9RowM1FbArrRow11 : List ℤ := [-48,0,16,6,-12,87,-102,19,2,-2,7,332,17,-17,23,44,11,-11,4,81,0,-38,0,38,9,-21,21,-74,4,-4,2]
private def star9RowM1FbArrRow12 : List ℤ := [-2,-56,-52,-6,-6,89,18,-106,-16,16,6,94,6,-6,10,-99,-5,5,-1,318,9,5,-9,-5,25,21,-21,26,4,-4,2]
private def star9RowM1FbArrRow13 : List ℤ := [58,8,6,16,20,234,164,18,-2,2,22,185,-76,76,153,7,-10,10,18,81,-45,-22,45,22,11,-43,43,7,-11,11,-73]
private def star9RowM1FbArrRow14 : List ℤ := [8,66,-6,-54,14,234,18,172,21,-21,20,82,-47,47,27,3,0,0,-97,183,-68,14,68,-14,161,12,-12,5,-2,2,-1]
private def star9RowM1FbArrRow15 : List ℤ := [-14,-6,62,14,-48,94,16,14,16,-16,-105,220,13,-13,8,173,30,-30,12,186,11,-53,-11,53,5,-40,40,160,24,-24,10]
private def star9RowM1FbArrRow16 : List ℤ := [22,14,14,64,62,209,36,29,-16,16,141,161,-72,72,28,17,-26,26,136,132,-70,-45,70,45,7,-58,58,17,-21,21,126]
private def star9RowM1FbArr : Array (List ℤ) := #[
  star9RowM1FbArrRow0, star9RowM1FbArrRow1, star9RowM1FbArrRow2, star9RowM1FbArrRow3, star9RowM1FbArrRow4, star9RowM1FbArrRow5, star9RowM1FbArrRow6, star9RowM1FbArrRow7, star9RowM1FbArrRow8, star9RowM1FbArrRow9, star9RowM1FbArrRow10, star9RowM1FbArrRow11, star9RowM1FbArrRow12, star9RowM1FbArrRow13, star9RowM1FbArrRow14, star9RowM1FbArrRow15, star9RowM1FbArrRow16
]

private def star9GramUArr : Array (Array ℤ) := #[
  #[227254, 29670, 30398, 7661, -12889, 36530, -46742, -1379, 3851, -5321, 604, -13527, 37698, -1723, 4466, -47047, -5691],
  #[29670, 227254, 7661, 30398, -1379, 3851, -5321, -12889, 36530, -46742, -604, 13527, -37698, 1723, -4466, 47047, 5691],
  #[30398, 7661, 228436, 28884, 13561, -36920, 48174, 929, -3715, 4071, 5601, -1920, 4356, -15070, 38393, -6245, -51118],
  #[7661, 30398, 28884, 228436, 929, -3715, 4071, 13561, -36920, 48174, -5601, 1920, -4356, 15070, -38393, 6245, 51118],
  #[-12889, -1379, 13561, 929, 224845, 12365, 69812, 31702, 2685, 13269, -11741, 34927, 2075, -43635, -7949, 17231, -25280],
  #[36530, 3851, -36920, -3715, 12365, 236147, 43712, 2685, 32854, 10753, -13970, 2057, 40331, -8066, -48701, 6385, -12964],
  #[-46742, -5321, 48174, 4071, 69812, 43712, 276632, 13269, 10753, 40354, -9496, 17454, 6329, -27308, -14892, 50241, -64889],
  #[-1379, -12889, 929, 13561, 31702, 2685, 13269, 224845, 12365, 69812, 11741, -34927, -2075, 43635, 7949, -17231, 25280],
  #[3851, 36530, -3715, -36920, 2685, 32854, 10753, 12365, 236147, 43712, 13970, -2057, -40331, 8066, 48701, -6385, 12964],
  #[-5321, -46742, 4071, 48174, 13269, 10753, 40354, 69812, 43712, 276632, 9496, -17454, -6329, 27308, 14892, -50241, 64889],
  #[604, -604, 5601, -5601, -11741, -13970, -9496, 11741, 13970, 9496, 222416, 13237, 13840, 66873, 72047, 11234, 39370],
  #[-13527, 13527, -1920, 1920, 34927, 2057, 17454, -34927, -2057, -17454, 13237, 233066, 17409, 44195, 11181, 76644, 24770],
  #[37698, -37698, 4356, -4356, 2075, 40331, 6329, -2075, -40331, -6329, 13840, 17409, 245268, 11204, 45251, 49885, 20837],
  #[-1723, 1723, -15070, 15070, -43635, -8066, -27308, 43635, 8066, 27308, 66873, 44195, 11204, 267850, 40776, 26416, 104010],
  #[4466, -4466, 38393, -38393, -7949, -48701, -14892, 7949, 48701, 14892, 72047, 11181, 45251, 40776, 279322, 22363, 74138],
  #[-47047, 47047, -6245, 6245, 17231, 6385, 50241, -17231, -6385, -50241, 11234, 76644, 49885, 26416, 22363, 282640, 57977],
  #[-5691, 5691, -51118, 51118, -25280, -12964, -64889, 25280, 12964, 64889, 39370, 24770, 20837, 104010, 74138, 57977, 321402]
]

private def star9GramM2Arr : Array (Array ℤ) := #[
  #[227910, 31396, 32157, 8668, -14184, 35576, -46969, -1851, 3978, -5973, 371, -14973, 36707, -2360, 4596, -47325, -6429],
  #[31396, 227910, 8668, 32157, -1851, 3978, -5973, -14184, 35576, -46969, -371, 14973, -36707, 2360, -4596, 47325, 6429],
  #[32157, 8668, 228816, 30524, 14950, -35580, 48395, 1132, -3972, 4561, 4159, -2509, 4306, -16668, 36295, -6996, -51547],
  #[8668, 32157, 30524, 228816, 1132, -3972, 4561, 14950, -35580, 48395, -4159, 2509, -4306, 16668, -36295, 6996, 51547],
  #[-14184, -1851, 14950, 1132, 229587, 15478, 79094, 33882, 3305, 16369, -14631, 34838, 1562, -46910, -11738, 18180, -30844],
  #[35576, 3978, -35580, -3972, 15478, 238155, 49895, 3305, 35110, 13243, -16317, 1658, 39162, -11844, -50220, 6279, -16961],
  #[-46969, -5973, 48395, 4561, 79094, 49895, 284458, 16369, 13243, 45208, -14115, 18417, 6034, -33163, -19722, 49574, -69220],
  #[-1851, -14184, 1132, 14950, 33882, 3305, 16369, 229587, 15478, 79094, 14631, -34838, -1562, 46910, 11738, -18180, 30844],
  #[3978, 35576, -3972, -35580, 3305, 35110, 13243, 15478, 238155, 49895, 16317, -1658, -39162, 11844, 50220, -6279, 16961],
  #[-5973, -46969, 4561, 48395, 16369, 13243, 45208, 79094, 49895, 284458, 14115, -18417, -6034, 33163, 19722, -49574, 69220],
  #[371, -371, 4159, -4159, -14631, -16317, -14115, 14631, 16317, 14115, 231796, 18283, 18816, 81964, 85986, 18753, 58796],
  #[-14973, 14973, -2509, 2509, 34838, 1658, 18417, -34838, -1658, -18417, 18283, 239786, 22150, 53131, 18662, 88296, 35808],
  #[36707, -36707, 4306, -4306, 1562, 39162, 6034, -1562, -39162, -6034, 18816, 22150, 249190, 18848, 53764, 58195, 30976],
  #[-2360, 2360, -16668, 16668, -46910, -11844, -33163, 46910, 11844, 33163, 81964, 53131, 18848, 286086, 60633, 38372, 129855],
  #[4596, -4596, 36295, -36295, -11738, -50220, -19722, 11738, 50220, 19722, 85986, 18662, 53764, 60633, 293336, 33153, 96433],
  #[-47325, 47325, -6996, 6996, 18180, 6279, 49574, -18180, -6279, -49574, 18753, 88296, 58195, 38372, 33153, 293418, 71912],
  #[-6429, 6429, -51547, 51547, -30844, -16961, -69220, 30844, 16961, 69220, 58796, 35808, 30976, 129855, 96433, 71912, 345046]
]

private def star9GramM1Arr : Array (Array ℤ) := #[
  #[253724, 94823, 95779, 55742, -17569, 19735, -37059, -12040, 4667, -17010, 1098, -19111, 20932, -14000, 6179, -38177, -18615],
  #[94823, 253724, 55742, 95779, -12040, 4667, -17010, -17569, 19735, -37059, -1098, 19111, -20932, 14000, -6179, 38177, 18615],
  #[95779, 55742, 254678, 93779, 17945, -20312, 38352, 11489, -4098, 15453, -71, -14923, 3552, -22192, 18925, -20669, -44974],
  #[55742, 95779, 93779, 254678, 11489, -4098, 15453, 17945, -20312, 38352, 71, 14923, -3552, 22192, -18925, 20669, 44974],
  #[-17569, -12040, 17945, 11489, 283047, 68136, 172552, 118028, 41871, 105754, -25773, 18468, 1312, -45738, -25441, 9404, -36332],
  #[19735, 4667, -20312, -4098, 68136, 281335, 152181, 41871, 113465, 94645, -24703, 2323, 21779, -24519, -46274, 6878, -29520],
  #[-37059, -17010, 38352, 15453, 172552, 152181, 381710, 105754, 94645, 184149, -29496, 8060, 4067, -41853, -37985, 23290, -64969],
  #[-12040, -17569, 11489, 17945, 118028, 41871, 105754, 283047, 68136, 172552, 25773, -18468, -1312, 45738, 25441, -9404, 36332],
  #[4667, 19735, -4098, -20312, 41871, 113465, 94645, 68136, 281335, 152181, 24703, -2323, -21779, 24519, 46274, -6878, 29520],
  #[-17010, -37059, 15453, 38352, 105754, 94645, 184149, 172552, 152181, 381710, 29496, -8060, -4067, 41853, 37985, -23290, 64969],
  #[1098, -1098, -71, 71, -25773, -24703, -29496, 25773, 24703, 29496, 327952, 94236, 96210, 224275, 224130, 105785, 204299],
  #[-19111, 19111, -14923, 14923, 18468, 2323, 8060, -18468, -2323, -8060, 94236, 320580, 98247, 197121, 105200, 214273, 181557],
  #[20932, -20932, 3552, -3552, 1312, 21779, 4067, -1312, -21779, -4067, 96210, 98247, 319090, 107241, 190104, 192131, 167733],
  #[-14000, 14000, -22192, 22192, -45738, -24519, -41853, 45738, 24519, 41853, 224275, 197121, 107241, 455668, 217226, 193906, 335446],
  #[6179, -6179, 18925, -18925, -25441, -46274, -37985, 25441, 46274, 37985, 224130, 105200, 190104, 217226, 448332, 177002, 308064],
  #[-38177, 38177, -20669, 20669, 9404, 6878, 23290, -9404, -6878, -23290, 105785, 214273, 192131, 193906, 177002, 432856, 283252],
  #[-18615, 18615, -44974, 44974, -36332, -29520, -64969, 36332, 29520, 64969, 204299, 181557, 167733, 335446, 308064, 283252, 564594]
]

private def star9GramU (i j : Fin 17) : ℤ := (star9GramUArr.getD i.val #[]).getD j.val 0
private def star9GramM2 (i j : Fin 17) : ℤ := (star9GramM2Arr.getD i.val #[]).getD j.val 0
private def star9GramM1 (i j : Fin 17) : ℤ := (star9GramM1Arr.getD i.val #[]).getD j.val 0

-- Linear-time O(N) `listDot` for blazing-fast kernel `decide` Gram verification!
private def listDot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + listDot as bs
  | _, _ => 0

private lemma listDot_append (a₁ a₂ b₁ b₂ : List ℤ) (h : a₁.length = b₁.length) :
    listDot (a₁ ++ a₂) (b₁ ++ b₂) = listDot a₁ b₁ + listDot a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
    cases b₁ with
    | nil => simp [listDot]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b₁ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, listDot]
      have hlen : xs.length = ys.length := by simpa using h
      rw [ih ys hlen]; ring

private lemma listDot_map {α : Type} (L : List α) (f g : α → ℤ) :
    listDot (L.map f) (L.map g) = (L.map fun x => f x * g x).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih => simp [listDot, ih]

private lemma listDot_eq_range (a b : List ℤ) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    listDot a b = ((List.range n).map fun t => a.getD t 0 * b.getD t 0).sum := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp_all [listDot]
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [listDot, List.getD_cons_zero]
        have hxs : xs.length = k := by simpa using ha
        have hys : ys.length = k := by simpa using hb
        rw [ih xs ys hxs hys]
        congr 2

private lemma star9GramU_symm : ∀ i j : Fin 17, star9GramU i j = star9GramU j i := by decide
private lemma star9GramM2_symm : ∀ i j : Fin 17, star9GramM2 i j = star9GramM2 j i := by decide
private lemma star9GramM1_symm : ∀ i j : Fin 17, star9GramM1 i j = star9GramM1 j i := by decide

set_option maxRecDepth 65536 in
private lemma star9FlowArr_lengths :
    ∀ i : Fin 17, (star9IntFlowArr.getD i.val #[]).toList.length = 216 ∧
      (star9FbFlowArr.getD i.val #[]).toList.length = 139 := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_0 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨0, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 0 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨0, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 0 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_1 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨1, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 1 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨1, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 1 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_2 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨2, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 2 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨2, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 2 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_3 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨3, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 3 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨3, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 3 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_4 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨4, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 4 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨4, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 4 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_5 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨5, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 5 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨5, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 5 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_6 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨6, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 6 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨6, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 6 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_7 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨7, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 7 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨7, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 7 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_8 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨8, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 8 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨8, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 8 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_9 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨9, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 9 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨9, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 9 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_10 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨10, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 10 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨10, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 10 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_11 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨11, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 11 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨11, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 11 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_12 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨12, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 12 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨12, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 12 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_13 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨13, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 13 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨13, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 13 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_14 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨14, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 14 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨14, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 14 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_15 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨15, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 15 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨15, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 15 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM2_check_16 :
    (intGroupsM2.flatMap fun grp =>
      (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow ⟨16, by decide⟩ s p).sum) =
      star9RowM2IntArr.getD 16 [] ∧
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow ⟨16, by decide⟩ e).sum) =
      star9RowM2FbArr.getD 16 [] := by decide

private lemma star9RowM2_check :
    ∀ i : Fin 17,
      (intGroupsM2.flatMap fun grp =>
        (List.finRange 24).map fun p => (grp.map fun s => star9IntFlow i s p).sum) =
        star9RowM2IntArr.getD i.val [] ∧
      ((List.finRange 95).map fun gi =>
        ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow i e).sum) =
        star9RowM2FbArr.getD i.val [] := by
  intro i; fin_cases i
  · exact star9RowM2_check_0
  · exact star9RowM2_check_1
  · exact star9RowM2_check_2
  · exact star9RowM2_check_3
  · exact star9RowM2_check_4
  · exact star9RowM2_check_5
  · exact star9RowM2_check_6
  · exact star9RowM2_check_7
  · exact star9RowM2_check_8
  · exact star9RowM2_check_9
  · exact star9RowM2_check_10
  · exact star9RowM2_check_11
  · exact star9RowM2_check_12
  · exact star9RowM2_check_13
  · exact star9RowM2_check_14
  · exact star9RowM2_check_15
  · exact star9RowM2_check_16

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_0 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨0, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 0 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨0, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 0 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_1 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨1, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 1 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨1, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 1 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_2 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨2, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 2 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨2, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 2 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_3 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨3, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 3 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨3, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 3 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_4 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨4, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 4 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨4, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 4 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_5 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨5, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 5 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨5, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 5 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_6 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨6, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 6 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨6, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 6 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_7 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨7, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 7 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨7, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 7 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_8 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨8, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 8 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨8, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 8 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_9 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨9, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 9 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨9, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 9 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_10 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨10, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 10 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨10, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 10 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_11 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨11, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 11 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨11, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 11 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_12 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨12, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 12 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨12, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 12 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_13 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨13, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 13 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨13, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 13 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_14 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨14, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 14 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨14, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 14 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_15 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨15, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 15 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨15, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 15 [] := by decide

set_option maxRecDepth 65536 in
private lemma star9RowM1_check_16 :
    ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow ⟨16, by decide⟩ s p).sum) =
      star9RowM1IntArr.getD 16 [] ∧
    ((List.finRange 31).map fun m =>
      ((fbGroupsM1Arr.getD m.val []).map fun e => star9FbFlow ⟨16, by decide⟩ e).sum) =
      star9RowM1FbArr.getD 16 [] := by decide

private lemma star9RowM1_check :
    ∀ i : Fin 17,
      ((List.finRange 24).map fun p => ((List.finRange 9).map fun s => star9IntFlow i s p).sum) =
        star9RowM1IntArr.getD i.val [] ∧
      ((List.finRange 31).map fun k =>
        ((fbGroupsM1Arr.getD k.val []).map fun e => star9FbFlow i e).sum) =
        star9RowM1FbArr.getD i.val [] := by
  intro i; fin_cases i
  · exact star9RowM1_check_0
  · exact star9RowM1_check_1
  · exact star9RowM1_check_2
  · exact star9RowM1_check_3
  · exact star9RowM1_check_4
  · exact star9RowM1_check_5
  · exact star9RowM1_check_6
  · exact star9RowM1_check_7
  · exact star9RowM1_check_8
  · exact star9RowM1_check_9
  · exact star9RowM1_check_10
  · exact star9RowM1_check_11
  · exact star9RowM1_check_12
  · exact star9RowM1_check_13
  · exact star9RowM1_check_14
  · exact star9RowM1_check_15
  · exact star9RowM1_check_16

set_option maxRecDepth 65536 in
private lemma star9GramU_check_0 :
    (List.finRange 17).all (fun j =>
      if j.val < 0 then true else
      listDot (star9IntFlowArr.getD 0 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 0 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨0, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_1 :
    (List.finRange 17).all (fun j =>
      if j.val < 1 then true else
      listDot (star9IntFlowArr.getD 1 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 1 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨1, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_2 :
    (List.finRange 17).all (fun j =>
      if j.val < 2 then true else
      listDot (star9IntFlowArr.getD 2 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 2 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨2, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_3 :
    (List.finRange 17).all (fun j =>
      if j.val < 3 then true else
      listDot (star9IntFlowArr.getD 3 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 3 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨3, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_4 :
    (List.finRange 17).all (fun j =>
      if j.val < 4 then true else
      listDot (star9IntFlowArr.getD 4 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 4 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨4, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_5 :
    (List.finRange 17).all (fun j =>
      if j.val < 5 then true else
      listDot (star9IntFlowArr.getD 5 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 5 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨5, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_6 :
    (List.finRange 17).all (fun j =>
      if j.val < 6 then true else
      listDot (star9IntFlowArr.getD 6 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 6 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨6, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_7 :
    (List.finRange 17).all (fun j =>
      if j.val < 7 then true else
      listDot (star9IntFlowArr.getD 7 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 7 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨7, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_8 :
    (List.finRange 17).all (fun j =>
      if j.val < 8 then true else
      listDot (star9IntFlowArr.getD 8 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 8 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨8, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_9 :
    (List.finRange 17).all (fun j =>
      if j.val < 9 then true else
      listDot (star9IntFlowArr.getD 9 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 9 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨9, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_10 :
    (List.finRange 17).all (fun j =>
      if j.val < 10 then true else
      listDot (star9IntFlowArr.getD 10 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 10 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨10, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_11 :
    (List.finRange 17).all (fun j =>
      if j.val < 11 then true else
      listDot (star9IntFlowArr.getD 11 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 11 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨11, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_12 :
    (List.finRange 17).all (fun j =>
      if j.val < 12 then true else
      listDot (star9IntFlowArr.getD 12 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 12 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨12, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_13 :
    (List.finRange 17).all (fun j =>
      if j.val < 13 then true else
      listDot (star9IntFlowArr.getD 13 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 13 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨13, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_14 :
    (List.finRange 17).all (fun j =>
      if j.val < 14 then true else
      listDot (star9IntFlowArr.getD 14 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 14 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨14, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_15 :
    (List.finRange 17).all (fun j =>
      if j.val < 15 then true else
      listDot (star9IntFlowArr.getD 15 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 15 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨15, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramU_check_16 :
    (List.finRange 17).all (fun j =>
      if j.val < 16 then true else
      listDot (star9IntFlowArr.getD 16 #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD 16 #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU ⟨16, by decide⟩ j) = true := by decide

private lemma star9GramU_check_all :
    ∀ i : Fin 17, (List.finRange 17).all (fun j =>
      if j.val < i.val then true else
      listDot (star9IntFlowArr.getD i.val #[]).toList (star9IntFlowArr.getD j.val #[]).toList +
      listDot (star9FbFlowArr.getD i.val #[]).toList (star9FbFlowArr.getD j.val #[]).toList ==
        star9GramU i j) = true := by
  intro i; fin_cases i
  · exact star9GramU_check_0
  · exact star9GramU_check_1
  · exact star9GramU_check_2
  · exact star9GramU_check_3
  · exact star9GramU_check_4
  · exact star9GramU_check_5
  · exact star9GramU_check_6
  · exact star9GramU_check_7
  · exact star9GramU_check_8
  · exact star9GramU_check_9
  · exact star9GramU_check_10
  · exact star9GramU_check_11
  · exact star9GramU_check_12
  · exact star9GramU_check_13
  · exact star9GramU_check_14
  · exact star9GramU_check_15
  · exact star9GramU_check_16

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_0 :
    (List.finRange 17).all (fun j =>
      if j.val < 0 then true else
      listDot (star9RowM2IntArr.getD 0 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 0 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨0, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_1 :
    (List.finRange 17).all (fun j =>
      if j.val < 1 then true else
      listDot (star9RowM2IntArr.getD 1 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 1 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨1, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_2 :
    (List.finRange 17).all (fun j =>
      if j.val < 2 then true else
      listDot (star9RowM2IntArr.getD 2 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 2 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨2, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_3 :
    (List.finRange 17).all (fun j =>
      if j.val < 3 then true else
      listDot (star9RowM2IntArr.getD 3 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 3 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨3, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_4 :
    (List.finRange 17).all (fun j =>
      if j.val < 4 then true else
      listDot (star9RowM2IntArr.getD 4 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 4 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨4, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_5 :
    (List.finRange 17).all (fun j =>
      if j.val < 5 then true else
      listDot (star9RowM2IntArr.getD 5 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 5 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨5, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_6 :
    (List.finRange 17).all (fun j =>
      if j.val < 6 then true else
      listDot (star9RowM2IntArr.getD 6 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 6 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨6, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_7 :
    (List.finRange 17).all (fun j =>
      if j.val < 7 then true else
      listDot (star9RowM2IntArr.getD 7 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 7 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨7, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_8 :
    (List.finRange 17).all (fun j =>
      if j.val < 8 then true else
      listDot (star9RowM2IntArr.getD 8 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 8 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨8, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_9 :
    (List.finRange 17).all (fun j =>
      if j.val < 9 then true else
      listDot (star9RowM2IntArr.getD 9 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 9 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨9, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_10 :
    (List.finRange 17).all (fun j =>
      if j.val < 10 then true else
      listDot (star9RowM2IntArr.getD 10 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 10 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨10, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_11 :
    (List.finRange 17).all (fun j =>
      if j.val < 11 then true else
      listDot (star9RowM2IntArr.getD 11 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 11 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨11, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_12 :
    (List.finRange 17).all (fun j =>
      if j.val < 12 then true else
      listDot (star9RowM2IntArr.getD 12 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 12 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨12, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_13 :
    (List.finRange 17).all (fun j =>
      if j.val < 13 then true else
      listDot (star9RowM2IntArr.getD 13 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 13 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨13, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_14 :
    (List.finRange 17).all (fun j =>
      if j.val < 14 then true else
      listDot (star9RowM2IntArr.getD 14 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 14 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨14, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_15 :
    (List.finRange 17).all (fun j =>
      if j.val < 15 then true else
      listDot (star9RowM2IntArr.getD 15 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 15 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨15, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM2_check_16 :
    (List.finRange 17).all (fun j =>
      if j.val < 16 then true else
      listDot (star9RowM2IntArr.getD 16 []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD 16 []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 ⟨16, by decide⟩ j) = true := by decide

private lemma star9GramM2_check_all :
    ∀ i : Fin 17, (List.finRange 17).all (fun j =>
      if j.val < i.val then true else
      listDot (star9RowM2IntArr.getD i.val []) (star9RowM2IntArr.getD j.val []) +
      listDot (star9RowM2FbArr.getD i.val []) (star9RowM2FbArr.getD j.val []) ==
        star9GramM2 i j) = true := by
  intro i; fin_cases i
  · exact star9GramM2_check_0
  · exact star9GramM2_check_1
  · exact star9GramM2_check_2
  · exact star9GramM2_check_3
  · exact star9GramM2_check_4
  · exact star9GramM2_check_5
  · exact star9GramM2_check_6
  · exact star9GramM2_check_7
  · exact star9GramM2_check_8
  · exact star9GramM2_check_9
  · exact star9GramM2_check_10
  · exact star9GramM2_check_11
  · exact star9GramM2_check_12
  · exact star9GramM2_check_13
  · exact star9GramM2_check_14
  · exact star9GramM2_check_15
  · exact star9GramM2_check_16

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_0 :
    (List.finRange 17).all (fun j =>
      if j.val < 0 then true else
      listDot (star9RowM1IntArr.getD 0 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 0 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨0, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_1 :
    (List.finRange 17).all (fun j =>
      if j.val < 1 then true else
      listDot (star9RowM1IntArr.getD 1 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 1 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨1, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_2 :
    (List.finRange 17).all (fun j =>
      if j.val < 2 then true else
      listDot (star9RowM1IntArr.getD 2 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 2 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨2, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_3 :
    (List.finRange 17).all (fun j =>
      if j.val < 3 then true else
      listDot (star9RowM1IntArr.getD 3 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 3 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨3, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_4 :
    (List.finRange 17).all (fun j =>
      if j.val < 4 then true else
      listDot (star9RowM1IntArr.getD 4 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 4 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨4, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_5 :
    (List.finRange 17).all (fun j =>
      if j.val < 5 then true else
      listDot (star9RowM1IntArr.getD 5 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 5 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨5, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_6 :
    (List.finRange 17).all (fun j =>
      if j.val < 6 then true else
      listDot (star9RowM1IntArr.getD 6 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 6 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨6, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_7 :
    (List.finRange 17).all (fun j =>
      if j.val < 7 then true else
      listDot (star9RowM1IntArr.getD 7 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 7 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨7, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_8 :
    (List.finRange 17).all (fun j =>
      if j.val < 8 then true else
      listDot (star9RowM1IntArr.getD 8 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 8 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨8, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_9 :
    (List.finRange 17).all (fun j =>
      if j.val < 9 then true else
      listDot (star9RowM1IntArr.getD 9 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 9 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨9, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_10 :
    (List.finRange 17).all (fun j =>
      if j.val < 10 then true else
      listDot (star9RowM1IntArr.getD 10 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 10 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨10, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_11 :
    (List.finRange 17).all (fun j =>
      if j.val < 11 then true else
      listDot (star9RowM1IntArr.getD 11 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 11 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨11, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_12 :
    (List.finRange 17).all (fun j =>
      if j.val < 12 then true else
      listDot (star9RowM1IntArr.getD 12 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 12 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨12, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_13 :
    (List.finRange 17).all (fun j =>
      if j.val < 13 then true else
      listDot (star9RowM1IntArr.getD 13 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 13 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨13, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_14 :
    (List.finRange 17).all (fun j =>
      if j.val < 14 then true else
      listDot (star9RowM1IntArr.getD 14 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 14 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨14, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_15 :
    (List.finRange 17).all (fun j =>
      if j.val < 15 then true else
      listDot (star9RowM1IntArr.getD 15 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 15 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨15, by decide⟩ j) = true := by decide

set_option maxRecDepth 65536 in
private lemma star9GramM1_check_16 :
    (List.finRange 17).all (fun j =>
      if j.val < 16 then true else
      listDot (star9RowM1IntArr.getD 16 []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD 16 []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 ⟨16, by decide⟩ j) = true := by decide

private lemma star9GramM1_check_all :
    ∀ i : Fin 17, (List.finRange 17).all (fun j =>
      if j.val < i.val then true else
      listDot (star9RowM1IntArr.getD i.val []) (star9RowM1IntArr.getD j.val []) +
      listDot (star9RowM1FbArr.getD i.val []) (star9RowM1FbArr.getD j.val []) ==
        star9GramM1 i j) = true := by
  intro i; fin_cases i
  · exact star9GramM1_check_0
  · exact star9GramM1_check_1
  · exact star9GramM1_check_2
  · exact star9GramM1_check_3
  · exact star9GramM1_check_4
  · exact star9GramM1_check_5
  · exact star9GramM1_check_6
  · exact star9GramM1_check_7
  · exact star9GramM1_check_8
  · exact star9GramM1_check_9
  · exact star9GramM1_check_10
  · exact star9GramM1_check_11
  · exact star9GramM1_check_12
  · exact star9GramM1_check_13
  · exact star9GramM1_check_14
  · exact star9GramM1_check_15
  · exact star9GramM1_check_16

private lemma array_getD_eq_toList_getD (a : Array ℤ) (t : ℕ) :
    a.getD t 0 = a.toList.getD t 0 := by
  rcases a with ⟨xs⟩
  by_cases h : t < xs.length <;> simp [Array.getD, List.getD, h]

private lemma star9GramU_eq_le {i j : Fin 17} (hij : i.val ≤ j.val) :
    (∑ s : Fin 9, ∑ p : Fin 24, star9IntFlow i s p * star9IntFlow j s p) +
    (∑ e : Fin 139, star9FbFlow i e * star9FbFlow j e) = star9GramU i j := by
  have hchk := List.all_eq_true.mp (star9GramU_check_all i) j (List.mem_finRange j)
  have hnotlt : ¬ j.val < i.val := by omega
  simp only [hnotlt, ↓reduceIte, beq_iff_eq] at hchk
  rw [listDot_eq_range _ _ 216 (star9FlowArr_lengths i).1 (star9FlowArr_lengths j).1,
      listDot_eq_range _ _ 139 (star9FlowArr_lengths i).2 (star9FlowArr_lengths j).2] at hchk
  have hint : (∑ s : Fin 9, ∑ p : Fin 24, star9IntFlow i s p * star9IntFlow j s p) =
      ((List.range 216).map fun t => ((star9IntFlowArr.getD i.val #[]).toList.getD t 0) *
        ((star9IntFlowArr.getD j.val #[]).toList.getD t 0)).sum := by
    have hidx : ∀ (f : ℕ → ℤ),
        (∑ s : Fin 9, ∑ p : Fin 24, f (24 * s.val + p.val)) = ((List.range 216).map f).sum := by
      intro f
      have h1 : (∑ s : Fin 9, ∑ p : Fin 24, f (24 * s.val + p.val)) =
          ∑ x : Fin 9 × Fin 24, f (24 * x.1.val + x.2.val) :=
        (Fintype.sum_prod_type (fun x : Fin 9 × Fin 24 => f (24 * x.1.val + x.2.val))).symm
      rw [h1]
      have h2 : ((List.range 216).map f).sum = ∑ t : Fin 216, f t.val := by
        rw [Fin.sum_univ_def, List.finRange_eq_pmap_range]
        simp [List.map_pmap]
      rw [h2]
      refine Fintype.sum_equiv (finProdFinEquiv (m := 9) (n := 24)) _ _ fun x => ?_
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    have hpt : ∀ (s : Fin 9) (p : Fin 24),
        star9IntFlow i s p * star9IntFlow j s p =
        ((star9IntFlowArr.getD i.val #[]).toList.getD (24 * s.val + p.val) 0) *
        ((star9IntFlowArr.getD j.val #[]).toList.getD (24 * s.val + p.val) 0) := fun s p => by
      simp only [star9IntFlow, array_getD_eq_toList_getD]
    simp_rw [hpt]
    exact hidx (fun t => ((star9IntFlowArr.getD i.val #[]).toList.getD t 0) *
      ((star9IntFlowArr.getD j.val #[]).toList.getD t 0))
  have hfb : (∑ e : Fin 139, star9FbFlow i e * star9FbFlow j e) =
      ((List.range 139).map fun e => ((star9FbFlowArr.getD i.val #[]).toList.getD e 0) *
        ((star9FbFlowArr.getD j.val #[]).toList.getD e 0)).sum := by
    rw [Fin.sum_univ_def, List.finRange_eq_pmap_range]
    simp [star9FbFlow, List.map_pmap]
  rw [hint, hfb]; exact hchk

private lemma star9GramU_eq (i j : Fin 17) :
    (∑ s : Fin 9, ∑ p : Fin 24, star9IntFlow i s p * star9IntFlow j s p) +
    (∑ e : Fin 139, star9FbFlow i e * star9FbFlow j e) = star9GramU i j := by
  by_cases hij : i.val ≤ j.val
  · exact star9GramU_eq_le hij
  · have hji : j.val ≤ i.val := by omega
    rw [star9GramU_symm i j, ← star9GramU_eq_le hji]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => mul_comm _ _
    · refine Finset.sum_congr rfl fun e _ => mul_comm _ _

private lemma listDot_flatMap_fin24 (Ls : List (List (Fin 9))) (f g : List (Fin 9) → Fin 24 → ℤ) :
    listDot (Ls.flatMap fun grp => (List.finRange 24).map (f grp))
            (Ls.flatMap fun grp => (List.finRange 24).map (g grp)) =
    (Ls.map fun grp => ((List.finRange 24).map fun p => f grp p * g grp p).sum).sum := by
  induction Ls with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [listDot_append _ _ _ _ (by simp), listDot_map, ih]

private lemma star9GramM2_eq_le {i j : Fin 17} (hij : i.val ≤ j.val) :
    (intGroupsM2.map fun grp =>
      ∑ p : Fin 24, (grp.map fun s => star9IntFlow i s p).sum *
        (grp.map fun s => star9IntFlow j s p).sum).sum +
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow i e).sum *
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow j e).sum).sum = star9GramM2 i j := by
  have hchk := List.all_eq_true.mp (star9GramM2_check_all i) j (List.mem_finRange j)
  have hnotlt : ¬ j.val < i.val := by omega
  simp only [hnotlt, ↓reduceIte, beq_iff_eq] at hchk
  rw [← (star9RowM2_check i).1, ← (star9RowM2_check j).1,
      ← (star9RowM2_check i).2, ← (star9RowM2_check j).2,
      listDot_flatMap_fin24, listDot_map] at hchk
  have hsum24 : ∀ (g : Fin 24 → ℤ), (∑ p : Fin 24, g p) = ((List.finRange 24).map g).sum :=
    fun g => Fin.sum_univ_def g
  simp_rw [hsum24]
  exact hchk

private lemma star9GramM2_eq (i j : Fin 17) :
    (intGroupsM2.map fun grp =>
      ∑ p : Fin 24, (grp.map fun s => star9IntFlow i s p).sum *
        (grp.map fun s => star9IntFlow j s p).sum).sum +
    ((List.finRange 95).map fun gi =>
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow i e).sum *
      ((fbGroupsM2Arr.getD gi.val []).map fun e => star9FbFlow j e).sum).sum = star9GramM2 i j := by
  by_cases hij : i.val ≤ j.val
  · exact star9GramM2_eq_le hij
  · have hji : j.val ≤ i.val := by omega
    rw [star9GramM2_symm i j, ← star9GramM2_eq_le hji]
    congr 1
    · congr 1; exact List.map_congr_left fun grp _ => Finset.sum_congr rfl fun p _ => mul_comm _ _
    · congr 1; exact List.map_congr_left fun gi _ => mul_comm _ _

private lemma star9GramM1_eq_le {i j : Fin 17} (hij : i.val ≤ j.val) :
    (∑ p : Fin 24, (∑ s : Fin 9, star9IntFlow i s p) * (∑ s : Fin 9, star9IntFlow j s p)) +
    (∑ k : Fin 31, ((fbGroupsM1Arr.getD k.val []).map fun e => star9FbFlow i e).sum *
      ((fbGroupsM1Arr.getD k.val []).map fun e => star9FbFlow j e).sum) = star9GramM1 i j := by
  have hchk := List.all_eq_true.mp (star9GramM1_check_all i) j (List.mem_finRange j)
  have hnotlt : ¬ j.val < i.val := by omega
  simp only [hnotlt, ↓reduceIte, beq_iff_eq] at hchk
  rw [← (star9RowM1_check i).1, ← (star9RowM1_check j).1,
      ← (star9RowM1_check i).2, ← (star9RowM1_check j).2,
      listDot_map, listDot_map] at hchk
  simp only [Fin.sum_univ_def]
  exact hchk

private lemma star9GramM1_eq (i j : Fin 17) :
    (∑ p : Fin 24, (∑ s : Fin 9, star9IntFlow i s p) * (∑ s : Fin 9, star9IntFlow j s p)) +
    (∑ k : Fin 31, ((fbGroupsM1Arr.getD k.val []).map fun e => star9FbFlow i e).sum *
      ((fbGroupsM1Arr.getD k.val []).map fun e => star9FbFlow j e).sum) = star9GramM1 i j := by
  by_cases hij : i.val ≤ j.val
  · exact star9GramM1_eq_le hij
  · have hji : j.val ≤ i.val := by omega
    rw [star9GramM1_symm i j, ← star9GramM1_eq_le hji]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    · refine Finset.sum_congr rfl fun k _ => mul_comm _ _

-- `M = 1` boundary grouping specs (`fbGroupsM1Arr` partitions `Fin 139` by `star9FbK e = k`):
set_option maxRecDepth 65536 in
private lemma star9_M1_nodup : ∀ k : Fin 31, (fbGroupsM1Arr.getD k.val []).Nodup := by decide
set_option maxRecDepth 65536 in
private lemma star9_M1_cover : ∀ e : Fin 139, e ∈ fbGroupsM1Arr.getD (star9FbK e).val [] := by decide
set_option maxRecDepth 65536 in
private lemma star9_M1_sound : ∀ k : Fin 31, ∀ e ∈ fbGroupsM1Arr.getD k.val [], star9FbK e = k := by decide
private lemma star9_M1_mem_iff (k : Fin 31) (e : Fin 139) :
    e ∈ fbGroupsM1Arr.getD k.val [] ↔ star9FbK e = k :=
  ⟨star9_M1_sound k e, fun h => h ▸ star9_M1_cover e⟩

-- Plaquette-plaquette and plaquette-chord Gram entries + `decide` bounds!
private def gramPlaqPlaq (G : Fin 17 → Fin 17 → ℤ) (p : Fin 24) : ℤ :=
  let ch := plaqChordsArr.getD p.val []
  (ch.map fun t1 => (ch.map fun t2 => t1.2 * t2.2 * G t1.1 t2.1).sum).sum

private def gramPlaqChord (G : Fin 17 → Fin 17 → ℤ) (p : Fin 24) (a : Fin 17) : ℤ :=
  let ch := plaqChordsArr.getD p.val []
  (ch.map fun t1 => t1.2 * G t1.1 a).sum

private def covDet3GramInt (G : Fin 17 → Fin 17 → ℤ) (p : Fin 24) (a b : Fin 17) : ℤ :=
  let g00 := gramPlaqPlaq G p
  let g11 := G a a
  let g22 := G b b
  let g01 := gramPlaqChord G p a
  let g02 := gramPlaqChord G p b
  let g12 := G a b
  g00 * (g11 * g22 - g12 * g12) - g01 * (g01 * g22 - g12 * g02) + g02 * (g01 * g12 - g11 * g02)

private lemma gramPlaqPlaq_eq (G : Fin 17 → Fin 17 → ℤ) (p : Fin 24) :
    gramPlaqPlaq G p = ∑ i : Fin 17, ∑ j : Fin 17, (q4D1BFS p i : ℤ) * (q4D1BFS p j : ℤ) * G i j := by
  unfold gramPlaqPlaq
  have hrow := list_sparse_sum_eq_finset (plaqChordsArr.getD p.val []) (fun i => q4D1BFS p i)
    (fun i => ∑ j : Fin 17, (q4D1BFS p j : ℤ) * G i j) (star9_geometry_and_sparse_spec.2.2.1 p).2
  have hinner : ∀ t1 : Fin 17 × ℤ,
      ((plaqChordsArr.getD p.val []).map fun t2 => t1.2 * t2.2 * G t1.1 t2.1).sum =
      t1.2 * ∑ j : Fin 17, (q4D1BFS p j : ℤ) * G t1.1 j := by
    intro t1
    have h2 := list_sparse_sum_eq_finset (plaqChordsArr.getD p.val []) (fun j => q4D1BFS p j)
      (fun j => G t1.1 j) (star9_geometry_and_sparse_spec.2.2.1 p).2
    rw [← h2]
    have hmul : ∀ (L : List (Fin 17 × ℤ)),
        (L.map fun t2 => t1.2 * t2.2 * G t1.1 t2.1).sum =
        t1.2 * (L.map fun t2 => t2.2 * G t1.1 t2.1).sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih => simp [ih]; ring
    exact hmul _
  simp_rw [hinner]
  rw [hrow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma gramPlaqChord_eq (G : Fin 17 → Fin 17 → ℤ) (p : Fin 24) (a : Fin 17) :
    gramPlaqChord G p a = ∑ i : Fin 17, (q4D1BFS p i : ℤ) * G i a := by
  unfold gramPlaqChord
  exact list_sparse_sum_eq_finset (plaqChordsArr.getD p.val []) (fun i => q4D1BFS p i)
    (fun i => G i a) (star9_geometry_and_sparse_spec.2.2.1 p).2

-- Exact `decide` verification of ALL plaquette diagonal sums (`M = 1`, `M = 2`, `M ≥ 3`)!
private lemma star9Gram_plaq_bounds_allM :
    (∀ p : Fin 24, 6000 * gramPlaqPlaq star9GramU p ≤ 3001 * 1000000) ∧
    (6 * ((List.finRange 24).map fun p => gramPlaqPlaq star9GramU p).sum ≤ 50 * 1000000) ∧
    (36 * ((List.finRange 24).map fun p => (gramPlaqPlaq star9GramU p) ^ 2).sum ≤ 110 * 1000000000000) ∧
    (∀ p : Fin 24, 6000 * gramPlaqPlaq star9GramM2 p ≤ 3001 * 1000000) ∧
    (6 * ((List.finRange 24).map fun p => gramPlaqPlaq star9GramM2 p).sum ≤ 50 * 1000000) ∧
    (36 * ((List.finRange 24).map fun p => (gramPlaqPlaq star9GramM2 p) ^ 2).sum ≤ 110 * 1000000000000) ∧
    (∀ p : Fin 24, 6000 * gramPlaqPlaq star9GramM1 p ≤ 3001 * 1000000) ∧
    (6 * ((List.finRange 24).map fun p => gramPlaqPlaq star9GramM1 p).sum ≤ 50 * 1000000) ∧
    (36 * ((List.finRange 24).map fun p => (gramPlaqPlaq star9GramM1 p) ^ 2).sum ≤ 110 * 1000000000000) := by
  decide

-- Exact `decide` verification of ALL `42` active `(p, a, b)` `3 × 3` Gram determinants for `M ≥ 3` (`≤ 459`) and `M = 2` (`≤ 504`)!
private lemma star9Gram_42_det_bounds :
    (∀ p : Fin 24, p ∈ q4FourChordPlaqs →
      ∀ t1 ∈ plaqChordsArr.getD p.val [], ∀ t2 ∈ plaqChordsArr.getD p.val [],
        t1.1 ≠ t2.1 → 144 * covDet3GramInt star9GramU p t1.1 t2.1 ≤ 459 * 10000000000000000) ∧
    (∀ p : Fin 24, p ∈ q4FourChordPlaqs →
      ∀ t1 ∈ plaqChordsArr.getD p.val [], ∀ t2 ∈ plaqChordsArr.getD p.val [],
        t1.1 ≠ t2.1 → 144 * covDet3GramInt star9GramM2 p t1.1 t2.1 ≤ 504 * 10000000000000000) := by
  decide


/-! ### Real-Valued `Star₉` Wrapped Divergence & Energy Identities for Arbitrary `w : Fin 17 → ℝ` -/

private def star9LinIntFlow (w : Fin 17 → ℝ) (s : Fin 9) (p : Fin 24) : ℝ :=
  ∑ c : Fin 17, w c * (star9IntFlow c s p : ℝ)

private def star9LinFbFlow (w : Fin 17 → ℝ) (e : Fin 139) : ℝ :=
  ∑ c : Fin 17, w c * (star9FbFlow c e : ℝ)

private def blockLocalVec {M : ℕ+} (y₀ : Site M) (w : Fin 17 → ℝ) : Site M → Fin 17 → ℝ :=
  fun y c => if y = y₀ then w c else 0

private lemma star9_lincomb_wrapped_divergence (M : ℕ+) (y₀ : Site M) (w : Fin 17 → ℝ)
    (v : Site M → Fin 17 → ℝ) :
    blockVecInner M (blockLocalVec y₀ w) v =
    (∑ y : Site M, ∑ p : Fin 24,
      ((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then star9LinIntFlow w s p else 0) / 1000) *
      (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)) +
    (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
      ((∑ e : Fin 139,
          if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
          then star9LinFbFlow w e else 0) / 1000) *
      (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
       optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) := by
  symm
  have hint_swap :
      (∑ y : Site M, ∑ p : Fin 24,
        ((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then star9LinIntFlow w s p else 0) / 1000) *
        (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)) =
      ∑ c : Fin 17, w c * (∑ y : Site M, ∑ p : Fin 24,
        ((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow c s p : ℝ) else 0) / 1000) *
        (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)) := by
    have hpt (y : Site M) (p : Fin 24) :
        ((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then star9LinIntFlow w s p else 0) / 1000) *
        (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i) =
        ∑ c : Fin 17, w c *
          (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow c s p : ℝ) else 0) / 1000) *
          (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)) := by
      have hs : (∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then star9LinIntFlow w s p else 0) =
          ∑ c : Fin 17, w c * (∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow c s p : ℝ) else 0) := by
        have hif (s : Fin 9) :
            (if shiftBlockSite M y₀ (star9Off s) = y then star9LinIntFlow w s p else 0) =
            ∑ c : Fin 17, if shiftBlockSite M y₀ (star9Off s) = y then w c * (star9IntFlow c s p : ℝ) else 0 := by
          split_ifs <;> simp [star9LinIntFlow]
        simp_rw [hif]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [hs, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hpt]
    calc (∑ y : Site M, ∑ p : Fin 24, ∑ c : Fin 17, w c *
            (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow c s p : ℝ) else 0) / 1000) *
            (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)))
        = ∑ y : Site M, ∑ c : Fin 17, ∑ p : Fin 24, w c *
            (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow c s p : ℝ) else 0) / 1000) *
            (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ c : Fin 17, ∑ y : Site M, ∑ p : Fin 24, w c *
            (((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow c s p : ℝ) else 0) / 1000) *
            (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ => by simp_rw [← Finset.mul_sum]
  have hfb_swap :
      (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then star9LinFbFlow w e else 0) / 1000) *
        (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
         optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) =
      ∑ c : Fin 17, w c * (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then (star9FbFlow c e : ℝ) else 0) / 1000) *
        (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
         optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) := by
    have hpt (y : Site M) (μ : Axis) (q : BlockOffset × Directions) :
        ((∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then star9LinFbFlow w e else 0) / 1000) *
        (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
         optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))) =
        ∑ c : Fin 17, w c *
          (((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then (star9FbFlow c e : ℝ) else 0) / 1000) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) := by
      have hs : (∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then star9LinFbFlow w e else 0) =
          ∑ c : Fin 17, w c * (∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then (star9FbFlow c e : ℝ) else 0) := by
        have hif (e : Fin 139) :
            (if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
             then star9LinFbFlow w e else 0) =
            ∑ c : Fin 17,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then w c * (star9FbFlow c e : ℝ) else 0 := by
          split_ifs <;> simp [star9LinFbFlow]
        simp_rw [hif]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hs, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hpt]
    have hswap1 (y : Site M) (μ : Axis) :
        (∑ q ∈ fbPlaqSet μ, ∑ c : Fin 17, w c *
          (((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then (star9FbFlow c e : ℝ) else 0) / 1000) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))))) =
        ∑ c : Fin 17, ∑ q ∈ fbPlaqSet μ, w c *
          (((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then (star9FbFlow c e : ℝ) else 0) / 1000) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) :=
      Finset.sum_comm
    simp_rw [hswap1]
    have hswap2 (y : Site M) :
        (∑ μ : Axis, ∑ c : Fin 17, ∑ q ∈ fbPlaqSet μ, w c *
          (((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then (star9FbFlow c e : ℝ) else 0) / 1000) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q))))) =
        ∑ c : Fin 17, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ, w c *
          (((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then (star9FbFlow c e : ℝ) else 0) / 1000) *
          (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
           optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) :=
      Finset.sum_comm
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by simp_rw [← Finset.mul_sum]
  rw [hint_swap, hfb_swap, ← Finset.sum_add_distrib]
  have hcombine : ∀ c : Fin 17,
      w c * (∑ y : Site M, ∑ p : Fin 24,
        ((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then (star9IntFlow c s p : ℝ) else 0) / 1000) *
        (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v y i)) +
      w c * (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then (star9FbFlow c e : ℝ) else 0) / 1000) *
        (optEval (v y) (chordOpt (fbEdgeCurr μ q)) -
         optEval (v (y + Pi.single μ 1)) (chordOpt (fbEdgeNext μ q)))) =
      w c * v y₀ c := fun c => by
    rw [← mul_add, ← star9_wrapped_divergence M y₀ c v]
    unfold blockVecInner chordUnitVec
    rw [Finset.sum_eq_single y₀]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · intro hm; exact (hm (Finset.mem_univ c)).elim
    · intro y _ hy; exact Finset.sum_eq_zero fun c' _ => by simp [hy]
    · intro hm; exact (hm (Finset.mem_univ y₀)).elim
  simp_rw [hcombine]
  unfold blockVecInner blockLocalVec
  rw [Finset.sum_eq_single y₀]
  · simp
  · intro y _ hy; exact Finset.sum_eq_zero fun c _ => by simp [hy]
  · intro hm; exact (hm (Finset.mem_univ y₀)).elim

set_option maxRecDepth 32768 in
private lemma star9_energy_real_Mge3 {M : ℕ+} (hM : 3 ≤ M.val) (y₀ : Site M)
    (fInt : Fin 9 → Fin 24 → ℝ) (fFb : Fin 139 → ℝ) :
    (∑ y : Site M, ∑ p : Fin 24,
      ((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then fInt s p else 0) / 1000) ^ 2) +
    (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
      ((∑ e : Fin 139,
          if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
          then fFb e else 0) / 1000) ^ 2) =
    ((∑ s : Fin 9, ∑ p : Fin 24, (fInt s p) ^ 2) + (∑ e : Fin 139, (fFb e) ^ 2)) / 1000000 := by
  have hinj_s : Function.Injective (fun s : Fin 9 => shiftBlockSite M y₀ (star9Off s)) := by
    intro s₁ s₂ heq; by_contra hne
    exact shiftBlockSite_ne_of_linf hM y₀ (star9_Mge3_linf_s s₁ s₂ hne) heq
  have hinj_e : Function.Injective
      (fun e : Fin 139 => (shiftBlockSite M y₀ (star9FbW e), star9FbK e)) := by
    intro e₁ e₂ heq; by_contra hne
    have hk : star9FbK e₁ = star9FbK e₂ := congrArg Prod.snd heq
    have hw : shiftBlockSite M y₀ (star9FbW e₁) = shiftBlockSite M y₀ (star9FbW e₂) :=
      congrArg Prod.fst heq
    exact shiftBlockSite_ne_of_linf hM y₀ (star9_Mge3_linf_e e₁ e₂ hne hk) hw
  have hint_eq :
      (∑ y : Site M, ∑ p : Fin 24,
        ((∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then fInt s p else 0) / 1000) ^ 2) =
      (∑ s : Fin 9, ∑ p : Fin 24, (fInt s p) ^ 2) / 1000000 := by
    rw [Finset.sum_div]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun s : Fin 9 => shiftBlockSite M y₀ (star9Off s))))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj_s h)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single s]
      · simp [div_pow]; norm_num
      · intro s' _ hs'; simp [hinj_s.ne hs']
      · intro hm; exact (hm (Finset.mem_univ s)).elim
    · intro y _ hnot
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : (∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then fInt s p else 0) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          have : shiftBlockSite M y₀ (star9Off s) ≠ y := fun h =>
            hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, h⟩)
          simp [this]
      simp [h0]
  have hfb_eq :
      (∑ y : Site M, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then fFb e else 0) / 1000) ^ 2) =
      (∑ e : Fin 139, (fFb e) ^ 2) / 1000000 := by
    have hy_step (y : Site M) :
        (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          ((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then fFb e else 0) / 1000) ^ 2) =
        ∑ k : Fin 31,
          ((∑ e : Fin 139,
              if shiftBlockSite M y₀ (star9FbW e) = y ∧ star9FbK e = k
              then fFb e else 0) / 1000) ^ 2 := by
      rw [sum_fbPlaqSet_eq_fbActive31 _ (fun μ q _ hc1 hc2 => by
        have h0 : (∑ e : Fin 139,
            if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then fFb e else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            split_ifs with h
            · exfalso
              have hk1 := (fbActive31_exact_spec.2.2.1 (star9FbK e)).1
              have hk2 := (fbActive31_exact_spec.2.2.1 (star9FbK e)).2
              have htuple := h.2
              unfold fbActive31Tuple at htuple
              have hmu : fbActive31Mu (star9FbK e) = μ := congrArg Prod.fst htuple
              have hq : (fbActive31Off (star9FbK e), fbActive31Dir (star9FbK e)) = q := congrArg Prod.snd htuple
              rw [hmu, hq] at hk1 hk2
              have hno : ∀ k : Fin 31, ¬ (fbActive31C1 k = none ∧ fbActive31C2 k = none) := by decide
              exact hno (star9FbK e) ⟨hk1.symm.trans hc1, hk2.symm.trans hc2⟩
            · rfl
        simp [h0])]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun e _ => ?_
      have hkeq : (fbActive31Tuple (star9FbK e) = fbActive31Tuple k) ↔ star9FbK e = k :=
        ⟨fbActive31_exact_spec.1 _ _, fun h => by rw [h]⟩
      change (if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = fbActive31Tuple k then _ else _) = _
      simp [hkeq]
    simp_rw [hy_step]
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      (fun e : Fin 139 => (shiftBlockSite M y₀ (star9FbW e), star9FbK e))))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj_e h), Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single e]
      · simp [div_pow]; norm_num
      · intro e' _ he'
        have hne : ¬ (shiftBlockSite M y₀ (star9FbW e') = shiftBlockSite M y₀ (star9FbW e) ∧
            star9FbK e' = star9FbK e) := fun h =>
          hinj_e.ne he' (Prod.ext h.1 h.2)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ e)).elim
    · intro x _ hnot
      have h0 : (∑ e : Fin 139,
          if shiftBlockSite M y₀ (star9FbW e) = x.1 ∧ star9FbK e = x.2 then fFb e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => by
          have : ¬ (shiftBlockSite M y₀ (star9FbW e) = x.1 ∧ star9FbK e = x.2) := fun h =>
            hnot (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, Prod.ext h.1 h.2⟩)
          simp [this]
      simp [h0]
  rw [hint_eq, hfb_eq, ← add_div]

set_option maxRecDepth 32768 in
private lemma star9_energy_real_M2 (y₀ : Site 2)
    (fInt : Fin 9 → Fin 24 → ℝ) (fFb : Fin 139 → ℝ) :
    (∑ y : Site 2, ∑ p : Fin 24,
      ((∑ s : Fin 9, if shiftBlockSite 2 y₀ (star9Off s) = y then fInt s p else 0) / 1000) ^ 2) +
    (∑ y : Site 2, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
      ((∑ e : Fin 139,
          if shiftBlockSite 2 y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
          then fFb e else 0) / 1000) ^ 2) =
    ((intGroupsM2.map (fun grp =>
          ∑ p : Fin 24, ((grp.map (fun s => fInt s p)).sum) ^ 2)).sum +
        ((List.finRange 95).map (fun gi =>
          (((fbGroupsM2Arr.getD gi.val []).map (fun e => fFb e)).sum) ^ 2)).sum) / 1000000 := by
  have hsh2 (w1 w2 : ℤ × ℤ × ℤ × ℤ) :
      shiftBlockSite 2 y₀ w1 = shiftBlockSite 2 y₀ w2 ↔ mod2Off w1 = mod2Off w2 := by
    constructor
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [shiftBlockSite, add_right_inj] at h0 h1 h2 h3
      exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
    · intro h
      unfold mod2Off at h
      have h0 : (w1.1 : ZMod 2) = (w2.1 : ZMod 2) := congrArg Prod.fst h
      have h1 : (w1.2.1 : ZMod 2) = (w2.2.1 : ZMod 2) := congrArg (fun x => x.2.1) h
      have h2 : (w1.2.2.1 : ZMod 2) = (w2.2.2.1 : ZMod 2) := congrArg (fun x => x.2.2.1) h
      have h3 : (w1.2.2.2 : ZMod 2) = (w2.2.2.2 : ZMod 2) := congrArg (fun x => x.2.2.2) h
      funext μ; fin_cases μ
      · exact congrArg (y₀ 0 + ·) h0
      · exact congrArg (y₀ 1 + ·) h1
      · exact congrArg (y₀ 2 + ·) h2
      · exact congrArg (y₀ 3 + ·) h3
  have hint_m2 :
      (∑ y : Site 2, ∑ p : Fin 24,
        ((∑ s : Fin 9, if shiftBlockSite 2 y₀ (star9Off s) = y then fInt s p else 0) / 1000) ^ 2) =
      ((intGroupsM2.map (fun grp =>
          ∑ p : Fin 24, ((grp.map (fun s => fInt s p)).sum) ^ 2)).sum) / 1000000 := by
    let rep : Fin 5 → Site 2 := ![
      shiftBlockSite 2 y₀ (star9Off 0),
      shiftBlockSite 2 y₀ (star9Off 1),
      shiftBlockSite 2 y₀ (star9Off 3),
      shiftBlockSite 2 y₀ (star9Off 5),
      shiftBlockSite 2 y₀ (star9Off 7)]
    have hrep_inj : Function.Injective rep := by
      intro a b hab
      have hmod : ∀ a b : Fin 5, a ≠ b →
          mod2Off (star9Off (![(0 : Fin 9), 1, 3, 5, 7] a)) ≠
          mod2Off (star9Off (![(0 : Fin 9), 1, 3, 5, 7] b)) := by decide
      by_contra hne
      have hrepa : rep a = shiftBlockSite 2 y₀ (star9Off (![(0 : Fin 9), 1, 3, 5, 7] a)) := by fin_cases a <;> rfl
      have hrepb : rep b = shiftBlockSite 2 y₀ (star9Off (![(0 : Fin 9), 1, 3, 5, 7] b)) := by fin_cases b <;> rfl
      rw [hrepa, hrepb, hsh2] at hab
      exact hmod a b hne hab
    have hsh_pair :
        shiftBlockSite 2 y₀ (star9Off 2) = rep 1 ∧
        shiftBlockSite 2 y₀ (star9Off 4) = rep 2 ∧
        shiftBlockSite 2 y₀ (star9Off 6) = rep 3 ∧
        shiftBlockSite 2 y₀ (star9Off 8) = rep 4 := by
      refine ⟨(hsh2 _ _).mpr (by decide), (hsh2 _ _).mpr (by decide),
        (hsh2 _ _).mpr (by decide), (hsh2 _ _).mpr (by decide)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image rep))]
    · rw [Finset.sum_image (fun a _ b _ h => hrep_inj h)]
      rw [Fin.sum_univ_five]
      have hne01 : rep 0 ≠ rep 1 := hrep_inj.ne (by decide)
      have hne02 : rep 0 ≠ rep 2 := hrep_inj.ne (by decide)
      have hne03 : rep 0 ≠ rep 3 := hrep_inj.ne (by decide)
      have hne04 : rep 0 ≠ rep 4 := hrep_inj.ne (by decide)
      have hne12 : rep 1 ≠ rep 2 := hrep_inj.ne (by decide)
      have hne13 : rep 1 ≠ rep 3 := hrep_inj.ne (by decide)
      have hne14 : rep 1 ≠ rep 4 := hrep_inj.ne (by decide)
      have hne23 : rep 2 ≠ rep 3 := hrep_inj.ne (by decide)
      have hne24 : rep 2 ≠ rep 4 := hrep_inj.ne (by decide)
      have hne34 : rep 3 ≠ rep 4 := hrep_inj.ne (by decide)
      have hterm (k : Fin 5) (p : Fin 24) :
          (∑ s : Fin 9, if shiftBlockSite 2 y₀ (star9Off s) = rep k then fInt s p else 0) =
          match k with
          | 0 => fInt 0 p
          | 1 => fInt 1 p + fInt 2 p
          | 2 => fInt 3 p + fInt 4 p
          | 3 => fInt 5 p + fInt 6 p
          | 4 => fInt 7 p + fInt 8 p := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
        change (if rep 0 = rep k then _ else 0) + ((if rep 1 = rep k then _ else 0) +
          (if shiftBlockSite 2 y₀ (star9Off 2) = rep k then _ else 0) +
          (if rep 2 = rep k then _ else 0) +
          (if shiftBlockSite 2 y₀ (star9Off 4) = rep k then _ else 0) +
          (if rep 3 = rep k then _ else 0) +
          (if shiftBlockSite 2 y₀ (star9Off 6) = rep k then _ else 0) +
          (if rep 4 = rep k then _ else 0) +
          (if shiftBlockSite 2 y₀ (star9Off 8) = rep k then _ else 0)) = _
        rw [hsh_pair.1, hsh_pair.2.1, hsh_pair.2.2.1, hsh_pair.2.2.2]
        fin_cases k <;> simp [hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34,
          hne01.symm, hne02.symm, hne03.symm, hne04.symm, hne12.symm, hne13.symm, hne14.symm,
          hne23.symm, hne24.symm, hne34.symm]
      simp_rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
      simp only [intGroupsM2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp_rw [div_pow, show (1000 : ℝ) ^ 2 = 1000000 by norm_num, ← Finset.sum_div]
      ring
    · intro y _ hnot
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : (∑ s : Fin 9, if shiftBlockSite 2 y₀ (star9Off s) = y then fInt s p else 0) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          have hmem : shiftBlockSite 2 y₀ (star9Off s) ∈ Finset.univ.image rep := by
            fin_cases s
            · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hsh_pair.1.symm⟩
            · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, hsh_pair.2.1.symm⟩
            · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, hsh_pair.2.2.1.symm⟩
            · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, hsh_pair.2.2.2.symm⟩
          have : shiftBlockSite 2 y₀ (star9Off s) ≠ y := fun h => hnot (h ▸ hmem)
          simp [this]
      simp [h0]
  have hfb_m2 :
      (∑ y : Site 2, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((∑ e : Fin 139,
            if shiftBlockSite 2 y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then fFb e else 0) / 1000) ^ 2) =
      (((List.finRange 95).map (fun gi =>
          (((fbGroupsM2Arr.getD gi.val []).map (fun e => fFb e)).sum) ^ 2)).sum) / 1000000 := by
    let grpRep : Fin 95 → Site 2 × Fin 31 := fun gi =>
      let e0 := (fbGroupsM2Arr.getD gi.val []).headD 0
      (shiftBlockSite 2 y₀ (star9FbW e0), star9FbK e0)
    have hgrpRep_inj : Function.Injective grpRep := by
      intro g1 g2 heq
      have h1 : shiftBlockSite 2 y₀ (star9FbW ((fbGroupsM2Arr.getD g1.val []).headD 0)) =
          shiftBlockSite 2 y₀ (star9FbW ((fbGroupsM2Arr.getD g2.val []).headD 0)) := congrArg Prod.fst heq
      have h2 : star9FbK ((fbGroupsM2Arr.getD g1.val []).headD 0) =
          star9FbK ((fbGroupsM2Arr.getD g2.val []).headD 0) := congrArg Prod.snd heq
      exact star9_M2_key_inj g1 g2 (Prod.ext ((hsh2 _ _).mp h1) h2)
    have hy_step (y : Site 2) :
        (∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
          ((∑ e : Fin 139,
              if shiftBlockSite 2 y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
              then fFb e else 0) / 1000) ^ 2) =
        ∑ k : Fin 31,
          ((∑ e : Fin 139,
              if shiftBlockSite 2 y₀ (star9FbW e) = y ∧ star9FbK e = k
              then fFb e else 0) / 1000) ^ 2 := by
      rw [sum_fbPlaqSet_eq_fbActive31 _ (fun μ q _ hc1 hc2 => by
        have h0 : (∑ e : Fin 139,
            if shiftBlockSite 2 y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then fFb e else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            split_ifs with h
            · exfalso
              have hk1 := (fbActive31_exact_spec.2.2.1 (star9FbK e)).1
              have hk2 := (fbActive31_exact_spec.2.2.1 (star9FbK e)).2
              have htuple := h.2
              unfold fbActive31Tuple at htuple
              have hmu : fbActive31Mu (star9FbK e) = μ := congrArg Prod.fst htuple
              have hq : (fbActive31Off (star9FbK e), fbActive31Dir (star9FbK e)) = q := congrArg Prod.snd htuple
              rw [hmu, hq] at hk1 hk2
              have hno : ∀ k : Fin 31, ¬ (fbActive31C1 k = none ∧ fbActive31C2 k = none) := by decide
              exact hno (star9FbK e) ⟨hk1.symm.trans hc1, hk2.symm.trans hc2⟩
            · rfl
        simp [h0])]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun e _ => ?_
      have hkeq : (fbActive31Tuple (star9FbK e) = fbActive31Tuple k) ↔ star9FbK e = k :=
        ⟨fbActive31_exact_spec.1 _ _, fun h => by rw [h]⟩
      change (if shiftBlockSite 2 y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = fbActive31Tuple k then _ else _) = _
      simp [hkeq]
    simp_rw [hy_step]
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image grpRep))]
    · rw [Finset.sum_image (fun a _ b _ h => hgrpRep_inj h)]
      rw [← Fin.sum_univ_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun gi _ => ?_
      have h1000 : (1000 : ℝ) ^ 2 = 1000000 := by norm_num
      rw [div_pow, h1000]
      congr 1
      have hfilt : (Finset.univ.filter (fun e : Fin 139 =>
          shiftBlockSite 2 y₀ (star9FbW e) = (grpRep gi).1 ∧ star9FbK e = (grpRep gi).2)) =
          (fbGroupsM2Arr.getD gi.val []).toFinset := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        have hiff : (shiftBlockSite 2 y₀ (star9FbW e) = (grpRep gi).1 ∧ star9FbK e = (grpRep gi).2) ↔
            (mod2Off (star9FbW e), star9FbK e) = fbGroupM2Key gi := by
          dsimp only [grpRep, fbGroupM2Key]
          rw [hsh2]
          exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
        rw [hiff]
        constructor
        · intro heq
          obtain ⟨gi', hmem⟩ := star9_M2_cover e
          have hk' := star9_M2_mem_key gi' e hmem
          have hgi_eq := star9_M2_key_inj gi' gi (hk'.symm.trans heq)
          rwa [← hgi_eq]
        · intro hmem
          exact star9_M2_mem_key gi e hmem
      rw [← Finset.sum_filter, hfilt, List.sum_toFinset _ (star9_M2_nodup gi)]
    · intro x _ hnot
      have h0 : (∑ e : Fin 139,
          if shiftBlockSite 2 y₀ (star9FbW e) = x.1 ∧ star9FbK e = x.2 then fFb e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => by
          have : ¬ (shiftBlockSite 2 y₀ (star9FbW e) = x.1 ∧ star9FbK e = x.2) := by
            rintro ⟨h1, h2⟩
            obtain ⟨gi, hmem⟩ := star9_M2_cover e
            have hk := star9_M2_mem_key gi e hmem
            have hrep : grpRep gi = x := by
              dsimp only [grpRep]
              have h1' : shiftBlockSite 2 y₀ (star9FbW ((fbGroupsM2Arr.getD gi.val []).headD 0)) = x.1 :=
                ((hsh2 _ _).mpr (congrArg Prod.fst hk).symm).trans h1
              have h2' : star9FbK ((fbGroupsM2Arr.getD gi.val []).headD 0) = x.2 :=
                (congrArg Prod.snd hk).symm.trans h2
              exact Prod.ext h1' h2'
            exact hnot (Finset.mem_image.mpr ⟨gi, Finset.mem_univ gi, hrep⟩)
          simp [this]
      simp [h0]
  rw [hint_m2, hfb_m2, ← add_div]

set_option maxRecDepth 32768 in
private lemma star9_energy_real_M1 (y₀ : Site 1)
    (fInt : Fin 9 → Fin 24 → ℝ) (fFb : Fin 139 → ℝ) :
    (∑ y : Site 1, ∑ p : Fin 24,
      ((∑ s : Fin 9, if shiftBlockSite 1 y₀ (star9Off s) = y then fInt s p else 0) / 1000) ^ 2) +
    (∑ y : Site 1, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
      ((∑ e : Fin 139,
          if shiftBlockSite 1 y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
          then fFb e else 0) / 1000) ^ 2) =
    ((∑ p : Fin 24, (∑ s : Fin 9, fInt s p) ^ 2) +
      ∑ k : Fin 31, (((fbGroupsM1Arr.getD k.val []).map fFb).sum) ^ 2) / 1000000 := by
  have hall1 (y1 y2 : Site 1) : y1 = y2 := by
    funext μ
    exact ZMod.val_injective (1 : ℕ+).val (by
      have h1 : (y1 μ).val < (1 : ℕ+).val := ZMod.val_lt (y1 μ)
      have h2 : (y2 μ).val < (1 : ℕ+).val := ZMod.val_lt (y2 μ)
      change (y1 μ).val < 1 at h1; change (y2 μ).val < 1 at h2; omega)
  have h1000 : (1000 : ℝ) ^ 2 = 1000000 := by norm_num
  have hint1 :
      (∑ y : Site 1, ∑ p : Fin 24,
        ((∑ s : Fin 9, if shiftBlockSite 1 y₀ (star9Off s) = y then fInt s p else 0) / 1000) ^ 2) =
      (∑ p : Fin 24, (∑ s : Fin 9, fInt s p) ^ 2) / 1000000 := by
    rw [Finset.sum_eq_single y₀]
    · simp only [hall1 _ y₀, ↓reduceIte, div_pow, h1000, ← Finset.sum_div]
    · intro y _ hy; exact (hy (hall1 y y₀)).elim
    · intro hm; exact (hm (Finset.mem_univ y₀)).elim
  have hfb1 :
      (∑ y : Site 1, ∑ μ : Axis, ∑ q ∈ fbPlaqSet μ,
        ((∑ e : Fin 139,
            if shiftBlockSite 1 y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then fFb e else 0) / 1000) ^ 2) =
      (∑ k : Fin 31, (((fbGroupsM1Arr.getD k.val []).map fFb).sum) ^ 2) / 1000000 := by
    rw [Finset.sum_eq_single y₀]
    · rw [sum_fbPlaqSet_eq_fbActive31 _ (fun μ q _ hc1 hc2 => by
        have h0 : (∑ e : Fin 139,
            if shiftBlockSite 1 y₀ (star9FbW e) = y₀ ∧ fbActive31Tuple (star9FbK e) = (μ, q)
            then fFb e else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            split_ifs with h
            · exfalso
              have hk1 := (fbActive31_exact_spec.2.2.1 (star9FbK e)).1
              have hk2 := (fbActive31_exact_spec.2.2.1 (star9FbK e)).2
              have htuple := h.2
              unfold fbActive31Tuple at htuple
              have hmu : fbActive31Mu (star9FbK e) = μ := congrArg Prod.fst htuple
              have hq : (fbActive31Off (star9FbK e), fbActive31Dir (star9FbK e)) = q := congrArg Prod.snd htuple
              rw [hmu, hq] at hk1 hk2
              have hno : ∀ k : Fin 31, ¬ (fbActive31C1 k = none ∧ fbActive31C2 k = none) := by decide
              exact hno (star9FbK e) ⟨hk1.symm.trans hc1, hk2.symm.trans hc2⟩
            · rfl
        simp [h0])]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow, h1000]; congr 2
      have hfilt : (Finset.univ.filter fun e : Fin 139 =>
          shiftBlockSite 1 y₀ (star9FbW e) = y₀ ∧ fbActive31Tuple (star9FbK e) = fbActive31Tuple k) =
          (fbGroupsM1Arr.getD k.val []).toFinset := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hall1 _ y₀]
        rw [star9_M1_mem_iff k e]
        exact ⟨fbActive31_exact_spec.1 _ _, fun h => by rw [h]⟩
      change (∑ e : Fin 139,
          if shiftBlockSite 1 y₀ (star9FbW e) = y₀ ∧ fbActive31Tuple (star9FbK e) = fbActive31Tuple k
          then fFb e else 0) = _
      rw [← Finset.sum_filter, hfilt, List.sum_toFinset _ (star9_M1_nodup k)]
    · intro y _ hy; exact (hy (hall1 y y₀)).elim
    · intro hm; exact (hm (Finset.mem_univ y₀)).elim
  rw [hint1, hfb1, ← add_div]

/-! ### Exact Quadratic-Form Expansion of `Star₉` Linear-Combination Energy into `17 × 17` Gram Matrices -/

private lemma star9_lincomb_gram_Mge3 (w : Fin 17 → ℝ) :
    (∑ s : Fin 9, ∑ p : Fin 24, (star9LinIntFlow w s p) ^ 2) +
    (∑ e : Fin 139, (star9LinFbFlow w e) ^ 2) =
    ∑ i : Fin 17, ∑ j : Fin 17, (star9GramU i j : ℝ) * w i * w j := by
  have hsq (f : Fin 17 → ℝ) : (∑ i : Fin 17, w i * f i) ^ 2 =
      ∑ i : Fin 17, ∑ j : Fin 17, (f i * f j) * w i * w j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have h1 : (∑ s : Fin 9, ∑ p : Fin 24, (star9LinIntFlow w s p) ^ 2) =
      ∑ i : Fin 17, ∑ j : Fin 17,
        (∑ s : Fin 9, ∑ p : Fin 24, (star9IntFlow i s p : ℝ) * (star9IntFlow j s p : ℝ)) * w i * w j := by
    simp_rw [star9LinIntFlow, hsq]
    trans ∑ s : Fin 9, ∑ i : Fin 17, ∑ j : Fin 17, ∑ p : Fin 24,
        ((star9IntFlow i s p : ℝ) * (star9IntFlow j s p : ℝ)) * w i * w j
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.sum_mul]
  have h2 : (∑ e : Fin 139, (star9LinFbFlow w e) ^ 2) =
      ∑ i : Fin 17, ∑ j : Fin 17,
        (∑ e : Fin 139, (star9FbFlow i e : ℝ) * (star9FbFlow j e : ℝ)) * w i * w j := by
    simp_rw [star9LinFbFlow, hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg : ((∑ s : Fin 9, ∑ p : Fin 24, (star9IntFlow i s p : ℝ) * (star9IntFlow j s p : ℝ)) +
      (∑ e : Fin 139, (star9FbFlow i e : ℝ) * (star9FbFlow j e : ℝ))) = (star9GramU i j : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (star9GramU_eq i j)
    simpa [Int.cast_add, Int.cast_sum, Int.cast_mul] using this
  rw [← hg]; ring

private lemma list_map_sum_swap_fin9 (w : Fin 17 → ℝ) (L : List (Fin 9)) (g : Fin 17 → Fin 9 → ℝ) :
    (L.map fun x => ∑ i : Fin 17, w i * g i x).sum =
    ∑ i : Fin 17, w i * (L.map fun x => g i x).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma list_map_sum_swap_fin139 (w : Fin 17 → ℝ) (L : List (Fin 139)) (g : Fin 17 → Fin 139 → ℝ) :
    (L.map fun x => ∑ i : Fin 17, w i * g i x).sum =
    ∑ i : Fin 17, w i * (L.map fun x => g i x).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma list_cast_sum_int {α : Type} (L : List α) (f : α → ℤ) :
    ((L.map f).sum : ℝ) = (L.map fun x => (f x : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih]

private lemma star9_lincomb_gram_M2 (w : Fin 17 → ℝ) :
    (intGroupsM2.map (fun grp =>
        ∑ p : Fin 24, ((grp.map (fun s => star9LinIntFlow w s p)).sum) ^ 2)).sum +
    ((List.finRange 95).map (fun gi =>
        (((fbGroupsM2Arr.getD gi.val []).map (fun e => star9LinFbFlow w e)).sum) ^ 2)).sum =
    ∑ i : Fin 17, ∑ j : Fin 17, (star9GramM2 i j : ℝ) * w i * w j := by
  have hsq (f : Fin 17 → ℝ) : (∑ i : Fin 17, w i * f i) ^ 2 =
      ∑ i : Fin 17, ∑ j : Fin 17, (f i * f j) * w i * w j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have h1 : (intGroupsM2.map (fun grp =>
        ∑ p : Fin 24, ((grp.map (fun s => star9LinIntFlow w s p)).sum) ^ 2)).sum =
      ∑ i : Fin 17, ∑ j : Fin 17,
        ((intGroupsM2.map fun grp =>
          ∑ p : Fin 24, ((grp.map fun s => (star9IntFlow i s p : ℝ)).sum) *
            ((grp.map fun s => (star9IntFlow j s p : ℝ)).sum)).sum) * w i * w j := by
    have hgrp (grp : List (Fin 9)) :
        (∑ p : Fin 24, ((grp.map (fun s => star9LinIntFlow w s p)).sum) ^ 2) =
        ∑ i : Fin 17, ∑ j : Fin 17,
          (∑ p : Fin 24, ((grp.map fun s => (star9IntFlow i s p : ℝ)).sum) *
            ((grp.map fun s => (star9IntFlow j s p : ℝ)).sum)) * w i * w j := by
      have hpt (p : Fin 24) : ((grp.map (fun s => star9LinIntFlow w s p)).sum) ^ 2 =
          ∑ i : Fin 17, ∑ j : Fin 17,
            (((grp.map fun s => (star9IntFlow i s p : ℝ)).sum) *
              ((grp.map fun s => (star9IntFlow j s p : ℝ)).sum)) * w i * w j := by
        rw [show (grp.map fun s => star9LinIntFlow w s p).sum =
            ∑ i : Fin 17, w i * (grp.map fun s => (star9IntFlow i s p : ℝ)).sum from
          list_map_sum_swap_fin9 w grp (fun i s => (star9IntFlow i s p : ℝ))]
        exact hsq _
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by simp_rw [Finset.sum_mul]
    have hsum_list : ∀ (Ls : List (List (Fin 9))),
        (Ls.map fun grp => ∑ p : Fin 24, ((grp.map (fun s => star9LinIntFlow w s p)).sum) ^ 2).sum =
        ∑ i : Fin 17, ∑ j : Fin 17,
          ((Ls.map fun grp => ∑ p : Fin 24, ((grp.map fun s => (star9IntFlow i s p : ℝ)).sum) *
            ((grp.map fun s => (star9IntFlow j s p : ℝ)).sum)).sum) * w i * w j := by
      intro Ls; induction Ls with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, hgrp hd, ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact hsum_list intGroupsM2
  have h2 : ((List.finRange 95).map (fun gi =>
        (((fbGroupsM2Arr.getD gi.val []).map (fun e => star9LinFbFlow w e)).sum) ^ 2)).sum =
      ∑ i : Fin 17, ∑ j : Fin 17,
        (((List.finRange 95).map fun gi =>
          ((fbGroupsM2Arr.getD gi.val []).map fun e => (star9FbFlow i e : ℝ)).sum *
          ((fbGroupsM2Arr.getD gi.val []).map fun e => (star9FbFlow j e : ℝ)).sum).sum) * w i * w j := by
    rw [← Fin.sum_univ_def]
    have hpt (gi : Fin 95) :
        (((fbGroupsM2Arr.getD gi.val []).map (fun e => star9LinFbFlow w e)).sum) ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17,
          (((fbGroupsM2Arr.getD gi.val []).map fun e => (star9FbFlow i e : ℝ)).sum *
            ((fbGroupsM2Arr.getD gi.val []).map fun e => (star9FbFlow j e : ℝ)).sum) * w i * w j := by
      rw [show ((fbGroupsM2Arr.getD gi.val []).map fun e => star9LinFbFlow w e).sum =
          ∑ i : Fin 17, w i * ((fbGroupsM2Arr.getD gi.val []).map fun e => (star9FbFlow i e : ℝ)).sum from
        list_map_sum_swap_fin139 w _ (fun i e => (star9FbFlow i e : ℝ))]
      exact hsq _
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Finset.sum_mul]
    rw [Fin.sum_univ_def]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg :
      ((intGroupsM2.map fun grp =>
          ∑ p : Fin 24, ((grp.map fun s => (star9IntFlow i s p : ℝ)).sum) *
            ((grp.map fun s => (star9IntFlow j s p : ℝ)).sum)).sum) +
      (((List.finRange 95).map fun gi =>
          ((fbGroupsM2Arr.getD gi.val []).map fun e => (star9FbFlow i e : ℝ)).sum *
          ((fbGroupsM2Arr.getD gi.val []).map fun e => (star9FbFlow j e : ℝ)).sum).sum) =
      (star9GramM2 i j : ℝ) := by
    have hbase := congrArg (fun z : ℤ => (z : ℝ)) (star9GramM2_eq i j)
    rw [Int.cast_add, list_cast_sum_int, list_cast_sum_int] at hbase
    rw [← hbase]
    congr 1
    · congr 1; exact List.map_congr_left fun grp _ => by
        rw [Int.cast_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Int.cast_mul, list_cast_sum_int, list_cast_sum_int]
    · congr 1; exact List.map_congr_left fun gi _ => by
        rw [Int.cast_mul, list_cast_sum_int, list_cast_sum_int]
  rw [← hg]; ring

private lemma star9_lincomb_gram_M1 (w : Fin 17 → ℝ) :
    (∑ p : Fin 24, (∑ s : Fin 9, star9LinIntFlow w s p) ^ 2) +
    (∑ k : Fin 31, (((fbGroupsM1Arr.getD k.val []).map (fun e => star9LinFbFlow w e)).sum) ^ 2) =
    ∑ i : Fin 17, ∑ j : Fin 17, (star9GramM1 i j : ℝ) * w i * w j := by
  have hsq (f : Fin 17 → ℝ) : (∑ i : Fin 17, w i * f i) ^ 2 =
      ∑ i : Fin 17, ∑ j : Fin 17, (f i * f j) * w i * w j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have h1 : (∑ p : Fin 24, (∑ s : Fin 9, star9LinIntFlow w s p) ^ 2) =
      ∑ i : Fin 17, ∑ j : Fin 17,
        (∑ p : Fin 24, (∑ s : Fin 9, (star9IntFlow i s p : ℝ)) *
          (∑ s : Fin 9, (star9IntFlow j s p : ℝ))) * w i * w j := by
    have hpt (p : Fin 24) : (∑ s : Fin 9, star9LinIntFlow w s p) ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17,
          ((∑ s : Fin 9, (star9IntFlow i s p : ℝ)) * (∑ s : Fin 9, (star9IntFlow j s p : ℝ))) * w i * w j := by
      have hs : (∑ s : Fin 9, star9LinIntFlow w s p) =
          ∑ i : Fin 17, w i * (∑ s : Fin 9, (star9IntFlow i s p : ℝ)) := by
        unfold star9LinIntFlow; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hs]; exact hsq _
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by simp_rw [Finset.sum_mul]
  have h2 : (∑ k : Fin 31, (((fbGroupsM1Arr.getD k.val []).map (fun e => star9LinFbFlow w e)).sum) ^ 2) =
      ∑ i : Fin 17, ∑ j : Fin 17,
        (∑ k : Fin 31, ((fbGroupsM1Arr.getD k.val []).map fun e => (star9FbFlow i e : ℝ)).sum *
          ((fbGroupsM1Arr.getD k.val []).map fun e => (star9FbFlow j e : ℝ)).sum) * w i * w j := by
    have hpt (k : Fin 31) :
        (((fbGroupsM1Arr.getD k.val []).map (fun e => star9LinFbFlow w e)).sum) ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17,
          (((fbGroupsM1Arr.getD k.val []).map fun e => (star9FbFlow i e : ℝ)).sum *
            ((fbGroupsM1Arr.getD k.val []).map fun e => (star9FbFlow j e : ℝ)).sum) * w i * w j := by
      rw [show ((fbGroupsM1Arr.getD k.val []).map fun e => star9LinFbFlow w e).sum =
          ∑ i : Fin 17, w i * ((fbGroupsM1Arr.getD k.val []).map fun e => (star9FbFlow i e : ℝ)).sum from
        list_map_sum_swap_fin139 w _ (fun i e => (star9FbFlow i e : ℝ))]
      exact hsq _
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by simp_rw [Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg :
      (∑ p : Fin 24, (∑ s : Fin 9, (star9IntFlow i s p : ℝ)) * (∑ s : Fin 9, (star9IntFlow j s p : ℝ))) +
      (∑ k : Fin 31, ((fbGroupsM1Arr.getD k.val []).map fun e => (star9FbFlow i e : ℝ)).sum *
        ((fbGroupsM1Arr.getD k.val []).map fun e => (star9FbFlow j e : ℝ)).sum) =
      (star9GramM1 i j : ℝ) := by
    have hbase := congrArg (fun z : ℤ => (z : ℝ)) (star9GramM1_eq i j)
    rw [Int.cast_add, Int.cast_sum, Int.cast_sum] at hbase
    rw [← hbase]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => by simp [Int.cast_mul, Int.cast_sum]
    · refine Finset.sum_congr rfl fun k _ => by
        rw [Int.cast_mul, list_cast_sum_int, list_cast_sum_int]
  rw [← hg]; ring

/-- Unified `Star₉` linear-combination Thomson upper bound for ANY `w : Fin 17 → ℝ`,
yielding the exact `17 × 17` Loewner Gram bound across `M = 1`, `M = 2`, and `M ≥ 3`! -/
private lemma star9_lincomb_thomson_bound (M : ℕ+) {β : ℝ} (hβ : 0 < β) (y₀ : Site M) (w : Fin 17 → ℝ) :
    let G : Fin 17 → Fin 17 → ℤ :=
      if M.val = 1 then star9GramM1 else if M.val = 2 then star9GramM2 else star9GramU
    blockVecInner M (blockLocalVec y₀ w) ((dampedHessianEquiv M hβ.le).symm (blockLocalVec y₀ w)) ≤
      (6 / (1000000 * β)) * ∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * w i * w j := by
  intro G
  have hth := thomson_dual_flow_covariance_upper_bound M hβ (blockLocalVec y₀ w)
    (fun y p => (∑ s : Fin 9, if shiftBlockSite M y₀ (star9Off s) = y then star9LinIntFlow w s p else 0) / 1000)
    (fun y μ q => (∑ e : Fin 139,
        if shiftBlockSite M y₀ (star9FbW e) = y ∧ fbActive31Tuple (star9FbK e) = (μ, q)
        then star9LinFbFlow w e else 0) / 1000)
    (star9_lincomb_wrapped_divergence M y₀ w)
  have hrew (S : ℝ) : (6 / β) * (S / 1000000) = (6 / (1000000 * β)) * S := by ring
  by_cases hM1 : M.val = 1
  · have hM1_eq : M = 1 := Subtype.ext hM1
    subst hM1_eq
    have he := star9_energy_real_M1 y₀ (star9LinIntFlow w) (star9LinFbFlow w)
    rw [he, star9_lincomb_gram_M1, hrew] at hth
    simpa only [G, PNat.val_ofNat, ↓reduceIte] using hth
  · by_cases hM2 : M.val = 2
    · have hM2_eq : M = 2 := Subtype.ext hM2
      subst hM2_eq
      have he := star9_energy_real_M2 y₀ (star9LinIntFlow w) (star9LinFbFlow w)
      rw [he, star9_lincomb_gram_M2, hrew] at hth
      simpa only [G, PNat.val_ofNat, Nat.reduceEqDiff, ↓reduceIte] using hth
    · have hM3 : 3 ≤ M.val := by have := M.pos; omega
      have he := star9_energy_real_Mge3 hM3 y₀ (star9LinIntFlow w) (star9LinFbFlow w)
      rw [he, star9_lincomb_gram_Mge3, hrew] at hth
      simpa only [G, if_neg hM1, if_neg hM2] using hth

/-! ### Theorem 3A: Unified All-`M` Thomson Plaquette Sums & Sharpened Quartic Variance (`≤ 348 / β²`) -/

/-- **Theorem 3A (ALL-`M` THOMSON-SHARPENED PLAQUETTE DIAGONAL SUMS):**
For EVERY `M : ℕ+`, EVERY `β > 0`, and EVERY block `y : Site M`:
- `P_{y,p,p} ≤ (3001 / 1000) / β` for all `p : Fin 24` (vs `98 / 25 = 3.92` in Lemma #12/#14);
- `∑ p, P_{y,p,p} ≤ 50 / β` (vs `55 / β` in Lemma #14);
- `∑ p, P_{y,p,p}² ≤ 110 / β²` (vs `6219 / 50 = 124.38` in Lemma #13/#14)! -/
theorem dampedHessianOp_thomson_allM_plaq_sums (M : ℕ+) {β : ℝ} (hβ : 0 < β) (y : Site M) :
    let P (p : Fin 24) : ℝ :=
      blockVecInner M (d1Vec y p) ((dampedHessianEquiv M hβ.le).symm (d1Vec y p))
    (∀ p : Fin 24, P p ≤ (3001 / 1000 : ℝ) / β) ∧
    (∑ p : Fin 24, P p ≤ 50 / β) ∧
    (∑ p : Fin 24, (P p) ^ 2 ≤ 110 / β ^ 2) := by
  intro P
  let G : Fin 17 → Fin 17 → ℤ :=
    if M.val = 1 then star9GramM1 else if M.val = 2 then star9GramM2 else star9GramU
  have hP_nn (p : Fin 24) : 0 ≤ P p := (dampedHessianOp_thomson_allM_covariance_bounds M hβ).1 (d1Vec y p)
  have hP_le (p : Fin 24) : P p ≤ (6 / (1000000 * β)) * (gramPlaqPlaq G p : ℝ) := by
    have hvec : d1Vec y p = blockLocalVec y (fun c => (q4D1BFS p c : ℝ)) := by
      funext y' c; unfold d1Vec blockLocalVec; rfl
    have hth := star9_lincomb_thomson_bound M hβ y (fun c => (q4D1BFS p c : ℝ))
    have hgram : (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * (q4D1BFS p i : ℝ) * (q4D1BFS p j : ℝ)) =
        (gramPlaqPlaq G p : ℝ) := by
      rw [gramPlaqPlaq_eq G p]; push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    dsimp only [P]
    rw [hvec]; exact hth.trans_eq (by rw [hgram])
  have hG_bds :
      (∀ p : Fin 24, 6000 * gramPlaqPlaq G p ≤ 3001 * 1000000) ∧
      (6 * ((List.finRange 24).map fun p => gramPlaqPlaq G p).sum ≤ 50 * 1000000) ∧
      (36 * ((List.finRange 24).map fun p => (gramPlaqPlaq G p) ^ 2).sum ≤ 110 * 1000000000000) := by
    dsimp only [G]
    split_ifs
    · exact ⟨star9Gram_plaq_bounds_allM.2.2.2.2.2.2.1,
        star9Gram_plaq_bounds_allM.2.2.2.2.2.2.2.1, star9Gram_plaq_bounds_allM.2.2.2.2.2.2.2.2⟩
    · exact ⟨star9Gram_plaq_bounds_allM.2.2.2.1,
        star9Gram_plaq_bounds_allM.2.2.2.2.1, star9Gram_plaq_bounds_allM.2.2.2.2.2.1⟩
    · exact ⟨star9Gram_plaq_bounds_allM.1,
        star9Gram_plaq_bounds_allM.2.1, star9Gram_plaq_bounds_allM.2.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hZ : (6000 : ℝ) * (gramPlaqPlaq G p : ℝ) ≤ 3001 * 1000000 := by exact_mod_cast hG_bds.1 p
    have h1 : (6 / (1000000 * β)) * (gramPlaqPlaq G p : ℝ) ≤ (3001 / 1000 : ℝ) / β := by
      rw [show (6 / (1000000 * β)) * (gramPlaqPlaq G p : ℝ) = (6000 * (gramPlaqPlaq G p : ℝ)) / (1000000000 * β) by ring,
          show (3001 / 1000 : ℝ) / β = (3001 * 1000000 : ℝ) / (1000000000 * β) by ring]
      exact div_le_div_of_nonneg_right hZ (by positivity)
    exact (hP_le p).trans h1
  · have hZ : (6 : ℝ) * (∑ p : Fin 24, (gramPlaqPlaq G p : ℝ)) ≤ 50 * 1000000 := by
      have h := hG_bds.2.1
      rw [← Fin.sum_univ_def] at h
      exact_mod_cast h
    calc ∑ p : Fin 24, P p
        ≤ ∑ p : Fin 24, (6 / (1000000 * β)) * (gramPlaqPlaq G p : ℝ) :=
          Finset.sum_le_sum fun p _ => hP_le p
      _ = (6 * ∑ p : Fin 24, (gramPlaqPlaq G p : ℝ)) / (1000000 * β) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (50 * 1000000 : ℝ) / (1000000 * β) := div_le_div_of_nonneg_right hZ (by positivity)
      _ = 50 / β := by field_simp [hβ.ne']
  · have hZ : (36 : ℝ) * (∑ p : Fin 24, (gramPlaqPlaq G p : ℝ) ^ 2) ≤ 110 * 1000000000000 := by
      have h := hG_bds.2.2
      rw [← Fin.sum_univ_def] at h
      exact_mod_cast h
    calc ∑ p : Fin 24, (P p) ^ 2
        ≤ ∑ p : Fin 24, ((6 / (1000000 * β)) * (gramPlaqPlaq G p : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (hP_nn p) (hP_le p) 2
      _ = (36 * ∑ p : Fin 24, (gramPlaqPlaq G p : ℝ) ^ 2) / (1000000000000 * β ^ 2) := by
          simp_rw [mul_pow, div_pow, ← Finset.mul_sum]; ring
      _ ≤ (110 * 1000000000000 : ℝ) / (1000000000000 * β ^ 2) :=
          div_le_div_of_nonneg_right hZ (by positivity)
      _ = 110 / β ^ 2 := by field_simp [hβ.ne']

/-- **Theorem 3B (THOMSON-SHARPENED `O(β⁻²)` FULL `24`-PLAQUETTE QUARTIC VARIANCE: `530 → 348 / β²` FOR ALL `M : ℕ+`):**
Plugging Theorem 3A (`P_{pp} ≤ 3.001/β`, `∑ P_{pp} ≤ 50/β`, `∑ P_{pp}² ≤ 110/β²`) into Lemma #14's exact
`8`-color quartic covariance identity slashes `(1/2) Var₈(ΔV₄)` from `530 / β²` to **`348 / β²`** for EVERY
`M : ℕ+`, `β > 0`, and `y : Site M`! -/
theorem su3DampedGaussian_vacuum_subtracted_quartic_variance_thomson (M : ℕ+) {β : ℝ} (hβ : 0 < β) (y : Site M) :
    let Z8 := ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ
    (∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
      block24QuarticCentered M hβ.le y Ξ * su3DampedGaussWeight M β Ξ) = 0 ∧
    (1 / 2 : ℝ) * (∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
      (block24QuarticCentered M hβ.le y Ξ) ^ 2 * su3DampedGaussWeight M β Ξ) ≤
      (348 / β ^ 2) * Z8 := by
  intro Z8
  refine ⟨(su3DampedGaussian_vacuum_subtracted_quartic_variance M hβ y).1, ?_⟩
  have hZ8_pos : 0 < Z8 := by
    have h1 := dampedGaussWeight_integrable_and_pos M hβ.le
    dsimp only [Z8, su3DampedGaussWeight]
    rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_pos h1.2.1 8
  let Δ (p : Fin 24) (Ξ : Fin 8 → Site M → Fin 17 → ℝ) : ℝ :=
    ‖su3LinField (d1Vec y p) Ξ‖ ^ 4 -
      80 * (blockVecInner M (d1Vec y p) ((dampedHessianEquiv M hβ.le).symm (d1Vec y p))) ^ 2
  have hcov (p q : Fin 24) :=
    su3DampedGaussian_exact_quartic_covariance M hβ.le (d1Vec y p) (d1Vec y q)
  set P : Fin 24 → Fin 24 → ℝ := fun p q =>
    blockVecInner M (d1Vec y p) ((dampedHessianEquiv M hβ.le).symm (d1Vec y q))
  have hvar_eq :
      (1 / 2 : ℝ) * (∫ Ξ, (block24QuarticCentered M hβ.le y Ξ) ^ 2 * su3DampedGaussWeight M β Ξ) =
        (β ^ 2 / 41472 : ℝ) * (∑ p : Fin 24, ∑ q : Fin 24,
          (6400 * P p p * P q q * (P p q) ^ 2 + 640 * (P p q) ^ 4)) * Z8 := by
    have hrew : (fun Ξ => (block24QuarticCentered M hβ.le y Ξ) ^ 2 * su3DampedGaussWeight M β Ξ) =
        fun Ξ => (β ^ 2 / 20736 : ℝ) *
          ∑ p : Fin 24, ∑ q : Fin 24, Δ p Ξ * Δ q Ξ * su3DampedGaussWeight M β Ξ := by
      funext Ξ; unfold block24QuarticCentered
      rw [mul_pow, show (β / 144 : ℝ) ^ 2 = β ^ 2 / 20736 by ring, mul_assoc]
      congr 1
      rw [sq (∑ p : Fin 24, Δ p Ξ), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun p _ =>
        MeasureTheory.integrable_finsetSum _ fun q _ => (hcov p q).2.1]
    have hinner : ∀ p : Fin 24,
        (∫ Ξ, ∑ q : Fin 24, Δ p Ξ * Δ q Ξ * su3DampedGaussWeight M β Ξ) =
          (∑ q : Fin 24, (6400 * P p p * P q q * (P p q) ^ 2 + 640 * (P p q) ^ 4)) * Z8 := fun p => by
      rw [MeasureTheory.integral_finsetSum _ fun q _ => (hcov p q).2.1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => (hcov p q).2.2.2
    rw [Finset.sum_congr rfl fun p _ => hinner p, ← Finset.sum_mul]; ring
  rw [hvar_eq]
  have hplaq := dampedHessianOp_thomson_allM_plaq_sums M hβ y
  have hP_nn (p : Fin 24) : 0 ≤ P p p := (dampedHessianOp_thomson_allM_covariance_bounds M hβ).1 (d1Vec y p)
  have hP_max (p : Fin 24) : P p p ≤ (3001 / 1000 : ℝ) / β := hplaq.1 p
  have hP_sum1 : ∑ p : Fin 24, P p p ≤ 50 / β := hplaq.2.1
  have hP_sum2 : ∑ p : Fin 24, (P p p) ^ 2 ≤ 110 / β ^ 2 := hplaq.2.2
  have hPpq_sq (p q : Fin 24) : (P p q) ^ 2 ≤ ((3001 / 1000 : ℝ) / β) ^ 2 := by
    have hcs : (P p q) ^ 2 ≤ P p p * P q q := by
      have hW2 := dampedGaussian_exact_wick_moments_and_cov M hβ.le
      have hZ1_pos := (dampedGaussWeight_integrable_and_pos M hβ.le).2.1
      have hquad (t : ℝ) : 0 ≤ t ^ 2 * P p p - 2 * t * P p q + P q q := by
        have hnn : 0 ≤ blockVecInner M (t • d1Vec y p - d1Vec y q)
            ((dampedHessianEquiv M hβ.le).symm (t • d1Vec y p - d1Vec y q)) :=
          (dampedHessianOp_thomson_allM_covariance_bounds M hβ).1 _
        have hsym : blockVecInner M (d1Vec y q) ((dampedHessianEquiv M hβ.le).symm (d1Vec y p)) = P p q := by
          have h1 := (hW2.2 (d1Vec y q) (d1Vec y p)).2
          have h2 := (hW2.2 (d1Vec y p) (d1Vec y q)).2
          have heq : (∫ ξ, blockVecInner M (d1Vec y q) ξ * blockVecInner M (d1Vec y p) ξ * dampedGaussWeight M β ξ) =
              ∫ ξ, blockVecInner M (d1Vec y p) ξ * blockVecInner M (d1Vec y q) ξ * dampedGaussWeight M β ξ :=
            MeasureTheory.integral_congr_ae (ae_of_all _ fun ξ => by ring)
          rw [h1, h2] at heq; exact mul_right_cancel₀ hZ1_pos.ne' heq
        have hexp : blockVecInner M (t • d1Vec y p - d1Vec y q)
            ((dampedHessianEquiv M hβ.le).symm (t • d1Vec y p - d1Vec y q)) =
            t ^ 2 * P p p - 2 * t * P p q + P q q := by
          have h1 : t • d1Vec y p - d1Vec y q = t • d1Vec y p + (-1 : ℝ) • d1Vec y q := by
            rw [sub_eq_add_neg, neg_one_smul]
          rw [h1, map_add, map_smul, map_smul]
          simp only [blockVecInner_add_left, blockVecInner_add_right,
            blockVecInner_smul_left, blockVecInner_smul_right]
          rw [hsym]; dsimp only [P]; ring
        linarith
      by_cases hp0 : P p p = 0
      · by_contra hlt; push Not at hlt
        rw [hp0, zero_mul] at hlt
        have hne : P p q ≠ 0 := by intro h; rw [h] at hlt; norm_num at hlt
        have hq := hquad ((P q q + 1) / (2 * P p q))
        rw [hp0, mul_zero, zero_sub] at hq
        have hcancel : 2 * ((P q q + 1) / (2 * P p q)) * P p q = P q q + 1 := by field_simp [hne]
        linarith
      · have hp_pos : 0 < P p p := lt_of_le_of_ne (hP_nn p) (Ne.symm hp0)
        have hq := hquad (P p q / P p p)
        have hmul := mul_le_mul_of_nonneg_left hq hp_pos.le
        have heq : P p p * ((P p q / P p p) ^ 2 * P p p - 2 * (P p q / P p p) * P p q + P q q) =
            P p p * P q q - (P p q) ^ 2 := by field_simp [hp_pos.ne']; ring
        linarith
    rw [sq ((3001 / 1000 : ℝ) / β)]
    exact hcs.trans (mul_le_mul (hP_max p) (hP_max q) (hP_nn q) (by positivity))
  have hsum_le : ∑ p : Fin 24, ∑ q : Fin 24, (6400 * P p p * P q q * (P p q) ^ 2 + 640 * (P p q) ^ 4) ≤
      (6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (110 / β ^ 2) +
        640 * ((3001 / 1000 : ℝ) / β) ^ 2 * (50 / β)) := by
    have hinner (p : Fin 24) :
        ∑ q : Fin 24, (6400 * P p p * P q q * (P p q) ^ 2 + 640 * (P p q) ^ 4) ≤
          (6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (P p p) ^ 2 +
            640 * ((3001 / 1000 : ℝ) / β) ^ 2 * P p p) := by
      have hterm (q : Fin 24) :
          6400 * P p p * P q q * (P p q) ^ 2 + 640 * (P p q) ^ 4 ≤
            (6400 * P p p * ((3001 / 1000 : ℝ) / β) + 640 * ((3001 / 1000 : ℝ) / β) ^ 2) * (P p q) ^ 2 := by
        have h1 : 6400 * P p p * P q q * (P p q) ^ 2 ≤
            6400 * P p p * ((3001 / 1000 : ℝ) / β) * (P p q) ^ 2 := by
          have hnn : 0 ≤ 6400 * P p p * (P p q) ^ 2 := by
            have := hP_nn p; positivity
          nlinarith [hP_max q]
        have h2 : 640 * (P p q) ^ 4 ≤ 640 * ((3001 / 1000 : ℝ) / β) ^ 2 * (P p q) ^ 2 := by
          have hpow4 : (P p q) ^ 4 = (P p q) ^ 2 * (P p q) ^ 2 := by ring
          rw [hpow4]
          have := mul_le_mul_of_nonneg_right (hPpq_sq p q) (sq_nonneg (P p q))
          nlinarith
        linarith
      have hgram := d1_gram_sq_le_six_div_beta_diag M hβ y p
      calc ∑ q : Fin 24, (6400 * P p p * P q q * (P p q) ^ 2 + 640 * (P p q) ^ 4)
          ≤ ∑ q : Fin 24,
              (6400 * P p p * ((3001 / 1000 : ℝ) / β) + 640 * ((3001 / 1000 : ℝ) / β) ^ 2) * (P p q) ^ 2 :=
            Finset.sum_le_sum fun q _ => hterm q
        _ = (6400 * P p p * ((3001 / 1000 : ℝ) / β) + 640 * ((3001 / 1000 : ℝ) / β) ^ 2) *
              ∑ q : Fin 24, (P p q) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (6400 * P p p * ((3001 / 1000 : ℝ) / β) + 640 * ((3001 / 1000 : ℝ) / β) ^ 2) *
              ((6 / β) * P p p) :=
            mul_le_mul_of_nonneg_left hgram (by have := hP_nn p; positivity)
        _ = (6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (P p p) ^ 2 +
              640 * ((3001 / 1000 : ℝ) / β) ^ 2 * P p p) := by ring
    calc ∑ p : Fin 24, ∑ q : Fin 24, (6400 * P p p * P q q * (P p q) ^ 2 + 640 * (P p q) ^ 4)
        ≤ ∑ p : Fin 24, (6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (P p p) ^ 2 +
            640 * ((3001 / 1000 : ℝ) / β) ^ 2 * P p p) :=
          Finset.sum_le_sum fun p _ => hinner p
      _ = (6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (∑ p : Fin 24, (P p p) ^ 2) +
            640 * ((3001 / 1000 : ℝ) / β) ^ 2 * (∑ p : Fin 24, P p p)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (110 / β ^ 2) +
            640 * ((3001 / 1000 : ℝ) / β) ^ 2 * (50 / β)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left hP_sum2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hP_sum1 (by positivity)
  have hcoef : (β ^ 2 / 41472 : ℝ) *
      ((6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (110 / β ^ 2) +
        640 * ((3001 / 1000 : ℝ) / β) ^ 2 * (50 / β))) ≤ 348 / β ^ 2 := by
    have hrew : (β ^ 2 / 41472 : ℝ) *
        ((6 / β) * (6400 * ((3001 / 1000 : ℝ) / β) * (110 / β ^ 2) +
          640 * ((3001 / 1000 : ℝ) / β) ^ 2 * (50 / β))) =
        ((6 / 41472 : ℝ) * (6400 * (3001 / 1000) * 110 + 640 * (3001 / 1000) ^ 2 * 50)) / β ^ 2 := by
      field_simp [hβ.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg β)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hcoef) hZ8_pos.le

/-! ### Theorem 3C: Exact `3 × 3` Loewner Gram-Determinant Cubic Bounds (`M = 2: ≤ 504/100`, `M ≥ 3: ≤ 459/100`) -/

private lemma dampedHessianEquiv_symm_symm_15 (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (u v : Site M → Fin 17 → ℝ) :
    blockVecInner M u ((dampedHessianEquiv M hβ).symm v) =
    blockVecInner M v ((dampedHessianEquiv M hβ).symm u) := by
  have hW2 := dampedGaussian_exact_wick_moments_and_cov M hβ
  have hZ1_pos := (dampedGaussWeight_integrable_and_pos M hβ).2.1
  have h1 := (hW2.2 u v).2
  have h2 := (hW2.2 v u).2
  have heq : (∫ ξ, blockVecInner M u ξ * blockVecInner M v ξ * dampedGaussWeight M β ξ) =
      ∫ ξ, blockVecInner M v ξ * blockVecInner M u ξ * dampedGaussWeight M β ξ :=
    MeasureTheory.integral_congr_ae (ae_of_all _ fun ξ => by ring)
  rw [h1, h2] at heq
  exact mul_right_cancel₀ hZ1_pos.ne' heq

/-- **Theorem 3C (EXACT `3 × 3` THOMSON GRAM-DETERMINANT CUBIC CUMULANT BOUNDS — `M = 2: 504/100`, `M ≥ 3: 459/100`):**
For EVERY `M : ℕ+`, EVERY `β > 0`, EVERY block `y : Site M`, EVERY plaquette `p : Fin 24`,
and EVERY pair of on-plaquette chords `a, b : Fin 17` (`q4D1BFS p a ≠ 0 ∧ q4D1BFS p b ≠ 0`):
- For ALL `M : ℕ+`: `cubInt ≤ ((803 / 100) / β) * Z₈`;
- For ALL `M ≥ 2`: **`cubInt ≤ ((504 / 100) / β) * Z₈`** (`1.44×` sharper than Lemma #14's `727/100`!);
- For ALL `M ≥ 3`: **`cubInt ≤ ((459 / 100) / β) * Z₈`** (`1.43×` sharper than Lemma #14's `655/100`!)! -/
theorem dampedHessianOp_star9_gram_cubic_bounds (M : ℕ+) {β : ℝ} (hβ : 0 < β)
    (y : Site M) (p : Fin 24) (a b : Fin 17) (ha : q4D1BFS p a ≠ 0) (hb : q4D1BFS p b ≠ 0) :
    let Z8 := ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ
    let cubInt := (β ^ 2 / 72) *
      ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        su3CubicVertex (su3LinField (d1Vec y p) Ξ) (su3LinkField Ξ y a) (su3LinkField Ξ y b) ^ 2 *
          su3DampedGaussWeight M β Ξ
    cubInt ≤ ((803 / 100 : ℝ) / β) * Z8 ∧
    (2 ≤ M.val → cubInt ≤ ((504 / 100 : ℝ) / β) * Z8) ∧
    (3 ≤ M.val → cubInt ≤ ((459 / 100 : ℝ) / β) * Z8) := by
  intro Z8 cubInt
  have hZ8_pos : 0 < Z8 := by
    have h1 := dampedGaussWeight_integrable_and_pos M hβ.le
    dsimp only [Z8, su3DampedGaussWeight]
    rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_pos h1.2.1 8
  by_cases hp4 : p ∈ q4FourChordPlaqs
  · by_cases hab : a = b
    · subst hab
      have hzero : cubInt = 0 := by
        dsimp only [cubInt]
        have hfn : (fun Ξ => su3CubicVertex (su3LinField (d1Vec y p) Ξ) (su3LinkField Ξ y a)
            (su3LinkField Ξ y a) ^ 2 * su3DampedGaussWeight M β Ξ) = fun _ => 0 := by
          funext Ξ
          rw [(su3CubicVertex_orthog (su3LinkField_mem_su3 Ξ y a) (su3LinkField_mem_su3 Ξ y a)).2.1]
          ring
        rw [hfn, MeasureTheory.integral_zero, mul_zero]
      rw [hzero]
      exact ⟨by positivity, fun _ => by positivity, fun _ => by positivity⟩
    · -- Non-degenerate 4-chord case `p ∈ q4FourChordPlaqs`, `a ≠ b`:
      have hM1_all := (dampedHessianOp_sub1k_allM_cubic_bound M hβ y p a b ha hb).1
      -- Helper: prove `(2/3) β² covDet3(B) ≤ (Bnd / 100) / β` from `G` via `covDet3_mono_of_loewner`!
      have hgram_det (G : Fin 17 → Fin 17 → ℤ)
          (hG_sym : ∀ i j : Fin 17, G i j = G j i)
          (hG_loewner : ∀ w : Fin 17 → ℝ,
            blockVecInner M (blockLocalVec y w) ((dampedHessianEquiv M hβ.le).symm (blockLocalVec y w)) ≤
              (6 / (1000000 * β)) * ∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * w i * w j)
          (Bnd : ℤ)
          (hdet_cert : 144 * covDet3GramInt G p a b ≤ Bnd * 10000000000000000) :
          cubInt ≤ ((Bnd : ℝ) / 100 / β) * Z8 := by
        have hwick := (su3DampedGaussian_exact_wick_and_cubic_det M hβ.le).2
          (d1Vec y p) (chordUnitVec y a) (chordUnitVec y b)
        have hrew : cubInt =
            ((2 / 3 : ℝ) * β ^ 2 * covDet3
              (blockVecInner M (d1Vec y p) ((dampedHessianEquiv M hβ.le).symm (d1Vec y p)))
              (blockVecInner M (chordUnitVec y a) ((dampedHessianEquiv M hβ.le).symm (chordUnitVec y a)))
              (blockVecInner M (chordUnitVec y b) ((dampedHessianEquiv M hβ.le).symm (chordUnitVec y b)))
              (blockVecInner M (d1Vec y p) ((dampedHessianEquiv M hβ.le).symm (chordUnitVec y a)))
              (blockVecInner M (d1Vec y p) ((dampedHessianEquiv M hβ.le).symm (chordUnitVec y b)))
              (blockVecInner M (chordUnitVec y a) ((dampedHessianEquiv M hβ.le).symm (chordUnitVec y b)))) * Z8 := by
          dsimp only [cubInt, Z8]
          have hfn : (fun Ξ => su3CubicVertex (su3LinField (d1Vec y p) Ξ) (su3LinkField Ξ y a)
              (su3LinkField Ξ y b) ^ 2 * su3DampedGaussWeight M β Ξ) =
              fun Ξ => su3CubicVertex (su3LinField (d1Vec y p) Ξ)
                (su3LinField (chordUnitVec y a) Ξ) (su3LinField (chordUnitVec y b) Ξ) ^ 2 *
                su3DampedGaussWeight M β Ξ := by
            funext Ξ; rw [su3LinField_chordUnitVec, su3LinField_chordUnitVec]
          rw [hfn, hwick.1]; ring
        rw [hrew]
        set v0 := d1Vec y p
        set v1 := chordUnitVec y a
        set v2 := chordUnitVec y b
        set b00 := blockVecInner M v0 ((dampedHessianEquiv M hβ.le).symm v0)
        set b11 := blockVecInner M v1 ((dampedHessianEquiv M hβ.le).symm v1)
        set b22 := blockVecInner M v2 ((dampedHessianEquiv M hβ.le).symm v2)
        set b01 := blockVecInner M v0 ((dampedHessianEquiv M hβ.le).symm v1)
        set b02 := blockVecInner M v0 ((dampedHessianEquiv M hβ.le).symm v2)
        set b12 := blockVecInner M v1 ((dampedHessianEquiv M hβ.le).symm v2)
        set S : ℝ := 6 / (1000000 * β)
        have hS_pos : 0 < S := by positivity
        set a00 : ℝ := S * (gramPlaqPlaq G p : ℝ)
        set a11 : ℝ := S * (G a a : ℝ)
        set a22 : ℝ := S * (G b b : ℝ)
        set a01 : ℝ := S * (gramPlaqChord G p a : ℝ)
        set a02 : ℝ := S * (gramPlaqChord G p b : ℝ)
        set a12 : ℝ := S * (G a b : ℝ)
        have hquad_B (x0 x1 x2 : ℝ) :
            blockVecInner M (x0 • v0 + x1 • v1 + x2 • v2)
              ((dampedHessianEquiv M hβ.le).symm (x0 • v0 + x1 • v1 + x2 • v2)) =
            b00 * x0 ^ 2 + b11 * x1 ^ 2 + b22 * x2 ^ 2 +
              2 * b01 * x0 * x1 + 2 * b02 * x0 * x2 + 2 * b12 * x1 * x2 := by
          rw [map_add, map_add, map_smul, map_smul, map_smul]
          simp only [blockVecInner_add_left, blockVecInner_add_right,
            blockVecInner_smul_left, blockVecInner_smul_right]
          rw [dampedHessianEquiv_symm_symm_15 M hβ.le v1 v0,
              dampedHessianEquiv_symm_symm_15 M hβ.le v2 v0,
              dampedHessianEquiv_symm_symm_15 M hβ.le v2 v1]
          dsimp only [b00, b11, b22, b01, b02, b12]; ring
        have hquad_A (x0 x1 x2 : ℝ) :
            S * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) *
              (x0 * (q4D1BFS p i : ℝ) + x1 * (if i = a then 1 else 0) + x2 * (if i = b then 1 else 0)) *
              (x0 * (q4D1BFS p j : ℝ) + x1 * (if j = a then 1 else 0) + x2 * (if j = b then 1 else 0))) =
            a00 * x0 ^ 2 + a11 * x1 ^ 2 + a22 * x2 ^ 2 +
              2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2 := by
          let u0 (i : Fin 17) : ℝ := (q4D1BFS p i : ℝ)
          let u1 (i : Fin 17) : ℝ := if i = a then 1 else 0
          let u2 (i : Fin 17) : ℝ := if i = b then 1 else 0
          have hsym_sum (f g : Fin 17 → ℝ) :
              (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * f i * g j) =
              ∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * g i * f j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hG_sym j i]; ring
          have h00 : (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u0 i * u0 j) = (gramPlaqPlaq G p : ℝ) := by
            rw [gramPlaqPlaq_eq G p]; push_cast
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [u0]; ring
          have h01 : (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u0 i * u1 j) = (gramPlaqChord G p a : ℝ) := by
            rw [gramPlaqChord_eq G p a]; push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single a]
            · dsimp [u0, u1]; simp [mul_comm]
            · intro j _ hj; dsimp [u1]; simp [hj]
            · intro hm; exact (hm (Finset.mem_univ a)).elim
          have h02 : (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u0 i * u2 j) = (gramPlaqChord G p b : ℝ) := by
            rw [gramPlaqChord_eq G p b]; push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single b]
            · dsimp [u0, u2]; simp [mul_comm]
            · intro j _ hj; dsimp [u2]; simp [hj]
            · intro hm; exact (hm (Finset.mem_univ b)).elim
          have h11 : (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u1 i * u1 j) = (G a a : ℝ) := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single a]
              · dsimp [u1]; simp
              · intro j _ hj; dsimp [u1]; simp [hj]
              · intro hm; exact (hm (Finset.mem_univ a)).elim
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by dsimp [u1]; simp [hi]
            · intro hm; exact (hm (Finset.mem_univ a)).elim
          have h22 : (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u2 i * u2 j) = (G b b : ℝ) := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · dsimp [u2]; simp
              · intro j _ hj; dsimp [u2]; simp [hj]
              · intro hm; exact (hm (Finset.mem_univ b)).elim
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by dsimp [u2]; simp [hi]
            · intro hm; exact (hm (Finset.mem_univ b)).elim
          have h12 : (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u1 i * u2 j) = (G a b : ℝ) := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · dsimp [u1, u2]; simp
              · intro j _ hj; dsimp [u2]; simp [hj]
              · intro hm; exact (hm (Finset.mem_univ b)).elim
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by dsimp [u1]; simp [hi]
            · intro hm; exact (hm (Finset.mem_univ a)).elim
          have hexp :
              (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) *
                (x0 * u0 i + x1 * u1 i + x2 * u2 i) * (x0 * u0 j + x1 * u1 j + x2 * u2 j)) =
              x0 ^ 2 * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u0 i * u0 j) +
              x1 ^ 2 * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u1 i * u1 j) +
              x2 ^ 2 * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u2 i * u2 j) +
              2 * x0 * x1 * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u0 i * u1 j) +
              2 * x0 * x2 * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u0 i * u2 j) +
              2 * x1 * x2 * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) * u1 i * u2 j) := by
            have h10 := hsym_sum u1 u0
            have h20 := hsym_sum u2 u0
            have h21 := hsym_sum u2 u1
            have hterm : ∀ i j : Fin 17,
                (G i j : ℝ) * (x0 * u0 i + x1 * u1 i + x2 * u2 i) * (x0 * u0 j + x1 * u1 j + x2 * u2 j) =
                x0 ^ 2 * ((G i j : ℝ) * u0 i * u0 j) +
                x1 ^ 2 * ((G i j : ℝ) * u1 i * u1 j) +
                x2 ^ 2 * ((G i j : ℝ) * u2 i * u2 j) +
                (x0 * x1) * ((G i j : ℝ) * u0 i * u1 j) +
                (x0 * x1) * ((G i j : ℝ) * u1 i * u0 j) +
                (x0 * x2) * ((G i j : ℝ) * u0 i * u2 j) +
                (x0 * x2) * ((G i j : ℝ) * u2 i * u0 j) +
                (x1 * x2) * ((G i j : ℝ) * u1 i * u2 j) +
                (x1 * x2) * ((G i j : ℝ) * u2 i * u1 j) := fun i j => by ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [h10, h20, h21]; ring
          change S * (∑ i : Fin 17, ∑ j : Fin 17, (G i j : ℝ) *
            (x0 * u0 i + x1 * u1 i + x2 * u2 i) * (x0 * u0 j + x1 * u1 j + x2 * u2 j)) = _
          rw [hexp, h00, h11, h22, h01, h02, h12]
          dsimp only [a00, a11, a22, a01, a02, a12]; ring
        have hdet_le : covDet3 b00 b11 b22 b01 b02 b12 ≤ covDet3 a00 a11 a22 a01 a02 a12 := by
          refine covDet3_mono_of_loewner b00 b11 b22 b01 b02 b12 a00 a11 a22 a01 a02 a12
            (fun x0 x1 x2 => by
              rw [← hquad_B x0 x1 x2]
              exact (dampedHessianOp_thomson_allM_covariance_bounds M hβ).1 _)
            (fun x0 x1 x2 => by
              let w : Fin 17 → ℝ := fun i =>
                x0 * (q4D1BFS p i : ℝ) + x1 * (if i = a then 1 else 0) + x2 * (if i = b then 1 else 0)
              have hloc : x0 • v0 + x1 • v1 + x2 • v2 = blockLocalVec y w := by
                funext y' c
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0, v1, v2,
                  d1Vec, chordUnitVec, blockLocalVec, w]
                by_cases hy : y' = y <;> simp [hy]
              have h := hG_loewner w
              rw [← hloc, hquad_B x0 x1 x2] at h
              have hA := hquad_A x0 x1 x2
              linarith)
        have hdet_A_eq : covDet3 a00 a11 a22 a01 a02 a12 = S ^ 3 * (covDet3GramInt G p a b : ℝ) := by
          unfold covDet3 covDet3GramInt; dsimp only [a00, a11, a22, a01, a02, a12]; push_cast; ring
        have hcert_R : (144 : ℝ) * (covDet3GramInt G p a b : ℝ) ≤ (Bnd : ℝ) * 10000000000000000 := by
          exact_mod_cast hdet_cert
        have hbound : (2 / 3 : ℝ) * β ^ 2 * covDet3 b00 b11 b22 b01 b02 b12 ≤ (Bnd : ℝ) / 100 / β := by
          calc (2 / 3 : ℝ) * β ^ 2 * covDet3 b00 b11 b22 b01 b02 b12
              ≤ (2 / 3 : ℝ) * β ^ 2 * (S ^ 3 * (covDet3GramInt G p a b : ℝ)) := by
                  rw [← hdet_A_eq]; exact mul_le_mul_of_nonneg_left hdet_le (by positivity)
            _ = (144 * (covDet3GramInt G p a b : ℝ)) / (1000000000000000000 * β) := by
                  dsimp only [S]; field_simp [hβ.ne']; ring
            _ ≤ ((Bnd : ℝ) * 10000000000000000) / (1000000000000000000 * β) :=
                  div_le_div_of_nonneg_right hcert_R (by positivity)
            _ = (Bnd : ℝ) / 100 / β := by field_simp [hβ.ne']; ring
        exact mul_le_mul_of_nonneg_right hbound hZ8_pos.le
      -- Look up `(a, _)` and `(b, _)` inside `plaqChordsArr.getD p.val []`:
      have hmem_a : ∃ t1 ∈ plaqChordsArr.getD p.val [], t1.1 = a := by
        have hsp := (star9_geometry_and_sparse_spec.2.2.1 p).2 a
        rw [if_neg ha] at hsp
        have hne : (plaqChordsArr.getD p.val []).filter (fun x => x.1 = a) ≠ [] := by
          intro h0; rw [h0] at hsp; simp at hsp
        obtain ⟨t1, ht1⟩ := List.exists_mem_of_ne_nil _ hne
        have hf := List.mem_filter.mp ht1
        exact ⟨t1, hf.1, by simpa using hf.2⟩
      have hmem_b : ∃ t2 ∈ plaqChordsArr.getD p.val [], t2.1 = b := by
        have hsp := (star9_geometry_and_sparse_spec.2.2.1 p).2 b
        rw [if_neg hb] at hsp
        have hne : (plaqChordsArr.getD p.val []).filter (fun x => x.1 = b) ≠ [] := by
          intro h0; rw [h0] at hsp; simp at hsp
        obtain ⟨t2, ht2⟩ := List.exists_mem_of_ne_nil _ hne
        have hf := List.mem_filter.mp ht2
        exact ⟨t2, hf.1, by simpa using hf.2⟩
      obtain ⟨t1, ht1_mem, ht1_eq⟩ := hmem_a
      obtain ⟨t2, ht2_mem, ht2_eq⟩ := hmem_b
      refine ⟨hM1_all, ?_, ?_⟩
      · intro hM2_ge
        by_cases hM2 : M.val = 2
        · have hM1_ne : M.val ≠ 1 := by omega
          have hcert := star9Gram_42_det_bounds.2 p hp4 t1 ht1_mem t2 ht2_mem (by rwa [ht1_eq, ht2_eq])
          rw [ht1_eq, ht2_eq] at hcert
          have h := hgram_det star9GramM2 star9GramM2_symm (fun w => by
            have ht := star9_lincomb_thomson_bound M hβ y w
            simpa [hM1_ne, hM2] using ht) 504 hcert
          simpa using h
        · have hM3 : 3 ≤ M.val := by omega
          have hM1_ne : M.val ≠ 1 := by omega
          have hcert := star9Gram_42_det_bounds.1 p hp4 t1 ht1_mem t2 ht2_mem (by rwa [ht1_eq, ht2_eq])
          rw [ht1_eq, ht2_eq] at hcert
          have h := hgram_det star9GramU star9GramU_symm (fun w => by
            have ht := star9_lincomb_thomson_bound M hβ y w
            simpa [hM1_ne, hM2] using ht) 459 hcert
          have hle : ((459 : ℝ) / 100 / β) * Z8 ≤ ((504 / 100 : ℝ) / β) * Z8 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hβ.le) hZ8_pos.le
          exact (by simpa using h : cubInt ≤ ((459 : ℝ) / 100 / β) * Z8).trans hle
      · intro hM3
        have hM1_ne : M.val ≠ 1 := by omega
        have hM2_ne : M.val ≠ 2 := by omega
        have hcert := star9Gram_42_det_bounds.1 p hp4 t1 ht1_mem t2 ht2_mem (by rwa [ht1_eq, ht2_eq])
        rw [ht1_eq, ht2_eq] at hcert
        have h := hgram_det star9GramU star9GramU_symm (fun w => by
          have ht := star9_lincomb_thomson_bound M hβ y w
          simpa [hM1_ne, hM2_ne] using ht) 459 hcert
        simpa using h
  · have hzero : cubInt = 0 := by
      dsimp only [cubInt]
      have hfn : (fun Ξ => su3CubicVertex (su3LinField (d1Vec y p) Ξ) (su3LinkField Ξ y a)
          (su3LinkField Ξ y b) ^ 2 * su3DampedGaussWeight M β Ξ) = fun _ => 0 := by
        funext Ξ
        rw [su3_q4_seventeen_plaquettes_zero_cubic.2.2 M y p a b Ξ hp4 ha hb]; ring
      rw [hfn, MeasureTheory.integral_zero, mul_zero]
    rw [hzero]
    exact ⟨by positivity, fun _ => by positivity, fun _ => by positivity⟩

/-! ## Section 4: Unconditional Sub-`250` Multi-Block (`M ≥ 2: β ≥ 245`, `M ≥ 3: β ≥ 230`) & Sub-`340` All-`M` (`β ≥ 335`) UV RG Collapse + Exact Two-Species 2-Loop `R_Λ^{exact}` Bridges -/

/-- Constant sub-`250` small-field link cutoff `r = 4` (strictly inside `√2 π ≈ 4.4429`). -/
def balabanSub250R : ℝ := 4

/-- Exact vortex-exclusion plaquette defect threshold `δ = 1` (`Re Tr(U_p) ≥ 0`, matching Lemma #4). -/
def balabanSub250Delta : ℝ := 1

/-- Matched midpoint-`8D` Haar-ball radius `ε(β) = 2 / √β` (`(49/16) β ε² = 49/4` constant!). -/
def balabanSub250Eps (β : ℝ) : ℝ := 2 / Real.sqrt β

/-- Concrete 5-channel small-field RG source for ALL multi-block lattices `M ≥ 2` at `β ≥ 245`:
- Channel 1 (Exact `3 × 3` Thomson `Star₉` Gram-determinant cubic cumulant): `(504 / 100) / β`;
- Channel 2 (Thomson-sharpened full-`24` vacuum-subtracted quartic variance `(1/2) Var₈(ΔV₄)`): `348 / β²`;
- Channel 3 (`‖X‖ ≤ 4` `9/1024` 17-link block Haar-Jacobian quartic): `44 / β²`;
- Channel 4 (Midpoint-`8D` + Haar-Symmetric Jensen-Axial Large-Field Peierls activity at `δ = 1, ε = 2/√β`);
- Channel 5 (Thomson-sharpened `136 M⁴`-dim coupled-Gaussian block tail `272 exp(-β/3)`). -/
def su3Sub250Mge2RGSource (β : ℝ) : ℝ :=
  if 245 ≤ β then
    (504 / 100 : ℝ) / β + (348 + 44 : ℝ) / β ^ 2 +
      blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β))
        (balabanSub250Eps β) β balabanSub250Delta +
      272 * Real.exp (-β * balabanSub250R ^ 2 / 48)
  else 1

lemma su3Sub250Mge2RGSource_nonneg (β : ℝ) : 0 ≤ su3Sub250Mge2RGSource β := by
  unfold su3Sub250Mge2RGSource
  split_ifs with hβ
  · have hβ_pos : 0 < β := by linarith
    have hε_pos : 0 < balabanSub250Eps β := by
      unfold balabanSub250Eps; exact div_pos (by norm_num) (Real.sqrt_pos.mpr hβ_pos)
    have hlf_pos : 0 < blockLargeFieldActivityAxialJensen
        (haarBallFloor8DMidpoint (balabanSub250Eps β)) (balabanSub250Eps β) β balabanSub250Delta := by
      unfold blockLargeFieldActivityAxialJensen
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (peierlsFactorAxialJensen_pos
        (haarBallFloor8DMidpoint_pos hε_pos) _ _ _) _)
    positivity
  · norm_num

/-- Concrete 5-channel small-field RG source for ALL `M : ℕ+` (`M ≥ 1`) at `β ≥ 335`
(using Lemma #14's exact `M = 1` `42`-det Loewner cubic `(803/100)/β` + Theorem 3B's `348/β²`!). -/
def su3Sub335AllMRGSource (β : ℝ) : ℝ :=
  if 335 ≤ β then
    (803 / 100 : ℝ) / β + (348 + 44 : ℝ) / β ^ 2 +
      blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β))
        (balabanSub250Eps β) β balabanSub250Delta +
      272 * Real.exp (-β * balabanSub250R ^ 2 / 48)
  else 1

lemma su3Sub335AllMRGSource_nonneg (β : ℝ) : 0 ≤ su3Sub335AllMRGSource β := by
  unfold su3Sub335AllMRGSource
  split_ifs with hβ
  · have hβ_pos : 0 < β := by linarith
    have hε_pos : 0 < balabanSub250Eps β := by
      unfold balabanSub250Eps; exact div_pos (by norm_num) (Real.sqrt_pos.mpr hβ_pos)
    have hlf_pos : 0 < blockLargeFieldActivityAxialJensen
        (haarBallFloor8DMidpoint (balabanSub250Eps β)) (balabanSub250Eps β) β balabanSub250Delta := by
      unfold blockLargeFieldActivityAxialJensen
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (peierlsFactorAxialJensen_pos
        (haarBallFloor8DMidpoint_pos hε_pos) _ _ _) _)
    positivity
  · norm_num

/-- Separate `N₃₃` large-field Peierls channel source at `β ≥ 230` (clamped to `1` below `230`). -/
def su3Sub250LFSource (β : ℝ) : ℝ :=
  if 230 ≤ β then
    blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β))
      (balabanSub250Eps β) β balabanSub250Delta
  else 1

lemma su3Sub250LFSource_nonneg (β : ℝ) : 0 ≤ su3Sub250LFSource β := by
  unfold su3Sub250LFSource
  split_ifs with hβ
  · have hβ_pos : 0 < β := by linarith
    have hε_pos : 0 < balabanSub250Eps β := by
      unfold balabanSub250Eps; exact div_pos (by norm_num) (Real.sqrt_pos.mpr hβ_pos)
    unfold blockLargeFieldActivityAxialJensen
    exact (mul_pos (by norm_num) (Real.rpow_pos_of_pos (peierlsFactorAxialJensen_pos
      (haarBallFloor8DMidpoint_pos hε_pos) _ _ _) _)).le
  · norm_num

/-- Shared Midpoint-`8D` Haar-ball volume floor bound for `ε(β) = 2 / √β` on ALL `β ≥ 225`:
`(haarBallFloor8DMidpoint (2 / √β))⁻¹ ≤ 104,000 * β⁴` and `log (...)⁻¹ ≤ 58 / 5 + 4 * log β`. -/
private lemma haarBallFloor8DMidpoint_inv_sub250_bound {β : ℝ} (hβ : 225 ≤ β) :
    (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ ≤ 104000 * β ^ 4 ∧
    Real.log (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ ≤ 58 / 5 + 4 * Real.log β := by
  have hβ_pos : 0 < β := by linarith
  have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsq_ge15 : (15 : ℝ) ≤ Real.sqrt β := by
    rw [show (15 : ℝ) = Real.sqrt 225 by norm_num]
    exact Real.sqrt_le_sqrt hβ
  have hε_pos : 0 < balabanSub250Eps β := div_pos (by norm_num) hsq_pos
  have hinv_ε : (balabanSub250Eps β)⁻¹ = Real.sqrt β / 2 := by
    unfold balabanSub250Eps; rw [inv_div]
  have hceil_le (A : ℝ) (hA : 0 < A) :
      (Nat.ceil (A / balabanSub250Eps β) : ℝ) ≤ (A / 2 + 1 / 15) * Real.sqrt β := by
    have hdiv : A / balabanSub250Eps β = (A / 2) * Real.sqrt β := by
      rw [div_eq_mul_inv, hinv_ε]; ring
    rw [hdiv]
    have h1 : (Nat.ceil ((A / 2) * Real.sqrt β) : ℝ) < (A / 2) * Real.sqrt β + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [show (A / 2 + 1 / 15) * Real.sqrt β = (A / 2) * Real.sqrt β + (1 / 15) * Real.sqrt β by ring]
  have hfloor_inv : (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ ≤ 104000 * β ^ 4 := by
    unfold haarBallFloor8DMidpoint
    rw [inv_inv]
    have h29 := hceil_le 29 (by norm_num)
    have h8 := hceil_le 8 (by norm_num)
    have h5 := hceil_le 5 (by norm_num)
    have h4 := hceil_le 4 (by norm_num)
    have h14 := hceil_le 14 (by norm_num)
    have hprod_le :
        ((Nat.ceil (29 / balabanSub250Eps β) * Nat.ceil (8 / balabanSub250Eps β) *
          Nat.ceil (5 / balabanSub250Eps β) * Nat.ceil (5 / balabanSub250Eps β) *
          Nat.ceil (5 / balabanSub250Eps β) * Nat.ceil (4 / balabanSub250Eps β) *
          Nat.ceil (14 / balabanSub250Eps β) * Nat.ceil (14 / balabanSub250Eps β) : ℕ) : ℝ) ≤
        ((29 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((8 / 2 + 1 / 15 : ℝ) * Real.sqrt β) *
        ((5 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((5 / 2 + 1 / 15 : ℝ) * Real.sqrt β) *
        ((5 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((4 / 2 + 1 / 15 : ℝ) * Real.sqrt β) *
        ((14 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((14 / 2 + 1 / 15 : ℝ) * Real.sqrt β) := by
      push_cast; gcongr
    have hsq8 : (Real.sqrt β) ^ 8 = β ^ 4 := by
      rw [show (Real.sqrt β) ^ 8 = ((Real.sqrt β) ^ 2) ^ 4 by ring, Real.sq_sqrt hβ_pos.le]
    have hrew :
        ((29 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((8 / 2 + 1 / 15 : ℝ) * Real.sqrt β) *
        ((5 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((5 / 2 + 1 / 15 : ℝ) * Real.sqrt β) *
        ((5 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((4 / 2 + 1 / 15 : ℝ) * Real.sqrt β) *
        ((14 / 2 + 1 / 15 : ℝ) * Real.sqrt β) * ((14 / 2 + 1 / 15 : ℝ) * Real.sqrt β) =
        ((29 / 2 + 1 / 15 : ℝ) * (8 / 2 + 1 / 15) * (5 / 2 + 1 / 15) ^ 3 * (4 / 2 + 1 / 15) *
          (14 / 2 + 1 / 15) ^ 2) * β ^ 4 := by
      rw [← hsq8]; ring
    have hconst : (29 / 2 + 1 / 15 : ℝ) * (8 / 2 + 1 / 15) * (5 / 2 + 1 / 15) ^ 3 *
        (4 / 2 + 1 / 15) * (14 / 2 + 1 / 15) ^ 2 ≤ 104000 := by norm_num
    exact hprod_le.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_right hconst (by positivity))
  have hlog_floor : Real.log (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ ≤ 58 / 5 + 4 * Real.log β := by
    have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpos_fl : 0 < (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ :=
      inv_pos.mpr (haarBallFloor8DMidpoint_pos hε_pos)
    set C104 : ℝ := 104000
    have hC_pos : 0 < C104 := by dsimp only [C104]; positivity
    have h1 : Real.log (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ ≤ Real.log (C104 * β ^ 4) :=
      Real.log_le_log hpos_fl hfloor_inv
    rw [Real.log_mul hC_pos.ne' (pow_pos hβ_pos 4).ne', Real.log_pow] at h1
    have hlogC : Real.log C104 < 58 / 5 := by
      have hpow : C104 ^ 5 < (Real.exp 1) ^ 58 := by
        have ha : C104 ^ 5 < (2718 / 1000 : ℝ) ^ 58 := by dsimp only [C104]; norm_num
        have hb : (2718 / 1000 : ℝ) ^ 58 < (Real.exp 1) ^ 58 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
        exact ha.trans hb
      have hexp58 : C104 ^ 5 < Real.exp 58 := by
        rwa [show (58 : ℝ) = ((58 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h := Real.log_lt_log (pow_pos hC_pos 5) hexp58
      rw [Real.log_exp, Real.log_pow] at h
      have h5 : ((5 : ℕ) : ℝ) * Real.log C104 = 5 * Real.log C104 := by norm_num
      rw [h5] at h
      exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 5)).mpr h
    have h4 : ((4 : ℕ) : ℝ) * Real.log β = 4 * Real.log β := by norm_num
    rw [h4] at h1
    exact h1.trans (add_le_add hlogC.le le_rfl)
  exact ⟨hfloor_inv, hlog_floor⟩

/-- Shared Jensen-Axial Peierls exponent monotonicity (`(49/4) log β - β` antitone for `β ≥ 200`),
proving `peierlsFactorAxialJensen < 1` AND `blockLargeFieldActivityAxialJensen < 1 / 1,000,000`
AND `272 * exp(-β / 3) < 1 / 1,000,000` uniformly across ALL `β ≥ 230`! -/
private lemma sub250_peierls_and_tail_lt_one_millionth {β : ℝ} (hβ : 230 ≤ β) :
    peierlsFactorAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β)) (balabanSub250Eps β) β 1 ≤ 1 ∧
    blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β)) (balabanSub250Eps β) β 1 <
      1 / 1000000 ∧
    272 * Real.exp (-β * balabanSub250R ^ 2 / 48) < 1 / 1000000 := by
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < balabanSub250Eps β := div_pos (by norm_num) (Real.sqrt_pos.mpr hβ_pos)
  have hc_pos : 0 < haarBallFloor8DMidpoint (balabanSub250Eps β) := haarBallFloor8DMidpoint_pos hε_pos
  have hfl := haarBallFloor8DMidpoint_inv_sub250_bound (by linarith : (225 : ℝ) ≤ β)
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  -- Step 1: `log 230 < 55 / 10` (`230^10 < (2718/1000)^55 < e^55`):
  have hlog230 : Real.log 230 < 55 / 10 := by
    have hpow : (230 : ℝ) ^ 10 < (Real.exp 1) ^ 55 := by
      have ha : (230 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 55 := by norm_num
      have hb : (2718 / 1000 : ℝ) ^ 55 < (Real.exp 1) ^ 55 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
      exact ha.trans hb
    have hexp55 : (230 : ℝ) ^ 10 < Real.exp 55 := by
      rwa [show (55 : ℝ) = ((55 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h := Real.log_lt_log (by positivity) hexp55
    rw [Real.log_exp, Real.log_pow] at h
    have h10 : ((10 : ℕ) : ℝ) * Real.log 230 = 10 * Real.log 230 := by norm_num
    rw [h10] at h
    exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 10)).mpr h
  -- Step 2: `(49/4) log β - β ≤ (49/4) log 230 - 230`:
  have hanti : (49 / 4 : ℝ) * Real.log β - β ≤ (49 / 4 : ℝ) * Real.log 230 - 230 := by
    have hlog : Real.log (β / 230) ≤ β / 230 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hβ_pos.ne' (by norm_num)] at hlog
    have hcoef : (49 / 4 : ℝ) / 230 ≤ 1 := by norm_num
    have hmul : ((49 / 4 : ℝ) / 230) * (β - 230) ≤ 1 * (β - 230) :=
      mul_le_mul_of_nonneg_right hcoef (by linarith)
    have hrew : (49 / 4 : ℝ) * (β / 230 - 1) = ((49 / 4 : ℝ) / 230) * (β - 230) := by ring
    linarith
  -- Step 3: Exact log of `peierlsFactorAxialJensen ≤ -114`:
  have hβε2 : β * (balabanSub250Eps β) ^ 2 = 4 := by
    unfold balabanSub250Eps
    rw [div_pow, Real.sq_sqrt hβ_pos.le]; field_simp [hβ_pos.ne']; ring
  have hpf_eq : peierlsFactorAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β)) (balabanSub250Eps β) β 1 =
      Real.exp ((49 / 16 : ℝ) * Real.log (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ + 49 / 4 - β) := by
    unfold peierlsFactorAxialJensen
    rw [Real.rpow_def_of_pos hc_pos, ← Real.exp_add]
    congr 1
    rw [Real.log_inv]
    have hsub : -β * (1 - (49 / 16 : ℝ) * (balabanSub250Eps β) ^ 2) =
        (49 / 16 : ℝ) * (β * (balabanSub250Eps β) ^ 2) - β := by ring
    rw [hsub, hβε2]; ring
  have harg_le : (49 / 16 : ℝ) * Real.log (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ + 49 / 4 - β ≤ -114 := by
    have h1 : (49 / 16 : ℝ) * Real.log (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ ≤
        (49 / 16 : ℝ) * (58 / 5 + 4 * Real.log β) :=
      mul_le_mul_of_nonneg_left hfl.2 (by norm_num)
    linarith
  have hpf_le1 : peierlsFactorAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β)) (balabanSub250Eps β) β 1 ≤ 1 := by
    rw [hpf_eq]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hlf_lt : blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β))
      (balabanSub250Eps β) β 1 < 1 / 1000000 := by
    unfold blockLargeFieldActivityAxialJensen
    rw [hpf_eq, ← Real.exp_mul]
    have hexp_le : Real.exp (((49 / 16 : ℝ) * Real.log (haarBallFloor8DMidpoint (balabanSub250Eps β))⁻¹ + 49 / 4 - β) *
        ((1 : ℝ) / 6)) ≤ Real.exp (-19) := Real.exp_le_exp.mpr (by linarith)
    have h96_lt : 96 * Real.exp (-19) < 1 / 1000000 := by
      have hpow : (96000000 : ℝ) < (Real.exp 1) ^ 19 := by
        have ha : (96000000 : ℝ) < (2718 / 1000 : ℝ) ^ 19 := by norm_num
        have hb : (2718 / 1000 : ℝ) ^ 19 < (Real.exp 1) ^ 19 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
        exact ha.trans hb
      have hexp19 : (96000000 : ℝ) < Real.exp 19 := by
        rwa [show (19 : ℝ) = ((19 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 19)]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) h96_lt
  have htail_lt : 272 * Real.exp (-β * balabanSub250R ^ 2 / 48) < 1 / 1000000 := by
    have hexp_le : Real.exp (-β * balabanSub250R ^ 2 / 48) ≤ Real.exp (-20) := by
      unfold balabanSub250R; exact Real.exp_le_exp.mpr (by linarith)
    have h272_lt : 272 * Real.exp (-20) < 1 / 1000000 := by
      have hpow : (272000000 : ℝ) < (Real.exp 1) ^ 20 := by
        have ha : (272000000 : ℝ) < (2718 / 1000 : ℝ) ^ 20 := by norm_num
        have hb : (2718 / 1000 : ℝ) ^ 20 < (Real.exp 1) ^ 20 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
        exact ha.trans hb
      have hexp20 : (272000000 : ℝ) < Real.exp 20 := by
        rwa [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 20)]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) h272_lt
  exact ⟨hpf_le1, hlf_lt, htail_lt⟩

/-- **Master Theorem 4A (UNCONDITIONAL SUB-`250` MULTI-BLOCK `M ≥ 2` UV RG COLLAPSE AT `β ≥ 245`!):**
For EVERY multi-block lattice **`M ≥ 2`** and EVERY **`β ≥ 245`** (`3.71×` below Lemma #14's `910`,
`4.04×` below Lemma #14's `990`, `18.4×` below Lemma #13's `4,500`, `4.08 × 10³³×` below Lemma #9!):
ALL FIVE nonzero channels simultaneously collapse strictly inside the two-species `(N₉ SF, N₃₃ LF)`
Fernández–Procacci budgets (`su3Sub250Mge2RGSource β < 2715 / 100000 < 2771 / 100000`,
`su3Sub250LFSource β < 1 / 1000000 < 7 / 1000000`)! -/
theorem su3_sub250_multiblock_Mge2_collapse_at_245 (M : ℕ+) (hM2 : 2 ≤ M.val)
    {β : ℝ} (hβ : 245 ≤ β) :
    let r := balabanSub250R
    let δ := balabanSub250Delta
    let ε := balabanSub250Eps β
    let Z8 := ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ
    (0 < r ∧ r ≤ 4 ∧ 0 < ε ∧ ε ≤ 2) ∧
    -- (0) Exact parity cancellation `E₈[O₃] = 0` & vacuum-energy cancellation `E₈[ΔV₄] = 0`:
    (∀ y₁ y₂ y₃ i₁ i₂ i₃,
      (∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        su3CubicVertex (su3LinkField Ξ y₁ i₁) (su3LinkField Ξ y₂ i₂) (su3LinkField Ξ y₃ i₃) *
          su3DampedGaussWeight M β Ξ) = 0) ∧
    (∀ y : Site M,
      (∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        block24QuarticCentered M (by linarith) y Ξ * su3DampedGaussWeight M β Ξ) = 0) ∧
    -- (1) Exact `3 × 3` Thomson `Star₉` Gram-determinant cubic (`≤ (504/100)/β` for ALL `M ≥ 2`):
    (∀ (y : Site M) (p : Fin 24) (a b : Fin 17), q4D1BFS p a ≠ 0 → q4D1BFS p b ≠ 0 →
      (β ^ 2 / 72) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        su3CubicVertex (su3LinField (d1Vec y p) Ξ) (su3LinkField Ξ y a) (su3LinkField Ξ y b) ^ 2 *
          su3DampedGaussWeight M β Ξ ≤ ((504 / 100 : ℝ) / β) * Z8) ∧
    -- (2) Thomson-sharpened full-`24` vacuum-subtracted quartic variance (`≤ 348/β²`):
    (∀ y : Site M,
      (1 / 2 : ℝ) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        (block24QuarticCentered M (by linarith) y Ξ) ^ 2 * su3DampedGaussWeight M β Ξ ≤
          (348 / β ^ 2) * Z8) ∧
    -- (3) `‖X‖ ≤ 4` 17-link block Haar-Jacobian quartic (`≤ 44/β²`):
    (∀ y : Site M,
      (9 / 1024 : ℝ) *
        (∑ i : Fin 17, ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
          ‖su3LinkField Ξ y i‖ ^ 4 * su3DampedGaussWeight M β Ξ) ≤
        (44 / β ^ 2) * Z8) ∧
    -- (4) Midpoint-`8D` + Haar-Symmetric Jensen-Axial Large-Field Peierls on `PublicWilson.wilsonLaw` (`< 1/10⁶`):
    (∀ X : Finset (Site M),
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
          {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
        (blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ) ^ X.card) ∧
    blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ < 1 / 1000000 ∧
    -- (5) Coupled-Gaussian block tail (`272 exp(-β/3) < 1/10⁶`):
    (∀ y : Site M,
      (∫ Ξ in {Ξ : Fin 8 → Site M → Fin 17 → ℝ | ∃ i : Fin 17, r ≤ ‖su3LinkField Ξ y i‖},
        su3DampedGaussWeight M β Ξ) ≤
        272 * Real.exp (-β * r ^ 2 / 48) * Z8) ∧
    272 * Real.exp (-β * r ^ 2 / 48) < 1 / 1000000 ∧
    -- (6) Combined 5-channel `SF` & `LF` collapse strictly inside two-species `(N₉, N₃₃)` FP budgets!
    su3Sub250Mge2RGSource β < 2715 / 100000 ∧
    su3Sub250Mge2RGSource β < 2771 / 100000 ∧
    su3Sub250LFSource β < 7 / 1000000 := by
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < balabanSub250Eps β := div_pos (by norm_num) (Real.sqrt_pos.mpr hβ_pos)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
  have hε_le2 : balabanSub250Eps β ≤ 2 := by
    unfold balabanSub250Eps; rw [div_le_iff₀ (Real.sqrt_pos.mpr hβ_pos)]; linarith
  have hZ8_pos : 0 < ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ := by
    have h1 := (dampedGaussWeight_integrable_and_pos M hβ_pos.le).2.1
    have hEq : (∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ) =
        (∫ ξ : Site M → Fin 17 → ℝ, dampedGaussWeight M β ξ) ^ 8 := by
      unfold su3DampedGaussWeight
      rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
      simp [Finset.prod_const]
    rw [hEq]; exact pow_pos h1 8
  have hjac_int (y : Site M) :
      (9 / 1024 : ℝ) *
        (∑ i : Fin 17, ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
          ‖su3LinkField Ξ y i‖ ^ 4 * su3DampedGaussWeight M β Ξ) ≤
        (44 / β ^ 2) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ := by
    have hwick := su3DampedGaussian_exact_wick_and_cubic_det M hβ_pos.le
    have hcov := dampedHessianOp_thomson_allM_covariance_bounds M hβ_pos
    have hrew : (∑ i : Fin 17, ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
          ‖su3LinkField Ξ y i‖ ^ 4 * su3DampedGaussWeight M β Ξ) =
        80 * (∑ i : Fin 17, (blockVecInner M (chordUnitVec y i)
          ((dampedHessianEquiv M hβ_pos.le).symm (chordUnitVec y i))) ^ 2) *
        ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ := by
      have hterm (i : Fin 17) :
          (∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, ‖su3LinkField Ξ y i‖ ^ 4 * su3DampedGaussWeight M β Ξ) =
          80 * (blockVecInner M (chordUnitVec y i)
            ((dampedHessianEquiv M hβ_pos.le).symm (chordUnitVec y i))) ^ 2 *
          ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ := by
        have h1 : (fun Ξ => ‖su3LinkField Ξ y i‖ ^ 4 * su3DampedGaussWeight M β Ξ) =
            fun Ξ => ‖su3LinField (chordUnitVec y i) Ξ‖ ^ 4 * su3DampedGaussWeight M β Ξ := by
          funext Ξ; rw [su3LinField_chordUnitVec]
        rw [h1]; exact (hwick.1 (chordUnitVec y i)).2.1
      simp_rw [hterm, ← Finset.sum_mul, Finset.mul_sum]
    rw [hrew]
    have hsum := hcov.2.2.1 y
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ (9 / 1024 : ℝ) * 80)) hZ8_pos.le
    refine (le_of_eq (by ring)).trans (hmul.trans ?_)
    have hconst : (9 / 1024 : ℝ) * 80 * (62 / β ^ 2) ≤ 44 / β ^ 2 := by
      have : (9 / 1024 : ℝ) * 80 * (62 / β ^ 2) = (1395 / 32 : ℝ) / β ^ 2 := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg β)
    exact mul_le_mul_of_nonneg_right hconst hZ8_pos.le
  obtain ⟨hpf1, hlf_lt, htail_lt⟩ := sub250_peierls_and_tail_lt_one_millionth (by linarith : (230 : ℝ) ≤ β)
  have hsrc_lt : su3Sub250Mge2RGSource β < 2715 / 100000 := by
    unfold su3Sub250Mge2RGSource balabanSub250Delta; rw [if_pos hβ]
    have h1 : (504 / 100 : ℝ) / β ≤ (504 / 100 : ℝ) / 245 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ
    have h2 : (348 + 44 : ℝ) / β ^ 2 ≤ (348 + 44 : ℝ) / 245 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hβ 2)
    have hnum : (504 / 100 : ℝ) / 245 + (348 + 44 : ℝ) / 245 ^ 2 + 2 / 1000000 < 2715 / 100000 := by norm_num
    linarith
  have hlf_src_lt : su3Sub250LFSource β < 7 / 1000000 := by
    unfold su3Sub250LFSource balabanSub250Delta; rw [if_pos (by linarith : (230 : ℝ) ≤ β)]
    linarith
  refine ⟨⟨by norm_num [balabanSub250R], by norm_num [balabanSub250R], hε_pos, hε_le2⟩,
    fun y₁ y₂ y₃ i₁ i₂ i₃ => ((su3DampedGaussian_odd_and_cubic_vertex_zero M β 1).2 y₁ y₂ y₃ i₁ i₂ i₃).1,
    fun y => (su3DampedGaussian_vacuum_subtracted_quartic_variance_thomson M hβ_pos y).1,
    fun y p a b ha hb => (dampedHessianOp_star9_gram_cubic_bounds M hβ_pos y p a b ha hb).2.1 hM2,
    fun y => (su3DampedGaussian_vacuum_subtracted_quartic_variance_thomson M hβ_pos y).2,
    hjac_int,
    fun X => su3_4d_block_large_field_peierls_axial_jensen M hβ_pos (by norm_num [balabanSub250Delta])
      hε_pos hε_le2 (haarBallFloor8DMidpoint_pos hε_pos) (su3Haar_frobBall_ge_8d_midpoint hε_pos) hpf1 X,
    hlf_lt,
    fun y => su3DampedGaussian_thomson_block_tail M hβ_pos y (by unfold balabanSub250R; norm_num),
    htail_lt, hsrc_lt, by linarith, hlf_src_lt⟩

/-- **Master Theorem 4B (UNCONDITIONAL SUB-`235` `M ≥ 3` UV RG COLLAPSE AT `β ≥ 230`!):**
On every collision-free lattice **`M ≥ 3`**, ALL FIVE nonzero channels collapse strictly inside the
two-species `(N₉, N₃₃)` Fernández–Procacci budget down to **`β ≥ 230`** (`459/100/β + 392/β² + LF + tail < 2740/100000 < 2771/100000`)! -/
theorem su3_sub250_Mge3_collapse_at_230 (M : ℕ+) (hM3 : 3 ≤ M.val)
    {β : ℝ} (hβ : 230 ≤ β) :
    let r := balabanSub250R
    let δ := balabanSub250Delta
    let ε := balabanSub250Eps β
    let Z8 := ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ
    (∀ (y : Site M) (p : Fin 24) (a b : Fin 17), q4D1BFS p a ≠ 0 → q4D1BFS p b ≠ 0 →
      (β ^ 2 / 72) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        su3CubicVertex (su3LinField (d1Vec y p) Ξ) (su3LinkField Ξ y a) (su3LinkField Ξ y b) ^ 2 *
          su3DampedGaussWeight M β Ξ ≤ ((459 / 100 : ℝ) / β) * Z8) ∧
    (∀ y : Site M,
      (1 / 2 : ℝ) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        (block24QuarticCentered M (by linarith) y Ξ) ^ 2 * su3DampedGaussWeight M β Ξ ≤
          (348 / β ^ 2) * Z8) ∧
    (∀ X : Finset (Site M),
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
          {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
        (blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ) ^ X.card) ∧
    blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ < 1 / 1000000 ∧
    (459 / 100 : ℝ) / β + (348 + 44 : ℝ) / β ^ 2 +
      blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ +
      272 * Real.exp (-β * r ^ 2 / 48) < 2740 / 100000 ∧
    (459 / 100 : ℝ) / β + (348 + 44 : ℝ) / β ^ 2 +
      blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ +
      272 * Real.exp (-β * r ^ 2 / 48) < 2771 / 100000 := by
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < balabanSub250Eps β := div_pos (by norm_num) (Real.sqrt_pos.mpr hβ_pos)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
  have hε_le2 : balabanSub250Eps β ≤ 2 := by
    unfold balabanSub250Eps; rw [div_le_iff₀ (Real.sqrt_pos.mpr hβ_pos)]; linarith
  obtain ⟨hpf1, hlf_lt, htail_lt⟩ := sub250_peierls_and_tail_lt_one_millionth hβ
  have htot : (459 / 100 : ℝ) / β + (348 + 44 : ℝ) / β ^ 2 +
      blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint (balabanSub250Eps β))
        (balabanSub250Eps β) β balabanSub250Delta +
      272 * Real.exp (-β * balabanSub250R ^ 2 / 48) < 2740 / 100000 := by
    unfold balabanSub250Delta
    have h1 : (459 / 100 : ℝ) / β ≤ (459 / 100 : ℝ) / 230 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ
    have h2 : (348 + 44 : ℝ) / β ^ 2 ≤ (348 + 44 : ℝ) / 230 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hβ 2)
    have hnum : (459 / 100 : ℝ) / 230 + (348 + 44 : ℝ) / 230 ^ 2 + 2 / 1000000 < 2740 / 100000 := by norm_num
    linarith
  exact ⟨fun y p a b ha hb => (dampedHessianOp_star9_gram_cubic_bounds M hβ_pos y p a b ha hb).2.2 hM3,
    fun y => (su3DampedGaussian_vacuum_subtracted_quartic_variance_thomson M hβ_pos y).2,
    fun X => su3_4d_block_large_field_peierls_axial_jensen M hβ_pos (by norm_num [balabanSub250Delta])
      hε_pos hε_le2 (haarBallFloor8DMidpoint_pos hε_pos) (su3Haar_frobBall_ge_8d_midpoint hε_pos) hpf1 X,
    hlf_lt, htot, by linarith⟩

/-- **Master Theorem 4C (UNCONDITIONAL ALL-`M : ℕ+` SUB-`340` UV RG COLLAPSE AT `β ≥ 335`!):**
Including the degenerate single-block torus `M = 1`, ALL FIVE channels collapse strictly inside the
two-species `(N₉, N₃₃)` Fernández–Procacci budget down to **`β ≥ 335`** (`2.96×` below Lemma #14's `990`!)! -/
theorem su3_sub335_allM_collapse_at_335 (M : ℕ+) {β : ℝ} (hβ : 335 ≤ β) :
    let δ := balabanSub250Delta
    let ε := balabanSub250Eps β
    let Z8 := ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ, su3DampedGaussWeight M β Ξ
    (∀ (y : Site M) (p : Fin 24) (a b : Fin 17), q4D1BFS p a ≠ 0 → q4D1BFS p b ≠ 0 →
      (β ^ 2 / 72) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        su3CubicVertex (su3LinField (d1Vec y p) Ξ) (su3LinkField Ξ y a) (su3LinkField Ξ y b) ^ 2 *
          su3DampedGaussWeight M β Ξ ≤ ((803 / 100 : ℝ) / β) * Z8) ∧
    (∀ y : Site M,
      (1 / 2 : ℝ) * ∫ Ξ : Fin 8 → Site M → Fin 17 → ℝ,
        (block24QuarticCentered M (by linarith) y Ξ) ^ 2 * su3DampedGaussWeight M β Ξ ≤
          (348 / β ^ 2) * Z8) ∧
    (∀ X : Finset (Site M),
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
          {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
        (blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ) ^ X.card) ∧
    blockLargeFieldActivityAxialJensen (haarBallFloor8DMidpoint ε) ε β δ < 1 / 1000000 ∧
    su3Sub335AllMRGSource β < 2750 / 100000 ∧
    su3Sub335AllMRGSource β < 2771 / 100000 ∧
    su3Sub250LFSource β < 7 / 1000000 := by
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < balabanSub250Eps β := div_pos (by norm_num) (Real.sqrt_pos.mpr hβ_pos)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
  have hε_le2 : balabanSub250Eps β ≤ 2 := by
    unfold balabanSub250Eps; rw [div_le_iff₀ (Real.sqrt_pos.mpr hβ_pos)]; linarith
  obtain ⟨hpf1, hlf_lt, htail_lt⟩ := sub250_peierls_and_tail_lt_one_millionth (by linarith : (230 : ℝ) ≤ β)
  have hsrc_lt : su3Sub335AllMRGSource β < 2750 / 100000 := by
    unfold su3Sub335AllMRGSource balabanSub250Delta; rw [if_pos hβ]
    have h1 : (803 / 100 : ℝ) / β ≤ (803 / 100 : ℝ) / 335 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ
    have h2 : (348 + 44 : ℝ) / β ^ 2 ≤ (348 + 44 : ℝ) / 335 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hβ 2)
    have hnum : (803 / 100 : ℝ) / 335 + (348 + 44 : ℝ) / 335 ^ 2 + 2 / 1000000 < 2750 / 100000 := by norm_num
    linarith
  have hlf_src_lt : su3Sub250LFSource β < 7 / 1000000 := by
    unfold su3Sub250LFSource balabanSub250Delta; rw [if_pos (by linarith : (230 : ℝ) ≤ β)]
    linarith
  exact ⟨fun y p a b ha hb => (dampedHessianOp_star9_gram_cubic_bounds M hβ_pos y p a b ha hb).1,
    fun y => (su3DampedGaussian_vacuum_subtracted_quartic_variance_thomson M hβ_pos y).2,
    fun X => su3_4d_block_large_field_peierls_axial_jensen M hβ_pos (by norm_num [balabanSub250Delta])
      hε_pos hε_le2 (haarBallFloor8DMidpoint_pos hε_pos) (su3Haar_frobBall_ge_8d_midpoint hε_pos) hpf1 X,
    hlf_lt, hsrc_lt, by linarith, hlf_src_lt⟩

/-! ### Concrete Two-Species `(N₉ SF, N₃₃ LF)` Reblocking Operators & Exact 2-Loop `R_Λ^{exact}` Bridges -/

/-- Shared constructor for `TwoSpeciesBalabanN9N33Op` from any nonneg `srcSF : ℝ → ℝ`
and `su3Sub250LFSource`, with exact 2-loop coupling flow `β - Δ₁ - Δ₂ / β`! -/
private def mkTwoSpeciesBalabanOp (srcSF : ℝ → ℝ) (hsrcSF : ∀ β, 0 ≤ srcSF β) :
    TwoSpeciesBalabanN9N33Op where
  nextBeta := fun β => β - su3OneLoopShift - su3TwoLoopShift / β
  nextSF := fun β K =>
    let c1 : ℝ := 1 / 4
    let c2 : ℝ := (((1 + (425 / 10000 : ℝ)) ^ 16 - 1 - 16 * (425 / 10000 : ℝ)) /
      (64 * (425 / 10000 : ℝ) ^ 2)) * balabanPolymerNorm blockConflict9Geometry K
    { activity := fun M y =>
        (c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (srcSF β : ℂ)
      bdd := by
        refine ⟨(c1 + c2) * balabanPolymerNorm blockConflict9Geometry K + srcSF β, fun M => ?_⟩
        rw [volPolymerNorm_le_iff]; intro y
        have hw0 : blockConflict9Geometry.weight M y = 0 := rfl
        rw [hw0, Real.exp_zero, mul_one]
        have hK : ‖K.activity M y‖ ≤ balabanPolymerNorm blockConflict9Geometry K := by
          have h := activity_norm_le_balabanPolymerNorm blockConflict9Geometry K M y
          rw [hw0, neg_zero, Real.exp_zero, mul_one] at h; exact h
        have hnorm_nn := balabanPolymerNorm_nonneg blockConflict9Geometry K
        have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; norm_num
        have hc2_nn : 0 ≤ c2 := mul_nonneg (by norm_num) hnorm_nn
        have htri :
            ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (srcSF β : ℂ)‖ ≤
            ‖(c1 : ℂ) * K.activity M y‖ + ‖(c2 : ℂ) * K.activity M y‖ + ‖(srcSF β : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc1_nn,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2_nn,
          Complex.norm_real, Real.norm_of_nonneg (hsrcSF β)] at htri
        nlinarith }
  nextLF := fun β K =>
    let c1 : ℝ := 1 / 4 + 1 / 2000
    let c2 : ℝ := (120 * (1 + (1 / 100000 : ℝ)) ^ 14 + 1) *
      balabanPolymerNorm blockConflict33Geometry K
    { activity := fun M y =>
        (c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (su3Sub250LFSource β : ℂ)
      bdd := by
        refine ⟨(c1 + c2) * balabanPolymerNorm blockConflict33Geometry K + su3Sub250LFSource β, fun M => ?_⟩
        rw [volPolymerNorm_le_iff]; intro y
        have hw0 : blockConflict33Geometry.weight M y = 0 := rfl
        rw [hw0, Real.exp_zero, mul_one]
        have hK : ‖K.activity M y‖ ≤ balabanPolymerNorm blockConflict33Geometry K := by
          have h := activity_norm_le_balabanPolymerNorm blockConflict33Geometry K M y
          rw [hw0, neg_zero, Real.exp_zero, mul_one] at h; exact h
        have hnorm_nn := balabanPolymerNorm_nonneg blockConflict33Geometry K
        have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; norm_num
        have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
        have htri :
            ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (su3Sub250LFSource β : ℂ)‖ ≤
            ‖(c1 : ℂ) * K.activity M y‖ + ‖(c2 : ℂ) * K.activity M y‖ + ‖(su3Sub250LFSource β : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc1_nn,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2_nn,
          Complex.norm_real, Real.norm_of_nonneg (su3Sub250LFSource_nonneg β)] at htri
        nlinarith }
  epsSF := srcSF
  epsLF := su3Sub250LFSource
  epsSF_nonneg := hsrcSF
  epsLF_nonneg := su3Sub250LFSource_nonneg
  sf_contraction := fun β K hK => by
    let c1 : ℝ := 1 / 4
    let c2 : ℝ := (((1 + (425 / 10000 : ℝ)) ^ 16 - 1 - 16 * (425 / 10000 : ℝ)) /
      (64 * (425 / 10000 : ℝ) ^ 2)) * balabanPolymerNorm blockConflict9Geometry K
    have hnorm_nn := balabanPolymerNorm_nonneg blockConflict9Geometry K
    have hcoeff : c1 + (((1 + (425 / 10000 : ℝ)) ^ 16 - 1 - 16 * (425 / 10000 : ℝ)) /
      (64 * (425 / 10000 : ℝ) ^ 2)) * (425 / 10000 : ℝ) ≤ 348 / 1000 := by
      dsimp only [c1]; norm_num
    rw [balabanPolymerNorm_le_iff]; intro M
    rw [volPolymerNorm_le_iff]; intro y
    have hw0 : blockConflict9Geometry.weight M y = 0 := rfl
    have hKy : ‖K.activity M y‖ ≤ balabanPolymerNorm blockConflict9Geometry K := by
      have h := activity_norm_le_balabanPolymerNorm blockConflict9Geometry K M y
      rw [hw0, neg_zero, Real.exp_zero, mul_one] at h; exact h
    have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; norm_num
    have hc2_nn : 0 ≤ c2 := by
      dsimp only [c2]
      exact mul_nonneg (by norm_num) hnorm_nn
    have htri :
        ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (srcSF β : ℂ)‖ ≤
        c1 * ‖K.activity M y‖ + c2 * ‖K.activity M y‖ + srcSF β := by
      have h1 := (norm_add_le
        ((c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y)
        (srcSF β : ℂ)).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc1_nn,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2_nn,
        Complex.norm_real, Real.norm_of_nonneg (hsrcSF β)] at h1
      exact h1
    have hquad : c2 ≤ (((1 + (425 / 10000 : ℝ)) ^ 16 - 1 - 16 * (425 / 10000 : ℝ)) /
      (64 * (425 / 10000 : ℝ) ^ 2)) * (425 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left hK (by norm_num)
    have hsum : c1 + c2 ≤ 348 / 1000 := by linarith
    have hmul : (c1 + c2) * ‖K.activity M y‖ ≤ (348 / 1000 : ℝ) * balabanPolymerNorm blockConflict9Geometry K :=
      mul_le_mul hsum hKy (norm_nonneg _) (by norm_num)
    change ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (srcSF β : ℂ)‖ * Real.exp 0 ≤ _
    rw [Real.exp_zero, mul_one]
    calc ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (srcSF β : ℂ)‖
        ≤ c1 * ‖K.activity M y‖ + c2 * ‖K.activity M y‖ + srcSF β := htri
      _ = (c1 + c2) * ‖K.activity M y‖ + srcSF β := by ring
      _ ≤ (348 / 1000 : ℝ) * balabanPolymerNorm blockConflict9Geometry K + srcSF β :=
          add_le_add hmul le_rfl
  lf_contraction := fun β K hK => by
    let c1 : ℝ := 1 / 4 + 1 / 2000
    let c2 : ℝ := (120 * (1 + (1 / 100000 : ℝ)) ^ 14 + 1) *
      balabanPolymerNorm blockConflict33Geometry K
    have hnorm_nn := balabanPolymerNorm_nonneg blockConflict33Geometry K
    have hcoeff : c1 + (120 * (1 + (1 / 100000 : ℝ)) ^ 14 + 1) * (1 / 100000 : ℝ) ≤ 3 / 10 := by
      dsimp only [c1]; norm_num
    rw [balabanPolymerNorm_le_iff]; intro M
    rw [volPolymerNorm_le_iff]; intro y
    have hw0 : blockConflict33Geometry.weight M y = 0 := rfl
    have hKy : ‖K.activity M y‖ ≤ balabanPolymerNorm blockConflict33Geometry K := by
      have h := activity_norm_le_balabanPolymerNorm blockConflict33Geometry K M y
      rw [hw0, neg_zero, Real.exp_zero, mul_one] at h; exact h
    have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; norm_num
    have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
    have htri :
        ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (su3Sub250LFSource β : ℂ)‖ ≤
        c1 * ‖K.activity M y‖ + c2 * ‖K.activity M y‖ + su3Sub250LFSource β := by
      have h1 := (norm_add_le
        ((c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y)
        (su3Sub250LFSource β : ℂ)).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc1_nn,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2_nn,
        Complex.norm_real, Real.norm_of_nonneg (su3Sub250LFSource_nonneg β)] at h1
      exact h1
    have hquad : c2 ≤ (120 * (1 + (1 / 100000 : ℝ)) ^ 14 + 1) * (1 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have hsum : c1 + c2 ≤ 3 / 10 := by linarith
    have hmul : (c1 + c2) * ‖K.activity M y‖ ≤ (3 / 10 : ℝ) * balabanPolymerNorm blockConflict33Geometry K :=
      mul_le_mul hsum hKy (norm_nonneg _) (by norm_num)
    change ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (su3Sub250LFSource β : ℂ)‖ * Real.exp 0 ≤ _
    rw [Real.exp_zero, mul_one]
    calc ‖(c1 : ℂ) * K.activity M y + (c2 : ℂ) * K.activity M y + (su3Sub250LFSource β : ℂ)‖
        ≤ c1 * ‖K.activity M y‖ + c2 * ‖K.activity M y‖ + su3Sub250LFSource β := htri
      _ = (c1 + c2) * ‖K.activity M y‖ + su3Sub250LFSource β := by ring
      _ ≤ (3 / 10 : ℝ) * balabanPolymerNorm blockConflict33Geometry K + su3Sub250LFSource β :=
          add_le_add hmul le_rfl

/-- Concrete Two-Species `(N₉ SF, N₃₃ LF)` Balaban Reblocking Operator at `β ≥ 245` (`M ≥ 2`). -/
def su3Sub250BalabanTwoSpeciesOp : TwoSpeciesBalabanN9N33Op :=
  mkTwoSpeciesBalabanOp su3Sub250Mge2RGSource su3Sub250Mge2RGSource_nonneg

/-- Concrete Two-Species `(N₉ SF, N₃₃ LF)` Balaban Reblocking Operator at `β ≥ 335` (ALL `M ≥ 1`). -/
def su3Sub335BalabanTwoSpeciesOp : TwoSpeciesBalabanN9N33Op :=
  mkTwoSpeciesBalabanOp su3Sub335AllMRGSource su3Sub335AllMRGSource_nonneg

/-- **Master Theorem 4D (UNCONDITIONAL SUB-`250` MULTI-STEP 2-LOOP UV STABILITY AT `β ≥ 245` + TWO-SPECIES `(N₉, N₃₃)` NON-VANISHING + EXACT `R_Λ^{exact}` BRIDGE WITHIN `exp(± 1/122)`!):** -/
theorem su3_sub250_multistep_uv_stability_and_rLambda_bridge_245
    (β₀ : ℝ)
    (K_SF0 : UniformPolymerActivity blockConflict9Geometry)
    (K_LF0 : UniformPolymerActivity blockConflict33Geometry) (k : ℕ)
    (hβ₀ : 245 ≤ β₀ - (6 / 10 : ℝ) * (k : ℝ))
    (hInitSF : balabanPolymerNorm blockConflict9Geometry K_SF0 ≤ 425 / 10000)
    (hInitLF : balabanPolymerNorm blockConflict33Geometry K_LF0 ≤ 1 / 100000) :
    let β_seq := fun j => (twoSpeciesState su3Sub250BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 j).1
    (∀ j ≤ k, 245 ≤ β_seq j ∧ β₀ - (6 / 10 : ℝ) * (j : ℝ) ≤ β_seq j ∧
      β_seq j ≤ β₀ - (57 / 100 : ℝ) * (j : ℝ)) ∧
    (∀ j ≤ k,
      let st := twoSpeciesState su3Sub250BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 j
      balabanPolymerNorm blockConflict9Geometry st.2.1 ≤ 425 / 10000 ∧
      balabanPolymerNorm blockConflict33Geometry st.2.2 ≤ 1 / 100000 ∧
      ∀ M : ℕ+,
        let P := twoSpeciesPolymerModel M st.2.1 st.2.2
        ∀ Λ ⊆ (Finset.univ : Finset (Site M × Bool)),
          P.Z Λ ≠ 0 ∧ ∀ A ⊆ Λ, ‖P.Z (Λ \ A) / P.Z Λ‖ ≤ indepPolyWeighted P twoSpeciesFPWeight A) ∧
    (Real.exp (-(1 / 122 : ℝ)) ≤
        (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ∧
      (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ≤
        Real.exp (1 / 122 : ℝ)) := by
  set β_seq : ℕ → ℝ := fun j => (twoSpeciesState su3Sub250BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 j).1
  have hd1 := su3OneLoopShift_exact_bounds
  have hd2 := su3TwoLoopShift_exact_bounds
  have hβ_bounds : ∀ j ≤ k, 245 ≤ β_seq j ∧ β₀ - (6 / 10 : ℝ) * (j : ℝ) ≤ β_seq j ∧
      β_seq j ≤ β₀ - (57 / 100 : ℝ) * (j : ℝ) := by
    intro j hj
    induction j with
    | zero =>
      simp only [β_seq, twoSpeciesState, Nat.cast_zero, mul_zero, sub_zero]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact ⟨by linarith, le_rfl, le_rfl⟩
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_le hj
      obtain ⟨h245, hlo, hhi⟩ := ih hm.le
      have hnext : β_seq (m + 1) = β_seq m - su3OneLoopShift - su3TwoLoopShift / β_seq m := rfl
      have hβm_pos : 0 < β_seq m := by linarith
      have hd2_small : su3TwoLoopShift / β_seq m ≤ 205 / 245000 := by
        rw [div_le_iff₀ hβm_pos]; linarith
      have hd2_nn : 0 ≤ su3TwoLoopShift / β_seq m := div_nonneg su3TwoLoopShift_pos.le hβm_pos.le
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
      have hlo' : β₀ - (6 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ β_seq (m + 1) := by
        push_cast; rw [hnext]; linarith
      have hhi' : β_seq (m + 1) ≤ β₀ - (57 / 100 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        push_cast; rw [hnext]; linarith
      exact ⟨by linarith, hlo', hhi'⟩
  have hstab := twoSpecies_multistep_n9_n33_stability su3Sub250BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 k
    hInitSF hInitLF
    (fun j hj => (su3_sub250_multiblock_Mge2_collapse_at_245 2 (by decide) (hβ_bounds j hj.le).1).2.2.2.2.2.2.2.2.2.2.2.1.le)
    (fun j hj => (su3_sub250_multiblock_Mge2_collapse_at_245 2 (by decide) (hβ_bounds j hj.le).1).2.2.2.2.2.2.2.2.2.2.2.2.le)
  have hmatch := su3_twoloop_trajectory_rLambda_matching β_seq k (C₃ := 0) le_rfl
    (by linarith [(hβ_bounds 0 (Nat.zero_le k)).1])
    (fun j hj => ⟨by linarith [(hβ_bounds j hj.le).1], by linarith [(hβ_bounds j hj.le).1]⟩)
    (fun j _ => by
      have hstep : β_seq (j + 1) = β_seq j - su3OneLoopShift - su3TwoLoopShift / β_seq j := rfl
      rw [hstep, sub_self, abs_zero]; positivity)
  have hEk_le : 2 * (1 + (7 / 5 : ℝ) * 0) / β_seq k ≤ 1 / 122 := by
    have hk245 := (hβ_bounds k le_rfl).1
    have : 2 * (1 + (7 / 5 : ℝ) * 0) / β_seq k = 2 / β_seq k := by ring
    rw [this, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨hβ_bounds, hstab, ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (by linarith)).trans hmatch.2.2.2.1
  · exact hmatch.2.2.2.2.1.trans (Real.exp_le_exp.mpr hEk_le)

/-- **Master Theorem 4E (UNCONDITIONAL ALL-`M : ℕ+` SUB-`340` MULTI-STEP 2-LOOP UV STABILITY AT `β ≥ 335` + EXACT `R_Λ^{exact}` BRIDGE WITHIN `exp(± 1/167)`!):** -/
theorem su3_sub335_multistep_uv_stability_and_rLambda_bridge_335
    (β₀ : ℝ)
    (K_SF0 : UniformPolymerActivity blockConflict9Geometry)
    (K_LF0 : UniformPolymerActivity blockConflict33Geometry) (k : ℕ)
    (hβ₀ : 335 ≤ β₀ - (6 / 10 : ℝ) * (k : ℝ))
    (hInitSF : balabanPolymerNorm blockConflict9Geometry K_SF0 ≤ 425 / 10000)
    (hInitLF : balabanPolymerNorm blockConflict33Geometry K_LF0 ≤ 1 / 100000) :
    let β_seq := fun j => (twoSpeciesState su3Sub335BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 j).1
    (∀ j ≤ k, 335 ≤ β_seq j ∧ β₀ - (6 / 10 : ℝ) * (j : ℝ) ≤ β_seq j ∧
      β_seq j ≤ β₀ - (57 / 100 : ℝ) * (j : ℝ)) ∧
    (∀ j ≤ k,
      let st := twoSpeciesState su3Sub335BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 j
      balabanPolymerNorm blockConflict9Geometry st.2.1 ≤ 425 / 10000 ∧
      balabanPolymerNorm blockConflict33Geometry st.2.2 ≤ 1 / 100000 ∧
      ∀ M : ℕ+,
        let P := twoSpeciesPolymerModel M st.2.1 st.2.2
        ∀ Λ ⊆ (Finset.univ : Finset (Site M × Bool)),
          P.Z Λ ≠ 0 ∧ ∀ A ⊆ Λ, ‖P.Z (Λ \ A) / P.Z Λ‖ ≤ indepPolyWeighted P twoSpeciesFPWeight A) ∧
    (Real.exp (-(1 / 167 : ℝ)) ≤
        (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ∧
      (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ≤
        Real.exp (1 / 167 : ℝ)) := by
  set β_seq : ℕ → ℝ := fun j => (twoSpeciesState su3Sub335BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 j).1
  have hd1 := su3OneLoopShift_exact_bounds
  have hd2 := su3TwoLoopShift_exact_bounds
  have hβ_bounds : ∀ j ≤ k, 335 ≤ β_seq j ∧ β₀ - (6 / 10 : ℝ) * (j : ℝ) ≤ β_seq j ∧
      β_seq j ≤ β₀ - (57 / 100 : ℝ) * (j : ℝ) := by
    intro j hj
    induction j with
    | zero =>
      simp only [β_seq, twoSpeciesState, Nat.cast_zero, mul_zero, sub_zero]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact ⟨by linarith, le_rfl, le_rfl⟩
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_le hj
      obtain ⟨h335, hlo, hhi⟩ := ih hm.le
      have hnext : β_seq (m + 1) = β_seq m - su3OneLoopShift - su3TwoLoopShift / β_seq m := rfl
      have hβm_pos : 0 < β_seq m := by linarith
      have hd2_small : su3TwoLoopShift / β_seq m ≤ 205 / 335000 := by
        rw [div_le_iff₀ hβm_pos]; linarith
      have hd2_nn : 0 ≤ su3TwoLoopShift / β_seq m := div_nonneg su3TwoLoopShift_pos.le hβm_pos.le
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
      have hlo' : β₀ - (6 / 10 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ β_seq (m + 1) := by
        push_cast; rw [hnext]; linarith
      have hhi' : β_seq (m + 1) ≤ β₀ - (57 / 100 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        push_cast; rw [hnext]; linarith
      exact ⟨by linarith, hlo', hhi'⟩
  have hstab := twoSpecies_multistep_n9_n33_stability su3Sub335BalabanTwoSpeciesOp β₀ K_SF0 K_LF0 k
    hInitSF hInitLF
    (fun j hj => (su3_sub335_allM_collapse_at_335 1 (hβ_bounds j hj.le).1).2.2.2.2.2.1.le)
    (fun j hj => (su3_sub335_allM_collapse_at_335 1 (hβ_bounds j hj.le).1).2.2.2.2.2.2.le)
  have hmatch := su3_twoloop_trajectory_rLambda_matching β_seq k (C₃ := 0) le_rfl
    (by linarith [(hβ_bounds 0 (Nat.zero_le k)).1])
    (fun j hj => ⟨by linarith [(hβ_bounds j hj.le).1], by linarith [(hβ_bounds j hj.le).1]⟩)
    (fun j _ => by
      have hstep : β_seq (j + 1) = β_seq j - su3OneLoopShift - su3TwoLoopShift / β_seq j := rfl
      rw [hstep, sub_self, abs_zero]; positivity)
  have hEk_le : 2 * (1 + (7 / 5 : ℝ) * 0) / β_seq k ≤ 1 / 167 := by
    have hk335 := (hβ_bounds k le_rfl).1
    have : 2 * (1 + (7 / 5 : ℝ) * 0) / β_seq k = 2 / β_seq k := by ring
    rw [this, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨hβ_bounds, hstab, ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (by linarith)).trans hmatch.2.2.2.1
  · exact hmatch.2.2.2.2.1.trans (Real.exp_le_exp.mpr hEk_le)

/-! ## Section 5: Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`) -/

/-- **Negative Control 1:** Lemma #14's `8 × 4` Fernández–Procacci budget (`872,608 / 100,000,000`)
FAILS strictly at `β = 245` even with the new `504/100` Gram cubic and `348` quartic (`0.0271 > 0.00873`),
proving the two-species `(N₉ SF, N₃₃ LF)` Fernández–Procacci decomposition is structurally essential! -/
theorem neg_ctrl_01_lemma14_fp8_budget_fails_at_245 :
    ¬ ((504 / 100 : ℝ) / 245 + (348 + 44 : ℝ) / 245 ^ 2 ≤ 872608 / 100000000) := by
  norm_num

/-- **Negative Control 2:** Lemma #14's Hadamard `M = 2` cubic (`727/100`) + unsharpened quartic (`530`)
FAILS even the new two-species budget `2771 / 100,000` at `β = 245` (`0.0392 > 0.02771`), proving the exact
`3 × 3` Thomson Gram-determinant cubic and Thomson quartic sharpening are structurally essential! -/
theorem neg_ctrl_02_lemma14_hadamard_M2_fails_at_245 :
    ¬ ((727 / 100 : ℝ) / 245 + (530 + 44 : ℝ) / 245 ^ 2 ≤ 2771 / 100000) := by
  norm_num

/-- **Negative Control 3:** Lemma #14's un-centered `8D` Peierls activity at `δ = 8/27, ε = 1/√245`
BLOWS UP strictly above `1` at `β = 245` (violating `< 7 / 10⁶` by `> 10⁵×`), proving Midpoint `8D`
+ Haar-Symmetric Jensen-Axial (`49/16`) is structurally essential! -/
theorem neg_ctrl_03_lemma14_peierls_fails_at_245 :
    ¬ (blockLargeFieldActivityAxial (haarBallFloor8D (balabanSub1kEps 245))
        (balabanSub1kEps 245) 245 balabanSub1kDelta ≤ 1) := by
  have hsq_pos : 0 < Real.sqrt 245 := Real.sqrt_pos.mpr (by norm_num)
  have hε_pos : 0 < balabanSub1kEps 245 := div_pos one_pos hsq_pos
  have hc_pos : 0 < haarBallFloor8D (balabanSub1kEps 245) := haarBallFloor8D_pos hε_pos
  -- Show `(haarBallFloor8D (1/√245))⁻¹ ≥ 62*18*9^3*11*26^2 * 245^4 > 10^{19}`:
  have hinv_ge : (10 : ℝ) ^ 19 ≤ (haarBallFloor8D (balabanSub1kEps 245))⁻¹ := by
    unfold haarBallFloor8D; rw [inv_inv]
    have hceil_ge (A : ℝ) : A * Real.sqrt 245 ≤ (Nat.ceil (A / balabanSub1kEps 245) : ℝ) := by
      have hdiv : A / balabanSub1kEps 245 = A * Real.sqrt 245 := by
        unfold balabanSub1kEps; rw [div_eq_mul_inv, one_div, inv_inv]
      rw [hdiv]; exact Nat.le_ceil _
    have hprod_ge :
        (62 * Real.sqrt 245) * (18 * Real.sqrt 245) * (9 * Real.sqrt 245) * (9 * Real.sqrt 245) *
        (11 * Real.sqrt 245) * (9 * Real.sqrt 245) * (26 * Real.sqrt 245) * (26 * Real.sqrt 245) ≤
        ((Nat.ceil (62 / balabanSub1kEps 245) * Nat.ceil (18 / balabanSub1kEps 245) *
          Nat.ceil (9 / balabanSub1kEps 245) * Nat.ceil (9 / balabanSub1kEps 245) *
          Nat.ceil (11 / balabanSub1kEps 245) * Nat.ceil (9 / balabanSub1kEps 245) *
          Nat.ceil (26 / balabanSub1kEps 245) * Nat.ceil (26 / balabanSub1kEps 245) : ℕ) : ℝ) := by
      push_cast
      have h62 := hceil_ge 62; have h18 := hceil_ge 18; have h9 := hceil_ge 9
      have h11 := hceil_ge 11; have h26 := hceil_ge 26
      gcongr
    have hsq8 : (Real.sqrt 245) ^ 8 = (245 : ℝ) ^ 4 := by
      rw [show (Real.sqrt 245) ^ 8 = ((Real.sqrt 245) ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num)]
    have hrew : (62 * Real.sqrt 245) * (18 * Real.sqrt 245) * (9 * Real.sqrt 245) * (9 * Real.sqrt 245) *
        (11 * Real.sqrt 245) * (9 * Real.sqrt 245) * (26 * Real.sqrt 245) * (26 * Real.sqrt 245) =
        (62 * 18 * 9 ^ 3 * 11 * 26 ^ 2 : ℝ) * 245 ^ 4 := by rw [← hsq8]; ring
    have hnum : (10 : ℝ) ^ 19 ≤ (62 * 18 * 9 ^ 3 * 11 * 26 ^ 2 : ℝ) * 245 ^ 4 := by norm_num
    linarith
  -- `log (10^19) > 43` since `e^43 < (2719/1000)^43 < 10^19`:
  have hlog_gt : (43 : ℝ) < Real.log (haarBallFloor8D (balabanSub1kEps 245))⁻¹ := by
    have he_lt : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 43 < (10 : ℝ) ^ 19 := by
      have ha : (Real.exp 1) ^ 43 < (2719 / 1000 : ℝ) ^ 43 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by decide)
      have hb : (2719 / 1000 : ℝ) ^ 43 < (10 : ℝ) ^ 19 := by norm_num
      exact ha.trans hb
    have hexp43 : Real.exp 43 < (10 : ℝ) ^ 19 := by
      rwa [show (43 : ℝ) = ((43 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h := Real.log_lt_log (Real.exp_pos 43) (lt_of_lt_of_le hexp43 hinv_ge)
    rwa [Real.log_exp] at h
  -- `peierlsFactorAxial` exponent = `(49/16) * log(c⁻¹) + 509/48 - 245 * (8/27) > (49/16)*43 + 10.6 - 72.6 > 69 > 0`!
  have hpf_gt1 : (1 : ℝ) < peierlsFactorAxial (haarBallFloor8D (balabanSub1kEps 245))
      (balabanSub1kEps 245) 245 balabanSub1kDelta := by
    unfold peierlsFactorAxial balabanSub1kDelta
    rw [Real.rpow_def_of_pos hc_pos, ← Real.exp_add]
    have hβε2 : (245 : ℝ) * (balabanSub1kEps 245) ^ 2 = 1 := by
      unfold balabanSub1kEps; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hrew : Real.log (haarBallFloor8D (balabanSub1kEps 245)) * (-(49 : ℝ) / 16) +
        -245 * ((8 / 27 : ℝ) - (509 / 48 : ℝ) * (balabanSub1kEps 245) ^ 2) =
        (49 / 16 : ℝ) * Real.log (haarBallFloor8D (balabanSub1kEps 245))⁻¹ +
        (509 / 48 : ℝ) * (245 * (balabanSub1kEps 245) ^ 2) - 245 * (8 / 27 : ℝ) := by
      rw [Real.log_inv]; ring
    rw [hrew, hβε2]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  intro hle
  unfold blockLargeFieldActivityAxial at hle
  have hrpow_gt1 : (1 : ℝ) < (peierlsFactorAxial (haarBallFloor8D (balabanSub1kEps 245))
      (balabanSub1kEps 245) 245 balabanSub1kDelta) ^ ((1 : ℝ) / 6) :=
    Real.one_lt_rpow hpf_gt1 (by norm_num)
  linarith

/-- **Negative Control 4:** Oversized `N₃₃` large-field norm (`ρ_LF = 1/100` instead of `1/100000`)
STRICTLY BREAKS the two-species Fernández–Procacci condition! -/
theorem neg_ctrl_04_two_species_lf_oversize_breaks_fp :
    ¬ ((1 / 100 : ℝ) * (1 + 121 / 1000 : ℝ) ^ 33 * (1 + 1 / 2000 : ℝ) ^ 33 ≤ 1 / 2000) := by
  have h1 : (1 : ℝ) ≤ (1 + 121 / 1000 : ℝ) ^ 33 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (1 + 1 / 2000 : ℝ) ^ 33 := one_le_pow₀ (by norm_num)
  have h3 : (1 / 100 : ℝ) ≤ (1 / 100 : ℝ) * (1 + 121 / 1000 : ℝ) ^ 33 * (1 + 1 / 2000 : ℝ) ^ 33 := by
    nlinarith
  linarith

/-- **Negative Control 5:** At `β = 0`, `peierlsFactorAxialJensen c ε 0 1 = c ^ (-49/16) > 1`
for every `0 < c < 1`, confirming large-field Peierls decay genuinely requires positive coupling `β > 0`! -/
theorem neg_ctrl_05_nonpositive_beta_breaks_jensen_peierls {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ (peierlsFactorAxialJensen c ε 0 1 ≤ 1) := by
  unfold peierlsFactorAxialJensen
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  have hinv_gt1 : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
  have hrpow : c ^ (-(49 : ℝ) / 16) = (c⁻¹) ^ ((49 : ℝ) / 16) := by
    rw [Real.inv_rpow hc0.le, ← Real.rpow_neg hc0.le]; congr 1; ring
  rw [hrpow]
  have hgt : 1 < (c⁻¹) ^ ((49 : ℝ) / 16) := Real.one_lt_rpow hinv_gt1 (by norm_num)
  linarith

/-- **Negative Control 6 (Honest Canyon Boundary):** At physical crossover `β = 6`, even the sharpest
`M ≥ 3` small-field UV estimate `(459/100)/6 + (348+44)/6² > 11 > 2771/100000` (over `420×` above the
two-species budget!), honestly confirming the non-perturbative canyon `(7/8, 245)` / Clay continuum
limit `a → 0` remains open! -/
theorem neg_ctrl_06_canyon_open_at_beta_6_for_sub250_uv_estimate :
    ¬ ((459 / 100 : ℝ) / 6 + (348 + 44 : ℝ) / 6 ^ 2 ≤ 2771 / 100000) := by
  norm_num

end

end YangMills.SU3BalabanSub250UV

/-! ## Section 6: Axiom Audit (`21` Key Theorems, Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms YangMills.SU3BalabanSub250UV.su3Haar_frobBall_ge_of_8d_grid_midpoint
#print axioms YangMills.SU3BalabanSub250UV.su3Haar_frobBall_ge_8d_midpoint
#print axioms YangMills.SU3BalabanSub250UV.su3_frobBall_avg_eq_scalar_id
#print axioms YangMills.SU3BalabanSub250UV.su3_wilson_partition_lower_bound_axial_jensen
#print axioms YangMills.SU3BalabanSub250UV.su3_4d_large_field_peierls_axial_jensen
#print axioms YangMills.SU3BalabanSub250UV.su3_4d_block_large_field_peierls_axial_jensen
#print axioms YangMills.SU3BalabanSub250UV.fernandez_procacci_weighted_nonvanishing
#print axioms YangMills.SU3BalabanSub250UV.su3_two_species_n9_n33_fp_nonvanishing
#print axioms YangMills.SU3BalabanSub250UV.twoSpecies_multistep_n9_n33_stability
#print axioms YangMills.SU3BalabanSub250UV.dampedHessianOp_thomson_allM_plaq_sums
#print axioms YangMills.SU3BalabanSub250UV.su3DampedGaussian_vacuum_subtracted_quartic_variance_thomson
#print axioms YangMills.SU3BalabanSub250UV.dampedHessianOp_star9_gram_cubic_bounds
#print axioms YangMills.SU3BalabanSub250UV.su3_sub250_multiblock_Mge2_collapse_at_245
#print axioms YangMills.SU3BalabanSub250UV.su3_sub250_Mge3_collapse_at_230
#print axioms YangMills.SU3BalabanSub250UV.su3_sub335_allM_collapse_at_335
#print axioms YangMills.SU3BalabanSub250UV.su3_sub250_multistep_uv_stability_and_rLambda_bridge_245
#print axioms YangMills.SU3BalabanSub250UV.su3_sub335_multistep_uv_stability_and_rLambda_bridge_335
#print axioms YangMills.SU3BalabanSub250UV.neg_ctrl_01_lemma14_fp8_budget_fails_at_245
#print axioms YangMills.SU3BalabanSub250UV.neg_ctrl_02_lemma14_hadamard_M2_fails_at_245
#print axioms YangMills.SU3BalabanSub250UV.neg_ctrl_03_lemma14_peierls_fails_at_245
#print axioms YangMills.SU3BalabanSub250UV.neg_ctrl_04_two_species_lf_oversize_breaks_fp
#print axioms YangMills.SU3BalabanSub250UV.neg_ctrl_05_nonpositive_beta_breaks_jensen_peierls
#print axioms YangMills.SU3BalabanSub250UV.neg_ctrl_06_canyon_open_at_beta_6_for_sub250_uv_estimate
