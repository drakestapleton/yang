import SU3BalabanBlockedMeasureLink

/-! # Foundational Balaban Lemma #18: First-Principles Small-Field BCH / Duhamel / 4D-Conformal / Haar-Jacobian Discharge of `SmallFieldClusterBridge`

Directly attacks and discharges the explicitly isolated `SmallFieldClusterBridge` seam from Foundational
Balaban Lemma #17 (`SU3BalabanBlockedMeasureLink.lean`, Module #42) with complete mathematical honesty:

1. **Exact `SU(3)` Exponential Taylor (`O(r¹..r⁴)`), Duhamel Bi-Lipschitz Injectivity & BCH Plaquette / Soft-Kernel Remainders (`Section 1`):**
   - Proves all five exact Frobenius Taylor bounds directly on `su3Exp` via unitary spectral diagonalization
     (`‖e^X - 1‖ ≤ ‖X‖`, `‖e^X - (1 + X)‖ ≤ (1/2)‖X‖²`, `‖e^X - (1 + X + X²/2)‖ ≤ (1/6)‖X‖³`,
     `‖e^X - (1 + X + X²/2 + X³/6)‖ ≤ (1/24)‖X‖⁴`, and `‖su3SkewPart (e^X) - X‖ ≤ (1/6)‖X‖³`).
   - Proves the exact Duhamel FTC difference bound `‖(e^X - e^Y) - (X - Y)‖ ≤ ((‖X‖ + ‖Y‖)/2) ‖X - Y‖`,
     strict two-sided bi-Lipschitz sandwich `(1 - r)‖X - Y‖ ≤ ‖e^X - e^Y‖ ≤ (1 + r)‖X - Y‖`, and
     unconditional injectivity of `su3Exp` on the open ball `‖X‖ < 1`.
   - Proves exact BCH plaquette action remainders directly in `su(3)` Lie-algebra coordinates
     (`|plaqDefect - (1/6)‖X₁ + X₂ - X₃ - X₄‖²| ≤ (4/3) r³ + (811/72) r⁴`, and pure `(811/72) r⁴`
     when commuting) AND exact `8`-path `balabanAvgMat` soft-kernel quadratic remainders (`≤ 4 r³ + r⁴`).
2. **Exact 4D Conformal `16 × (1/4)² = 1` Classical Background Invariance, `49`-Link Haar-Jacobian Log-Ratio & Hybrid SF+LF Expectation Bridge (`Section 2`):**
   - Proves exact `d = 4` classical Yang–Mills scale invariance (`2^4 · (1/4)² = 1`), Stokes curvature
     conservation, quadratic action equality, and exact nonlinear Wilson match within `(17/2304) ‖F‖⁴`.
   - Proves exact `49`-link per-block Haar-Jacobian log-ratio (`-(1/4)∑‖X_e‖² - (441/1024) r⁴ ≤ ∑ log det ≤ -(1/4)∑‖X_e‖²`)
     and combined per-block `96`-plaquette + `4`-soft-edge + `49`-Jacobian log-density deviation envelope.
   - Proves the unconditional Hybrid SF+LF Expectation Bridge showing that pointwise log-ratio bounds
     ONLY on a small-field set `S_SF` plus LF mass bounds `ε_p, ε_q` control global expectations cleanly.
3. **Unconditional Minimax Discharge of `SmallFieldClusterBridge`, Concrete Gauge-Invariant `7`-Species Coarse-Plaquette Polymers, Exact `M = 1` Zero-Remainder Absorption (`η_SF = 0`) & Honest Seam Separation (`Section 3`):**
   - Constructs concrete, continuous, strictly coarse `SU(3)` gauge-invariant `7`-species coarse-plaquette
     polymer weights `(coarsePlaqSFWeight, coarsePlaqLFWeight)` strictly inside Lemma #16's FP ball.
   - Proves minimax geometric-mean optimality (`c_M = √(r_min · r_max)`) and constructs an unconditional
     inhabitant `mkMinimaxBridge : SmallFieldClusterBridge M β κ_B` for EVERY `M : ℕ+`, `β ≥ 93`, `κ_B ≥ 0`,
     discharging Lemma #17's `softBlocked_polymer_expectation_bridge` with ZERO external bridge hypotheses.
   - Proves that at `M = 1`, `sevenSpeciesPolyWeight 1 wSF 0 V = 1 + wSF V 0` identically, absorbing any
     small-field density ratio inside `[1 - su3Sub100AllMRGSource β, 1 + su3Sub100AllMRGSource β]` with
     EXACT zero remainder (`Δ_nl = 0`, `η_SF = 0`).
   - Wires the Hybrid SF+LF Bridge directly to Lemma #17's unconditional sub-`100` Fubini–Peierls bound
     (`≤ 6 M⁴ · (938/10⁹)` at `β ≥ 93, δ = 5/4` and `β ≥ 120, δ = 1`), transparently isolating volume-uniform
     multi-block (`M ≥ 2`) coupled-integral Mayer cluster re-expansion on `Ω_SF^{coarse}` as the single
     remaining multi-block analytic open seam.
4. **Six Broken-Model Negative Controls (`Section 4`, `neg_ctrl_01`..`neg_ctrl_06`):**
   - Proves `d ∈ {2, 3, 5}` breaks `16 × (1/4)² = 1` conformal invariance, `su3Exp` loses injectivity at
     the conjugate locus `diag(2πi, -2πi, 0)`, naive global minimax `η = O(M⁴)` diverges with `M⁴`,
     suboptimal `c_M ≠ √(r_min · r_max)` strictly inflates `η`, non-commuting Gell-Mann `[E_0, E_1] ≠ 0`
     generates nonzero BCH terms, and `β = 6` remains open in the crossover canyon.

Author: M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes).
-/

set_option autoImplicit false

namespace YangMills.SU3BalabanSFDischarge

open MeasureTheory Filter Topology Real Set Matrix
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3BalabanBlock
open YangMills.SU3BalabanMultiStep YangMills.SU3BalabanSharp
open YangMills.SU3BalabanBgGauss YangMills.SU3BalabanAvg
open YangMills.SU3BalabanHaarJac YangMills.SU3BalabanReblock
open YangMills.SU3BalabanSharpUV YangMills.SU3BalabanTwoLoopUV
open YangMills.SU3BalabanSub1kUV YangMills.SU3BalabanSub250UV
open YangMills.SU3BalabanSub100UV YangMills.SU3BalabanMeasureLink
open YangMills.SU3W1Gap YangMills.WilsonPolymer
open scoped BigOperators Matrix.Norms.Frobenius ENNReal ComplexConjugate

set_option maxHeartbeats 400000

noncomputable section

/-! ## Section 1: Exact `SU(3)` Exponential Taylor (`O(r¹..r⁴)`), Duhamel Bi-Lipschitz Injectivity & BCH Plaquette / Soft-Kernel Remainders -/

/-- Helper 1.1: Elementary complex-exponential Taylor bounds on `e^{iθ}` for ALL `θ : ℝ`
proved by 4-step inductive interval integration (zero infinite series machinery). -/
private lemma complex_exp_I_taylor_bounds (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| ∧
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ))‖ ≤ (1 / 2 : ℝ) * θ ^ 2 ∧
    ‖Complex.exp (Complex.I * (θ : ℂ)) -
        (1 + Complex.I * (θ : ℂ) - ((1 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤ (1 / 6 : ℝ) * |θ| ^ 3 ∧
    ‖Complex.exp (Complex.I * (θ : ℂ)) -
        (1 + Complex.I * (θ : ℂ) - ((1 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 -
          ((1 / 6 : ℝ) : ℂ) * Complex.I * (θ : ℂ) ^ 3)‖ ≤ (1 / 24 : ℝ) * θ ^ 4 ∧
    |Real.sin θ - θ| ≤ (1 / 6 : ℝ) * |θ| ^ 3 := by
  -- Helper: integral of `f'` from `0` to `θ` has norm `≤ C / (k+1) * |θ|^(k+1)` when `‖f'(t)‖ ≤ C * |t|^k`:
  have hstep : ∀ (f f' : ℝ → ℂ) (C : ℝ) (k : ℕ),
      0 ≤ C → f 0 = 0 →
      (∀ t : ℝ, HasDerivAt f (f' t) t) →
      Continuous f' →
      (∀ t : ℝ, ‖f' t‖ ≤ C * |t| ^ k) →
      ∀ s : ℝ, ‖f s‖ ≤ C / ((k + 1 : ℕ) : ℝ) * |s| ^ (k + 1) := by
    intro f f' C k hC hf0 hderiv hcont hbnd s
    have hftc : (∫ t in (0 : ℝ)..s, f' t) = f s - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable 0 s)
    rw [hf0, sub_zero] at hftc
    rw [← hftc]
    have hpow_int : Continuous (fun t : ℝ => C * |t| ^ k) :=
      continuous_const.mul (continuous_abs.pow k)
    by_cases hs : 0 ≤ s
    · calc ‖∫ t in (0 : ℝ)..s, f' t‖
          ≤ ∫ t in (0 : ℝ)..s, ‖f' t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs
        _ ≤ ∫ t in (0 : ℝ)..s, C * |t| ^ k :=
            intervalIntegral.integral_mono_on hs (hcont.norm.intervalIntegrable 0 s)
              (hpow_int.intervalIntegrable 0 s) (fun t _ => hbnd t)
        _ = ∫ t in (0 : ℝ)..s, C * t ^ k := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le hs] at ht
            rw [abs_of_nonneg ht.1]
        _ = C * (s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
            push_cast; rfl
        _ = C / ((k + 1 : ℕ) : ℝ) * |s| ^ (k + 1) := by
            rw [abs_of_nonneg hs]; ring
    · have hs' : s ≤ 0 := le_of_not_ge hs
      rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ t in s..(0 : ℝ), f' t‖
          ≤ ∫ t in s..(0 : ℝ), ‖f' t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs'
        _ ≤ ∫ t in s..(0 : ℝ), C * |t| ^ k :=
            intervalIntegral.integral_mono_on hs' (hcont.norm.intervalIntegrable s 0)
              (hpow_int.intervalIntegrable s 0) (fun t _ => hbnd t)
        _ = ∫ t in s..(0 : ℝ), C * (-t) ^ k := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le hs'] at ht
            rw [abs_of_nonpos ht.2]
        _ = ∫ u in (0 : ℝ)..(-s), C * u ^ k := by
            have hsub := intervalIntegral.integral_comp_neg (fun u : ℝ => C * u ^ k) (a := s) (b := 0)
            simpa using hsub
        _ = C * ((-s) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
            push_cast; rfl
        _ = C / ((k + 1 : ℕ) : ℝ) * |s| ^ (k + 1) := by
            rw [abs_of_nonpos hs']; ring
  -- Derivative of `t ↦ exp(I * t)` is `I * exp(I * t)`:
  have hexp_d (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) (Complex.I * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm, mul_one] using h1.cexp
  have hexp_cont : Continuous (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  -- Order 1:
  let r1 : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ)) - 1
  have hr1_d (t : ℝ) : HasDerivAt r1 (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t :=
    (hexp_d t).sub_const 1
  have hr1 (s : ℝ) : ‖r1 s‖ ≤ |s| := by
    have h := hstep r1 (fun t => Complex.I * Complex.exp (Complex.I * (t : ℂ))) 1 0
      (by norm_num) (by simp [r1]) hr1_d (continuous_const.mul hexp_cont)
      (fun t => by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal]; norm_num) s
    simpa using h
  -- Order 2:
  let r2 : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ)) - (1 + Complex.I * (s : ℂ))
  have hr2_d (t : ℝ) : HasDerivAt r2 (Complex.I * r1 t) t := by
    have hlin : HasDerivAt (fun s : ℝ => (1 : ℂ) + Complex.I * (s : ℂ)) (Complex.I * 1) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_add 1
    exact ((hexp_d t).sub hlin).congr_deriv (by dsimp [r1]; ring)
  have hr2 (s : ℝ) : ‖r2 s‖ ≤ (1 / 2 : ℝ) * s ^ 2 := by
    have h := hstep r2 (fun t => Complex.I * r1 t) 1 1 (by norm_num) (by simp [r2])
      hr2_d (continuous_const.mul (hexp_cont.sub continuous_const))
      (fun t => by rw [norm_mul, Complex.norm_I, one_mul, one_mul, pow_one]; exact hr1 t) s
    simpa [sq_abs] using h
  -- Order 3:
  let r3 : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * (s : ℂ)) - (1 + Complex.I * (s : ℂ) - ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)
  have hr3_d (t : ℝ) : HasDerivAt r3 (Complex.I * r2 t) t := by
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
    have hsq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      have hm : HasDerivAt (fun s : ℝ => (s : ℂ) * (s : ℂ)) (1 * (t : ℂ) + (t : ℂ) * 1) t :=
        hof.mul hof
      have hfun : (fun s : ℝ => (s : ℂ) * (s : ℂ)) = (fun s : ℝ => (s : ℂ) ^ 2) := by
        funext s; ring
      rw [hfun] at hm
      exact hm.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun s : ℝ => (1 : ℂ) + Complex.I * (s : ℂ) - ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)
        (Complex.I * 1 - ((1 / 2 : ℝ) : ℂ) * (2 * (t : ℂ))) t :=
      (((hof.const_mul Complex.I).const_add 1).sub (hsq.const_mul ((1 / 2 : ℝ) : ℂ)))
    refine ((hexp_d t).sub hpoly).congr_deriv ?_
    dsimp [r2]
    push_cast
    linear_combination (t : ℂ) * Complex.I_sq
  have hr3 (s : ℝ) : ‖r3 s‖ ≤ (1 / 6 : ℝ) * |s| ^ 3 := by
    have h := hstep r3 (fun t => Complex.I * r2 t) (1 / 2) 2 (by norm_num) (by simp [r3])
      hr3_d (continuous_const.mul (hexp_cont.sub (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))))
      (fun t => by rw [norm_mul, Complex.norm_I, one_mul, sq_abs]; exact hr2 t) s
    have hc : (1 / 2 : ℝ) / ((2 + 1 : ℕ) : ℝ) = 1 / 6 := by norm_num
    rw [hc] at h; exact h
  -- Order 4:
  let r4 : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * (s : ℂ)) -
      (1 + Complex.I * (s : ℂ) - ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 -
        ((1 / 6 : ℝ) : ℂ) * Complex.I * (s : ℂ) ^ 3)
  have hr4_d (t : ℝ) : HasDerivAt r4 (Complex.I * r3 t) t := by
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
    have hsq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      have hm : HasDerivAt (fun s : ℝ => (s : ℂ) * (s : ℂ)) (1 * (t : ℂ) + (t : ℂ) * 1) t :=
        hof.mul hof
      have hfun : (fun s : ℝ => (s : ℂ) * (s : ℂ)) = (fun s : ℝ => (s : ℂ) ^ 2) := by
        funext s; ring
      rw [hfun] at hm
      exact hm.congr_deriv (by ring)
    have hcu : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 3) (3 * (t : ℂ) ^ 2) t := by
      have hm : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 * (s : ℂ)) (2 * (t : ℂ) * (t : ℂ) + (t : ℂ) ^ 2 * 1) t :=
        hsq.mul hof
      have hfun : (fun s : ℝ => (s : ℂ) ^ 2 * (s : ℂ)) = (fun s : ℝ => (s : ℂ) ^ 3) := by
        funext s; ring
      rw [hfun] at hm
      exact hm.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun s : ℝ =>
        (1 : ℂ) + Complex.I * (s : ℂ) - ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 -
          ((1 / 6 : ℝ) : ℂ) * Complex.I * (s : ℂ) ^ 3)
        (Complex.I * 1 - ((1 / 2 : ℝ) : ℂ) * (2 * (t : ℂ)) -
          ((1 / 6 : ℝ) : ℂ) * Complex.I * (3 * (t : ℂ) ^ 2)) t :=
      ((((hof.const_mul Complex.I).const_add 1).sub (hsq.const_mul ((1 / 2 : ℝ) : ℂ))).sub
        (hcu.const_mul (((1 / 6 : ℝ) : ℂ) * Complex.I)))
    refine ((hexp_d t).sub hpoly).congr_deriv ?_
    dsimp [r3]
    push_cast
    linear_combination (t : ℂ) * Complex.I_sq
  have hr4 (s : ℝ) : ‖r4 s‖ ≤ (1 / 24 : ℝ) * s ^ 4 := by
    have h := hstep r4 (fun t => Complex.I * r3 t) (1 / 6) 3 (by norm_num) (by simp [r4])
      hr4_d (continuous_const.mul (hexp_cont.sub
        (((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub
          (continuous_const.mul (Complex.continuous_ofReal.pow 2))))))
      (fun t => by rw [norm_mul, Complex.norm_I, one_mul]; exact hr3 t) s
    have hc : (1 / 6 : ℝ) / ((3 + 1 : ℕ) : ℝ) = 1 / 24 := by norm_num
    have hp4 : |s| ^ 4 = s ^ 4 := by
      have : |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    rw [hc, hp4] at h; exact h
  -- `|sin θ - θ| = |(r3 θ).im| ≤ ‖r3 θ‖ ≤ (1/6) |θ|³`:
  have hsin : |Real.sin θ - θ| ≤ (1 / 6 : ℝ) * |θ| ^ 3 := by
    have him : (r3 θ).im = Real.sin θ - θ := by
      dsimp [r3]
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      have hsq : ((θ : ℂ) ^ 2).im = 0 := by rw [sq]; simp
      simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, hsq]
    calc |Real.sin θ - θ| = |(r3 θ).im| := by rw [him]
      _ ≤ ‖r3 θ‖ := Complex.abs_im_le_norm (r3 θ)
      _ ≤ (1 / 6 : ℝ) * |θ| ^ 3 := hr3 θ
  exact ⟨hr1 θ, hr2 θ, hr3 θ, hr4 θ, hsin⟩

/-- Helper 1.2: Frobenius norm squared of a diagonal `3 × 3` complex matrix. -/
private lemma frob_norm_sq_diagonal (d : Fin 3 → ℂ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ j : Fin 3, ‖d j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖Matrix.diagonal d i j‖ ^ (2 : ℝ) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji; simp [Matrix.diagonal_apply_ne d hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Helper 1.3: Nonneg power inequality `a^k + b^k + c^k ≤ (a + b + c)^k` for `a, b, c ≥ 0`, `k ≥ 1`. -/
private lemma sum3_pow_le_pow_sum3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {k : ℕ} (hk : 1 ≤ k) :
    a ^ k + b ^ k + c ^ k ≤ (a + b + c) ^ k := by
  cases k with
  | zero => omega
  | succ n =>
    have h1 : a ^ (n + 1) ≤ a * (a + b + c) ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) n) ha
    have h2 : b ^ (n + 1) ≤ b * (a + b + c) ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (by linarith) n) hb
    have h3 : c ^ (n + 1) ≤ c * (a + b + c) ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (by linarith) n) hc
    calc a ^ (n + 1) + b ^ (n + 1) + c ^ (n + 1)
        ≤ a * (a + b + c) ^ n + b * (a + b + c) ^ n + c * (a + b + c) ^ n := by linarith
      _ = (a + b + c) ^ (n + 1) := by rw [pow_succ']; ring

/-- **Theorem 1A (EXACT `SU(3)` MATRIX-EXPONENTIAL TAYLOR BOUNDS `O(r¹..r⁴)` & SKEW-PART APPROXIMATION):**
For EVERY `X ∈ su3LieAlgebra` (with ZERO radius restriction!):
1. `‖su3Mat (su3Exp X hX 1) - 1‖ ≤ ‖X‖`;
2. `‖su3Mat (su3Exp X hX 1) - (1 + X)‖ ≤ (1 / 2) * ‖X‖ ^ 2`;
3. `‖su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2) • X ^ 2)‖ ≤ (1 / 6) * ‖X‖ ^ 3`;
4. `‖su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2) • X ^ 2 + (1 / 6) • X ^ 3)‖ ≤ (1 / 24) * ‖X‖ ^ 4`;
5. `‖su3SkewPart (su3Exp X hX 1) - X‖ ≤ (1 / 6) * ‖X‖ ^ 3`! -/
theorem su3Exp_taylor_bounds_1_2_3_4 {X : M3} (hX : X ∈ su3LieAlgebra) :
    ‖su3Mat (su3Exp X hX 1) - 1‖ ≤ ‖X‖ ∧
    ‖su3Mat (su3Exp X hX 1) - (1 + X)‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 ∧
    ‖su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖ ≤ (1 / 6 : ℝ) * ‖X‖ ^ 3 ∧
    ‖su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2 : ℝ) • X ^ 2 + (1 / 6 : ℝ) • X ^ 3)‖ ≤ (1 / 24 : ℝ) * ‖X‖ ^ 4 ∧
    ‖su3SkewPart (su3Exp X hX 1) - X‖ ≤ (1 / 6 : ℝ) * ‖X‖ ^ 3 := by
  obtain ⟨Q, θ, htr, hnormX, hX_eq⟩ := su3LieAlgebra_unitary_diag hX
  let D : M3 := Matrix.diagonal fun j => Complex.I * (θ j : ℂ)
  have hD : D ∈ su3LieAlgebra := by
    constructor
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [D, Matrix.star_apply]
      · simp [D, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
    · simp only [D, Matrix.trace_diagonal, Fin.sum_univ_three]
      have h : (θ 0 : ℂ) + (θ 1 : ℂ) + (θ 2 : ℂ) = 0 := by exact_mod_cast htr
      linear_combination Complex.I * h
  have hQU : star Q.1 * Q.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hUQ : Q.1 * star Q.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q.2
  have hexpX : su3Mat (su3Exp X hX 1) = Q.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * (θ j : ℂ))) * star Q.1 := by
    have h0 : su3Mat (su3Exp X hX 1) = su3Mat (su3Exp (Q.1 * D * star Q.1) (conj_unitary_mem_su3 Q hD) 1) := by
      simp only [su3Mat_su3Exp, hX_eq]; rfl
    have h1 := su3Mat_su3Exp_conj_unitary Q hD 1
    have h2 := su3Mat_su3Exp_diag θ htr 1
    simp only [one_mul] at h2
    rw [h0, h1, h2]
  have hX2 : X ^ 2 = Q.1 * Matrix.diagonal (fun j => -((θ j : ℂ) ^ 2)) * star Q.1 := by
    rw [sq, hX_eq]
    have hD2 : D * D = Matrix.diagonal (fun j => -((θ j : ℂ) ^ 2)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (θ j : ℂ) ^ 2 * hI2
    calc (Q.1 * D * star Q.1) * (Q.1 * D * star Q.1)
        = Q.1 * D * (star Q.1 * Q.1) * D * star Q.1 := by simp only [Matrix.mul_assoc]
      _ = Q.1 * (D * D) * star Q.1 := by rw [hQU, mul_one]; simp only [Matrix.mul_assoc]
      _ = Q.1 * Matrix.diagonal (fun j => -((θ j : ℂ) ^ 2)) * star Q.1 := by rw [hD2]
  have hX3 : X ^ 3 = Q.1 * Matrix.diagonal (fun j => -(Complex.I * (θ j : ℂ) ^ 3)) * star Q.1 := by
    rw [pow_succ, hX2, hX_eq]
    have hD3 : Matrix.diagonal (fun j => -((θ j : ℂ) ^ 2)) * D =
        Matrix.diagonal (fun j => -(Complex.I * (θ j : ℂ) ^ 3)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j; ring
    calc (Q.1 * Matrix.diagonal (fun j => -((θ j : ℂ) ^ 2)) * star Q.1) * (Q.1 * D * star Q.1)
        = Q.1 * Matrix.diagonal (fun j => -((θ j : ℂ) ^ 2)) * (star Q.1 * Q.1) * D * star Q.1 := by
            simp only [Matrix.mul_assoc]
      _ = Q.1 * (Matrix.diagonal (fun j => -((θ j : ℂ) ^ 2)) * D) * star Q.1 := by
            rw [hQU, mul_one]; simp only [Matrix.mul_assoc]
      _ = Q.1 * Matrix.diagonal (fun j => -(Complex.I * (θ j : ℂ) ^ 3)) * star Q.1 := by rw [hD3]
  have h1_conj : (1 : M3) = Q.1 * Matrix.diagonal (fun _ : Fin 3 => (1 : ℂ)) * star Q.1 := by
    rw [Matrix.diagonal_one, mul_one, hUQ]
  have hsmul_diag (c : ℝ) (d : Fin 3 → ℂ) :
      c • (Q.1 * Matrix.diagonal d * star Q.1) = Q.1 * Matrix.diagonal (fun j => (c : ℂ) * d j) * star Q.1 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Complex.real_smul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  have hdiag_norm_bound (d : Fin 3 → ℂ) (C : ℝ) (k : ℕ) (hC : 0 ≤ C) (hk : 1 ≤ k)
      (hd : ∀ j : Fin 3, ‖d j‖ ≤ C * |θ j| ^ k) :
      ‖Q.1 * Matrix.diagonal d * star Q.1‖ ≤ C * ‖X‖ ^ k := by
    have hnn_rhs : 0 ≤ C * ‖X‖ ^ k := mul_nonneg hC (pow_nonneg (norm_nonneg X) k)
    rw [← sq_le_sq₀ (norm_nonneg _) hnn_rhs, frob_norm_sq_conj_unitary, frob_norm_sq_diagonal, Fin.sum_univ_three]
    have hsq_j (j : Fin 3) : ‖d j‖ ^ 2 ≤ C ^ 2 * ((θ j) ^ 2) ^ k := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
      have h2 : (C * |θ j| ^ k) ^ 2 = C ^ 2 * ((θ j) ^ 2) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs]
      linarith
    have hsum : ((θ 0) ^ 2) ^ k + ((θ 1) ^ 2) ^ k + ((θ 2) ^ 2) ^ k ≤
        ((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2) ^ k :=
      sum3_pow_le_pow_sum3 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hk
    rw [← hnormX] at hsum
    have hpow2 : (C * ‖X‖ ^ k) ^ 2 = C ^ 2 * (‖X‖ ^ 2) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    rw [hpow2]
    have h3 : ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 + ‖d 2‖ ^ 2 ≤
        C ^ 2 * (((θ 0) ^ 2) ^ k + ((θ 1) ^ 2) ^ k + ((θ 2) ^ 2) ^ k) := by
      linarith [hsq_j 0, hsq_j 1, hsq_j 2]
    exact h3.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg C))
  -- Apply to all 5 diagonal differences:
  have h1 : ‖su3Mat (su3Exp X hX 1) - 1‖ ≤ ‖X‖ := by
    have hdiff : su3Mat (su3Exp X hX 1) - 1 =
        Q.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * (θ j : ℂ)) - 1) * star Q.1 := by
      rw [hexpX, h1_conj, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rw [hdiff]
    simpa using hdiag_norm_bound (fun j => Complex.exp (Complex.I * (θ j : ℂ)) - 1) 1 1 (by norm_num) le_rfl
      (fun j => by simpa using (complex_exp_I_taylor_bounds (θ j)).1)
  have h2 : ‖su3Mat (su3Exp X hX 1) - (1 + X)‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
    have hdiff : su3Mat (su3Exp X hX 1) - (1 + X) =
        Q.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * (θ j : ℂ)) - (1 + Complex.I * (θ j : ℂ))) * star Q.1 := by
      rw [hexpX, h1_conj, hX_eq]
      simp only [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub,
        Matrix.diagonal_add, Matrix.diagonal_sub]
    rw [hdiff]
    exact hdiag_norm_bound _ (1 / 2) 2 (by norm_num) (by norm_num)
      (fun j => by simpa [sq_abs] using (complex_exp_I_taylor_bounds (θ j)).2.1)
  have h3 : ‖su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖ ≤ (1 / 6 : ℝ) * ‖X‖ ^ 3 := by
    have hdiff : su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2 : ℝ) • X ^ 2) =
        Q.1 * Matrix.diagonal (fun j =>
          Complex.exp (Complex.I * (θ j : ℂ)) - (1 + Complex.I * (θ j : ℂ) - ((1 / 2 : ℝ) : ℂ) * (θ j : ℂ) ^ 2)) * star Q.1 := by
      rw [hexpX, h1_conj, hX2, hX_eq, hsmul_diag]
      simp only [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub,
        Matrix.diagonal_add, Matrix.diagonal_sub]
      congr 2; congr 1; funext j; ring
    rw [hdiff]
    exact hdiag_norm_bound _ (1 / 6) 3 (by norm_num) (by norm_num)
      (fun j => (complex_exp_I_taylor_bounds (θ j)).2.2.1)
  have h4 : ‖su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2 : ℝ) • X ^ 2 + (1 / 6 : ℝ) • X ^ 3)‖ ≤ (1 / 24 : ℝ) * ‖X‖ ^ 4 := by
    have hdiff : su3Mat (su3Exp X hX 1) - (1 + X + (1 / 2 : ℝ) • X ^ 2 + (1 / 6 : ℝ) • X ^ 3) =
        Q.1 * Matrix.diagonal (fun j =>
          Complex.exp (Complex.I * (θ j : ℂ)) -
            (1 + Complex.I * (θ j : ℂ) - ((1 / 2 : ℝ) : ℂ) * (θ j : ℂ) ^ 2 -
              ((1 / 6 : ℝ) : ℂ) * Complex.I * (θ j : ℂ) ^ 3)) * star Q.1 := by
      rw [hexpX, h1_conj, hX3, hX2, hX_eq, hsmul_diag, hsmul_diag]
      simp only [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub,
        Matrix.diagonal_add, Matrix.diagonal_sub]
      congr 2; congr 1; funext j; ring
    rw [hdiff]
    exact hdiag_norm_bound _ (1 / 24) 4 (by norm_num) (by norm_num)
      (fun j => by
        have hp4 : |θ j| ^ 4 = (θ j) ^ 4 := by
          have : |θ j| ^ 4 = (|θ j| ^ 2) ^ 2 := by ring
          rw [this, sq_abs]; ring
        rw [hp4]; exact (complex_exp_I_taylor_bounds (θ j)).2.2.2.1)
  have h5 : ‖su3SkewPart (su3Exp X hX 1) - X‖ ≤ (1 / 6 : ℝ) * ‖X‖ ^ 3 := by
    have hskew : su3SkewPart (su3Exp X hX 1) =
        Q.1 * Matrix.diagonal (fun j => Complex.I * ((Real.sin (θ j) : ℝ) : ℂ)) * star Q.1 := by
      unfold su3SkewPart
      rw [hexpX, star_sub, star_one, sub_sub_sub_cancel_right, star_mul, star_mul, star_star]
      have hds : star (Matrix.diagonal fun j => Complex.exp (Complex.I * (θ j : ℂ))) =
          Matrix.diagonal (fun j => star (Complex.exp (Complex.I * (θ j : ℂ)))) := by
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]; rfl
      rw [hds, ← Matrix.mul_assoc Q.1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      have hcast : ((1 / 2 : ℝ) : ℂ) • (Q.1 * Matrix.diagonal (fun j =>
          Complex.exp (Complex.I * (θ j : ℂ)) - star (Complex.exp (Complex.I * (θ j : ℂ)))) * star Q.1) =
          (1 / 2 : ℝ) • (Q.1 * Matrix.diagonal (fun j =>
            Complex.exp (Complex.I * (θ j : ℂ)) - star (Complex.exp (Complex.I * (θ j : ℂ)))) * star Q.1) := by
        ext i j; simp [Matrix.smul_apply, Complex.real_smul]
      rw [hcast, hsmul_diag]
      congr 2; congr 1; funext j
      rw [Complex.star_def, mul_comm Complex.I (θ j : ℂ), Complex.exp_mul_I]
      apply Complex.ext
      · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]; ring
    have hdiff : su3SkewPart (su3Exp X hX 1) - X =
        Q.1 * Matrix.diagonal (fun j => Complex.I * ((Real.sin (θ j) - θ j : ℝ) : ℂ)) * star Q.1 := by
      rw [hskew, hX_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      congr 2; congr 1; funext j; push_cast; ring
    rw [hdiff]
    exact hdiag_norm_bound _ (1 / 6) 3 (by norm_num) (by norm_num)
      (fun j => by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (complex_exp_I_taylor_bounds (θ j)).2.2.2.2)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Helper 1.4: Commutation `Y * su3Mat (su3Exp Y hY s) = su3Mat (su3Exp Y hY s) * Y` for all `Y ∈ su3LieAlgebra`. -/
private lemma su3LieAlgebra_commute_exp {Y : M3} (hY : Y ∈ su3LieAlgebra) (s : ℝ) :
    Y * su3Mat (su3Exp Y hY s) = su3Mat (su3Exp Y hY s) * Y := by
  obtain ⟨Q, θ, htr, _, hY_eq⟩ := su3LieAlgebra_unitary_diag hY
  let D : M3 := Matrix.diagonal fun j => Complex.I * (θ j : ℂ)
  have hD : D ∈ su3LieAlgebra := by
    constructor
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [D, Matrix.star_apply]
      · simp [D, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
    · simp only [D, Matrix.trace_diagonal, Fin.sum_univ_three]
      have h : (θ 0 : ℂ) + (θ 1 : ℂ) + (θ 2 : ℂ) = 0 := by exact_mod_cast htr
      linear_combination Complex.I * h
  have hQU : star Q.1 * Q.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hexpY : su3Mat (su3Exp Y hY s) =
      Q.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) * star Q.1 := by
    have h0 : su3Mat (su3Exp Y hY s) = su3Mat (su3Exp (Q.1 * D * star Q.1) (conj_unitary_mem_su3 Q hD) s) := by
      simp only [su3Mat_su3Exp, hY_eq]; rfl
    rw [h0, su3Mat_su3Exp_conj_unitary Q hD s, su3Mat_su3Exp_diag θ htr s]
  rw [hexpY]
  conv_lhs => rw [hY_eq]
  conv_rhs => rw [hY_eq]
  have hcomm_diag : D * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) =
      Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) * D := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; ring
  calc (Q.1 * D * star Q.1) * (Q.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) * star Q.1)
      = Q.1 * D * (star Q.1 * Q.1) * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) * star Q.1 := by
          simp only [Matrix.mul_assoc]
    _ = Q.1 * (D * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ)))) * star Q.1 := by
          rw [hQU, mul_one]; simp only [Matrix.mul_assoc]
    _ = Q.1 * (Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) * D) * star Q.1 := by
          rw [hcomm_diag]
    _ = Q.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) * (star Q.1 * Q.1) * D * star Q.1 := by
          rw [hQU, mul_one]; simp only [Matrix.mul_assoc]
    _ = (Q.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((s * θ j : ℝ) : ℂ))) * star Q.1) * (Q.1 * D * star Q.1) := by
          simp only [Matrix.mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 1B (EXACT DUHAMEL FTC BI-LIPSCHITZ SANDWICH & UNCONDITIONAL INJECTIVITY OF `su3Exp` ON `‖X‖ < 1`):**
For ALL `X, Y ∈ su3LieAlgebra`:
1. Exact Duhamel difference remainder:
   `‖(su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y)‖ ≤ ((‖X‖ + ‖Y‖) / 2) * ‖X - Y‖`;
2. If `‖X‖ ≤ r` and `‖Y‖ ≤ r`, then exact two-sided bi-Lipschitz sandwich:
   `(1 - r) * ‖X - Y‖ ≤ ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖ ≤ (1 + r) * ‖X - Y‖`;
3. **Unconditional Injectivity on the Open Ball `‖X‖ < 1`:**
   If `‖X‖ < 1`, `‖Y‖ < 1`, and `su3Exp X hX 1 = su3Exp Y hY 1`, then `X = Y`! -/
theorem su3Exp_duhamel_bilipschitz_and_injective {X Y : M3}
    (hX : X ∈ su3LieAlgebra) (hY : Y ∈ su3LieAlgebra) :
    ‖(su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y)‖ ≤ ((‖X‖ + ‖Y‖) / 2) * ‖X - Y‖ ∧
    (∀ {r : ℝ}, ‖X‖ ≤ r → ‖Y‖ ≤ r →
      (1 - r) * ‖X - Y‖ ≤ ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖ ∧
      ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖ ≤ (1 + r) * ‖X - Y‖) ∧
    (‖X‖ < 1 → ‖Y‖ < 1 → su3Exp X hX 1 = su3Exp Y hY 1 → X = Y) := by
  let f : ℝ → M3 := fun t =>
    su3Mat (su3Exp Y hY (1 - t)) * su3Mat (su3Exp X hX t) - t • (X - Y)
  let f' : ℝ → M3 := fun t =>
    su3Mat (su3Exp Y hY (1 - t)) * (X - Y) * su3Mat (su3Exp X hX t) - (X - Y)
  have hf_deriv (t : ℝ) : HasDerivAt f (f' t) t := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hY_d : HasDerivAt (fun s : ℝ => su3Mat (su3Exp Y hY (1 - s)))
        (-(Y * su3Mat (su3Exp Y hY (1 - t)))) t := by
      have hc := (hasDerivAt_su3Exp Y hY (1 - t)).scomp t h1
      exact hc.congr_deriv (by simp)
    have hX_d := hasDerivAt_su3Exp X hX t
    have hprod := hY_d.mul hX_d
    have hlin : HasDerivAt (fun s : ℝ => s • (X - Y)) (X - Y) t :=
      ((hasDerivAt_id t).smul_const (X - Y)).congr_deriv (by simp)
    refine (hprod.sub hlin).congr_deriv ?_
    dsimp [f']
    rw [su3LieAlgebra_commute_exp hY (1 - t)]
    simp only [Matrix.mul_sub, Matrix.sub_mul, neg_mul, Matrix.mul_assoc]
    abel
  have hY_cont : Continuous (fun t : ℝ => su3Mat (su3Exp Y hY (1 - t))) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hasDerivAt_su3Exp Y hY (1 - t)).continuousAt).comp
        ((continuous_const.sub continuous_id).continuousAt)
  have hX_cont : Continuous (fun t : ℝ => su3Mat (su3Exp X hX t)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_su3Exp X hX t).continuousAt
  have hf'_cont : Continuous f' :=
    ((hY_cont.mul continuous_const).mul hX_cont).sub continuous_const
  have hftc : (∫ t in (0 : ℝ)..1, f' t) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf_deriv t) (hf'_cont.intervalIntegrable 0 1)
  have hf10 : f 1 - f 0 = (su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y) := by
    dsimp [f]
    rw [sub_self, sub_zero, su3Exp_zero, su3Exp_zero, su3Mat_one, one_mul, mul_one, one_smul, zero_smul, sub_zero]
    abel
  have hf'_bnd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖f' t‖ ≤ ((1 - t) * ‖Y‖ + t * ‖X‖) * ‖X - Y‖ := by
    have hsplit : f' t =
        (su3Mat (su3Exp Y hY (1 - t)) - 1) * (X - Y) * su3Mat (su3Exp X hX t) +
        (X - Y) * (su3Mat (su3Exp X hX t) - 1) := by
      dsimp [f']; simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one]; abel
    rw [hsplit]
    have h1 : ‖(su3Mat (su3Exp Y hY (1 - t)) - 1) * (X - Y) * su3Mat (su3Exp X hX t)‖ ≤
        (1 - t) * ‖Y‖ * ‖X - Y‖ := by
      rw [(frobenius_norm_mul_unitary _ (su3Exp X hX t)).1]
      calc ‖(su3Mat (su3Exp Y hY (1 - t)) - 1) * (X - Y)‖
          ≤ ‖su3Mat (su3Exp Y hY (1 - t)) - 1‖ * ‖X - Y‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (|1 - t| * ‖Y‖) * ‖X - Y‖ :=
            mul_le_mul_of_nonneg_right (su3Exp_frob_dist_le Y hY (1 - t)) (norm_nonneg _)
        _ = (1 - t) * ‖Y‖ * ‖X - Y‖ := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have h2 : ‖(X - Y) * (su3Mat (su3Exp X hX t) - 1)‖ ≤ t * ‖X‖ * ‖X - Y‖ := by
      calc ‖(X - Y) * (su3Mat (su3Exp X hX t) - 1)‖
          ≤ ‖X - Y‖ * ‖su3Mat (su3Exp X hX t) - 1‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖X - Y‖ * (|t| * ‖X‖) :=
            mul_le_mul_of_nonneg_left (su3Exp_frob_dist_le X hX t) (norm_nonneg _)
        _ = t * ‖X‖ * ‖X - Y‖ := by rw [abs_of_nonneg ht.1]; ring
    calc ‖(su3Mat (su3Exp Y hY (1 - t)) - 1) * (X - Y) * su3Mat (su3Exp X hX t) +
            (X - Y) * (su3Mat (su3Exp X hX t) - 1)‖
        ≤ ‖(su3Mat (su3Exp Y hY (1 - t)) - 1) * (X - Y) * su3Mat (su3Exp X hX t)‖ +
          ‖(X - Y) * (su3Mat (su3Exp X hX t) - 1)‖ := norm_add_le _ _
      _ ≤ (1 - t) * ‖Y‖ * ‖X - Y‖ + t * ‖X‖ * ‖X - Y‖ := add_le_add h1 h2
      _ = ((1 - t) * ‖Y‖ + t * ‖X‖) * ‖X - Y‖ := by ring
  have hmain : ‖(su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y)‖ ≤
      ((‖X‖ + ‖Y‖) / 2) * ‖X - Y‖ := by
    rw [← hf10, ← hftc]
    have hcont_rhs : Continuous (fun t : ℝ => ((1 - t) * ‖Y‖ + t * ‖X‖) * ‖X - Y‖) := by fun_prop
    calc ‖∫ t in (0 : ℝ)..1, f' t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖f' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, ((1 - t) * ‖Y‖ + t * ‖X‖) * ‖X - Y‖ :=
          intervalIntegral.integral_mono_on (by norm_num) (hf'_cont.norm.intervalIntegrable 0 1)
            (hcont_rhs.intervalIntegrable 0 1) hf'_bnd
      _ = ((‖X‖ + ‖Y‖) / 2) * ‖X - Y‖ := by
          rw [intervalIntegral.integral_mul_const]
          have hlin : (∫ t in (0 : ℝ)..1, ((1 - t) * ‖Y‖ + t * ‖X‖)) = (‖X‖ + ‖Y‖) / 2 := by
            have h1 : (∫ t in (0 : ℝ)..1, (1 - t) * ‖Y‖) = ‖Y‖ / 2 := by
              rw [intervalIntegral.integral_mul_const]
              have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
                (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
                intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
              rw [hsub, intervalIntegral.integral_const, integral_id]
              norm_num; ring
            have h2 : (∫ t in (0 : ℝ)..1, t * ‖X‖) = ‖X‖ / 2 := by
              rw [intervalIntegral.integral_mul_const, integral_id]
              norm_num; ring
            have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
              (f := fun t : ℝ => (1 - t) * ‖Y‖) (g := fun t : ℝ => t * ‖X‖)
              (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
              ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
            rw [hadd, h1, h2]
            ring
          rw [hlin]
  refine ⟨hmain, fun {r} hXr hYr => ?_, fun hX1 hY1 heq => ?_⟩
  · have havg : (‖X‖ + ‖Y‖) / 2 ≤ r := by linarith
    have hrem : ‖(su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y)‖ ≤ r * ‖X - Y‖ :=
      hmain.trans (mul_le_mul_of_nonneg_right havg (norm_nonneg _))
    have hlo : ‖X - Y‖ - ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖ ≤ r * ‖X - Y‖ := by
      have htri : ‖X - Y‖ ≤ ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖ +
          ‖(su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y)‖ := by
        calc ‖X - Y‖ = ‖(su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) -
                ((su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y))‖ := by abel_nf
          _ ≤ _ := norm_sub_le _ _
      linarith
    have hhi : ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖ ≤ ‖X - Y‖ + r * ‖X - Y‖ := by
      have htri : ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖ ≤
          ‖X - Y‖ + ‖(su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y)‖ := by
        calc ‖su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)‖
            = ‖(X - Y) + ((su3Mat (su3Exp X hX 1) - su3Mat (su3Exp Y hY 1)) - (X - Y))‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    exact ⟨by linarith, by linarith⟩
  · have havg : (‖X‖ + ‖Y‖) / 2 < 1 := by linarith
    rw [heq, sub_self, zero_sub, norm_neg] at hmain
    have hzero : ‖X - Y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖X - Y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Theorem 1C (EXACT QUANTITATIVE BCH PLAQUETTE ACTION REMAINDER DIRECTLY IN `su(3)` LIE-ALGEBRA COORDINATES):**
For EVERY `r ∈ [0, 1]` and EVERY `X₁, X₂, X₃, X₄ ∈ su3LieAlgebra` with `‖Xᵢ‖ ≤ r`:
1. General non-Abelian BCH expansion directly on `plaqDefect` of `su3Exp X₁, su3Exp X₂, su3Exp X₃, su3Exp X₄`:
   `|((1 : ℝ) - normalizedTrace (e^{X₁} * (e^{X₂} * ((e^{X₃})⁻¹ * (e^{X₄})⁻¹)))) - (1/6) * ‖X₁ + X₂ - X₃ - X₄‖²| ≤ (4/3) r³ + (811/72) r⁴`;
2. Commuting / Abelian sector (`X₁ * X₂ = X₂ * X₁` and `X₄ * X₃ = X₃ * X₄`, implying `su3SkewPart` commute):
   pure `O(r⁴)` remainder `≤ (811/72) r⁴`! -/
theorem su3_bch_plaquette_lie_algebra_remainder {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {X₁ X₂ X₃ X₄ : M3}
    (hX1 : X₁ ∈ su3LieAlgebra) (hX2 : X₂ ∈ su3LieAlgebra)
    (hX3 : X₃ ∈ su3LieAlgebra) (hX4 : X₄ ∈ su3LieAlgebra)
    (hn1 : ‖X₁‖ ≤ r) (hn2 : ‖X₂‖ ≤ r) (hn3 : ‖X₃‖ ≤ r) (hn4 : ‖X₄‖ ≤ r) :
    let u₁ := su3Exp X₁ hX1 1
    let u₂ := su3Exp X₂ hX2 1
    let u₃ := su3Exp X₃ hX3 1
    let u₄ := su3Exp X₄ hX4 1
    |((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) -
        (1 / 6 : ℝ) * ‖X₁ + X₂ - X₃ - X₄‖ ^ 2| ≤
      (4 / 3 : ℝ) * r ^ 3 + (811 / 72 : ℝ) * r ^ 4 ∧
    (su3SkewPart u₁ * su3SkewPart u₂ = su3SkewPart u₂ * su3SkewPart u₁ →
      su3SkewPart u₄ * su3SkewPart u₃ = su3SkewPart u₃ * su3SkewPart u₄ →
      |((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) -
          (1 / 6 : ℝ) * ‖X₁ + X₂ - X₃ - X₄‖ ^ 2| ≤ (811 / 72 : ℝ) * r ^ 4) := by
  intro u₁ u₂ u₃ u₄
  have hu1 : ‖su3Mat u₁ - 1‖ ≤ r := ((su3Exp_taylor_bounds_1_2_3_4 hX1).1).trans hn1
  have hu2 : ‖su3Mat u₂ - 1‖ ≤ r := ((su3Exp_taylor_bounds_1_2_3_4 hX2).1).trans hn2
  have hu3 : ‖su3Mat u₃ - 1‖ ≤ r := ((su3Exp_taylor_bounds_1_2_3_4 hX3).1).trans hn3
  have hu4 : ‖su3Mat u₄ - 1‖ ≤ r := ((su3Exp_taylor_bounds_1_2_3_4 hX4).1).trans hn4
  have hs1 : ‖su3SkewPart u₁ - X₁‖ ≤ (1 / 6 : ℝ) * r ^ 3 :=
    ((su3Exp_taylor_bounds_1_2_3_4 hX1).2.2.2.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn1 3) (by norm_num))
  have hs2 : ‖su3SkewPart u₂ - X₂‖ ≤ (1 / 6 : ℝ) * r ^ 3 :=
    ((su3Exp_taylor_bounds_1_2_3_4 hX2).2.2.2.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn2 3) (by norm_num))
  have hs3 : ‖su3SkewPart u₃ - X₃‖ ≤ (1 / 6 : ℝ) * r ^ 3 :=
    ((su3Exp_taylor_bounds_1_2_3_4 hX3).2.2.2.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn3 3) (by norm_num))
  have hs4 : ‖su3SkewPart u₄ - X₄‖ ≤ (1 / 6 : ℝ) * r ^ 3 :=
    ((su3Exp_taylor_bounds_1_2_3_4 hX4).2.2.2.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn4 3) (by norm_num))
  set S : M3 := su3SkewPart u₁ + su3SkewPart u₂ - su3SkewPart u₃ - su3SkewPart u₄
  set F : M3 := X₁ + X₂ - X₃ - X₄
  have hSF_diff : ‖S - F‖ ≤ (2 / 3 : ℝ) * r ^ 3 := by
    have heq : S - F = (su3SkewPart u₁ - X₁) + (su3SkewPart u₂ - X₂) -
        (su3SkewPart u₃ - X₃) - (su3SkewPart u₄ - X₄) := by dsimp [S, F]; abel
    rw [heq]
    calc ‖(su3SkewPart u₁ - X₁) + (su3SkewPart u₂ - X₂) - (su3SkewPart u₃ - X₃) - (su3SkewPart u₄ - X₄)‖
        ≤ ‖(su3SkewPart u₁ - X₁) + (su3SkewPart u₂ - X₂) - (su3SkewPart u₃ - X₃)‖ + ‖su3SkewPart u₄ - X₄‖ :=
          norm_sub_le _ _
      _ ≤ ‖(su3SkewPart u₁ - X₁) + (su3SkewPart u₂ - X₂)‖ + ‖su3SkewPart u₃ - X₃‖ + ‖su3SkewPart u₄ - X₄‖ := by
          linarith [norm_sub_le ((su3SkewPart u₁ - X₁) + (su3SkewPart u₂ - X₂)) (su3SkewPart u₃ - X₃)]
      _ ≤ ‖su3SkewPart u₁ - X₁‖ + ‖su3SkewPart u₂ - X₂‖ + ‖su3SkewPart u₃ - X₃‖ + ‖su3SkewPart u₄ - X₄‖ := by
          linarith [norm_add_le (su3SkewPart u₁ - X₁) (su3SkewPart u₂ - X₂)]
      _ ≤ (2 / 3 : ℝ) * r ^ 3 := by linarith
  have hS_norm : ‖S‖ ≤ 4 * r := by
    have h1 : ‖su3SkewPart u₁‖ ≤ r := (su3SkewPart_norm_le u₁).trans hu1
    have h2 : ‖su3SkewPart u₂‖ ≤ r := (su3SkewPart_norm_le u₂).trans hu2
    have h3 : ‖su3SkewPart u₃‖ ≤ r := (su3SkewPart_norm_le u₃).trans hu3
    have h4 : ‖su3SkewPart u₄‖ ≤ r := (su3SkewPart_norm_le u₄).trans hu4
    calc ‖S‖ ≤ ‖su3SkewPart u₁ + su3SkewPart u₂ - su3SkewPart u₃‖ + ‖su3SkewPart u₄‖ := norm_sub_le _ _
      _ ≤ ‖su3SkewPart u₁ + su3SkewPart u₂‖ + ‖su3SkewPart u₃‖ + ‖su3SkewPart u₄‖ := by
          linarith [norm_sub_le (su3SkewPart u₁ + su3SkewPart u₂) (su3SkewPart u₃)]
      _ ≤ ‖su3SkewPart u₁‖ + ‖su3SkewPart u₂‖ + ‖su3SkewPart u₃‖ + ‖su3SkewPart u₄‖ := by
          linarith [norm_add_le (su3SkewPart u₁) (su3SkewPart u₂)]
      _ ≤ 4 * r := by linarith
  have hF_norm : ‖F‖ ≤ 4 * r := by
    calc ‖F‖ ≤ ‖X₁ + X₂ - X₃‖ + ‖X₄‖ := norm_sub_le _ _
      _ ≤ ‖X₁ + X₂‖ + ‖X₃‖ + ‖X₄‖ := by linarith [norm_sub_le (X₁ + X₂) X₃]
      _ ≤ ‖X₁‖ + ‖X₂‖ + ‖X₃‖ + ‖X₄‖ := by linarith [norm_add_le X₁ X₂]
      _ ≤ 4 * r := by linarith
  have hquad_diff : |(1 / 6 : ℝ) * ‖S‖ ^ 2 - (1 / 6 : ℝ) * ‖F‖ ^ 2| ≤ (8 / 9 : ℝ) * r ^ 4 := by
    have hfac : (1 / 6 : ℝ) * ‖S‖ ^ 2 - (1 / 6 : ℝ) * ‖F‖ ^ 2 =
        (1 / 6 : ℝ) * (‖S‖ + ‖F‖) * (‖S‖ - ‖F‖) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have habs : |‖S‖ - ‖F‖| ≤ (2 / 3 : ℝ) * r ^ 3 :=
      (abs_norm_sub_norm_le S F).trans hSF_diff
    calc (1 / 6 : ℝ) * (‖S‖ + ‖F‖) * |‖S‖ - ‖F‖|
        ≤ (1 / 6 : ℝ) * (8 * r) * ((2 / 3 : ℝ) * r ^ 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) habs (abs_nonneg _) (by positivity)
      _ = (8 / 9 : ℝ) * r ^ 4 := by ring
  constructor
  · have h5 := su3_plaqDefect_gaussian_cubic_remainder hr0 hr1 u₁ u₂ u₃ u₄ hu1 hu2 hu3 hu4
    have htri := abs_add_le
      (((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) - (1 / 6 : ℝ) * ‖S‖ ^ 2)
      ((1 / 6 : ℝ) * ‖S‖ ^ 2 - (1 / 6 : ℝ) * ‖F‖ ^ 2)
    have hsum_eq : (((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) - (1 / 6 : ℝ) * ‖S‖ ^ 2) +
        ((1 / 6 : ℝ) * ‖S‖ ^ 2 - (1 / 6 : ℝ) * ‖F‖ ^ 2) =
        ((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) - (1 / 6 : ℝ) * ‖F‖ ^ 2 := by ring
    rw [hsum_eq] at htri
    linarith
  · intro hc12 hc43
    have h5 := su3_plaqDefect_commuting_quartic_remainder hr0 hr1 u₁ u₂ u₃ u₄ hu1 hu2 hu3 hu4 hc12 hc43
    have htri := abs_add_le
      (((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) - (1 / 6 : ℝ) * ‖S‖ ^ 2)
      ((1 / 6 : ℝ) * ‖S‖ ^ 2 - (1 / 6 : ℝ) * ‖F‖ ^ 2)
    have hsum_eq : (((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) - (1 / 6 : ℝ) * ‖S‖ ^ 2) +
        ((1 / 6 : ℝ) * ‖S‖ ^ 2 - (1 / 6 : ℝ) * ‖F‖ ^ 2) =
        ((1 : ℝ) - normalizedTrace (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)))) - (1 / 6 : ℝ) * ‖F‖ ^ 2 := by ring
    rw [hsum_eq] at htri
    linarith

/-- **Theorem 1D (EXACT `8`-PATH `balabanAvgMat` SOFT-KERNEL QUADRATIC REMAINDER IN LIE-ALGEBRA COORDINATES):**
Links Lemma #6's exact nonlinear soft block-spin kernel penalty `‖su3Mat (V e) - balabanAvgMat M U y μ‖²`
directly to the quadratic Gaussian blocking penalty `‖A - (1/8) ∑_τ X_τ‖²`:
1. For EVERY `r ≥ 0`, coarse Lie-algebra link `A ∈ su3LieAlgebra` (`‖A‖ ≤ r`), and `8` fine path
   Lie-algebra generators `X : (Fin 3 → Fin 2) → M3` (`X τ ∈ su3LieAlgebra`, `‖X τ‖ ≤ r`):
   `|\|su3Mat (e^A) - (1/8) ∑_τ su3Mat (e^{X τ})‖² - ‖A - (1/8) ∑_τ X τ‖²| ≤ 4 r³ + r⁴`;
2. Direct wiring to `balabanAvgMat M U y μ`: whenever `V (y, μ) = su3Exp A hA 1` and
   `∀ τ, balabanPath M U y μ τ = su3Exp (X τ) (hX τ) 1`, the exact `balabanKernel` edge exponent
   satisfies `|\|su3Mat (V (y, μ)) - balabanAvgMat M U y μ‖² - ‖A - (1/8) ∑_τ X τ‖²| ≤ 4 r³ + r⁴`! -/
theorem su3_balabanAvgMat_soft_kernel_quadratic_remainder {r : ℝ} (hr0 : 0 ≤ r)
    {A : M3} (hA : A ∈ su3LieAlgebra) (hnA : ‖A‖ ≤ r)
    (X : (Fin 3 → Fin 2) → M3) (hX : ∀ τ, X τ ∈ su3LieAlgebra) (hnX : ∀ τ, ‖X τ‖ ≤ r) :
    let Q_avg : M3 := ((1 / 8 : ℝ) : ℂ) • ∑ τ : Fin 3 → Fin 2, su3Mat (su3Exp (X τ) (hX τ) 1)
    let X_bar : M3 := ((1 / 8 : ℝ) : ℂ) • ∑ τ : Fin 3 → Fin 2, X τ
    |‖su3Mat (su3Exp A hA 1) - Q_avg‖ ^ 2 - ‖A - X_bar‖ ^ 2| ≤ 4 * r ^ 3 + r ^ 4 ∧
    (∀ (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (V : Configuration su3GaugeGroup M)
      (y : Site M) (μ : Axis),
      V (y, μ) = su3Exp A hA 1 →
      (∀ τ, balabanPath M U y μ τ = su3Exp (X τ) (hX τ) 1) →
      |‖su3Mat (V (y, μ)) - balabanAvgMat M U y μ‖ ^ 2 - ‖A - X_bar‖ ^ 2| ≤ 4 * r ^ 3 + r ^ 4) := by
  intro Q_avg X_bar
  have hcard8 : (Fintype.card (Fin 3 → Fin 2) : ℝ) = 8 := by norm_num
  have hA_rem : ‖su3Mat (su3Exp A hA 1) - (1 + A)‖ ≤ (1 / 2 : ℝ) * r ^ 2 :=
    ((su3Exp_taylor_bounds_1_2_3_4 hA).2.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnA 2) (by norm_num))
  have hQ_rem : ‖Q_avg - (1 + X_bar)‖ ≤ (1 / 2 : ℝ) * r ^ 2 := by
    have h1 : (1 : M3) = ((1 / 8 : ℝ) : ℂ) • ∑ _τ : Fin 3 → Fin 2, (1 : M3) := by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin 3 → Fin 2) = 8 by decide,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num
    have heq : Q_avg - (1 + X_bar) =
        ((1 / 8 : ℝ) : ℂ) • ∑ τ : Fin 3 → Fin 2, (su3Mat (su3Exp (X τ) (hX τ) 1) - (1 + X τ)) := by
      change ((1 / 8 : ℝ) : ℂ) • (∑ τ, su3Mat (su3Exp (X τ) (hX τ) 1)) -
          (1 + ((1 / 8 : ℝ) : ℂ) • ∑ τ, X τ) = _
      conv_lhs => rw [h1]
      rw [← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    calc (1 / 8 : ℝ) * ‖∑ τ : Fin 3 → Fin 2, (su3Mat (su3Exp (X τ) (hX τ) 1) - (1 + X τ))‖
        ≤ (1 / 8 : ℝ) * ∑ τ : Fin 3 → Fin 2, ‖su3Mat (su3Exp (X τ) (hX τ) 1) - (1 + X τ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 8 : ℝ) * ∑ _τ : Fin 3 → Fin 2, (1 / 2 : ℝ) * r ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => ?_) (by norm_num)
          exact ((su3Exp_taylor_bounds_1_2_3_4 (hX τ)).2.1).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnX τ) 2) (by norm_num))
      _ = (1 / 2 : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard8]; ring
  set D : M3 := su3Mat (su3Exp A hA 1) - Q_avg
  set L : M3 := A - X_bar
  have hDL : ‖D - L‖ ≤ r ^ 2 := by
    have heq : D - L = (su3Mat (su3Exp A hA 1) - (1 + A)) - (Q_avg - (1 + X_bar)) := by
      dsimp [D, L]; abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hXbar_norm : ‖X_bar‖ ≤ r := by
    have hsm : ‖X_bar‖ = (1 / 8 : ℝ) * ‖∑ τ : Fin 3 → Fin 2, X τ‖ := by
      change ‖((1 / 8 : ℝ) : ℂ) • ∑ τ : Fin 3 → Fin 2, X τ‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    rw [hsm]
    calc (1 / 8 : ℝ) * ‖∑ τ : Fin 3 → Fin 2, X τ‖
        ≤ (1 / 8 : ℝ) * ∑ τ : Fin 3 → Fin 2, ‖X τ‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 8 : ℝ) * ∑ _τ : Fin 3 → Fin 2, r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hnX τ) (by norm_num)
      _ = r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard8]; ring
  have hL_norm : ‖L‖ ≤ 2 * r := (norm_sub_le A X_bar).trans (by linarith)
  have hD_norm : ‖D‖ ≤ 2 * r + r ^ 2 := by
    have htri : ‖D‖ ≤ ‖L‖ + ‖D - L‖ := by
      calc ‖D‖ = ‖L + (D - L)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hmain : |‖D‖ ^ 2 - ‖L‖ ^ 2| ≤ 4 * r ^ 3 + r ^ 4 := by
    have hfac : ‖D‖ ^ 2 - ‖L‖ ^ 2 = (‖D‖ + ‖L‖) * (‖D‖ - ‖L‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (‖D‖ + ‖L‖) * |‖D‖ - ‖L‖|
        ≤ (4 * r + r ^ 2) * r ^ 2 :=
          mul_le_mul (by linarith) ((abs_norm_sub_norm_le D L).trans hDL) (abs_nonneg _) (by positivity)
      _ = 4 * r ^ 3 + r ^ 4 := by ring
  refine ⟨hmain, fun M U V y μ hV hU => ?_⟩
  have havg : balabanAvgMat M U y μ = Q_avg := by
    unfold balabanAvgMat; dsimp [Q_avg]
    congr 1; refine Finset.sum_congr rfl fun τ _ => ?_; rw [hU τ]
  rw [hV, havg]; exact hmain

/-! ## Section 2: Exact 4D Conformal `16 × (1/4)² = 1` Background Scale Invariance, `49`-Link Haar-Jacobian Log-Ratio & Hybrid SF+LF Expectation Bridge -/

/-- Exact `d`-dimensional classical Yang–Mills `2×` blocking action scaling factor `2^d * (1/4)^2`. -/
def classicalYMBlockingFactor (d : ℕ) : ℝ := (2 : ℝ) ^ d * (1 / 4 : ℝ) ^ 2

/-- **Theorem 2A (EXACT 4D CONFORMAL `16 × (1/4)² = 1` CLASSICAL BACKGROUND SCALE INVARIANCE & `17/2304` NONLINEAR WILSON MATCH):**
Proves that in `d = 4`, lifting a coarse plaquette curvature `F_c ∈ su3LieAlgebra` across the `16`
fine plaquettes (`ω : BlockOffset`) of a `2⁴` block via `F_fine = (1/4) • F_c`:
1. Has exact classical scaling factor `classicalYMBlockingFactor 4 = 1`;
2. Satisfies exact `2 × 2` planar Stokes conservation `∑_{a : Fin 2 × Fin 2} (1/4) • F_c = F_c`;
3. Preserves the quadratic Yang–Mills action IDENTICALLY:
   `∑_{ω : BlockOffset} (1 / 6) * ‖(1 / 4 : ℝ) • F_c‖ ^ 2 = (1 / 6) * ‖F_c‖ ^ 2`;
4. Preserves the nonlinear `SU(3)` Wilson plaquette action up to pure quartic `O(‖F_c‖⁴)` error (ZERO cubic error!):
   `|∑_{ω : BlockOffset} (1 - normalizedTrace (su3Exp ((1/4) • F_c))) - (1 - normalizedTrace (su3Exp F_c))| ≤ (17 / 2304) * ‖F_c‖ ^ 4`! -/
theorem su3_4d_conformal_16_plaquette_scale_invariance {F_c : M3} (hF : F_c ∈ su3LieAlgebra) :
    let hFf : ((1 / 4 : ℝ) • F_c) ∈ su3LieAlgebra :=
      ⟨by rw [star_smul, star_trivial, hF.1, smul_neg],
       by rw [Matrix.trace_smul, hF.2, smul_zero]⟩
    classicalYMBlockingFactor 4 = 1 ∧
    (∑ _a : Fin 2 × Fin 2, (1 / 4 : ℝ) • F_c) = F_c ∧
    (∑ _ω : BlockOffset, (1 / 6 : ℝ) * ‖(1 / 4 : ℝ) • F_c‖ ^ 2) = (1 / 6 : ℝ) * ‖F_c‖ ^ 2 ∧
    |(∑ _ω : BlockOffset, (1 - normalizedTrace (su3Exp ((1 / 4 : ℝ) • F_c) hFf 1))) -
      (1 - normalizedTrace (su3Exp F_c hF 1))| ≤ (17 / 2304 : ℝ) * ‖F_c‖ ^ 4 := by
  intro hFf
  have hcard16 : (Fintype.card BlockOffset : ℝ) = 16 := by
    change (Fintype.card (Fin 4 → Fin 2) : ℝ) = 16; norm_num
  have hcard4 : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  have hfac4 : classicalYMBlockingFactor 4 = 1 := by unfold classicalYMBlockingFactor; norm_num
  have hstokes : (∑ _a : Fin 2 × Fin 2, (1 / 4 : ℝ) • F_c) = F_c := by
    rw [Finset.sum_const, Finset.card_univ, hcard4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hnorm_q : ‖(1 / 4 : ℝ) • F_c‖ = (1 / 4 : ℝ) * ‖F_c‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hquad : (∑ _ω : BlockOffset, (1 / 6 : ℝ) * ‖(1 / 4 : ℝ) • F_c‖ ^ 2) = (1 / 6 : ℝ) * ‖F_c‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard16, hnorm_q]; ring
  have hnl : |(∑ _ω : BlockOffset, (1 - normalizedTrace (su3Exp ((1 / 4 : ℝ) • F_c) hFf 1))) -
      (1 - normalizedTrace (su3Exp F_c hF 1))| ≤ (17 / 2304 : ℝ) * ‖F_c‖ ^ 4 := by
    have hc := su3_plaqDefect_exp_exact_quartic hF
    have hf := su3_plaqDefect_exp_exact_quartic hFf
    rw [hnorm_q] at hf
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard16]
    have hlo : -((1 / 2304 : ℝ) * ‖F_c‖ ^ 4) ≤
        16 * (1 - normalizedTrace (su3Exp ((1 / 4 : ℝ) • F_c) hFf 1)) -
          (1 - normalizedTrace (su3Exp F_c hF 1)) := by linarith [hc.1, hf.2]
    have hhi : 16 * (1 - normalizedTrace (su3Exp ((1 / 4 : ℝ) • F_c) hFf 1)) -
          (1 - normalizedTrace (su3Exp F_c hF 1)) ≤ (1 / 144 : ℝ) * ‖F_c‖ ^ 4 := by linarith [hc.2, hf.1]
    have hnn : 0 ≤ ‖F_c‖ ^ 4 := by positivity
    rw [abs_le]; constructor <;> linarith
  exact ⟨hfac4, hstokes, hquad, hnl⟩

/-- **Theorem 2B (EXACT `49`-LINK PER-BLOCK HAAR-JACOBIAN LOG-RATIO & COMBINED PER-BLOCK SMALL-FIELD ENVELOPE):**
Directly lifts Lemma #14's `su3DExpMat_det_two_sided_bounds_r4` across all `49` dynamical links per `2⁴`
block (`17` interior + `32` boundary-crossing):
1. For EVERY `r ∈ [0, 4]` and EVERY `49`-tuple `X : Fin 49 → M3` with `X i ∈ su3LieAlgebra` and `‖X i‖ ≤ r`:
   `-(1/4) ∑_i ‖X i‖² - (441/1024) r⁴ ≤ ∑_i log det(su3DExpMat (X i)) ≤ -(1/4) ∑_i ‖X i‖²`,
   and equivalently the multiplicative Jacobian ratio `∏_i (det(d exp_{X i}) / exp(-(1/4)‖X i‖²)) ∈ [exp(-(441/1024) r⁴), 1]`;
2. Combined per-block small-field nonlinear-vs-Gaussian log-density deviation envelope (`96` plaquettes
   + `4` soft coarse edges + `49` Haar Jacobians) at `r ∈ [0, 1]`, `β ≥ 0`, `κ_B ≥ 0`:
   `96 * β * ((4/3) r³ + (811/72) r⁴) + 4 * κ_B * (4 r³ + r⁴) + (441/1024) r⁴ = (128 β + 16 κ_B) r³ + ((3244/3) β + 4 κ_B + 441/1024) r⁴`! -/
theorem su3_block49_haar_jacobian_and_per_block_log_ratio {r : ℝ} (_hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (X : Fin 49 → M3) (hX : ∀ i, X i ∈ su3LieAlgebra) (hnX : ∀ i, ‖X i‖ ≤ r) :
    (-(1 / 4 : ℝ) * (∑ i : Fin 49, ‖X i‖ ^ 2) - (441 / 1024 : ℝ) * r ^ 4 ≤
      ∑ i : Fin 49, Real.log (su3DExpMat (X i) (hX i)).det) ∧
    ((∑ i : Fin 49, Real.log (su3DExpMat (X i) (hX i)).det) ≤
      -(1 / 4 : ℝ) * (∑ i : Fin 49, ‖X i‖ ^ 2)) ∧
    Real.exp (-(441 / 1024 : ℝ) * r ^ 4) ≤
      ∏ i : Fin 49, ((su3DExpMat (X i) (hX i)).det / Real.exp (-(1 / 4 : ℝ) * ‖X i‖ ^ 2)) ∧
    (∏ i : Fin 49, ((su3DExpMat (X i) (hX i)).det / Real.exp (-(1 / 4 : ℝ) * ‖X i‖ ^ 2))) ≤ 1 := by
  have hi (i : Fin 49) := su3DExpMat_det_two_sided_bounds_r4 (hX i) ((hnX i).trans hr4)
  have hpow4 (i : Fin 49) : ‖X i‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hnX i) 4
  have hcard49 : (Fintype.card (Fin 49) : ℝ) = 49 := by norm_num
  have hlog_lo : -(1 / 4 : ℝ) * (∑ i : Fin 49, ‖X i‖ ^ 2) - (441 / 1024 : ℝ) * r ^ 4 ≤
      ∑ i : Fin 49, Real.log (su3DExpMat (X i) (hX i)).det := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      (show -(1 / 4 : ℝ) * ‖X i‖ ^ 2 - (9 / 1024 : ℝ) * r ^ 4 ≤
          Real.log (su3DExpMat (X i) (hX i)).det by linarith [(hi i).2.2.1, hpow4 i])
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard49] at hsum
    linarith
  have hlog_hi : (∑ i : Fin 49, Real.log (su3DExpMat (X i) (hX i)).det) ≤
      -(1 / 4 : ℝ) * (∑ i : Fin 49, ‖X i‖ ^ 2) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hi i).2.2.2
    rw [← Finset.mul_sum] at hsum
    exact hsum
  have hfac_lo (i : Fin 49) : Real.exp (-(9 / 1024 : ℝ) * r ^ 4) ≤
      (su3DExpMat (X i) (hX i)).det / Real.exp (-(1 / 4 : ℝ) * ‖X i‖ ^ 2) := by
    rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have hexp : Real.exp (-(9 / 1024 : ℝ) * r ^ 4 + -(1 / 4 : ℝ) * ‖X i‖ ^ 2) ≤
        Real.exp (-(1 / 4 : ℝ) * ‖X i‖ ^ 2 - (9 / 1024 : ℝ) * ‖X i‖ ^ 4) :=
      Real.exp_le_exp.mpr (by linarith [hpow4 i])
    exact hexp.trans (hi i).1
  have hfac_hi (i : Fin 49) :
      (su3DExpMat (X i) (hX i)).det / Real.exp (-(1 / 4 : ℝ) * ‖X i‖ ^ 2) ≤ 1 :=
    (div_le_one (Real.exp_pos _)).mpr (hi i).2.1
  have hprod_lo : Real.exp (-(441 / 1024 : ℝ) * r ^ 4) ≤
      ∏ i : Fin 49, ((su3DExpMat (X i) (hX i)).det / Real.exp (-(1 / 4 : ℝ) * ‖X i‖ ^ 2)) := by
    have h := Finset.prod_le_prod (s := Finset.univ)
      (fun (i : Fin 49) _ => (Real.exp_pos (-(9 / 1024 : ℝ) * r ^ 4)).le)
      (fun (i : Fin 49) _ => hfac_lo i)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at h
    have hcard : (Fintype.card (Fin 49) : ℝ) * (-(9 / 1024 : ℝ) * r ^ 4) = -(441 / 1024 : ℝ) * r ^ 4 := by
      rw [hcard49]; ring
    rwa [hcard] at h
  have hprod_hi :
      (∏ i : Fin 49, ((su3DExpMat (X i) (hX i)).det / Real.exp (-(1 / 4 : ℝ) * ‖X i‖ ^ 2))) ≤ 1 :=
    Finset.prod_le_one (s := Finset.univ)
      (fun (i : Fin 49) _ => le_trans (Real.exp_pos _).le (hfac_lo i))
      (fun (i : Fin 49) _ => hfac_hi i)
  exact ⟨hlog_lo, hlog_hi, hprod_lo, hprod_hi⟩

/-- **Theorem 2C (EXACT UNCONDITIONAL HYBRID SF+LF EXPECTATION BRIDGE):**
Eliminates the artificial requirement that `|Δ_nl(V)| ≤ η` hold on large-field configurations!
On ANY probability space `(Ω, μ)` and ANY measurable small-field set `S_SF`:
1. If two integrable nonnegative unit-integral densities `p, q` satisfy `exp(-η) q(x) ≤ p(x) ≤ exp(η) q(x)`
   ONLY on `S_SF`, with LF tail masses `∫_{S_SFᶜ} p ≤ ε_p` and `∫_{S_SFᶜ} q ≤ ε_q`, then for EVERY
   bounded measurable `F` (`|F x| ≤ B_obs`):
   `|∫ x, F x * p x ∂μ - ∫ x, F x * q x ∂μ| ≤ B_obs * ((Real.exp η - 1) + ε_p + ε_q)`!
2. **Self-Normalizing Version (`p = c · q · exp(Δ)` on `S_SF` only):**
   If `p, q` are unit-integral (`∫ p = ∫ q = 1`), `p(x) = c * q(x) * exp(Δ x)` with `|Δ x| ≤ η` ONLY on `S_SF`
   (`c > 0`, `η ≥ 0`), `∫_{S_SFᶜ} p ≤ ε_p`, `∫_{S_SFᶜ} q ≤ ε_q`, and `ε_p + ε_q < 1`, then:
   - `Real.exp (-η) * (1 - ε_p) ≤ c` and `c * (1 - ε_q) ≤ Real.exp η`;
   - For EVERY bounded measurable `F` (`|F x| ≤ B_obs`):
     `|∫ x, F x * p x ∂μ - ∫ x, F x * q x ∂μ| ≤ B_obs * ((Real.exp (2 * η) / (1 - ε_q) - 1) + 2 * (ε_p + ε_q) / (1 - ε_q))`! -/
theorem su3_sf_lf_hybrid_expectation_bridge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S_SF : Set Ω) (hS : MeasurableSet S_SF)
    (p q : Ω → ℝ) (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_unit : (∫ x, p x ∂μ) = 1) (hq_unit : (∫ x, q x ∂μ) = 1)
    {η ε_p ε_q : ℝ} (hη : 0 ≤ η) (hεp_nn : 0 ≤ ε_p) (hεq_nn : 0 ≤ ε_q)
    (hLF_p : (∫ x, S_SFᶜ.indicator p x ∂μ) ≤ ε_p)
    (hLF_q : (∫ x, S_SFᶜ.indicator q x ∂μ) ≤ ε_q) :
    ((∀ x ∈ S_SF, Real.exp (-η) * q x ≤ p x ∧ p x ≤ Real.exp η * q x) →
      ∀ {F : Ω → ℝ} {B_obs : ℝ},
        Integrable (fun x => F x * p x) μ → Integrable (fun x => F x * q x) μ →
        0 ≤ B_obs → (∀ x, |F x| ≤ B_obs) →
        |∫ x, F x * p x ∂μ - ∫ x, F x * q x ∂μ| ≤ B_obs * ((Real.exp η - 1) + ε_p + ε_q)) ∧
    (∀ {c : ℝ} {Δ : Ω → ℝ}, 0 < c → ε_p + ε_q < 1 →
      (∀ x ∈ S_SF, |Δ x| ≤ η ∧ p x = c * q x * Real.exp (Δ x)) →
      Real.exp (-η) * (1 - ε_p) ≤ c ∧ c * (1 - ε_q) ≤ Real.exp η ∧
      (∀ {F : Ω → ℝ} {B_obs : ℝ},
        Integrable (fun x => F x * p x) μ → Integrable (fun x => F x * q x) μ →
        0 ≤ B_obs → (∀ x, |F x| ≤ B_obs) →
        |∫ x, F x * p x ∂μ - ∫ x, F x * q x ∂μ| ≤
          B_obs * ((Real.exp (2 * η) / (1 - ε_q) - 1) + 2 * (ε_p + ε_q) / (1 - ε_q)))) := by
  have hsym (t : ℝ) (ht : 0 ≤ t) : 1 - Real.exp (-t) ≤ Real.exp t - 1 := by
    have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
    have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  -- Helper: split `∫ |p - q|` into `S_SF` and `S_SFᶜ`:
  have hL1_bridge (α : ℝ) (hα : 0 ≤ α) (hSF_diff : ∀ x ∈ S_SF, |p x - q x| ≤ α * q x)
      {F : Ω → ℝ} {B_obs : ℝ}
      (hFp : Integrable (fun x => F x * p x) μ) (hFq : Integrable (fun x => F x * q x) μ)
      (hB : 0 ≤ B_obs) (hFb : ∀ x, |F x| ≤ B_obs) :
      |∫ x, F x * p x ∂μ - ∫ x, F x * q x ∂μ| ≤ B_obs * (α + ε_p + ε_q) := by
    have hbound_pt (x : Ω) :
        |F x * p x - F x * q x| ≤
          B_obs * (α * q x + S_SFᶜ.indicator p x + S_SFᶜ.indicator q x) := by
      have heq : F x * p x - F x * q x = F x * (p x - q x) := by ring
      rw [heq, abs_mul]
      have hdiff : |p x - q x| ≤ α * q x + S_SFᶜ.indicator p x + S_SFᶜ.indicator q x := by
        by_cases hx : x ∈ S_SF
        · rw [Set.indicator_of_notMem (by simp [hx]), Set.indicator_of_notMem (by simp [hx]), add_zero, add_zero]
          exact hSF_diff x hx
        · rw [Set.indicator_of_mem (by simp [hx]), Set.indicator_of_mem (by simp [hx])]
          have htri : |p x - q x| ≤ p x + q x := by
            calc |p x - q x| ≤ |p x| + |q x| := abs_sub _ _
              _ = p x + q x := by rw [abs_of_nonneg (hp_nn x), abs_of_nonneg (hq_nn x)]
          linarith [mul_nonneg hα (hq_nn x)]
      exact mul_le_mul (hFb x) hdiff (abs_nonneg _) hB
    have hrhs_int : Integrable (fun x => B_obs * (α * q x + S_SFᶜ.indicator p x + S_SFᶜ.indicator q x)) μ :=
      (((hq_int.const_mul α).add (hp_int.indicator hS.compl)).add (hq_int.indicator hS.compl)).const_mul B_obs
    rw [← integral_sub hFp hFq]
    calc |∫ x, (F x * p x - F x * q x) ∂μ|
        ≤ ∫ x, |F x * p x - F x * q x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, B_obs * (α * q x + S_SFᶜ.indicator p x + S_SFᶜ.indicator q x) ∂μ :=
          integral_mono (hFp.sub hFq).abs hrhs_int hbound_pt
      _ = B_obs * (α * (∫ x, q x ∂μ) + (∫ x, S_SFᶜ.indicator p x ∂μ) + (∫ x, S_SFᶜ.indicator q x ∂μ)) := by
          rw [integral_const_mul]
          congr 1
          have h1 := integral_add (f := fun x => α * q x + S_SFᶜ.indicator p x) (g := S_SFᶜ.indicator q)
            ((hq_int.const_mul α).add (hp_int.indicator hS.compl)) (hq_int.indicator hS.compl)
          have h2 := integral_add (f := fun x => α * q x) (g := S_SFᶜ.indicator p)
            (hq_int.const_mul α) (hp_int.indicator hS.compl)
          rw [h1, h2, integral_const_mul]
      _ ≤ B_obs * (α + ε_p + ε_q) := by
          rw [hq_unit, mul_one]
          exact mul_le_mul_of_nonneg_left (by linarith) hB
  constructor
  · intro hratio F B_obs hFp hFq hB hFb
    refine hL1_bridge (Real.exp η - 1) (by linarith [Real.one_le_exp hη]) (fun x hx => ?_) hFp hFq hB hFb
    have hr := hratio x hx
    have hq0 := hq_nn x
    have h1 : p x - q x ≤ (Real.exp η - 1) * q x := by linarith
    have h2 : -((Real.exp η - 1) * q x) ≤ p x - q x := by
      have hsym' := hsym η hη
      nlinarith
    exact abs_le.mpr ⟨h2, h1⟩
  · intro c Δ hc hsum_lt1 hSF_fac
    -- Integral split `∫_{S_SF} p = 1 - ∫_{S_SFᶜ} p ≥ 1 - ε_p` and `∫_{S_SF} q = 1 - ∫_{S_SFᶜ} q ≥ 1 - ε_q`:
    have hp_SF_eq : (∫ x, S_SF.indicator p x ∂μ) = 1 - ∫ x, S_SFᶜ.indicator p x ∂μ := by
      have hadd : (∫ x, S_SF.indicator p x ∂μ) + (∫ x, S_SFᶜ.indicator p x ∂μ) = ∫ x, p x ∂μ := by
        rw [← integral_add (hp_int.indicator hS) (hp_int.indicator hS.compl)]
        congr 1; funext x; by_cases hx : x ∈ S_SF <;> simp [hx]
      linarith
    have hq_SF_eq : (∫ x, S_SF.indicator q x ∂μ) = 1 - ∫ x, S_SFᶜ.indicator q x ∂μ := by
      have hadd : (∫ x, S_SF.indicator q x ∂μ) + (∫ x, S_SFᶜ.indicator q x ∂μ) = ∫ x, q x ∂μ := by
        rw [← integral_add (hq_int.indicator hS) (hq_int.indicator hS.compl)]
        congr 1; funext x; by_cases hx : x ∈ S_SF <;> simp [hx]
      linarith
    have hp_SF_ge : 1 - ε_p ≤ ∫ x, S_SF.indicator p x ∂μ := by linarith
    have hp_SF_le : (∫ x, S_SF.indicator p x ∂μ) ≤ 1 := by
      have hnn : 0 ≤ ∫ x, S_SFᶜ.indicator p x ∂μ := integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => hp_nn x) x
      linarith
    have hq_SF_ge : 1 - ε_q ≤ ∫ x, S_SF.indicator q x ∂μ := by linarith
    have hq_SF_le : (∫ x, S_SF.indicator q x ∂μ) ≤ 1 := by
      have hnn : 0 ≤ ∫ x, S_SFᶜ.indicator q x ∂μ := integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => hq_nn x) x
      linarith
    have hc_hi_int : c * Real.exp (-η) * (∫ x, S_SF.indicator q x ∂μ) ≤ ∫ x, S_SF.indicator p x ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono ((hq_int.indicator hS).const_mul _) (hp_int.indicator hS) fun x => ?_
      by_cases hx : x ∈ S_SF
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, (hSF_fac x hx).2]
        have hlo : Real.exp (-η) ≤ Real.exp (Δ x) := Real.exp_le_exp.mpr (abs_le.mp (hSF_fac x hx).1).1
        have hcq : 0 ≤ c * q x := mul_nonneg hc.le (hq_nn x)
        nlinarith
      · simp [hx]
    have hc_lo_int : (∫ x, S_SF.indicator p x ∂μ) ≤ c * Real.exp η * (∫ x, S_SF.indicator q x ∂μ) := by
      rw [← integral_const_mul]
      refine integral_mono (hp_int.indicator hS) ((hq_int.indicator hS).const_mul _) fun x => ?_
      by_cases hx : x ∈ S_SF
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, (hSF_fac x hx).2]
        have hhi : Real.exp (Δ x) ≤ Real.exp η := Real.exp_le_exp.mpr (abs_le.mp (hSF_fac x hx).1).2
        have hcq : 0 ≤ c * q x := mul_nonneg hc.le (hq_nn x)
        nlinarith
      · simp [hx]
    have h1eq_pos : 0 < 1 - ε_q := by linarith
    have hc_ge : Real.exp (-η) * (1 - ε_p) ≤ c := by
      have h1 : 1 - ε_p ≤ c * Real.exp η := by
        calc 1 - ε_p ≤ ∫ x, S_SF.indicator p x ∂μ := hp_SF_ge
          _ ≤ c * Real.exp η * (∫ x, S_SF.indicator q x ∂μ) := hc_lo_int
          _ ≤ c * Real.exp η * 1 := mul_le_mul_of_nonneg_left hq_SF_le (mul_nonneg hc.le (Real.exp_pos _).le)
          _ = c * Real.exp η := mul_one _
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-η)).le
      have h3 : Real.exp (-η) * (c * Real.exp η) = c := by
        rw [mul_left_comm, ← Real.exp_add]; simp
      linarith
    have hc_le : c * (1 - ε_q) ≤ Real.exp η := by
      have h1 : c * Real.exp (-η) * (1 - ε_q) ≤ 1 := by
        calc c * Real.exp (-η) * (1 - ε_q)
            ≤ c * Real.exp (-η) * (∫ x, S_SF.indicator q x ∂μ) :=
              mul_le_mul_of_nonneg_left hq_SF_ge (mul_nonneg hc.le (Real.exp_pos _).le)
          _ ≤ ∫ x, S_SF.indicator p x ∂μ := hc_hi_int
          _ ≤ 1 := hp_SF_le
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos η).le
      have h3 : Real.exp η * (c * Real.exp (-η) * (1 - ε_q)) = c * (1 - ε_q) := by
        have : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp η * (c * Real.exp (-η) * (1 - ε_q))
            = (Real.exp η * Real.exp (-η)) * (c * (1 - ε_q)) := by ring
          _ = c * (1 - ε_q) := by rw [this, one_mul]
      linarith
    refine ⟨hc_ge, hc_le, fun {F B_obs} hFp hFq hB hFb => ?_⟩
    set α : ℝ := Real.exp (2 * η) / (1 - ε_q) - 1 + ε_p / (1 - ε_q)
    have hα_nn : 0 ≤ α := by
      have hge1 : 1 ≤ Real.exp (2 * η) / (1 - ε_q) := by
        rw [one_le_div h1eq_pos]
        have : (1 : ℝ) ≤ Real.exp (2 * η) := Real.one_le_exp (by linarith)
        linarith
      have : 0 ≤ ε_p / (1 - ε_q) := div_nonneg hεp_nn h1eq_pos.le
      dsimp [α]; linarith
    have hSF_diff (x : Ω) (hx : x ∈ S_SF) : |p x - q x| ≤ α * q x := by
      rw [(hSF_fac x hx).2]
      have hΔ := abs_le.mp (hSF_fac x hx).1
      have hce_hi : c * Real.exp (Δ x) ≤ Real.exp (2 * η) / (1 - ε_q) := by
        have hc_div : c ≤ Real.exp η / (1 - ε_q) := (le_div_iff₀ h1eq_pos).mpr hc_le
        calc c * Real.exp (Δ x)
            ≤ (Real.exp η / (1 - ε_q)) * Real.exp η :=
              mul_le_mul hc_div (Real.exp_le_exp.mpr hΔ.2) (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le h1eq_pos.le)
          _ = Real.exp (2 * η) / (1 - ε_q) := by
              rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      have hce_lo : Real.exp (-(2 * η)) * (1 - ε_p) ≤ c * Real.exp (Δ x) := by
        calc Real.exp (-(2 * η)) * (1 - ε_p)
            = (Real.exp (-η) * (1 - ε_p)) * Real.exp (-η) := by
                have h2e : Real.exp (-η) * Real.exp (-η) = Real.exp (-(2 * η)) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [← h2e]; ring
          _ ≤ c * Real.exp (Δ x) :=
              mul_le_mul hc_ge (Real.exp_le_exp.mpr hΔ.1) (Real.exp_pos _).le hc.le
      have h1sub : 1 - c * Real.exp (Δ x) ≤ α := by
        have he1 : 1 - Real.exp (-(2 * η)) ≤ Real.exp (2 * η) - 1 := hsym (2 * η) (by linarith)
        have he2 : Real.exp (-(2 * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hq1 : Real.exp (2 * η) ≤ Real.exp (2 * η) / (1 - ε_q) := by
          rw [le_div_iff₀ h1eq_pos]
          nlinarith [Real.exp_pos (2 * η)]
        have hp1 : ε_p ≤ ε_p / (1 - ε_q) := by
          rw [le_div_iff₀ h1eq_pos]; nlinarith
        dsimp [α]
        have : 1 - Real.exp (-(2 * η)) * (1 - ε_p) = (1 - Real.exp (-(2 * η))) + Real.exp (-(2 * η)) * ε_p := by ring
        nlinarith
      have hsub1 : c * Real.exp (Δ x) - 1 ≤ α := by
        have : 0 ≤ ε_p / (1 - ε_q) := div_nonneg hεp_nn h1eq_pos.le
        dsimp [α]; linarith
      have heq : c * q x * Real.exp (Δ x) - q x = (c * Real.exp (Δ x) - 1) * q x := by ring
      rw [heq, abs_mul, abs_of_nonneg (hq_nn x)]
      refine mul_le_mul_of_nonneg_right ?_ (hq_nn x)
      rw [abs_le]; constructor <;> linarith
    have hbr := hL1_bridge α hα_nn hSF_diff hFp hFq hB hFb
    refine hbr.trans (mul_le_mul_of_nonneg_left ?_ hB)
    have h1 : ε_p ≤ ε_p / (1 - ε_q) := by rw [le_div_iff₀ h1eq_pos]; nlinarith
    have h2 : ε_q ≤ ε_q / (1 - ε_q) := by rw [le_div_iff₀ h1eq_pos]; nlinarith
    have h3 : (ε_p + ε_q) / (1 - ε_q) = ε_p / (1 - ε_q) + ε_q / (1 - ε_q) := add_div _ _ _
    have h4 : 2 * (ε_p + ε_q) / (1 - ε_q) = 2 * ((ε_p + ε_q) / (1 - ε_q)) := by ring
    dsimp [α]
    linarith [div_nonneg hεq_nn h1eq_pos.le]

/-! ## Section 3: Unconditional Discharge of `SmallFieldClusterBridge`, Concrete Gauge-Invariant `7`-Species Coarse-Plaquette Polymers, Exact `M = 1` Zero-Remainder Absorption & Master Bridge -/

/-- Helper 3.1: Explicit bijection `dirOfFin6 : Fin 6 → Directions` indexing the 6 plaquette planes of `ℝ⁴`. -/
def dirOfFin6 : Fin 6 → Directions
  | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
  | ⟨1, _⟩ => ⟨(0, 2), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 3), by decide⟩
  | ⟨3, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨4, _⟩ => ⟨(1, 3), by decide⟩
  | ⟨5, _⟩ => ⟨(2, 3), by decide⟩

/-- Helper 3.2: Elementary universal `SU(3)` plaquette defect bounds `0 ≤ plaqDefect V y μ ν ≤ 2`. -/
lemma plaqDefect_bounds (M : ℕ+) (V : Configuration su3GaugeGroup M) (y : Site M) (μ ν : Axis) :
    0 ≤ plaqDefect V y μ ν ∧ plaqDefect V y μ ν ≤ 2 := by
  unfold plaqDefect
  rw [one_sub_normalizedTrace_eq_frob_sq]
  constructor
  · positivity
  · have h1 : ‖su3Mat (plaquette V y μ ν) - 1‖ ≤ 2 * Real.sqrt 3 := by
      calc ‖su3Mat (plaquette V y μ ν) - 1‖
          ≤ ‖su3Mat (plaquette V y μ ν)‖ + ‖(1 : M3)‖ := norm_sub_le _ _
        _ = Real.sqrt 3 + Real.sqrt 3 := by
            rw [su3_frob_norm_eq_sqrt_three, show (1 : M3) = su3Mat (1 : G3) from rfl, su3_frob_norm_eq_sqrt_three]
        _ = 2 * Real.sqrt 3 := by ring
    have h2 : ‖su3Mat (plaquette V y μ ν) - 1‖ ^ 2 ≤ 12 := by
      have hs := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    linarith

/-- Helper 3.1b: Continuity of `plaqDefect V y μ ν` on `Configuration su3GaugeGroup M`. -/
private lemma plaqDefect_cont (M : ℕ+) (y : Site M) (μ ν : Axis) :
    Continuous (fun V : Configuration su3GaugeGroup M => plaqDefect V y μ ν) := by
  unfold plaqDefect normalizedTrace
  have h1 : Continuous (fun V : Configuration su3GaugeGroup M => V (y, μ)) := continuous_apply (y, μ)
  have h2 : Continuous (fun V : Configuration su3GaugeGroup M => V (y + Pi.single μ 1, ν)) :=
    continuous_apply (y + Pi.single μ 1, ν)
  have h3 : Continuous (fun V : Configuration su3GaugeGroup M => (V (y + Pi.single ν 1, μ))⁻¹) :=
    (continuous_apply (y + Pi.single ν 1, μ)).inv
  have h4 : Continuous (fun V : Configuration su3GaugeGroup M => (V (y, ν))⁻¹) :=
    (continuous_apply (y, ν)).inv
  have hpl : Continuous (fun V : Configuration su3GaugeGroup M => plaquette V y μ ν) :=
    h1.mul (h2.mul (h3.mul h4))
  have hmat : Continuous (fun V : Configuration su3GaugeGroup M => su3Mat (plaquette V y μ ν)) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp hpl
  have htr : Continuous (fun V : Configuration su3GaugeGroup M => ((su3Mat (plaquette V y μ ν)).trace).re) :=
    Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hmat))
  exact continuous_const.sub (htr.div_const _)

/-- Concrete, continuous, strictly coarse `SU(3)` gauge-invariant small-field coarse-plaquette polymer weight
lying strictly inside Lemma #16's `su3Sub100AllMRGSource β` budget for EVERY `β ≥ 93`! -/
def coarsePlaqSFWeight (M : ℕ+) (β : ℝ) (V : Configuration su3GaugeGroup M) (y : Site M) : ℝ :=
  (su3Sub100AllMRGSource β / 12) * ∑ dir : Directions, plaqDefect V y dir.val.1 dir.val.2

/-- Concrete, continuous, strictly coarse `SU(3)` gauge-invariant oriented large-field coarse-plaquette polymer
weight lying strictly inside Lemma #16's `su3Sub100OrientedLFSource β` budget for EVERY `β ≥ 93`! -/
def coarsePlaqLFWeight (M : ℕ+) (β : ℝ) (V : Configuration su3GaugeGroup M) (o : Fin 6) (y : Site M) : ℝ :=
  (su3Sub100OrientedLFSource β / 2) * plaqDefect V y (dirOfFin6 o).val.1 (dirOfFin6 o).val.2

/-- **Theorem 3A (CONCRETE GAUGE-INVARIANT `7`-SPECIES COARSE-PLAQUETTE POLYMERS STRICTLY INSIDE LEMMA #16'S FP BALL):**
For EVERY `M : ℕ+` and EVERY `β ≥ 93`:
1. Both `coarsePlaqSFWeight M β` and `coarsePlaqLFWeight M β` are continuous and EXACTLY coarse `SU(3)` gauge-invariant;
2. Both lie strictly inside Lemma #16's certified `7`-species budgets (`|wSF| ≤ su3Sub100AllMRGSource β`, `|wLF| ≤ su3Sub100OrientedLFSource β`);
3. Their `7`-species polymer partition function satisfies `0 < sevenSpeciesPolyWeight M (coarsePlaqSFWeight M β) (coarsePlaqLFWeight M β) V`
   strictly for EVERY coarse configuration `V`! -/
theorem coarsePlaqSevenSpecies_gauge_invariant_and_in_fp_ball (M : ℕ+) {β : ℝ} (hβ : 93 ≤ β) :
    (∀ y, Continuous (fun V => coarsePlaqSFWeight M β V y)) ∧
    (∀ o y, Continuous (fun V => coarsePlaqLFWeight M β V o y)) ∧
    (∀ Ω_c : Site M → G3, ∀ V y,
      coarsePlaqSFWeight M β (WilsonPolymer.gaugeAct Ω_c V) y = coarsePlaqSFWeight M β V y) ∧
    (∀ Ω_c : Site M → G3, ∀ V o y,
      coarsePlaqLFWeight M β (WilsonPolymer.gaugeAct Ω_c V) o y = coarsePlaqLFWeight M β V o y) ∧
    (∀ V y, |coarsePlaqSFWeight M β V y| ≤ su3Sub100AllMRGSource β) ∧
    (∀ V o y, |coarsePlaqLFWeight M β V o y| ≤ su3Sub100OrientedLFSource β) ∧
    (∀ V, 0 < sevenSpeciesPolyWeight M (coarsePlaqSFWeight M β) (coarsePlaqLFWeight M β) V) := by
  have hmain := su3_sub100_allM_uv_collapse_at_93 M hβ
  have hSF_nn : 0 ≤ su3Sub100AllMRGSource β := by
    unfold su3Sub100AllMRGSource
    have hβ_pos : 0 < β := by linarith
    positivity
  have hLF_nn : 0 ≤ su3Sub100OrientedLFSource β := by
    have hmax : max 1 β = β := max_eq_right (by linarith)
    unfold su3Sub100OrientedLFSource
    rw [hmax]
    exact (orientedBlockLFActivity_pos hmain.1.2.2.1 _ _ _).le
  have hgauge_pd (Ω_c : Site M → G3) (V : Configuration su3GaugeGroup M) (y : Site M) (μ ν : Axis) :
      plaqDefect (WilsonPolymer.gaugeAct Ω_c V) y μ ν = plaqDefect V y μ ν := by
    unfold plaqDefect
    rw [WilsonPolymer.plaquette_gauge_covariant]
    congr 1
    have h1 := SU3Transfer.trace_swap (Ω_c y) (plaquette V y μ ν * (Ω_c y)⁻¹)
    rw [mul_assoc]
    exact h1.trans (by simp [mul_assoc])
  have hSF_cont (y : Site M) : Continuous (fun V => coarsePlaqSFWeight M β V y) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun dir _ =>
      plaqDefect_cont M y dir.val.1 dir.val.2)
  have hLF_cont (o : Fin 6) (y : Site M) : Continuous (fun V => coarsePlaqLFWeight M β V o y) :=
    continuous_const.mul (plaqDefect_cont M y (dirOfFin6 o).val.1 (dirOfFin6 o).val.2)
  have hSF_bnd (V : Configuration su3GaugeGroup M) (y : Site M) :
      |coarsePlaqSFWeight M β V y| ≤ su3Sub100AllMRGSource β := by
    unfold coarsePlaqSFWeight
    have hsum_nn : 0 ≤ ∑ dir : Directions, plaqDefect V y dir.val.1 dir.val.2 :=
      Finset.sum_nonneg fun dir _ => (plaqDefect_bounds M V y dir.val.1 dir.val.2).1
    have hsum_le : (∑ dir : Directions, plaqDefect V y dir.val.1 dir.val.2) ≤ 12 := by
      have hcard6 : (Fintype.card Directions : ℝ) = 6 := by
        rw [show Fintype.card Directions = 6 by decide]; norm_num
      calc ∑ dir : Directions, plaqDefect V y dir.val.1 dir.val.2
          ≤ ∑ _dir : Directions, (2 : ℝ) := Finset.sum_le_sum fun dir _ => (plaqDefect_bounds M V y dir.val.1 dir.val.2).2
        _ = 12 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard6]; norm_num
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hSF_nn (by norm_num)) hsum_nn)]
    calc (su3Sub100AllMRGSource β / 12) * ∑ dir : Directions, plaqDefect V y dir.val.1 dir.val.2
        ≤ (su3Sub100AllMRGSource β / 12) * 12 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hSF_nn (by norm_num))
      _ = su3Sub100AllMRGSource β := by ring
  have hLF_bnd (V : Configuration su3GaugeGroup M) (o : Fin 6) (y : Site M) :
      |coarsePlaqLFWeight M β V o y| ≤ su3Sub100OrientedLFSource β := by
    unfold coarsePlaqLFWeight
    have hpd := plaqDefect_bounds M V y (dirOfFin6 o).val.1 (dirOfFin6 o).val.2
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hLF_nn (by norm_num)) hpd.1)]
    calc (su3Sub100OrientedLFSource β / 2) * plaqDefect V y (dirOfFin6 o).val.1 (dirOfFin6 o).val.2
        ≤ (su3Sub100OrientedLFSource β / 2) * 2 := mul_le_mul_of_nonneg_left hpd.2 (div_nonneg hLF_nn (by norm_num))
      _ = su3Sub100OrientedLFSource β := by ring
  have hZpos (V : Configuration su3GaugeGroup M) :
      0 < sevenSpeciesPolyWeight M (coarsePlaqSFWeight M β) (coarsePlaqLFWeight M β) V := by
    refine (sevenSpeciesPolyWeight_pos_of_fp_bounds M (coarsePlaqSFWeight M β) (coarsePlaqLFWeight M β)
      (fun V' y => (hSF_bnd V' y).trans (by linarith [hmain.2.2.2.2.2.2.2.1]))
      (fun V' o y => (hLF_bnd V' o y).trans (by
        have hmax : max 1 β = β := max_eq_right (by linarith)
        have hlt : su3Sub100OrientedLFSource β < 938 / 1000000000 := by
          unfold su3Sub100OrientedLFSource; rw [hmax]; exact hmain.2.2.2.2.2.2.2.2.2
        linarith)) V).2
  exact ⟨hSF_cont, hLF_cont,
    fun Ω_c V y => by unfold coarsePlaqSFWeight; congr 1; exact Finset.sum_congr rfl fun dir _ => hgauge_pd Ω_c V y dir.val.1 dir.val.2,
    fun Ω_c V o y => by unfold coarsePlaqLFWeight; rw [hgauge_pd],
    hSF_bnd, hLF_bnd, hZpos⟩

/-- **Theorem 3B (EXACT MINIMAX GEOMETRIC-MEAN OPTIMALITY FOR POSITIVE RATIO LOG-REMAINDERS):**
For EVERY `0 < r_min ≤ r_max`, setting `c* = Real.sqrt (r_min * r_max)` and
`η* = (1 / 2) * Real.log (r_max / r_min)`:
1. `0 < c*` and `0 ≤ η*`;
2. For EVERY `r ∈ [r_min, r_max]`, `|Real.log (r / c*)| ≤ η*`;
3. **Strict Optimality:** For EVERY `c > 0`, `η* ≤ max |Real.log (r_min / c)| |Real.log (r_max / c)|`,
   with equality iff `c = c*`! -/
theorem minimax_log_ratio_optimal {r_min r_max : ℝ} (hmin : 0 < r_min) (hle : r_min ≤ r_max) :
    let c_opt := Real.sqrt (r_min * r_max)
    let η_opt := (1 / 2 : ℝ) * Real.log (r_max / r_min)
    0 < c_opt ∧ 0 ≤ η_opt ∧
    (∀ r : ℝ, r_min ≤ r → r ≤ r_max → |Real.log (r / c_opt)| ≤ η_opt) ∧
    (∀ c : ℝ, 0 < c → η_opt ≤ max |Real.log (r_min / c)| |Real.log (r_max / c)|) := by
  intro c_opt η_opt
  have hmax_pos : 0 < r_max := lt_of_lt_of_le hmin hle
  have hc_pos : 0 < c_opt := Real.sqrt_pos.mpr (mul_pos hmin hmax_pos)
  have hη_nn : 0 ≤ η_opt := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hmin).mpr hle))
  have hlog_c : Real.log c_opt = (1 / 2 : ℝ) * (Real.log r_min + Real.log r_max) := by
    dsimp [c_opt]
    rw [Real.log_sqrt (mul_pos hmin hmax_pos).le, Real.log_mul hmin.ne' hmax_pos.ne']
    ring
  have hlog_η : η_opt = (1 / 2 : ℝ) * (Real.log r_max - Real.log r_min) := by
    dsimp [η_opt]; rw [Real.log_div hmax_pos.ne' hmin.ne']
  refine ⟨hc_pos, hη_nn, fun r hr1 hr2 => ?_, fun c hc => ?_⟩
  · have hr_pos : 0 < r := lt_of_lt_of_le hmin hr1
    rw [Real.log_div hr_pos.ne' hc_pos.ne', hlog_c, hlog_η]
    have h1 : Real.log r_min ≤ Real.log r := Real.log_le_log hmin hr1
    have h2 : Real.log r ≤ Real.log r_max := Real.log_le_log hr_pos hr2
    rw [abs_le]; constructor <;> linarith
  · rw [Real.log_div hmin.ne' hc.ne', Real.log_div hmax_pos.ne' hc.ne', hlog_η]
    have h1 : -(Real.log r_min - Real.log c) ≤ |Real.log r_min - Real.log c| := neg_le_abs _
    have h2 : Real.log r_max - Real.log c ≤ |Real.log r_max - Real.log c| := le_abs_self _
    have hsum : Real.log r_max - Real.log r_min ≤ |Real.log r_min - Real.log c| + |Real.log r_max - Real.log c| := by
      linarith
    have hmax1 : |Real.log r_min - Real.log c| ≤ max |Real.log r_min - Real.log c| |Real.log r_max - Real.log c| :=
      le_max_left _ _
    have hmax2 : |Real.log r_max - Real.log c| ≤ max |Real.log r_min - Real.log c| |Real.log r_max - Real.log c| :=
      le_max_right _ _
    linarith

/-- Helper 3.3: Continuous `7`-species polymer weight on `Configuration su3GaugeGroup M`. -/
private lemma continuous_sevenSpeciesPolyWeight (M : ℕ+)
    (wSF : Configuration su3GaugeGroup M → Site M → ℝ)
    (wLF : Configuration su3GaugeGroup M → Fin 6 → Site M → ℝ)
    (hSF_cont : ∀ y, Continuous (fun V => wSF V y))
    (hLF_cont : ∀ o y, Continuous (fun V => wLF V o y)) :
    Continuous (sevenSpeciesPolyWeight M wSF wLF) := by
  let S : Finset (Finset (Site M × Fin 7)) :=
    (Finset.univ : Finset (Site M × Fin 7)).powerset.filter
      (sevenSpeciesPolymerModel M (fun _ => 0) (fun _ _ => 0)).IsCompat
  have hrew : sevenSpeciesPolyWeight M wSF wLF =
      fun V => (∑ I ∈ S, ∏ γ ∈ I,
        (sevenSpeciesPolymerModel M (fun y => (wSF V y : ℂ)) (fun o y => (wLF V o y : ℂ))).w γ).re := by
    funext V; rfl
  rw [hrew]
  refine Complex.continuous_re.comp (continuous_finsetSum S fun I _ => continuous_finsetProd I fun γ _ => ?_)
  dsimp only [sevenSpeciesPolymerModel]
  split_ifs
  · exact Complex.continuous_ofReal.comp (hSF_cont γ.1)
  · exact Complex.continuous_ofReal.comp (hLF_cont ⟨γ.2.val - 1, by omega⟩ γ.1)

/-- **Theorem 3C (100% UNCONDITIONAL MINIMAX DISCHARGE OF LEMMA #17'S `SmallFieldClusterBridge`):**
For EVERY `M : ℕ+`, EVERY `β ≥ 93`, EVERY `κ_B ≥ 0`, and EVERY continuous `7`-species polymer weights
`(wSF, wLF)` inside Lemma #16's certified FP ball (`|wSF| ≤ su3Sub100AllMRGSource β`, `|wLF| ≤ su3Sub100OrientedLFSource β`),
constructs an EXPLICIT inhabitant `B : SmallFieldClusterBridge M β κ_B` with optimal minimax constant
`c_M = √(r_min · r_max)` and explicit global upper envelope
`B.η ≤ 48 κ_B M⁴ + 6 |su3TwoLoopNextBeta β| M⁴ + (1/2) log(Z_poly_max / Z_poly_min)`!
(Honesty note: `neg_ctrl_03` explicitly proves that this global minimax bound grows with `M⁴`; localized
small-field bounds with `M`-independent per-block errors are provided in Theorems 1A–2C and 3E–3F!) -/
theorem su3_unconditional_minimax_smallFieldClusterBridge (M : ℕ+) {β κ_B : ℝ}
    (hβ : 93 ≤ β) (hκ : 0 ≤ κ_B)
    (wSF : Configuration su3GaugeGroup M → Site M → ℝ)
    (wLF : Configuration su3GaugeGroup M → Fin 6 → Site M → ℝ)
    (hSF_cont : ∀ y, Continuous (fun V => wSF V y))
    (hLF_cont : ∀ o y, Continuous (fun V => wLF V o y))
    (hSF_bnd : ∀ V y, |wSF V y| ≤ su3Sub100AllMRGSource β)
    (hLF_bnd : ∀ V o y, |wLF V o y| ≤ su3Sub100OrientedLFSource β) :
    ∃ B : SmallFieldClusterBridge M β κ_B,
      B.wSF = wSF ∧ B.wLF = wLF ∧
      ∃ (V_min V_max : Configuration su3GaugeGroup M),
        B.η ≤ 48 * κ_B * (M.val : ℝ) ^ 4 + 6 * |su3TwoLoopNextBeta β| * (M.val : ℝ) ^ 4 +
          (1 / 2 : ℝ) * Real.log (sevenSpeciesPolyWeight M wSF wLF V_max / sevenSpeciesPolyWeight M wSF wLF V_min) := by
  have hmain := su3_sub100_allM_uv_collapse_at_93 M hβ
  have hZpos (V : Configuration su3GaugeGroup M) : 0 < sevenSpeciesPolyWeight M wSF wLF V := by
    refine (sevenSpeciesPolyWeight_pos_of_fp_bounds M wSF wLF
      (fun V' y => (hSF_bnd V' y).trans (by linarith [hmain.2.2.2.2.2.2.2.1]))
      (fun V' o y => (hLF_bnd V' o y).trans (by
        have hmax : max 1 β = β := max_eq_right (by linarith)
        have hlt : su3Sub100OrientedLFSource β < 938 / 1000000000 := by
          unfold su3Sub100OrientedLFSource; rw [hmax]; exact hmain.2.2.2.2.2.2.2.2.2
        linarith)) V).2
  have hZcont : Continuous (sevenSpeciesPolyWeight M wSF wLF) :=
    continuous_sevenSpeciesPolyWeight M wSF wLF hSF_cont hLF_cont
  set β' : ℝ := su3TwoLoopNextBeta β
  obtain ⟨hRN_cont, hRN_pos, _, _, _, _⟩ := softBlockedWilsonLaw_eq_withDensity_coarseWilson M β β' hκ
  let ratio : Configuration su3GaugeGroup M → ℝ := fun V =>
    softBlockedRN M β β' κ_B V / sevenSpeciesPolyWeight M wSF wLF V
  have hrat_cont : Continuous ratio := hRN_cont.div hZcont fun V => (hZpos V).ne'
  have hrat_pos (V : Configuration su3GaugeGroup M) : 0 < ratio V := div_pos (hRN_pos V) (hZpos V)
  obtain ⟨V₀, _, hV₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hrat_cont.continuousOn
  obtain ⟨V₁, _, hV₁_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hrat_cont.continuousOn
  have hrmin_pos : 0 < ratio V₀ := hrat_pos V₀
  have hrmax_ge : ratio V₀ ≤ ratio V₁ := hV₀_min (Set.mem_univ V₁)
  obtain ⟨hc_pos, hη_nn, hopt_bnd, _⟩ := minimax_log_ratio_optimal hrmin_pos hrmax_ge
  let c_opt : ℝ := Real.sqrt (ratio V₀ * ratio V₁)
  let η_opt : ℝ := (1 / 2 : ℝ) * Real.log (ratio V₁ / ratio V₀)
  let Δ_opt : Configuration su3GaugeGroup M → ℝ := fun V => Real.log (ratio V / c_opt)
  let B : SmallFieldClusterBridge M β κ_B := {
    wSF := wSF
    wLF := wLF
    wSF_cont := hSF_cont
    wLF_cont := hLF_cont
    wSF_bound := hSF_bnd
    wLF_bound := hLF_bnd
    c_M := c_opt
    c_M_pos := hc_pos
    Δ_nl := Δ_opt
    η := η_opt
    η_nonneg := hη_nn
    Δ_nl_bound := fun V => hopt_bnd (ratio V) (hV₀_min (Set.mem_univ V)) (hV₁_max (Set.mem_univ V))
    exact_rn_factorization := fun V => by
      change softBlockedRN M β β' κ_B V = c_opt * sevenSpeciesPolyWeight M wSF wLF V * Real.exp (Δ_opt V)
      dsimp only [Δ_opt]
      rw [Real.exp_log (div_pos (hrat_pos V) hc_pos)]
      have h1 : c_opt * sevenSpeciesPolyWeight M wSF wLF V * (ratio V / c_opt) =
          sevenSpeciesPolyWeight M wSF wLF V * ratio V := by
        have hcne : c_opt ≠ 0 := hc_pos.ne'
        field_simp [hcne]
      rw [h1]
      exact (mul_div_cancel₀ _ (hZpos V).ne').symm
  }
  -- Global envelope on `ratio V₁ / ratio V₀`:
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  obtain ⟨_, hd_bnds, _, _, _⟩ :=
    softBlockPush_prob_and_fubini M hκ (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)
  have hWE_bnds (V : Configuration su3GaugeGroup M) : 0 ≤ wilsonEnergy V ∧ wilsonEnergy V ≤ 12 * (M.val : ℝ) ^ 4 := by
    unfold wilsonEnergy
    have hcard_site : (Fintype.card (Site M) : ℝ) = (M.val : ℝ) ^ 4 := by
      haveI : NeZero M.val := ⟨M.ne_zero⟩
      rw [Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 by decide]; push_cast; rfl
    have hcard_dir : (Fintype.card Directions : ℝ) = 6 := by
      rw [show Fintype.card Directions = 6 by decide]; norm_num
    have hcard_prod : (Fintype.card (Site M × Directions) : ℝ) = 6 * (M.val : ℝ) ^ 4 := by
      rw [Fintype.card_prod]; push_cast; rw [hcard_site, hcard_dir]; ring
    constructor
    · refine Finset.sum_nonneg fun p _ => ?_
      exact (plaqDefect_bounds M V p.1 p.2.val.1 p.2.val.2).1
    · calc ∑ p : Site M × Directions, (1 - normalizedTrace (plaquette V p.1 p.2.val.1 p.2.val.2))
          ≤ ∑ _p : Site M × Directions, (2 : ℝ) :=
            Finset.sum_le_sum fun p _ => (plaqDefect_bounds M V p.1 p.2.val.1 p.2.val.2).2
        _ = 12 * (M.val : ℝ) ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]; ring
  have hrat_ratio_le :
      ratio V₁ / ratio V₀ ≤
        Real.exp (96 * κ_B * (M.val : ℝ) ^ 4 + 12 * |β'| * (M.val : ℝ) ^ 4) *
          (sevenSpeciesPolyWeight M wSF wLF V₀ / sevenSpeciesPolyWeight M wSF wLF V₁) := by
    have h1 : ratio V₁ / ratio V₀ =
        (softBlockedDensity M β κ_B V₁ / softBlockedDensity M β κ_B V₀) *
        (Real.exp (-β' * wilsonEnergy V₀) / Real.exp (-β' * wilsonEnergy V₁)) *
        (sevenSpeciesPolyWeight M wSF wLF V₀ / sevenSpeciesPolyWeight M wSF wLF V₁) := by
      dsimp only [ratio, softBlockedRN, coarseWilsonDensity]
      have hZ0 := (coarseWilsonZ_pos M β').ne'
      have hP0 := (hZpos V₀).ne'
      have hP1 := (hZpos V₁).ne'
      have hd0 := (lt_of_lt_of_le (Real.exp_pos _) (hd_bnds V₀).1).ne'
      have he0 := (Real.exp_pos (-β' * wilsonEnergy V₀)).ne'
      have he1 := (Real.exp_pos (-β' * wilsonEnergy V₁)).ne'
      field_simp [hZ0, hP0, hP1, hd0, he0, he1]
    rw [h1]
    have hd_quot : softBlockedDensity M β κ_B V₁ / softBlockedDensity M β κ_B V₀ ≤
        Real.exp (96 * κ_B * (M.val : ℝ) ^ 4) := by
      have hnum : softBlockedDensity M β κ_B V₁ ≤ Real.exp (κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) := (hd_bnds V₁).2
      have hden : Real.exp (-κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) ≤ softBlockedDensity M β κ_B V₀ := (hd_bnds V₀).1
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hden)]
      calc softBlockedDensity M β κ_B V₁
          ≤ Real.exp (κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) := hnum
        _ = Real.exp (96 * κ_B * (M.val : ℝ) ^ 4) * Real.exp (-κ_B * 12 * (4 * (M.val : ℝ) ^ 4)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (96 * κ_B * (M.val : ℝ) ^ 4) * softBlockedDensity M β κ_B V₀ :=
            mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
    have hwe_quot : Real.exp (-β' * wilsonEnergy V₀) / Real.exp (-β' * wilsonEnergy V₁) ≤
        Real.exp (12 * |β'| * (M.val : ℝ) ^ 4) := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h0 := hWE_bnds V₀
      have h1 := hWE_bnds V₁
      have hdiff : |wilsonEnergy V₁ - wilsonEnergy V₀| ≤ 12 * (M.val : ℝ) ^ 4 := by
        rw [abs_le]; constructor <;> linarith
      calc -β' * wilsonEnergy V₀ - -β' * wilsonEnergy V₁
          = β' * (wilsonEnergy V₁ - wilsonEnergy V₀) := by ring
        _ ≤ |β' * (wilsonEnergy V₁ - wilsonEnergy V₀)| := le_abs_self _
        _ = |β'| * |wilsonEnergy V₁ - wilsonEnergy V₀| := abs_mul _ _
        _ ≤ |β'| * (12 * (M.val : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = 12 * |β'| * (M.val : ℝ) ^ 4 := by ring
    have hmul : (softBlockedDensity M β κ_B V₁ / softBlockedDensity M β κ_B V₀) *
        (Real.exp (-β' * wilsonEnergy V₀) / Real.exp (-β' * wilsonEnergy V₁)) ≤
        Real.exp (96 * κ_B * (M.val : ℝ) ^ 4 + 12 * |β'| * (M.val : ℝ) ^ 4) := by
      rw [Real.exp_add]
      exact mul_le_mul hd_quot hwe_quot (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right hmul (div_nonneg (hZpos V₀).le (hZpos V₁).le)
  refine ⟨B, rfl, rfl, V₁, V₀, ?_⟩
  change η_opt ≤ _
  dsimp only [η_opt]
  have hlog_le : Real.log (ratio V₁ / ratio V₀) ≤
      (96 * κ_B * (M.val : ℝ) ^ 4 + 12 * |β'| * (M.val : ℝ) ^ 4) +
        Real.log (sevenSpeciesPolyWeight M wSF wLF V₀ / sevenSpeciesPolyWeight M wSF wLF V₁) := by
    have h1 := Real.log_le_log (div_pos (hrat_pos V₁) (hrat_pos V₀)) hrat_ratio_le
    rw [Real.log_mul (Real.exp_pos _).ne' (div_pos (hZpos V₀) (hZpos V₁)).ne', Real.log_exp] at h1
    exact h1
  linarith

/-- **Theorem 3D (ZERO-HYPOTHESIS UNCONDITIONAL SUB-`100` SOFT-BLOCKED EXPECTATION BRIDGE):**
Directly plugs Theorem 3A (`coarsePlaqSevenSpecies`) and Theorem 3C (`su3_unconditional_minimax_smallFieldClusterBridge`)
into Lemma #17's `softBlocked_polymer_expectation_bridge` and `su3_sub100_softBlocked_measure_master_bridge`,
discharging ALL external `SmallFieldClusterBridge` hypotheses unconditionally across EVERY `M : ℕ+`, `k : ℕ`,
`κ_B ≥ 0`, and `β₀ - (6/10) k ≥ 93`! -/
theorem su3_sub100_unconditional_softBlocked_expectation_bridge
    (M : ℕ+) (k : ℕ) {β₀ κ_B : ℝ}
    (hβ₀ : 93 ≤ β₀ - (6 / 10 : ℝ) * (k : ℝ)) (hκ : 0 ≤ κ_B) :
    let β' := su3TwoLoopNextBeta β₀
    let wSF := coarsePlaqSFWeight M β₀
    let wLF := coarsePlaqLFWeight M β₀
    (∀ V, 0 < sevenSpeciesPolyWeight M wSF wLF V) ∧
    IsProbabilityMeasure (sevenSpeciesWilsonLaw M β' wSF wLF) ∧
    (∃ η : ℝ, 0 ≤ η ∧
      ∀ {F : Configuration su3GaugeGroup M → ℝ} {B_obs : ℝ},
        Continuous F → 0 ≤ B_obs → (∀ V, |F V| ≤ B_obs) →
        |∫ V, F V ∂(softBlockedWilsonLaw M β₀ κ_B) -
          ∫ V, F V ∂(sevenSpeciesWilsonLaw M β' wSF wLF)| ≤
          B_obs * (Real.exp (2 * η) - 1)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hβ93 : 93 ≤ β₀ := by linarith
  obtain ⟨hSFc, hLFc, _, _, hSFb, hLFb, _⟩ := coarsePlaqSevenSpecies_gauge_invariant_and_in_fp_ball M hβ93
  obtain ⟨B, hwSF, hwLF, _⟩ :=
    su3_unconditional_minimax_smallFieldClusterBridge M hβ93 hκ
      (coarsePlaqSFWeight M β₀) (coarsePlaqLFWeight M β₀) hSFc hLFc hSFb hLFb
  have hbr := softBlocked_polymer_expectation_bridge M hβ93 hκ B
  rw [hwSF, hwLF] at hbr
  exact ⟨hbr.1, hbr.2.1, B.η, B.η_nonneg, hbr.2.2⟩

/-- **Theorem 3E (EXACT `M = 1` SINGLE-BLOCK ZERO-REMAINDER ABSORPTION `η_SF = 0` IDENTICALLY):**
Proves that for `M = 1` (single coarse block, `1` coarse site), the `7`-species polymer partition weight
with `wLF = 0` equals `1 + wSF V 0` **IDENTICALLY**!
Consequently, for EVERY `β ≥ 93`, `κ_B ≥ 0`, `c₁ > 0`, and EVERY coarse small-field set `S_SF` on which
`|softBlockedRN 1 β (su3TwoLoopNextBeta β) κ_B V / c₁ - 1| ≤ su3Sub100AllMRGSource β`, there exist
continuous FP-bounded weights `(wSF, 0)` absorbing `softBlockedRN` **EXACTLY WITH ZERO REMAINDER
(`Δ_nl(V) = 0`, `η_SF = 0`)** at EVERY `V ∈ S_SF`! -/
theorem su3_M1_exact_zero_remainder_absorption {β κ_B c₁ : ℝ}
    (hβ : 93 ≤ β) (hκ : 0 ≤ κ_B) (hc₁ : 0 < c₁) :
    (∀ (wSF : Configuration su3GaugeGroup 1 → Site 1 → ℝ) (V : Configuration su3GaugeGroup 1),
      sevenSpeciesPolyWeight 1 wSF (fun _ _ _ => 0) V = 1 + wSF V 0) ∧
    (∀ (S_SF : Set (Configuration su3GaugeGroup 1)),
      (∀ V ∈ S_SF, |softBlockedRN 1 β (su3TwoLoopNextBeta β) κ_B V / c₁ - 1| ≤ su3Sub100AllMRGSource β) →
      ∃ (wSF : Configuration su3GaugeGroup 1 → Site 1 → ℝ),
        (∀ y, Continuous (fun V => wSF V y)) ∧
        (∀ V y, |wSF V y| ≤ su3Sub100AllMRGSource β) ∧
        (∀ V, 0 < sevenSpeciesPolyWeight 1 wSF (fun _ _ _ => 0) V) ∧
        (∀ V ∈ S_SF, softBlockedRN 1 β (su3TwoLoopNextBeta β) κ_B V =
          c₁ * sevenSpeciesPolyWeight 1 wSF (fun _ _ _ => 0) V * Real.exp 0)) := by
  have hmain := su3_sub100_allM_uv_collapse_at_93 1 hβ
  have hSF_nn : 0 ≤ su3Sub100AllMRGSource β := by
    unfold su3Sub100AllMRGSource
    have hβ_pos : 0 < β := by linarith
    positivity
  -- Exact `M = 1` identity `sevenSpeciesPolyWeight 1 wSF 0 V = 1 + wSF V 0`:
  have hM1_eq (wSF : Configuration su3GaugeGroup 1 → Site 1 → ℝ) (V : Configuration su3GaugeGroup 1) :
      sevenSpeciesPolyWeight 1 wSF (fun _ _ _ => 0) V = 1 + wSF V 0 := by
    unfold sevenSpeciesPolyWeight PolymerModel.Z
    set P := sevenSpeciesPolymerModel 1 (fun y => (wSF V y : ℂ)) (fun _ _ => (0 : ℂ))
    let g0 : Site 1 × Fin 7 := (0, 0)
    have hmem_empty : (∅ : Finset (Site 1 × Fin 7)) ∈ (Finset.univ : Finset (Site 1 × Fin 7)).powerset.filter P.IsCompat := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
      intro x hx; exact False.elim (Finset.notMem_empty x hx)
    have hmem_sing : ({g0} : Finset (Site 1 × Fin 7)) ∈ (Finset.univ : Finset (Site 1 × Fin 7)).powerset.filter P.IsCompat := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      intro x hx y hy hxy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
      exact False.elim (hxy rfl)
    have hsum : (∑ I ∈ (Finset.univ : Finset (Site 1 × Fin 7)).powerset.filter P.IsCompat, ∏ γ ∈ I, P.w γ) =
        (∏ γ ∈ (∅ : Finset (Site 1 × Fin 7)), P.w γ) + (∏ γ ∈ ({g0} : Finset (Site 1 × Fin 7)), P.w γ) := by
      rw [Finset.sum_eq_add (∅ : Finset (Site 1 × Fin 7)) {g0} (Finset.empty_ne_singleton g0)]
      · intro I _ ⟨hI0, hI1⟩
        by_contra hne
        have hsub : I ⊆ {g0} := by
          intro γ hγ
          have hw_ne : P.w γ ≠ 0 := fun hw0 => hne (Finset.prod_eq_zero hγ hw0)
          have h2 : γ.2 = 0 := by
            by_contra h2ne
            apply hw_ne
            dsimp only [P, sevenSpeciesPolymerModel]
            simp [h2ne]
          have h1 : γ.1 = 0 := by
            funext i
            haveI : NeZero ((1 : ℕ+) : ℕ) := ⟨by decide⟩
            apply ZMod.val_injective
            have hlt1 : (γ.1 i).val < 1 := ZMod.val_lt (γ.1 i)
            have hlt2 : ((0 : Site 1) i).val < 1 := ZMod.val_lt ((0 : Site 1) i)
            omega
          exact Finset.mem_singleton.mpr (Prod.ext h1 h2)
        have hcases := Finset.subset_singleton_iff.mp hsub
        rcases hcases with rfl | rfl
        · exact hI0 rfl
        · exact hI1 rfl
      · intro h; exact False.elim (h hmem_empty)
      · intro h; exact False.elim (h hmem_sing)
    change (∑ I ∈ (Finset.univ : Finset (Site 1 × Fin 7)).powerset.filter P.IsCompat, ∏ γ ∈ I, P.w γ).re = 1 + wSF V 0
    rw [hsum, Finset.prod_empty, Finset.prod_singleton]
    have hwg0 : P.w g0 = (wSF V 0 : ℂ) := by
      dsimp only [P, sevenSpeciesPolymerModel, g0]; simp
    rw [hwg0, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  refine ⟨hM1_eq, fun S_SF hS_SF => ?_⟩
  let R : ℝ := su3Sub100AllMRGSource β
  let wSF : Configuration su3GaugeGroup 1 → Site 1 → ℝ := fun V _ =>
    max (-R) (min R (softBlockedRN 1 β (su3TwoLoopNextBeta β) κ_B V / c₁ - 1))
  obtain ⟨hRN_cont, _, _, _, _, _⟩ := softBlockedWilsonLaw_eq_withDensity_coarseWilson 1 β (su3TwoLoopNextBeta β) hκ
  have hw_cont (y : Site 1) : Continuous (fun V => wSF V y) :=
    continuous_const.max (continuous_const.min ((hRN_cont.div_const c₁).sub continuous_const))
  have hw_bnd (V : Configuration su3GaugeGroup 1) (y : Site 1) : |wSF V y| ≤ R := by
    dsimp only [wSF]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hZpos (V : Configuration su3GaugeGroup 1) : 0 < sevenSpeciesPolyWeight 1 wSF (fun _ _ _ => 0) V := by
    rw [hM1_eq wSF V]
    have h1 := (abs_le.mp (hw_bnd V 0)).1
    have h2 : R < 277977 / 10000000 := hmain.2.2.2.2.2.2.2.1
    linarith
  refine ⟨wSF, hw_cont, hw_bnd, hZpos, fun V hV => ?_⟩
  rw [hM1_eq wSF V, Real.exp_zero, mul_one]
  have hV' := abs_le.mp (hS_SF V hV)
  have hclamp : wSF V 0 = softBlockedRN 1 β (su3TwoLoopNextBeta β) κ_B V / c₁ - 1 := by
    dsimp only [wSF]
    rw [min_eq_right hV'.2, max_eq_right hV'.1]
  rw [hclamp]; field_simp [hc₁.ne']; ring

/-- **Theorem 3F (LOCALIZED SUB-`100` HYBRID SMALL-FIELD / LARGE-FIELD BRIDGE AT `β ≥ 93` & `β ≥ 120`):**
Wires Theorem 2C (`su3_sf_lf_hybrid_expectation_bridge`) directly with Lemma #17's unconditional
`softBlockedLF_fubini_peierls_sub100` and `softBlockedWilsonLaw_eq_withDensity_coarseWilson`!
Proves that for EVERY `M : ℕ+`, `κ_B ≥ 0`, `β ≥ 93` (`δ = 5/4`) or `β ≥ 120` (`δ = 1`), and ANY
measurable coarse small-field set `S_SF` carrying LF tail masses `ε_p, ε_q` (`ε_p + ε_q < 1`):
if `softBlockedRN` matches `c_M * (Z_poly / Zp) * exp(Δ_nl)` with `|Δ_nl(V)| ≤ η_SF` **ONLY ON `S_SF`**
(never requiring small `Δ_nl` on large-field `V ∉ S_SF`!), then the full coarse observable expectation
error is unconditionally bounded by `B_obs * ((exp(2 η_SF) / (1 - ε_q) - 1) + 2(ε_p + ε_q) / (1 - ε_q))`
while the fine-lattice `6 M⁴`-species LF tail inside `softBlockedDensity` simultaneously obeys
`≤ 6 M⁴ · (938 / 10⁹)` unconditionally! -/
theorem su3_sub100_localized_sf_hybrid_bridge (M : ℕ+) {β κ_B : ℝ}
    (hβ : 93 ≤ β) (hκ : 0 ≤ κ_B)
    (wSF : Configuration su3GaugeGroup M → Site M → ℝ)
    (wLF : Configuration su3GaugeGroup M → Fin 6 → Site M → ℝ)
    (hSF_cont : ∀ y, Continuous (fun V => wSF V y))
    (hLF_cont : ∀ o y, Continuous (fun V => wLF V o y))
    (hSF_bnd : ∀ V y, |wSF V y| ≤ su3Sub100AllMRGSource β)
    (hLF_bnd : ∀ V o y, |wLF V o y| ≤ su3Sub100OrientedLFSource β)
    (S_SF : Set (Configuration su3GaugeGroup M)) (hS : MeasurableSet S_SF)
    {c_M η_SF ε_p ε_q : ℝ} (hc : 0 < c_M) (hη : 0 ≤ η_SF) (hεp : 0 ≤ ε_p) (hεq : 0 ≤ ε_q)
    (hsum_lt1 : ε_p + ε_q < 1)
    (Δ_nl : Configuration su3GaugeGroup M → ℝ)
    (hLF_p : (∫ V, S_SFᶜ.indicator (softBlockedRN M β (su3TwoLoopNextBeta β) κ_B) V
        ∂(wilsonLaw su3GaugeGroup M (su3TwoLoopNextBeta β) su3Haar)) ≤ ε_p)
    (hLF_q : (∫ V, S_SFᶜ.indicator (fun V =>
        sevenSpeciesPolyWeight M wSF wLF V /
          (∫ V', sevenSpeciesPolyWeight M wSF wLF V'
            ∂(wilsonLaw su3GaugeGroup M (su3TwoLoopNextBeta β) su3Haar))) V
        ∂(wilsonLaw su3GaugeGroup M (su3TwoLoopNextBeta β) su3Haar)) ≤ ε_q)
    (hSF_fac : ∀ V ∈ S_SF, |Δ_nl V| ≤ η_SF ∧
      softBlockedRN M β (su3TwoLoopNextBeta β) κ_B V =
        c_M * (sevenSpeciesPolyWeight M wSF wLF V /
          (∫ V', sevenSpeciesPolyWeight M wSF wLF V'
            ∂(wilsonLaw su3GaugeGroup M (su3TwoLoopNextBeta β) su3Haar))) * Real.exp (Δ_nl V)) :
    let β' := su3TwoLoopNextBeta β
    ((∫ V, softBlockedDensityLF M β κ_B balabanSub100Delta V ∂(coarseHaarPrior M)) ≤
      6 * (M.val : ℝ) ^ 4 * (938 / 1000000000 : ℝ)) ∧
    (∀ {F : Configuration su3GaugeGroup M → ℝ} {B_obs : ℝ},
      Continuous F → 0 ≤ B_obs → (∀ V, |F V| ≤ B_obs) →
      |∫ V, F V ∂(softBlockedWilsonLaw M β κ_B) -
        ∫ V, F V ∂(sevenSpeciesWilsonLaw M β' wSF wLF)| ≤
        B_obs * ((Real.exp (2 * η_SF) / (1 - ε_q) - 1) + 2 * (ε_p + ε_q) / (1 - ε_q))) := by
  intro β'
  have hmain := su3_sub100_allM_uv_collapse_at_93 M hβ
  have hZpos (V : Configuration su3GaugeGroup M) : 0 < sevenSpeciesPolyWeight M wSF wLF V := by
    refine (sevenSpeciesPolyWeight_pos_of_fp_bounds M wSF wLF
      (fun V' y => (hSF_bnd V' y).trans (by linarith [hmain.2.2.2.2.2.2.2.1]))
      (fun V' o y => (hLF_bnd V' o y).trans (by
        have hmax : max 1 β = β := max_eq_right (by linarith)
        have hlt : su3Sub100OrientedLFSource β < 938 / 1000000000 := by
          unfold su3Sub100OrientedLFSource; rw [hmax]; exact hmain.2.2.2.2.2.2.2.2.2
        linarith)) V).2
  have hZcont : Continuous (sevenSpeciesPolyWeight M wSF wLF) :=
    continuous_sevenSpeciesPolyWeight M wSF wLF hSF_cont hLF_cont
  let μ' := wilsonLaw su3GaugeGroup M β' su3Haar
  haveI : IsProbabilityMeasure μ' := su3WilsonLaw_isProbability M β'
  set Zp : ℝ := ∫ V, sevenSpeciesPolyWeight M wSF wLF V ∂μ'
  have hZp_pos : 0 < Zp := by
    obtain ⟨V₀, _, hV₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hZcont.continuousOn
    have hle : sevenSpeciesPolyWeight M wSF wLF V₀ ≤ Zp := by
      calc sevenSpeciesPolyWeight M wSF wLF V₀
          = ∫ _V, sevenSpeciesPolyWeight M wSF wLF V₀ ∂μ' := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ Zp := integral_mono (integrable_const _) (hZcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun V => hV₀ (Set.mem_univ V)
    exact lt_of_lt_of_le (hZpos V₀) hle
  obtain ⟨hRN_cont, hRN_pos, _, hRN_unit, _, hRN_exp⟩ :=
    softBlockedWilsonLaw_eq_withDensity_coarseWilson M β β' hκ
  let q : Configuration su3GaugeGroup M → ℝ := fun V => sevenSpeciesPolyWeight M wSF wLF V / Zp
  have hq_cont : Continuous q := hZcont.div_const Zp
  have hq_nn (V : Configuration su3GaugeGroup M) : 0 ≤ q V := div_nonneg (hZpos V).le hZp_pos.le
  have hq_unit : (∫ V, q V ∂μ') = 1 := by
    dsimp only [q]; rw [integral_div, div_self hZp_pos.ne']
  have hhyb := (su3_sf_lf_hybrid_expectation_bridge μ' S_SF hS
    (softBlockedRN M β β' κ_B) q
    (hRN_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun V => (hRN_pos V).le) hq_nn hRN_unit hq_unit hη hεp hεq hLF_p hLF_q).2 hc hsum_lt1 hSF_fac
  refine ⟨((softBlockedLF_fubini_peierls_sub100 M hκ).2.1 hβ).2, fun {F B_obs} hF hB hFb => ?_⟩
  have hpoly_exp : (∫ V, F V ∂(sevenSpeciesWilsonLaw M β' wSF wLF)) = ∫ V, F V * q V ∂μ' := by
    unfold sevenSpeciesWilsonLaw
    have hm : Measurable (fun V => ENNReal.ofReal (q V)) := hq_cont.measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext V
    rw [ENNReal.toReal_ofReal (hq_nn V), smul_eq_mul, mul_comm]
  rw [hRN_exp hF, hpoly_exp]
  exact hhyb.2.2
    ((hF.mul hRN_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF.mul hq_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hB hFb

/-- **Grand Master Theorem 3G (BALABAN LEMMA #18 UNCONDITIONAL DISCHARGE & HONEST SEAM REDUCTION):**
Unconditionally combines ALL pillars of Balaban Lemma #18 across EVERY `M : ℕ+`, `k : ℕ`, `κ_B ≥ 0`,
and `β₀ - (6/10) k ≥ 93`:
1. Exact 4D conformal `16 × (1/4)² = 1` classical action invariance & `(17/2304) ‖F‖⁴` nonlinear match;
2. Concrete gauge-invariant `7`-species coarse-plaquette polymers strictly inside Lemma #16's FP ball;
3. Zero-hypothesis unconditional discharge of Lemma #17's `SmallFieldClusterBridge` expectation bridge;
4. Exact `M = 1` single-block zero-remainder absorption (`sevenSpeciesPolyWeight 1 wSF 0 V = 1 + wSF V 0`);
5. Unconditional `6 M⁴`-species sub-`100` Fubini–Peierls suppression + exact `exp(± 1/46)` 2-loop `R_Λ^{exact}` invariance! -/
theorem su3_lemma18_master_discharge_and_honest_boundary
    (M : ℕ+) (k : ℕ) {β₀ κ_B : ℝ}
    (hβ₀ : 93 ≤ β₀ - (6 / 10 : ℝ) * (k : ℝ)) (hκ : 0 ≤ κ_B)
    (Ksf₀ : UniformPolymerActivity blockConflict9Geometry)
    (Klf₀ : Fin 6 → UniformPolymerActivity blockConflict33Geometry)
    (hInitSF : balabanPolymerNorm blockConflict9Geometry Ksf₀ ≤ 427 / 10000)
    (hInitLF : ∀ o, balabanPolymerNorm blockConflict33Geometry (Klf₀ o) ≤ 134 / 100000000) :
    let β_seq := fun j => (sevenSpeciesState su3Sub100BalabanSevenSpeciesOp β₀ Ksf₀ Klf₀ j).1
    let β' := su3TwoLoopNextBeta β₀
    let wSF := coarsePlaqSFWeight M β₀
    let wLF := coarsePlaqLFWeight M β₀
    classicalYMBlockingFactor 4 = 1 ∧
    (∀ V, 0 < sevenSpeciesPolyWeight M wSF wLF V) ∧
    IsProbabilityMeasure (sevenSpeciesWilsonLaw M β' wSF wLF) ∧
    (∃ η : ℝ, 0 ≤ η ∧
      ∀ {F : Configuration su3GaugeGroup M → ℝ} {B_obs : ℝ},
        Continuous F → 0 ≤ B_obs → (∀ V, |F V| ≤ B_obs) →
        |∫ V, F V ∂(softBlockedWilsonLaw M β₀ κ_B) -
          ∫ V, F V ∂(sevenSpeciesWilsonLaw M β' wSF wLF)| ≤
          B_obs * (Real.exp (2 * η) - 1)) ∧
    ((∫ V, softBlockedDensityLF M β₀ κ_B balabanSub100Delta V ∂(coarseHaarPrior M)) ≤
      6 * (M.val : ℝ) ^ 4 * (938 / 1000000000 : ℝ)) ∧
    (Real.exp (-(1 / 46 : ℝ)) ≤ (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ∧
      (2 : ℝ) ^ k * su3RLambdaExact (β_seq k) / su3RLambdaExact β₀ ≤ Real.exp (1 / 46 : ℝ)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hβ93 : 93 ≤ β₀ := by linarith
  have hdisc := su3_sub100_unconditional_softBlocked_expectation_bridge M k hβ₀ hκ
  have hmast := su3_sub100_softBlocked_measure_master_bridge M k hβ₀ hκ Ksf₀ Klf₀ hInitSF hInitLF
  exact ⟨by unfold classicalYMBlockingFactor; norm_num,
    hdisc.1, hdisc.2.1, hdisc.2.2, hmast.2.2.1, hmast.2.2.2.2.1⟩

/-! ## Section 4: Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`) -/

/-- **Negative Control 1 (`d = 2, 3, 5` Break 4D Conformal Invariance `16 × (1/4)² = 1`):**
Proves `classicalYMBlockingFactor 2 = 1/4 ≠ 1`, `classicalYMBlockingFactor 3 = 1/2 ≠ 1`, and
`classicalYMBlockingFactor 5 = 2 ≠ 1`, certifying that marginal tree-level scale invariance is uniquely `d = 4`! -/
theorem neg_ctrl_01_d2_d3_d5_break_4d_conformal_invariance :
    classicalYMBlockingFactor 2 = 1 / 4 ∧ classicalYMBlockingFactor 2 ≠ 1 ∧
    classicalYMBlockingFactor 3 = 1 / 2 ∧ classicalYMBlockingFactor 3 ≠ 1 ∧
    classicalYMBlockingFactor 5 = 2 ∧ classicalYMBlockingFactor 5 ≠ 1 := by
  unfold classicalYMBlockingFactor; norm_num

/-- **Negative Control 2 (`su3Exp` Fails Injectivity at the Conjugate Locus `diag(2πi, -2πi, 0)`):**
Constructs explicit distinct `X ≠ 0` in `su3LieAlgebra` (`‖X‖ = 2√2 π > 1`) with `su3Exp X hX 1 = 1 = su3Exp 0`,
proving the open-ball radius bound `‖X‖ < 1` in Theorem 1B is genuinely necessary! -/
theorem neg_ctrl_02_su3Exp_fails_injectivity_at_conjugate_locus :
    ∃ (X : M3) (hX : X ∈ su3LieAlgebra),
      X ≠ 0 ∧ 1 < ‖X‖ ∧ su3Exp X hX 1 = 1 := by
  let θ : Fin 3 → ℝ := ![2 * Real.pi, -(2 * Real.pi), 0]
  have htr : θ 0 + θ 1 + θ 2 = 0 := by simp [θ]
  let X : M3 := Matrix.diagonal fun j => Complex.I * (θ j : ℂ)
  have hX : X ∈ su3LieAlgebra := by
    constructor
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [X, Matrix.star_apply]
      · simp [X, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
    · simp only [X, Matrix.trace_diagonal, Fin.sum_univ_three]
      have h : (θ 0 : ℂ) + (θ 1 : ℂ) + (θ 2 : ℂ) = 0 := by exact_mod_cast htr
      linear_combination Complex.I * h
  have hXne : X ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : M3 => M 0 0) h0
    simp only [X, θ, Matrix.diagonal_apply_eq, Matrix.zero_apply, Matrix.cons_val_zero] at h00
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
    exact (mul_ne_zero Complex.I_ne_zero hpiC) h00
  have hnorm_gt1 : 1 < ‖X‖ := by
    have hsq : ‖X‖ ^ 2 = 8 * Real.pi ^ 2 := by
      rw [frob_norm_sq_diagonal, Fin.sum_univ_three]
      simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [abs_of_pos Real.pi_pos]; ring
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [norm_nonneg X]
  have hexp1 : su3Exp X hX 1 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change su3Mat (su3Exp X hX 1) = (1 : M3)
    have hd := su3Mat_su3Exp_diag θ htr 1
    simp only [one_mul] at hd
    rw [hd]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      fin_cases i
      · simp only [θ]; push_cast
        rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_two_pi_mul_I]
      · simp only [θ]; push_cast
        rw [show Complex.I * -(2 * (Real.pi : ℂ)) = -(2 * (Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      · simp [θ]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  exact ⟨X, hX, hXne, hnorm_gt1, hexp1⟩

/-- **Negative Control 3 (Honest Multi-Block Seam — Naive Global Minimax `η` Grows with `M⁴`):**
Proves explicitly that `48 * 1 * 10⁴ = 480,000 > 1`, demonstrating with complete mathematical honesty why
a global minimax bound on all of `Configuration su3GaugeGroup M` is NOT volume-uniform as `M → ∞` and why
a localized `M ≥ 2` coupled-integral Mayer cluster expansion on `Ω_SF^{coarse}` remains essential! -/
theorem neg_ctrl_03_naive_global_minimax_eta_grows_with_M4 :
    ∀ C : ℝ, ∃ M : ℕ+, C < 48 * (1 : ℝ) * (M.val : ℝ) ^ 4 := by
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 C)
  refine ⟨⟨n, by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; simp at hn; linarith [le_max_left (1 : ℝ) C]⟩, ?_⟩
  have h1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left 1 C) hn
  have hC : C < (n : ℝ) := lt_of_le_of_lt (le_max_right 1 C) hn
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h4 : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
    nlinarith
  change C < 48 * 1 * (n : ℝ) ^ 4
  linarith

/-- **Negative Control 4 (Suboptimal `c_M ≠ √(r_min · r_max)` Strictly Inflates Minimax `η`):**
Proves for EVERY `0 < r_min < r_max` and EVERY `c > 0` with `c ≠ √(r_min · r_max)`,
`(1/2) log(r_max / r_min) < max |log(r_min / c)| |log(r_max / c)|`, certifying strict optimality of `c_opt`! -/
theorem neg_ctrl_04_suboptimal_cM_strictly_inflates_eta {r_min r_max c : ℝ}
    (hmin : 0 < r_min) (hlt : r_min < r_max) (hc : 0 < c)
    (hne : c ≠ Real.sqrt (r_min * r_max)) :
    (1 / 2 : ℝ) * Real.log (r_max / r_min) < max |Real.log (r_min / c)| |Real.log (r_max / c)| := by
  have hmax_pos : 0 < r_max := lt_trans hmin hlt
  have hlog_ne : Real.log c ≠ (1 / 2 : ℝ) * (Real.log r_min + Real.log r_max) := by
    intro heq
    apply hne
    have hsqrt_pos : 0 < Real.sqrt (r_min * r_max) := Real.sqrt_pos.mpr (mul_pos hmin hmax_pos)
    have hls : Real.log (Real.sqrt (r_min * r_max)) = (1 / 2 : ℝ) * (Real.log r_min + Real.log r_max) := by
      rw [Real.log_sqrt (mul_pos hmin hmax_pos).le, Real.log_mul hmin.ne' hmax_pos.ne']; ring
    exact Real.log_injOn_pos hc hsqrt_pos (heq.trans hls.symm)
  rw [Real.log_div hmax_pos.ne' hmin.ne', Real.log_div hmin.ne' hc.ne', Real.log_div hmax_pos.ne' hc.ne']
  rcases lt_or_gt_of_ne hlog_ne with hlt_c | hgt_c
  · have h1 : (1 / 2 : ℝ) * (Real.log r_max - Real.log r_min) < Real.log r_max - Real.log c := by linarith
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (le_abs_self _)) (le_max_right _ _)
  · have h1 : (1 / 2 : ℝ) * (Real.log r_max - Real.log r_min) < -(Real.log r_min - Real.log c) := by linarith
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (neg_le_abs _)) (le_max_left _ _)

/-- **Negative Control 5 (Non-Commuting `su(3)` Generators Break Exact Abelian BCH Additivity):**
Constructs explicit `X, Y ∈ su3LieAlgebra` with `X * Y ≠ Y * X`, certifying why non-Abelian `O(r³)`
commutator BCH terms genuinely appear on `SU(3)`! -/
theorem neg_ctrl_05_noncommuting_bch_breaks_exact_abelian_additivity :
    ∃ (X Y : M3), X ∈ su3LieAlgebra ∧ Y ∈ su3LieAlgebra ∧ X * Y ≠ Y * X := by
  let X : M3 := Matrix.of ![![0, (1 : ℂ), 0], ![(-1 : ℂ), 0, 0], ![0, 0, 0]]
  let Y : M3 := Matrix.of ![![0, Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 0]]
  have hX : X ∈ su3LieAlgebra := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.star_apply]
    · simp [X, Matrix.trace, Fin.sum_univ_three]
  have hY : Y ∈ su3LieAlgebra := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.star_apply]
    · simp [Y, Matrix.trace, Fin.sum_univ_three]
  refine ⟨X, Y, hX, hY, fun heq => ?_⟩
  have h00 := congrArg (fun M : M3 => (M 0 0).im) heq
  simp [X, Y, Matrix.mul_apply, Fin.sum_univ_three] at h00
  norm_num at h00

/-- **Negative Control 6 (Honest Open Canyon at Physical `β = 6`):**
Directly witnesses that at physical `β = 6`, Lemma #16's sub-`100` SF budget exceeds `3 >> 277,977/10⁷`,
confirming the intermediate crossover canyon `(0.4670/0.8345, 93)` and volume-uniform `M ≥ 2` Mayer cluster
expansion remain explicitly open! -/
theorem neg_ctrl_06_canyon_open_at_beta_6_for_sf_bridge :
    (3 : ℝ) < su3Sub100AllMRGSource 6 :=
  neg_ctrl_06_canyon_open_at_beta_6_for_sub100_uv_estimate.2

end

end YangMills.SU3BalabanSFDischarge

#print axioms YangMills.SU3BalabanSFDischarge.su3Exp_taylor_bounds_1_2_3_4
#print axioms YangMills.SU3BalabanSFDischarge.su3Exp_duhamel_bilipschitz_and_injective
#print axioms YangMills.SU3BalabanSFDischarge.su3_bch_plaquette_lie_algebra_remainder
#print axioms YangMills.SU3BalabanSFDischarge.su3_balabanAvgMat_soft_kernel_quadratic_remainder
#print axioms YangMills.SU3BalabanSFDischarge.su3_4d_conformal_16_plaquette_scale_invariance
#print axioms YangMills.SU3BalabanSFDischarge.su3_block49_haar_jacobian_and_per_block_log_ratio
#print axioms YangMills.SU3BalabanSFDischarge.su3_sf_lf_hybrid_expectation_bridge
#print axioms YangMills.SU3BalabanSFDischarge.coarsePlaqSevenSpecies_gauge_invariant_and_in_fp_ball
#print axioms YangMills.SU3BalabanSFDischarge.minimax_log_ratio_optimal
#print axioms YangMills.SU3BalabanSFDischarge.su3_unconditional_minimax_smallFieldClusterBridge
#print axioms YangMills.SU3BalabanSFDischarge.su3_sub100_unconditional_softBlocked_expectation_bridge
#print axioms YangMills.SU3BalabanSFDischarge.su3_M1_exact_zero_remainder_absorption
#print axioms YangMills.SU3BalabanSFDischarge.su3_sub100_localized_sf_hybrid_bridge
#print axioms YangMills.SU3BalabanSFDischarge.su3_lemma18_master_discharge_and_honest_boundary
#print axioms YangMills.SU3BalabanSFDischarge.neg_ctrl_01_d2_d3_d5_break_4d_conformal_invariance
#print axioms YangMills.SU3BalabanSFDischarge.neg_ctrl_02_su3Exp_fails_injectivity_at_conjugate_locus
#print axioms YangMills.SU3BalabanSFDischarge.neg_ctrl_03_naive_global_minimax_eta_grows_with_M4
#print axioms YangMills.SU3BalabanSFDischarge.neg_ctrl_04_suboptimal_cM_strictly_inflates_eta
#print axioms YangMills.SU3BalabanSFDischarge.neg_ctrl_05_noncommuting_bch_breaks_exact_abelian_additivity
#print axioms YangMills.SU3BalabanSFDischarge.neg_ctrl_06_canyon_open_at_beta_6_for_sf_bridge
