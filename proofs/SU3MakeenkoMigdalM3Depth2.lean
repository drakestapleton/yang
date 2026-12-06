-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-
  proofs/SU3MakeenkoMigdalM3Depth2.lean

  Sections 4A–4C of Milestone 3: Computable `ℤ⁴` plaquette combinatorics, hereditary 3-step `B₁`
  shadow recursion (`z4B2_le_of_b1Witness`), universal Depth-2 & Depth-(2,1) `|R_{0,0}|` bounds
  (`wilsonTorus_r00_depth2_bound`, `wilsonTorus_p3_le_223_1000`, `wilsonTorus_r00_depth21_bound`),
  and pure-integer AM-GM `FeasibleSysM3Torus` assembly (`wilsonTorus_feasibleSysM3Torus_d21`).

  Zero `sorry`, zero `native_decide`, strictly standard core axioms.
  Author: M. Drake Stapleton (AIEN / Omega Principia, ORCID 0009-0002-6890-7111)
-/

import SU3MakeenkoMigdalM3Core

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3W1Gap YangMills.SU3W1TightGap
open YangMills.SU3MakeenkoMigdal
open scoped BigOperators Matrix Matrix.Norms.Frobenius ComplexConjugate ENNReal

namespace YangMills.SU3MakeenkoMigdalM3

/-! ## Section 4: Finite-Depth-3 `ℤ⁴` Double-SD Engine, `B₁` Shadow Recursion, Depth-(2,1), & Contraction -/

/-! ### 4A. Computable `ℤ⁴` Plaquette Combinatorics & Pure-Integer Rational Witnesses (`by decide`) -/

/-- Integer lattice site on `ℤ⁴`. -/
structure Z4Site where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

def Z4Site.coord (s : Z4Site) : Axis → Int
  | 0 => s.x0
  | 1 => s.x1
  | 2 => s.x2
  | 3 => s.x3

def z4Origin : Z4Site := ⟨0, 0, 0, 0⟩

def z4Step (s : Z4Site) (μ : Axis) (d : Int) : Z4Site :=
  match μ with
  | 0 => ⟨s.x0 + d, s.x1, s.x2, s.x3⟩
  | 1 => ⟨s.x0, s.x1 + d, s.x2, s.x3⟩
  | 2 => ⟨s.x0, s.x1, s.x2 + d, s.x3⟩
  | 3 => ⟨s.x0, s.x1, s.x2, s.x3 + d⟩

structure Z4Edge where
  s : Z4Site
  μ : Axis
  deriving DecidableEq

/-- Oriented plaquette anchored at base edge `(x, μ)` spanning plane `(μ, ν)` in `+ν` (`negDir = false`) or `-ν` (`negDir = true`). -/
structure Z4EdgePlaq where
  x : Z4Site
  μ : Axis
  ν : Axis
  negDir : Bool
  deriving DecidableEq

/-- Global `[-3, 4]⁴` box (span `7 < 8 ≤ 2M` for all `M ≥ 4`) guaranteeing injective embedding into `(2M)⁴`. -/
def z4InBox (s : Z4Site) : Bool :=
  (-3 ≤ s.x0 && s.x0 ≤ 4) && (-3 ≤ s.x1 && s.x1 ≤ 4) &&
  (-3 ≤ s.x2 && s.x2 ≤ 4) && (-3 ≤ s.x3 && s.x3 ≤ 4)

def z4SwapAxis (i j a : Axis) : Axis :=
  if a = i then j else if a = j then i else a

def z4AxisPerm (μ ν a : Axis) : Axis :=
  z4SwapAxis 0 μ (z4SwapAxis 1 (z4SwapAxis 0 μ ν) a)

def z4EPEdge (ep : Z4EdgePlaq) (k : Fin 4) : Z4Edge :=
  if ep.negDir then
    match k with
    | 0 => ⟨ep.x, ep.μ⟩
    | 1 => ⟨z4Step (z4Step ep.x ep.μ 1) ep.ν (-1), ep.ν⟩
    | 2 => ⟨z4Step ep.x ep.ν (-1), ep.μ⟩
    | 3 => ⟨z4Step ep.x ep.ν (-1), ep.ν⟩
  else
    match k with
    | 0 => ⟨ep.x, ep.μ⟩
    | 1 => ⟨z4Step ep.x ep.μ 1, ep.ν⟩
    | 2 => ⟨z4Step ep.x ep.ν 1, ep.μ⟩
    | 3 => ⟨ep.x, ep.ν⟩

def z4EPEdges (ep : Z4EdgePlaq) : List Z4Edge :=
  [z4EPEdge ep 0, z4EPEdge ep 1, z4EPEdge ep 2, z4EPEdge ep 3]

def z4EPInBox (ep : Z4EdgePlaq) : Bool :=
  (z4EPEdges ep).all fun e => z4InBox e.s

def z4Rebase (ep : Z4EdgePlaq) (k : Fin 4) : Z4EdgePlaq :=
  if ep.negDir then
    match k with
    | 0 => ep
    | 1 => ⟨z4Step (z4Step ep.x ep.μ 1) ep.ν (-1), ep.ν, ep.μ, true⟩
    | 2 => ⟨z4Step ep.x ep.ν (-1), ep.μ, ep.ν, false⟩
    | 3 => ⟨z4Step ep.x ep.ν (-1), ep.ν, ep.μ, false⟩
  else
    match k with
    | 0 => ep
    | 1 => ⟨z4Step ep.x ep.μ 1, ep.ν, ep.μ, true⟩
    | 2 => ⟨z4Step ep.x ep.ν 1, ep.μ, ep.ν, true⟩
    | 3 => ⟨ep.x, ep.ν, ep.μ, false⟩

def z4RebaseIsInv (ep : Z4EdgePlaq) (k : Fin 4) : Bool :=
  if ep.negDir then
    match k with | 0 => false | 1 => true | 2 => true | 3 => false
  else
    match k with | 0 => false | 1 => false | 2 => true | 3 => true

def z4RebaseGEdges (ep : Z4EdgePlaq) (k : Fin 4) : List Z4Edge :=
  if ep.negDir then
    match k with
    | 0 => []
    | 1 => [z4EPEdge ep 3, z4EPEdge ep 2]
    | 2 => [z4EPEdge ep 3]
    | 3 => [z4EPEdge ep 0, z4EPEdge ep 1, z4EPEdge ep 2]
  else
    match k with
    | 0 => []
    | 1 => [z4EPEdge ep 0]
    | 2 => [z4EPEdge ep 3]
    | 3 => []

def z4StarPlaq (ep : Z4EdgePlaq) (α : Fin 6) : Z4EdgePlaq :=
  match α with
  | 0 => ep
  | 1 => ⟨ep.x, ep.μ, ep.ν, !ep.negDir⟩
  | 2 => ⟨ep.x, ep.μ, z4AxisPerm ep.μ ep.ν 2, false⟩
  | 3 => ⟨ep.x, ep.μ, z4AxisPerm ep.μ ep.ν 2, true⟩
  | 4 => ⟨ep.x, ep.μ, z4AxisPerm ep.μ ep.ν 3, false⟩
  | 5 => ⟨ep.x, ep.μ, z4AxisPerm ep.μ ep.ν 3, true⟩

def z4StarEdges (ep : Z4EdgePlaq) : List Z4Edge :=
  z4EPEdges (z4StarPlaq ep 0) ++ z4EPEdges (z4StarPlaq ep 1) ++
  z4EPEdges (z4StarPlaq ep 2) ++ z4EPEdges (z4StarPlaq ep 3) ++
  z4EPEdges (z4StarPlaq ep 4) ++ z4EPEdges (z4StarPlaq ep 5)

def z4StarInBox (ep : Z4EdgePlaq) : Bool :=
  (z4StarEdges ep).all fun e => z4InBox e.s

def z4P0 : Z4EdgePlaq := ⟨z4Origin, 0, 1, false⟩

def z4TakeGoodK (limit : Nat) (f : Fin 4 → Bool) : List (Fin 4) :=
  let rec go : List (Fin 4) → Nat → List (Fin 4)
    | [], _ => []
    | _, 0 => []
    | k :: rest, n + 1 =>
      if f k then k :: go rest n else go rest (n + 1)
  go [2, 1, 3, 0] limit

def z4PairClean (q1 q2 : Z4EdgePlaq) (k1 k2 : Fin 4) : Bool :=
  let e1 := z4EPEdge q1 k1
  let e2 := z4EPEdge q2 k2
  let rp1 := z4Rebase q1 k1
  let rp2 := z4Rebase q2 k2
  (!(z4EPEdges q2).contains e1 && !(z4StarEdges rp1).contains e2) ||
  (!(z4EPEdges q1).contains e2 && !(z4StarEdges rp2).contains e1)

def z4HasCleanPair (q1 q2 : Z4EdgePlaq) (ks1 ks2 : List (Fin 4)) : Bool :=
  ks1.any fun k1 => ks2.any fun k2 => z4PairClean q1 q2 k1 k2

/-- Exact `O(1)` star-in-box predicate (`-3 ≤ x_μ ≤ 3` and `-2 ≤ x_a ≤ 3` for `a ≠ μ`). -/
@[inline] def z4StarInBoxFast (rp : Z4EdgePlaq) : Bool :=
  let lo (a : Axis) : Int := if a == rp.μ then -3 else -2
  decide (lo 0 ≤ rp.x.x0) && decide (rp.x.x0 ≤ 3) &&
  decide (lo 1 ≤ rp.x.x1) && decide (rp.x.x1 ≤ 3) &&
  decide (lo 2 ≤ rp.x.x2) && decide (rp.x.x2 ≤ 3) &&
  decide (lo 3 ≤ rp.x.x3) && decide (rp.x.x3 ≤ 3)

/-- Exact `O(1)` translation- and orientation-invariant pairwise cleanliness predicate for `k1, k2 ∈ {1, 2, 3}`. -/
@[inline] def z4PairCleanFast (i j : Fin 5) (k1 k2 : Fin 4) : Bool :=
  k1 == 2 || k2 == 2 || k1 != k2 || (i == 1 && j == 2) || (i == 3 && j == 4)

@[inline] def z4EdgeEq (a b : Z4Edge) : Bool :=
  a.μ.val == b.μ.val &&
  a.s.x0 == b.s.x0 && a.s.x1 == b.s.x1 && a.s.x2 == b.s.x2 && a.s.x3 == b.s.x3

def z4Mem (e : Z4Edge) : List Z4Edge → Bool
  | [] => false
  | x :: xs => z4EdgeEq x e || z4Mem e xs

def z4B2Pick (next : Z4EdgePlaq → List Z4Edge → Bool) (fn : List Z4Edge) (q : Z4EdgePlaq) : Option (Fin 4) :=
  if !z4Mem (z4EPEdge q 2) fn && next (z4Rebase q 2) fn then some 2
  else if !z4Mem (z4EPEdge q 1) fn && next (z4Rebase q 1) fn then some 1
  else if !z4Mem (z4EPEdge q 3) fn && next (z4Rebase q 3) fn then some 3
  else none

def z4B2Step (next : Z4EdgePlaq → List Z4Edge → Bool) (rp : Z4EdgePlaq) (forb : List Z4Edge) : Bool :=
  if !z4StarInBoxFast rp then false
  else
    let fn := forb ++ z4EPEdges rp
    let q0 := z4StarPlaq rp 1; let q1 := z4StarPlaq rp 2; let q2 := z4StarPlaq rp 3
    let q3 := z4StarPlaq rp 4; let q4 := z4StarPlaq rp 5
    match z4B2Pick next fn q0, z4B2Pick next fn q1, z4B2Pick next fn q2, z4B2Pick next fn q3, z4B2Pick next fn q4 with
    | some k0, some k1, some k2, some k3, some k4 =>
      z4PairCleanFast 0 1 k0 k1 && z4PairCleanFast 0 2 k0 k2 && z4PairCleanFast 0 3 k0 k3 && z4PairCleanFast 0 4 k0 k4 &&
      z4PairCleanFast 1 2 k1 k2 && z4PairCleanFast 1 3 k1 k3 && z4PairCleanFast 1 4 k1 k4 &&
      z4PairCleanFast 2 3 k2 k3 && z4PairCleanFast 2 4 k2 k4 &&
      z4PairCleanFast 3 4 k3 k4
    | _, _, _, _, _ => false

/-- Hereditary finite-depth `B₂` recursion cleanliness & `[-3, 4]⁴` box certificate (pure structural `Nat.rec`). -/
def z4B2Valid : Nat → Z4EdgePlaq → List Z4Edge → Bool
  | 0 => fun rp _ => z4StarInBoxFast rp
  | d + 1 => z4B2Step (z4B2Valid d)

/-- Pure-integer exact witness checker for the 3-step `B₁` shadow recursion (`S = 10⁶`, `DEN = 1.8 × 10¹⁴`). -/
def checkB1H0 (h1 ek0N ek02N bcent bS : Int) : Bool :=
  let den : Int := 180000000000000
  let s : Int := 1000000
  (9 * h1 * den ≥ 4 * ek0N * s &&
    (9 * h1 * den - 4 * ek0N * s) ^ 2 * 9000000000 ≥ 81 * 388 * ek02N * den * bcent * bS * s * s) ||
  (2 * h1 * den ≥ ek0N * s &&
    (2 * h1 * den - ek0N * s) ^ 2 * 9000000000 ≥ 4 * 337 * ek02N * den * bcent * bS * s * s)

def checkB1H (hn hp bcent bS : Int) : Bool :=
  let s : Int := 1000000
  (9 * hn ≥ 4 * hp && (9 * hn - 4 * hp) ^ 2 * 90000000000 ≥ 81 * 388 * 7 * hp * s * bcent * bS) ||
  (2 * hn ≥ hp && (2 * hn - hp) ^ 2 * 90000000000 ≥ 4 * 337 * 7 * hp * s * bcent * bS)

def checkB1O (ok hk bcent bS : Int) : Bool :=
  let s : Int := 1000000
  18 * ok ≥ hk && (18 * ok - hk) ^ 2 * 90000000000 ≥ 324 * 243 * 7 * hk * s * bcent * bS

def checkB1Witness (bcent : Nat) (ek0N ek02N b1S bS h1 h2 h3 o1 o2 o3 s3 s2 s1 b3 b2 : Int) : Bool :=
  let bc : Int := Int.ofNat bcent
  let den : Int := 180000000000000
  let s : Int := 1000000
  (h1 ≥ 0 && h2 ≥ 0 && h3 ≥ 0 && o1 ≥ 0 && o2 ≥ 0 && o3 ≥ 0 &&
   s3 ≥ 0 && s2 ≥ 0 && s1 ≥ 0 && b3 ≥ 0 && b2 ≥ 0 && bS ≥ 0 && ek0N ≥ 0 && ek02N ≥ 0) &&
  checkB1H0 h1 ek0N ek02N bc bS &&
  checkB1H h2 h1 bc bS &&
  checkB1H h3 h2 bc bS &&
  checkB1O o1 h1 bc bS &&
  checkB1O o2 h2 bc bS &&
  checkB1O o3 h3 bc bS &&
  (s3 * s3 * 5400000000 ≥ 17 * 7 * h2 * bc * bS * s) &&
  (b3 * 54000000 ≥ 7 * bc * bS * s ||
    b3 * 36000000 * 54000000 ≥ bc * bc * (54000000 * (17 * h2 + 500 * o3 + 750 * s3) + 1125 * 7 * bc * bS * s)) &&
  (s2 * s2 * 100 ≥ 17 * h1 * b3) &&
  (b2 * 54000000 ≥ 7 * bc * bS * s ||
    b2 * 36000000 ≥ bc * bc * (17 * h1 + 500 * o2 + 1125 * b3 + 750 * s2)) &&
  (s1 * s1 * 100 * den ≥ 17 * ek0N * b2 * s) &&
  (b1S * 500 * s * den ≥ bc * bc * (17 * ek0N * s + (500 * o1 + 1125 * b2 + 750 * s1) * den))

/-- Exact pure-integer global AM-GM check for `rad0 + rad1 * P_3 ≥ √(0.1944 E[k_0²] β P_3)` on ALL `P_3 ≥ 0`:
    since `rad0, rad1 ≥ 0`, `(rad0 + rad1 * P_3)² ≥ 4 * rad0 * rad1 * P_3`, so
    `4 * rad0 * rad1 ≥ 0.1944 * E[k_0²] * β` implies the inequality uniformly for every `P_3 ≥ 0`! -/
def checkRadWitness (bcent : Nat) (ek02N aS bS rad0S rad1S : Int) : Bool :=
  let bc : Int := Int.ofNat bcent
  let den : Int := 180000000000000
  0 ≤ aS && aS ≤ bS && 0 ≤ ek02N && 0 ≤ rad0S && 0 ≤ rad1S &&
  4 * rad0S * rad1S * 1000000 * den ≥ 1944 * ek02N * bc * (72000 * 72000)

/-- Exact pure-integer AM-GM check for Depth-(2,1) `|R_{0,0}| ≤ cCst + cSlp * P_3`. -/
def checkD21AMGM (bcent : Nat) (cCstS cSlpS : Int) : Bool :=
  let bc : Int := Int.ofNat bcent
  let b3 := bc * bc * bc
  let b4 := b3 * bc
  -- cLin = (5695 * 100 * b3 + 10731 * b4) / 10^12; cSgl = (40 * b3) / 10^10
  -- Multiply (cSlp - cLin) by 72000 * 10^12 = 72 * 10^15:
  let diffN : Int := cSlpS * 1000000000000 - 72000 * (569500 * b3 + 10731 * b4)
  -- 4 * (cCstS/72000) * (diffN / (72000 * 10^12)) >= (40*b3 / 10^10)^2 * (bc / 100) = 1600 * b3^2 * bc / 10^22
  -- Multiply both sides by 72000^2 * 10^22:
  -- 4 * cCstS * diffN * 10^10 >= 1600 * b3^2 * bc * 72000^2!
  bcent ≤ 120 && 0 ≤ cCstS && 0 ≤ diffN &&
  4 * cCstS * diffN * 10000000000 ≥ 1600 * b3 * b3 * bc * (72000 * 72000)

/-- All `6` canonical `(opp/orth, ke ∈ {1, 2, 3})` neighbors of `z4P0` are hereditarily depth-3 `B₂`-valid inside `[-3, 4]⁴`! -/
theorem z4B2Valid_all_six_canonical :
    z4B2Valid 3 (z4Rebase (z4StarPlaq z4P0 1) 1) (z4EPEdges z4P0) = true ∧
    z4B2Valid 3 (z4Rebase (z4StarPlaq z4P0 1) 2) (z4EPEdges z4P0) = true ∧
    z4B2Valid 3 (z4Rebase (z4StarPlaq z4P0 1) 3) (z4EPEdges z4P0) = true ∧
    z4B2Valid 3 (z4Rebase (z4StarPlaq z4P0 2) 1) (z4EPEdges z4P0) = true ∧
    z4B2Valid 3 (z4Rebase (z4StarPlaq z4P0 2) 2) (z4EPEdges z4P0) = true ∧
    z4B2Valid 3 (z4Rebase (z4StarPlaq z4P0 2) 3) (z4EPEdges z4P0) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

noncomputable section

/-! ### 4B. Universal `(2M)⁴` (`M ≥ 4`) Embedding, Rebase, Star-Ktot, & 3-Step `B₁` Shadow Recursion -/

def embedSite (M : ℕ+) (s : Z4Site) : Site (evenSide M) :=
  fun a => ((s.coord a : Int) : ZMod (evenSide M).val)

def embedEdge (M : ℕ+) (e : Z4Edge) : Site (evenSide M) × Axis :=
  (embedSite M e.s, e.μ)

def z4EPVal (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (ep : Z4EdgePlaq) : G3 :=
  plaqAtEdge U (embedSite M ep.x) ep.μ ep.ν ep.negDir

def z4RebaseG (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (ep : Z4EdgePlaq) (k : Fin 4) : G3 :=
  if ep.negDir then
    match k with
    | 0 => 1
    | 1 => (U (embedEdge M (z4EPEdge ep 3)))⁻¹ * U (embedEdge M (z4EPEdge ep 2))
    | 2 => (U (embedEdge M (z4EPEdge ep 3)))⁻¹
    | 3 => U (embedEdge M (z4EPEdge ep 0)) * (U (embedEdge M (z4EPEdge ep 1)))⁻¹ * (U (embedEdge M (z4EPEdge ep 2)))⁻¹
  else
    match k with
    | 0 => 1
    | 1 => U (embedEdge M (z4EPEdge ep 0))
    | 2 => U (embedEdge M (z4EPEdge ep 3))
    | 3 => 1

lemma embedSite_step_pos (M : ℕ+) (s : Z4Site) (μ : Axis) :
    embedSite M (z4Step s μ 1) = embedSite M s + Pi.single μ 1 := by
  funext a; simp only [embedSite, Pi.add_apply]
  match μ, a with
  | 0, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_one]
  | 0, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 0), add_zero]
  | 0, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 0), add_zero]
  | 0, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 0), add_zero]
  | 1, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 1), add_zero]
  | 1, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_one]
  | 1, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1), add_zero]
  | 1, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1), add_zero]
  | 2, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 2), add_zero]
  | 2, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), add_zero]
  | 2, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_one]
  | 2, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 2), add_zero]
  | 3, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 3), add_zero]
  | 3, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3), add_zero]
  | 3, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3), add_zero]
  | 3, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_one]

lemma embedSite_step_neg (M : ℕ+) (s : Z4Site) (μ : Axis) :
    embedSite M (z4Step s μ (-1)) = embedSite M s - Pi.single μ 1 := by
  funext a; simp only [embedSite, Pi.sub_apply]
  match μ, a with
  | 0, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_neg, Int.cast_one, sub_eq_add_neg]
  | 0, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 0), sub_zero]
  | 0, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 0), sub_zero]
  | 0, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 0), sub_zero]
  | 1, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 1), sub_zero]
  | 1, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_neg, Int.cast_one, sub_eq_add_neg]
  | 1, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1), sub_zero]
  | 1, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1), sub_zero]
  | 2, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 2), sub_zero]
  | 2, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), sub_zero]
  | 2, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_neg, Int.cast_one, sub_eq_add_neg]
  | 2, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 2), sub_zero]
  | 3, 0 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 3), sub_zero]
  | 3, 1 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3), sub_zero]
  | 3, 2 => simp only [z4Step, Z4Site.coord, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3), sub_zero]
  | 3, 3 => simp only [z4Step, Z4Site.coord, Pi.single_eq_same, Int.cast_add, Int.cast_neg, Int.cast_one, sub_eq_add_neg]

lemma zmod_intCast_ne_zero_of_abs_lt_8 {M : ℕ+} (hM : 4 ≤ M.val) {d : Int}
    (hne : d ≠ 0) (hlo : -7 ≤ d) (hhi : d ≤ 7) :
    (d : ZMod (evenSide M).val) ≠ 0 := by
  intro h0
  have hdvd : ((evenSide M).val : Int) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d (evenSide M).val).mp h0
  have hnat : (evenSide M).val ∣ d.natAbs := Int.natCast_dvd.mp hdvd
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hne
  have hle : (evenSide M).val ≤ d.natAbs := Nat.le_of_dvd hpos hnat
  have heven : (evenSide M).val = 2 * M.val := rfl
  omega

lemma embedSite_ne_of_inBox {M : ℕ+} (hM : 4 ≤ M.val) {a b : Z4Site}
    (ha : z4InBox a = true) (hb : z4InBox b = true) (hne : a ≠ b) :
    embedSite M a ≠ embedSite M b := by
  intro heq
  have hcoord (μ : Axis) : a.coord μ = b.coord μ := by
    by_contra hne_c
    have h0 : ((a.coord μ - b.coord μ : Int) : ZMod (evenSide M).val) = 0 := by
      have h1 := congrFun heq μ; dsimp only [embedSite] at h1
      rw [Int.cast_sub, h1, sub_self]
    have hbox : -7 ≤ a.coord μ - b.coord μ ∧ a.coord μ - b.coord μ ≤ 7 := by
      simp only [z4InBox, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      match μ with
      | 0 => simp only [Z4Site.coord]; omega
      | 1 => simp only [Z4Site.coord]; omega
      | 2 => simp only [Z4Site.coord]; omega
      | 3 => simp only [Z4Site.coord]; omega
    exact zmod_intCast_ne_zero_of_abs_lt_8 hM (sub_ne_zero.mpr hne_c) hbox.1 hbox.2 h0
  apply hne
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
  simp only [Z4Site.coord] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3; rfl

lemma z4_contains_false_iff {l : List Z4Edge} {e : Z4Edge} :
    l.contains e = false ↔ e ∉ l := by
  rw [List.contains_eq_mem, decide_eq_false_iff_not]

lemma embedEdge_ne_of_inBox {M : ℕ+} (hM : 4 ≤ M.val) {e1 e2 : Z4Edge}
    (h1 : z4InBox e1.s = true) (h2 : z4InBox e2.s = true) (hne : e1 ≠ e2) :
    embedEdge M e1 ≠ embedEdge M e2 := by
  intro heq
  rcases e1 with ⟨s1, μ1⟩; rcases e2 with ⟨s2, μ2⟩
  dsimp only at h1 h2
  rcases Prod.mk.inj heq with ⟨hs, hμ⟩
  subst hμ
  exact embedSite_ne_of_inBox hM h1 h2 (fun h => hne (by subst h; rfl)) hs

lemma z4EPVal_eq_edges (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (ep : Z4EdgePlaq) :
    z4EPVal M U ep =
      if ep.negDir then
        U (embedEdge M (z4EPEdge ep 0)) * (U (embedEdge M (z4EPEdge ep 1)))⁻¹ *
          (U (embedEdge M (z4EPEdge ep 2)))⁻¹ * U (embedEdge M (z4EPEdge ep 3))
      else
        U (embedEdge M (z4EPEdge ep 0)) * U (embedEdge M (z4EPEdge ep 1)) *
          (U (embedEdge M (z4EPEdge ep 2)))⁻¹ * (U (embedEdge M (z4EPEdge ep 3)))⁻¹ := by
  unfold z4EPVal plaqAtEdge z4EPEdge embedEdge
  cases ep.negDir <;> simp only [Bool.false_eq_true, ↓reduceIte, embedSite_step_pos, embedSite_step_neg]

lemma z4EPVal_continuous (M : ℕ+) (ep : Z4EdgePlaq) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => z4EPVal M U ep) := by
  have ca (k : Fin 4) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => U (embedEdge M (z4EPEdge ep k))) :=
    continuous_apply (embedEdge M (z4EPEdge ep k))
  have hrew : (fun U => z4EPVal M U ep) = fun U =>
      if ep.negDir then
        U (embedEdge M (z4EPEdge ep 0)) * (U (embedEdge M (z4EPEdge ep 1)))⁻¹ *
          (U (embedEdge M (z4EPEdge ep 2)))⁻¹ * U (embedEdge M (z4EPEdge ep 3))
      else
        U (embedEdge M (z4EPEdge ep 0)) * U (embedEdge M (z4EPEdge ep 1)) *
          (U (embedEdge M (z4EPEdge ep 2)))⁻¹ * (U (embedEdge M (z4EPEdge ep 3)))⁻¹ :=
    funext fun U => z4EPVal_eq_edges M U ep
  rw [hrew]; cases ep.negDir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (((ca 0).mul (ca 1)).mul (ContinuousInv.continuous_inv.comp (ca 2))).mul
      (ContinuousInv.continuous_inv.comp (ca 3))
  · simp only [↓reduceIte]
    exact (((ca 0).mul (ContinuousInv.continuous_inv.comp (ca 1))).mul
      (ContinuousInv.continuous_inv.comp (ca 2))).mul (ca 3)

lemma z4EPVal_indep {M : ℕ+} (hM : 4 ≤ M.val) {ep : Z4EdgePlaq} (hBox : z4EPInBox ep = true)
    {e : Z4Edge} (heBox : z4InBox e.s = true) (hnot : (z4EPEdges ep).contains e = false)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    z4EPVal M (Function.update U (embedEdge M e) u) ep = z4EPVal M U ep := by
  simp only [z4EPInBox, z4EPEdges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hBox
  rw [z4_contains_false_iff] at hnot
  simp only [z4EPEdges, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  have hne (k : Fin 4) : embedEdge M (z4EPEdge ep k) ≠ embedEdge M e := by
    match k with
    | 0 => exact embedEdge_ne_of_inBox hM hBox.1 heBox (Ne.symm hnot.1)
    | 1 => exact embedEdge_ne_of_inBox hM hBox.2.1 heBox (Ne.symm hnot.2.1)
    | 2 => exact embedEdge_ne_of_inBox hM hBox.2.2.1 heBox (Ne.symm hnot.2.2.1)
    | 3 => exact embedEdge_ne_of_inBox hM hBox.2.2.2 heBox (Ne.symm hnot.2.2.2)
  rw [z4EPVal_eq_edges, z4EPVal_eq_edges]
  cases ep.negDir <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne (hne 0),
      Function.update_of_ne (hne 1), Function.update_of_ne (hne 2), Function.update_of_ne (hne 3)]

lemma z4Rebase_eq (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (ep : Z4EdgePlaq) (k : Fin 4) :
    z4EPVal M U ep =
      z4RebaseG M U ep k *
        (if z4RebaseIsInv ep k then (z4EPVal M U (z4Rebase ep k))⁻¹ else z4EPVal M U (z4Rebase ep k)) *
        (z4RebaseG M U ep k)⁻¹ := by
  have hstep_cancel (s : Z4Site) (a : Axis) (d : Int) : z4Step (z4Step s a d) a (-d) = s := by
    rcases s with ⟨x0, x1, x2, x3⟩; match a with
    | 0 => simp [z4Step]
    | 1 => simp [z4Step]
    | 2 => simp [z4Step]
    | 3 => simp [z4Step]
  have hstep_comm (s : Z4Site) (a b : Axis) (d1 d2 : Int) :
      z4Step (z4Step s a d1) b d2 = z4Step (z4Step s b d2) a d1 := by
    rcases s with ⟨x0, x1, x2, x3⟩; match a, b with
    | 0, 0 => simp [z4Step]; omega
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp [z4Step]
    | 1, 1 => simp [z4Step]; omega
    | 2, 2 => simp [z4Step]; omega
    | 3, 3 => simp [z4Step]; omega
  rw [z4EPVal_eq_edges, z4EPVal_eq_edges]
  rcases ep with ⟨x, μ, ν, neg⟩
  cases neg <;> fin_cases k <;>
    simp only [z4Rebase, z4RebaseIsInv, z4RebaseG, z4EPEdge, Bool.false_eq_true, ↓reduceIte,
      hstep_cancel, hstep_comm, one_mul, mul_one, inv_one, mul_inv_rev, inv_inv, mul_assoc] <;>
    group

lemma z4RebaseG_continuous (M : ℕ+) (ep : Z4EdgePlaq) (k : Fin 4) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => z4RebaseG M U ep k) := by
  have ca (j : Fin 4) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => U (embedEdge M (z4EPEdge ep j))) :=
    continuous_apply (embedEdge M (z4EPEdge ep j))
  unfold z4RebaseG
  rcases ep with ⟨x, μ, ν, neg⟩
  match neg, k with
  | false, 0 => exact continuous_const
  | false, 1 => exact ca 0
  | false, 2 => exact ca 3
  | false, 3 => exact continuous_const
  | true, 0 => exact continuous_const
  | true, 1 => exact (ContinuousInv.continuous_inv.comp (ca 3)).mul (ca 2)
  | true, 2 => exact ContinuousInv.continuous_inv.comp (ca 3)
  | true, 3 => exact ((ca 0).mul (ContinuousInv.continuous_inv.comp (ca 1))).mul (ContinuousInv.continuous_inv.comp (ca 2))

lemma z4Rebase_mu_ne_nu {ep : Z4EdgePlaq} (hμν : ep.μ ≠ ep.ν) (k : Fin 4) :
    (z4Rebase ep k).μ ≠ (z4Rebase ep k).ν := by
  rcases ep with ⟨x, μ, ν, neg⟩; dsimp only at hμν ⊢
  match neg, k with
  | false, 0 => exact hμν
  | false, 1 => exact hμν.symm
  | false, 2 => exact hμν
  | false, 3 => exact hμν.symm
  | true, 0 => exact hμν
  | true, 1 => exact hμν.symm
  | true, 2 => exact hμν
  | true, 3 => exact hμν.symm

lemma z4Rebase_baseEdge (ep : Z4EdgePlaq) (k : Fin 4) :
    z4EPEdge (z4Rebase ep k) 0 = z4EPEdge ep k := by
  rcases ep with ⟨x, μ, ν, neg⟩
  cases neg <;> match k with
  | 0 | 1 | 2 | 3 => rfl

lemma z4RebaseGEdges_subset_and_ne {ep : Z4EdgePlaq} (hμν : ep.μ ≠ ep.ν) (k : Fin 4) :
    ∀ e ∈ z4RebaseGEdges ep k, e ∈ z4EPEdges ep ∧ e ≠ z4EPEdge ep k := by
  have hstep_ne (s : Z4Site) (a : Axis) : z4Step s a 1 ≠ s := by
    intro h; rcases s with ⟨x0, x1, x2, x3⟩; match a with
    | 0 => simp [z4Step] at h
    | 1 => simp [z4Step] at h
    | 2 => simp [z4Step] at h
    | 3 => simp [z4Step] at h
  have hstep_comm (s : Z4Site) (a b : Axis) : z4Step (z4Step s a 1) b (-1) = z4Step (z4Step s b (-1)) a 1 := by
    rcases s with ⟨x0, x1, x2, x3⟩; match a, b with
    | 0, 0 => simp [z4Step]
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp [z4Step]
    | 1, 1 => simp [z4Step]
    | 2, 2 => simp [z4Step]
    | 3, 3 => simp [z4Step]
  intro e he
  cases hneg : ep.negDir <;> fin_cases k <;>
    simp only [z4RebaseGEdges, z4EPEdges, hneg, Bool.false_eq_true, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at he ⊢
  · rcases he with rfl
    exact ⟨Or.inl rfl, fun h => hμν (by simpa [z4EPEdge, hneg] using congrArg Z4Edge.μ h)⟩
  · rcases he with rfl
    exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => hμν.symm (by simpa [z4EPEdge, hneg] using congrArg Z4Edge.μ h)⟩
  · rcases he with rfl | rfl
    · refine ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => ?_⟩
      have hs := congrArg Z4Edge.s h
      simp only [z4EPEdge, hneg, ↓reduceIte, hstep_comm] at hs
      exact hstep_ne (z4Step ep.x ep.ν (-1)) ep.μ hs.symm
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => hμν (by simpa [z4EPEdge, hneg] using congrArg Z4Edge.μ h)⟩
  · rcases he with rfl
    exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => hμν.symm (by simpa [z4EPEdge, hneg] using congrArg Z4Edge.μ h)⟩
  · rcases he with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, fun h => hμν (by simpa [z4EPEdge, hneg] using congrArg Z4Edge.μ h)⟩
    · refine ⟨Or.inr (Or.inl rfl), fun h => ?_⟩
      have hs := congrArg Z4Edge.s h
      simp only [z4EPEdge, hneg, ↓reduceIte, hstep_comm] at hs
      exact hstep_ne (z4Step ep.x ep.ν (-1)) ep.μ hs
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => hμν (by simpa [z4EPEdge, hneg] using congrArg Z4Edge.μ h)⟩

lemma z4RebaseG_indep_of_not_mem {M : ℕ+} (hM : 4 ≤ M.val) {ep : Z4EdgePlaq} (hBox : z4EPInBox ep = true)
    (k : Fin 4) {e : Z4Edge} (heBox : z4InBox e.s = true)
    (hnot : ∀ e' ∈ z4RebaseGEdges ep k, e' ≠ e)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    z4RebaseG M (Function.update U (embedEdge M e) u) ep k = z4RebaseG M U ep k := by
  simp only [z4EPInBox, z4EPEdges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hBox
  have hne0 (h : z4EPEdge ep 0 ≠ e) : embedEdge M (z4EPEdge ep 0) ≠ embedEdge M e :=
    embedEdge_ne_of_inBox hM hBox.1 heBox h
  have hne1 (h : z4EPEdge ep 1 ≠ e) : embedEdge M (z4EPEdge ep 1) ≠ embedEdge M e :=
    embedEdge_ne_of_inBox hM hBox.2.1 heBox h
  have hne2 (h : z4EPEdge ep 2 ≠ e) : embedEdge M (z4EPEdge ep 2) ≠ embedEdge M e :=
    embedEdge_ne_of_inBox hM hBox.2.2.1 heBox h
  have hne3 (h : z4EPEdge ep 3 ≠ e) : embedEdge M (z4EPEdge ep 3) ≠ embedEdge M e :=
    embedEdge_ne_of_inBox hM hBox.2.2.2 heBox h
  unfold z4RebaseG
  cases hneg : ep.negDir <;> fin_cases k <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Function.update_of_ne (hne0 (hnot _ (by simp [z4RebaseGEdges, hneg])))]
  · rw [Function.update_of_ne (hne3 (hnot _ (by simp [z4RebaseGEdges, hneg])))]
  · rw [Function.update_of_ne (hne3 (hnot _ (by simp [z4RebaseGEdges, hneg]))),
      Function.update_of_ne (hne2 (hnot _ (by simp [z4RebaseGEdges, hneg])))]
  · rw [Function.update_of_ne (hne3 (hnot _ (by simp [z4RebaseGEdges, hneg])))]
  · rw [Function.update_of_ne (hne0 (hnot _ (by simp [z4RebaseGEdges, hneg]))),
      Function.update_of_ne (hne1 (hnot _ (by simp [z4RebaseGEdges, hneg]))),
      Function.update_of_ne (hne2 (hnot _ (by simp [z4RebaseGEdges, hneg])))]

lemma z4RebaseG_indep_base {M : ℕ+} (hM : 4 ≤ M.val) {ep : Z4EdgePlaq} (hμν : ep.μ ≠ ep.ν)
    (hBox : z4EPInBox ep = true) (k : Fin 4) (heBox : z4InBox (z4EPEdge (z4Rebase ep k) 0).s = true)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    z4RebaseG M (Function.update U (embedEdge M (z4EPEdge (z4Rebase ep k) 0)) u) ep k = z4RebaseG M U ep k :=
  z4RebaseG_indep_of_not_mem hM hBox k heBox (fun e' hm => by
    have hne := (z4RebaseGEdges_subset_and_ne hμν k e' hm).2
    rwa [z4Rebase_baseEdge]) U u

lemma z4RebaseG_indep_of_ep_clean {M : ℕ+} (hM : 4 ≤ M.val) {ep : Z4EdgePlaq} (hμν : ep.μ ≠ ep.ν)
    (hBox : z4EPInBox ep = true) (k : Fin 4) {e : Z4Edge} (heBox : z4InBox e.s = true)
    (hnot : (z4EPEdges ep).contains e = false)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    z4RebaseG M (Function.update U (embedEdge M e) u) ep k = z4RebaseG M U ep k :=
  z4RebaseG_indep_of_not_mem hM hBox k heBox (fun e' hm hEq => by
    subst hEq; rw [z4_contains_false_iff] at hnot
    exact hnot (z4RebaseGEdges_subset_and_ne hμν k e' hm).1) U u

lemma z4RebaseG_indep_of_g_clean {M : ℕ+} (hM : 4 ≤ M.val) {ep : Z4EdgePlaq}
    (hBox : z4EPInBox ep = true) (k : Fin 4) {e : Z4Edge} (heBox : z4InBox e.s = true)
    (hnot : (z4RebaseGEdges ep k).contains e = false)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    z4RebaseG M (Function.update U (embedEdge M e) u) ep k = z4RebaseG M U ep k :=
  z4RebaseG_indep_of_not_mem hM hBox k heBox (fun e' hm hEq => by
    subst hEq; rw [z4_contains_false_iff] at hnot; exact hnot hm) U u

lemma z4EPInBox_mem {ep : Z4EdgePlaq} (h : z4EPInBox ep = true) {e : Z4Edge} (he : e ∈ z4EPEdges ep) :
    z4InBox e.s = true := by
  unfold z4EPInBox at h; exact List.all_eq_true.mp h e he

lemma z4EPInBox_base {ep : Z4EdgePlaq} (h : z4EPInBox ep = true) :
    z4InBox (z4EPEdge ep 0).s = true :=
  z4EPInBox_mem h (by unfold z4EPEdges; simp)

lemma z4Rebase_edges_mem (ep : Z4EdgePlaq) (k : Fin 4) (e : Z4Edge) :
    e ∈ z4EPEdges (z4Rebase ep k) ↔ e ∈ z4EPEdges ep := by
  have hstep_cancel (s : Z4Site) (a : Axis) (d : Int) : z4Step (z4Step s a d) a (-d) = s := by
    rcases s with ⟨x0, x1, x2, x3⟩; match a with
    | 0 => simp [z4Step] | 1 => simp [z4Step] | 2 => simp [z4Step] | 3 => simp [z4Step]
  have hstep_comm (s : Z4Site) (a b : Axis) (d1 d2 : Int) :
      z4Step (z4Step s a d1) b d2 = z4Step (z4Step s b d2) a d1 := by
    rcases s with ⟨x0, x1, x2, x3⟩; match a, b with
    | 0, 0 => simp [z4Step]; omega | 1, 1 => simp [z4Step]; omega
    | 2, 2 => simp [z4Step]; omega | 3, 3 => simp [z4Step]; omega
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp [z4Step]
  cases hneg : ep.negDir <;> fin_cases k <;>
    simp only [z4EPEdges, z4Rebase, z4EPEdge, hneg, Bool.false_eq_true, ↓reduceIte,
      hstep_cancel, hstep_comm, List.mem_cons, List.not_mem_nil, or_false] <;>
    tauto

lemma z4EPInBox_rebase_base {ep : Z4EdgePlaq} (h : z4EPInBox ep = true) (k : Fin 4) :
    z4InBox (z4EPEdge (z4Rebase ep k) 0).s = true :=
  z4EPInBox_mem h ((z4Rebase_edges_mem ep k _).mp (by unfold z4EPEdges; simp))

lemma z4AxisPerm_eq_axisPerm01 (μ ν a : Axis) : z4AxisPerm μ ν a = axisPerm01 μ ν a := by
  fin_cases μ <;> fin_cases ν <;> fin_cases a <;> decide

lemma z4StarPlaq_zero (ep : Z4EdgePlaq) : z4StarPlaq ep 0 = ep := by
  rcases ep with ⟨x, μ, ν, neg⟩; rfl

lemma z4StarPlaq_mu_ne_nu {ep : Z4EdgePlaq} (hμν : ep.μ ≠ ep.ν) (α : Fin 6) :
    (z4StarPlaq ep α).μ ≠ (z4StarPlaq ep α).ν := by
  rcases ep with ⟨x, μ, ν, neg⟩; dsimp only at hμν ⊢
  match α with
  | 0 => exact hμν
  | 1 => exact hμν
  | 2 =>
    change μ ≠ z4AxisPerm μ ν 2
    rw [z4AxisPerm_eq_axisPerm01]
    intro h; exact absurd ((axisPerm01 μ ν).injective ((axisPerm01_zero hμν).trans h)) (by decide : (0 : Axis) ≠ 2)
  | 3 =>
    change μ ≠ z4AxisPerm μ ν 2
    rw [z4AxisPerm_eq_axisPerm01]
    intro h; exact absurd ((axisPerm01 μ ν).injective ((axisPerm01_zero hμν).trans h)) (by decide : (0 : Axis) ≠ 2)
  | 4 =>
    change μ ≠ z4AxisPerm μ ν 3
    rw [z4AxisPerm_eq_axisPerm01]
    intro h; exact absurd ((axisPerm01 μ ν).injective ((axisPerm01_zero hμν).trans h)) (by decide : (0 : Axis) ≠ 3)
  | 5 =>
    change μ ≠ z4AxisPerm μ ν 3
    rw [z4AxisPerm_eq_axisPerm01]
    intro h; exact absurd ((axisPerm01 μ ν).injective ((axisPerm01_zero hμν).trans h)) (by decide : (0 : Axis) ≠ 3)

/-- Exact identification of all `6` star plaquettes `torusPlaq M (edgeDirSym ...) α` with `z4EPVal M U (z4StarPlaq ep α)`. -/
lemma torusPlaq_edgeDirSym_eq_z4StarPlaq {M : ℕ+} (ep : Z4EdgePlaq) (hμν : ep.μ ≠ ep.ν)
    (α : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) :
    torusPlaq M (edgeDirSym (embedSite M ep.x) ep.μ ep.ν ep.negDir U) α =
      z4EPVal M U (z4StarPlaq ep α) := by
  let x := embedSite M ep.x
  let σ := axisPerm01 ep.μ ep.ν
  have hs0 : σ 0 = ep.μ := axisPerm01_zero hμν
  have hs1 : σ 1 = ep.ν := axisPerm01_one hμν
  have hp0 : permSite σ (0 : Site (evenSide M)) = 0 := by funext a; rfl
  have hp_single (k : Axis) : permSite σ (Pi.single k 1 : Site (evenSide M)) = Pi.single (σ k) 1 := by
    simpa only [hp0, zero_add] using permSite_single σ (0 : Site (evenSide M)) k
  have hp_neg (k : Axis) : permSite σ (-Pi.single k 1 : Site (evenSide M)) = -Pi.single (σ k) 1 := by
    funext a; exact congrArg Neg.neg (congrFun (hp_single k) a)
  have hp_sub (k : Axis) : permSite σ (Pi.single 0 1 - Pi.single k 1 : Site (evenSide M)) =
      Pi.single (σ 0) 1 - Pi.single (σ k) 1 := by
    funext a; exact congrArg₂ HSub.hSub (congrFun (hp_single 0) a) (congrFun (hp_single k) a)
  have ha_sub (a : Axis) : Pi.single ep.μ 1 - Pi.single a 1 + x = x + Pi.single ep.μ 1 - Pi.single a 1 := by abel
  have ha_neg (a : Axis) : -Pi.single a 1 + x = x - Pi.single a 1 := by abel
  unfold edgeDirSym z4EPVal
  cases hneg : ep.negDir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change torusPlaq M (permConfig σ (shiftVec x U)) α = _
    match α with
    | 0 =>
      simp only [z4StarPlaq, hneg, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        Bool.false_eq_true, ↓reduceIte, hp0, hp_single, hs0, hs1, add_comm _ x, add_zero, mul_assoc, x]
    | 1 =>
      simp only [z4StarPlaq, hneg, Bool.not_false, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        ↓reduceIte, hp0, hp_neg, hp_sub, hs0, hs1, zero_add, ha_sub, ha_neg, mul_assoc, x]
    | 2 | 4 =>
      simp only [z4StarPlaq, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        z4AxisPerm_eq_axisPerm01, Bool.false_eq_true, ↓reduceIte, hp0, hp_single, hs0, add_comm _ x, add_zero, mul_assoc, x, σ]
    | 3 | 5 =>
      simp only [z4StarPlaq, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        z4AxisPerm_eq_axisPerm01, ↓reduceIte, hp0, hp_neg, hp_sub, hs0, zero_add, ha_sub, ha_neg, mul_assoc, x, σ]
  · simp only [↓reduceIte]
    change torusPlaq M (reflectConfig 1 (permConfig σ (shiftVec x U))) α = _
    have hrf := torusPlaq_reflect1 M (permConfig σ (shiftVec x U))
    match α with
    | 0 =>
      rw [hrf.1]
      simp only [z4StarPlaq, hneg, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply, ↓reduceIte,
        hp0, hp_neg, hp_sub, hs0, hs1, zero_add, ha_sub, ha_neg, mul_assoc, x]
    | 1 =>
      rw [hrf.2.1]
      simp only [z4StarPlaq, hneg, Bool.not_true, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        Bool.false_eq_true, ↓reduceIte, hp0, hp_single, hs0, hs1, add_comm _ x, add_zero, mul_assoc, x]
    | 2 =>
      rw [hrf.2.2.1]
      simp only [z4StarPlaq, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        z4AxisPerm_eq_axisPerm01, Bool.false_eq_true, ↓reduceIte, hp0, hp_single, hs0, add_comm _ x, add_zero, mul_assoc, x, σ]
    | 3 =>
      rw [hrf.2.2.2.1]
      simp only [z4StarPlaq, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        z4AxisPerm_eq_axisPerm01, ↓reduceIte, hp0, hp_neg, hp_sub, hs0, zero_add, ha_sub, ha_neg, mul_assoc, x, σ]
    | 4 =>
      rw [hrf.2.2.2.2.1]
      simp only [z4StarPlaq, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        z4AxisPerm_eq_axisPerm01, Bool.false_eq_true, ↓reduceIte, hp0, hp_single, hs0, add_comm _ x, add_zero, mul_assoc, x, σ]
    | 5 =>
      rw [hrf.2.2.2.2.2]
      simp only [z4StarPlaq, torusPlaq, torusStaple, plaqAtEdge, permConfig, shiftVec_apply,
        z4AxisPerm_eq_axisPerm01, ↓reduceIte, hp0, hp_neg, hp_sub, hs0, zero_add, ha_sub, ha_neg, mul_assoc, x, σ]

lemma edgeStarKtot_eq_z4StarPlaq {M : ℕ+} (ep : Z4EdgePlaq) (hμν : ep.μ ≠ ep.ν)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir =
      ∑ α : Fin 6, su3K (z4EPVal M U (z4StarPlaq ep α)) := by
  unfold edgeStarKtot
  exact Finset.sum_congr rfl fun α _ => by rw [torusPlaq_edgeDirSym_eq_z4StarPlaq ep hμν α U]

lemma z4StarInBox_imp_EPInBox {ep : Z4EdgePlaq} (h : z4StarInBox ep = true) (α : Fin 6) :
    z4EPInBox (z4StarPlaq ep α) = true := by
  simp only [z4StarInBox, z4StarEdges, List.all_append, Bool.and_eq_true] at h
  match α with
  | 0 => exact h.1.1.1.1.1
  | 1 => exact h.1.1.1.1.2
  | 2 => exact h.1.1.1.2
  | 3 => exact h.1.1.2
  | 4 => exact h.1.2
  | 5 => exact h.2

lemma z4StarInBox_imp_self {ep : Z4EdgePlaq} (h : z4StarInBox ep = true) : z4EPInBox ep = true := by
  simpa only [z4StarPlaq_zero] using z4StarInBox_imp_EPInBox h 0

lemma edgeStarKtot_indep_of_not_mem {M : ℕ+} (hM : 4 ≤ M.val) {ep : Z4EdgePlaq} (hμν : ep.μ ≠ ep.ν)
    (hBox : z4StarInBox ep = true) {e : Z4Edge} (heBox : z4InBox e.s = true)
    (hnot : (z4StarEdges ep).contains e = false)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    edgeStarKtot (Function.update U (embedEdge M e) u) (embedSite M ep.x) ep.μ ep.ν ep.negDir =
      edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir := by
  rw [edgeStarKtot_eq_z4StarPlaq ep hμν, edgeStarKtot_eq_z4StarPlaq ep hμν]
  refine Finset.sum_congr rfl fun α _ => congrArg su3K ?_
  have hnot_α : (z4EPEdges (z4StarPlaq ep α)).contains e = false := by
    rw [z4_contains_false_iff] at hnot ⊢
    simp only [z4StarEdges, List.mem_append, not_or] at hnot
    match α with
    | 0 => exact hnot.1.1.1.1.1
    | 1 => exact hnot.1.1.1.1.2
    | 2 => exact hnot.1.1.1.2
    | 3 => exact hnot.1.1.2
    | 4 => exact hnot.1.2
    | 5 => exact hnot.2
  exact z4EPVal_indep hM (z4StarInBox_imp_EPInBox hBox α) heBox hnot_α U u

/-- The universal shadow operator `S(ep; M_obs) = -(β/8) (1/3) Re Tr(E_{ep, M_obs} * K_tot(ep.baseEdge))` and its scaled second moment `B₂(ep; M_obs) = (16/9) E[S²]`. -/
def z4Shadow (M : ℕ+) (β : ℝ) (ep : Z4EdgePlaq)
    (M_obs : Configuration su3GaugeGroup (evenSide M) → M3)
    (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  -(β / 8 : ℝ) * ((su3MatrixSymE (z4EPVal M U ep) (M_obs U) *
    edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir).trace.re / 3)

def z4B2 (M : ℕ+) (β : ℝ) (ep : Z4EdgePlaq)
    (M_obs : Configuration su3GaugeGroup (evenSide M) → M3) : ℝ :=
  (16 / 9 : ℝ) * torusExpect M β (fun U => (z4Shadow M β ep M_obs U) ^ 2)

lemma z4Shadow_continuous (M : ℕ+) (β : ℝ) (ep : Z4EdgePlaq)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3} (cM : Continuous M_obs) :
    Continuous (z4Shadow M β ep M_obs) := by
  have cP := z4EPVal_continuous M ep
  have cU := su3Mat_continuous.comp cP
  have cSym : Continuous (fun U => su3MatrixSymE (z4EPVal M U ep) (M_obs U)) := by
    unfold su3MatrixSymE su3Em
    exact (((cU.mul cM).add (cM.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cM).matrix_trace)).div_const 3)).smul continuous_const)
  have cKt : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir) :=
    continuous_finsetSum _ fun γ _ => su3K_continuous.comp
      ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (embedSite M ep.x) ep.μ ep.ν ep.negDir))
  exact continuous_const.mul ((Complex.continuous_re.comp ((cSym.mul cKt).matrix_trace)).div_const 3)

/-- Exact identity `su3MatrixSymEAdj U (su3K U) = su3DerivK U (i K_U)` and pointwise self-force ceiling `(17/100) m`. -/
lemma su3MatrixSymE_mul_su3K_eq_derivK (U : G3) {M : M3} (hMs : star M = M) (hMt : M.trace = 0) :
    (su3MatrixSymE U M * su3K U).trace.re / 3 = (su3DerivK U (Complex.I • su3K U) * M).trace.re / 3 ∧
    ((su3MatrixSymE U M * su3K U).trace.re / 3) ^ 2 ≤ (17 / 100 : ℝ) * ((M * M).trace.re / 3) := by
  have hmat : su3MatrixSymEAdj U (su3K U) = su3DerivK U (Complex.I • su3K U) := by
    unfold su3MatrixSymEAdj su3DerivK su3Em
    have h1 : (-(1 / 2 : ℂ) * Complex.I) • ((Complex.I • su3K U) * su3Mat U + star (su3Mat U) * (Complex.I • su3K U)) =
        (1 / 2 : ℂ) • (su3K U * su3Mat U + star (su3Mat U) * su3K U) := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(1 / 2 : ℂ) * ((su3K U * su3Mat U) i j + (star (su3Mat U) * su3K U) i j)) * hI
    have h2 : (((Complex.I • su3K U) * su3Mat U).trace.im / 3 : ℝ) = (su3Mat U * su3K U).trace.re / 3 := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.I_mul, Matrix.trace_mul_comm]
    rw [h1, h2]
  have heq : (su3MatrixSymE U M * su3K U).trace.re / 3 = (su3DerivK U (Complex.I • su3K U) * M).trace.re / 3 := by
    rw [su3MatrixSymE_adjoint U hMt (su3K_trace U), hmat, Matrix.trace_mul_comm]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hr2 := su3_r2_eq_self_force_sq_and_le_17_100 U
  have hDK_st : star (su3DerivK U (Complex.I • su3K U)) = su3DerivK U (Complex.I • su3K U) := by
    rw [← hmat]; exact su3MatrixSymEAdj_star U (su3K_star U)
  have hcs := herm_trace_mul_cs (su3DerivK U (Complex.I • su3K U)) M hDK_st hMs
  have hM2_nn : 0 ≤ (M * M).trace.re / 3 := div_nonneg (herm_sq_trace_re_nonneg _ hMs) (by norm_num)
  nlinarith [hr2.2.1, hr2.2.2]

/-- Exact first-moment shadow SD identity for any rebased plaquette `(ep, k)` and `e_k`-independent `(φ, M_obs)`. -/
lemma z4Shadow_sd_rebase {M : ℕ+} (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (ep : Z4EdgePlaq) (hμν : ep.μ ≠ ep.ν) (hBox : z4EPInBox ep = true) (k : Fin 4)
    {φ : Configuration su3GaugeGroup (evenSide M) → ℝ} (cφ : Continuous φ)
    (hφ_indep : ∀ U u, φ (Function.update U (embedEdge M (z4EPEdge ep k)) u) = φ U)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3} (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U) (hM_tr : ∀ U, (M_obs U).trace = 0)
    (hM_indep : ∀ U u, M_obs (Function.update U (embedEdge M (z4EPEdge ep k)) u) = M_obs U) :
    let rp := z4Rebase ep k
    let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U ep k)) * M_obs U * su3Mat (z4RebaseG M U ep k)
    let sgn : ℝ := if z4RebaseIsInv ep k then -1 else 1
    torusExpect M β (fun U => φ U * ((su3K (z4EPVal M U ep) * M_obs U).trace.re / 3)) =
      sgn * torusExpect M β (fun U => φ U * z4Shadow M β rp M_c U) := by
  intro rp M_c sgn
  have heBox : z4InBox (z4EPEdge ep k).s = true := by
    simp only [z4EPInBox, z4EPEdges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hBox
    fin_cases k
    · exact hBox.1
    · exact hBox.2.1
    · exact hBox.2.2.1
    · exact hBox.2.2.2
  have hg_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      z4RebaseG M (Function.update U (embedEdge M (z4EPEdge ep k)) u) ep k = z4RebaseG M U ep k :=
    z4RebaseG_indep_of_not_mem hM hBox k heBox (fun e' he' => (z4RebaseGEdges_subset_and_ne hμν k e' he').2) U u
  have hbase_eq : embedEdge M (z4EPEdge ep k) = (embedSite M rp.x, rp.μ) := by
    rw [← z4Rebase_baseEdge ep k]; unfold z4EPEdge embedEdge; cases rp.negDir <;> rfl
  let N (U : Configuration su3GaugeGroup (evenSide M)) : M3 := ((φ U : ℝ) : ℂ) • M_c U
  have cG := z4RebaseG_continuous M ep k
  have cMc : Continuous M_c :=
    ((continuous_star.comp (su3Mat_continuous.comp cG)).mul cM).mul (su3Mat_continuous.comp cG)
  have cN : Continuous N := (Complex.continuous_ofReal.comp cφ).smul cMc
  have hMc_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M_c U) = M_c U := by
    dsimp only [M_c]; rw [star_mul, star_mul, star_star, hM_star, Matrix.mul_assoc]
  have hMc_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M_c U).trace = 0 := by
    dsimp only [M_c]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hM_tr]
  have hN_star (U : Configuration su3GaugeGroup (evenSide M)) : star (N U) = N U := by
    dsimp only [N]; rw [star_smul, hMc_star]; simp
  have hN_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      N (Function.update U (embedSite M rp.x, rp.μ) u) = N U := by
    dsimp only [N, M_c]; rw [← hbase_eq, hφ_indep, hg_indep, hM_indep]
  have hptL (U : Configuration su3GaugeGroup (evenSide M)) :
      φ U * ((su3K (z4EPVal M U ep) * M_obs U).trace.re / 3) =
        sgn * su3Km (plaqAtEdge U (embedSite M rp.x) rp.μ rp.ν rp.negDir) (N U) := by
    have hK_eq : (su3K (z4EPVal M U ep) * M_obs U).trace.re / 3 = sgn * su3Km (z4EPVal M U rp) (M_c U) := by
      rw [z4Rebase_eq M U ep k]
      dsimp only [sgn, rp, M_c]
      cases hinv : z4RebaseIsInv ep k
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [su3K_conj, su3Km_eq_trace_K _ (hMc_star U) (hMc_tr U)]
        congr 1; congr 1
        calc (su3Mat (z4RebaseG M U ep k) * su3K (z4EPVal M U (z4Rebase ep k)) *
              star (su3Mat (z4RebaseG M U ep k)) * M_obs U).trace
            = (su3K (z4EPVal M U (z4Rebase ep k)) * star (su3Mat (z4RebaseG M U ep k)) *
                M_obs U * su3Mat (z4RebaseG M U ep k)).trace := by
                  rw [Matrix.mul_assoc (su3Mat (z4RebaseG M U ep k)),
                    Matrix.mul_assoc (su3Mat (z4RebaseG M U ep k)),
                    Matrix.trace_mul_comm (su3Mat (z4RebaseG M U ep k))]
          _ = _ := by dsimp only [M_c]; simp only [Matrix.mul_assoc]
      · simp only [↓reduceIte, neg_one_mul]
        exact su3Km_conj_inv (z4RebaseG M U ep k) (z4EPVal M U (z4Rebase ep k)) (hM_star U) (hM_tr U)
    rw [hK_eq]
    have hsmul : su3Km (z4EPVal M U rp) (N U) = φ U * su3Km (z4EPVal M U rp) (M_c U) := by
      dsimp only [N]; unfold su3Km
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    change φ U * (sgn * su3Km (z4EPVal M U rp) (M_c U)) = sgn * su3Km (z4EPVal M U rp) (N U)
    rw [hsmul]; ring
  have hsd := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rp.x) (z4Rebase_mu_ne_nu hμν k) rp.negDir cN hN_star hN_indep).1
  have hptR (U : Configuration su3GaugeGroup (evenSide M)) :
      -(β / 8 : ℝ) * ((su3MatrixSymE (plaqAtEdge U (embedSite M rp.x) rp.μ rp.ν rp.negDir) (N U) *
          edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3) =
        φ U * z4Shadow M β rp M_c U := by
    have hsym_smul : su3MatrixSymE (z4EPVal M U rp) (N U) = ((φ U : ℝ) : ℂ) • su3MatrixSymE (z4EPVal M U rp) (M_c U) := by
      dsimp only [N]; unfold su3MatrixSymE su3Em
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← smul_add, smul_comm, smul_sub]
      congr 1; ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div]; ring
    change -(β / 8 : ℝ) * ((su3MatrixSymE (z4EPVal M U rp) (N U) *
        edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3) = _
    rw [hsym_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold z4Shadow; ring
  have hL : (fun U => φ U * ((su3K (z4EPVal M U ep) * M_obs U).trace.re / 3)) =
      fun U => sgn * su3Km (plaqAtEdge U (embedSite M rp.x) rp.μ rp.ν rp.negDir) (N U) := funext hptL
  rw [hL, torusExpect_const_mul, hsd, ← torusExpect_const_mul M β (-(β / 8 : ℝ))]
  congr 1; exact congrArg (torusExpect M β) (funext hptR)

/-- Exact base bound `z4B2 M β rp M_obs ≤ (14/15) β P_3` whenever pointwise `(M_obs²) / 3 ≤ 7/10`. -/
lemma z4B2_base_le (M : ℕ+) {β : ℝ} (_hβ : 0 ≤ β) (rp : Z4EdgePlaq)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3} (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U)
    (hM_le : ∀ U, (M_obs U * M_obs U).trace.re / 3 ≤ 7 / 10) :
    z4B2 M β rp M_obs ≤ (14 / 15 : ℝ) * β * torusP3 M β := by
  have cKt : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir) :=
    continuous_finsetSum _ fun γ _ => su3K_continuous.comp
      ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (embedSite M rp.x) rp.μ rp.ν rp.negDir))
  have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
      (z4Shadow M β rp M_obs U) ^ 2 ≤
        (β ^ 2 / 64 : ℝ) * (7 / 10 : ℝ) *
          ((edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir *
            edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3) := by
    have hE_st := su3MatrixSymE_star (z4EPVal M U rp) (hM_star U)
    have hK_st : star (edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir) =
        edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir := by
      unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
    have hcs := herm_trace_mul_cs (su3MatrixSymE (z4EPVal M U rp) (M_obs U))
      (edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir) hE_st hK_st
    have hE_le := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rp) (hM_star U)
    have hK2_nn : 0 ≤ (edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir *
        edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3 :=
      div_nonneg (herm_sq_trace_re_nonneg _ hK_st) (by norm_num)
    have hE2_le : (su3MatrixSymE (z4EPVal M U rp) (M_obs U) * su3MatrixSymE (z4EPVal M U rp) (M_obs U)).trace.re / 3 ≤
        7 / 10 := by linarith [hE_le.1, hE_le.2.2, hM_le U]
    have hsq1 : ((su3MatrixSymE (z4EPVal M U rp) (M_obs U) *
          edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3) ^ 2 ≤
        (7 / 10 : ℝ) * ((edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir *
          edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3) := by nlinarith
    unfold z4Shadow
    have hrew : (-(β / 8 : ℝ) * ((su3MatrixSymE (z4EPVal M U rp) (M_obs U) *
          edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3)) ^ 2 =
        (β ^ 2 / 64 : ℝ) * ((su3MatrixSymE (z4EPVal M U rp) (M_obs U) *
          edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3) ^ 2 := by ring
    rw [hrew]; nlinarith [sq_nonneg β]
  have hmono := torusExpect_mono M β
    (F := fun U => (z4Shadow M β rp M_obs U) ^ 2)
    (G := fun U => ((β ^ 2 / 64 : ℝ) * (7 / 10 : ℝ)) *
      ((edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir *
        edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3))
    ((z4Shadow_continuous M β rp cM).pow 2)
    (continuous_const.mul ((Complex.continuous_re.comp ((cKt.mul cKt).matrix_trace)).div_const 3)) hpt
  rw [torusExpect_const_mul] at hmono
  have hforce := torusExpect_edge_force_sq M β (embedSite M rp.x) rp.μ rp.ν rp.negDir
  unfold z4B2
  calc (16 / 9 : ℝ) * torusExpect M β (fun U => (z4Shadow M β rp M_obs U) ^ 2)
      ≤ (16 / 9 : ℝ) * ((β ^ 2 / 64 : ℝ) * (7 / 10 : ℝ) *
          torusExpect M β (fun U => (edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir *
            edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3)) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (7 / 360 : ℝ) * β * (β * torusExpect M β (fun U =>
          (edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir *
            edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3)) := by ring
    _ = (7 / 360 : ℝ) * β * (48 * torusP3 M β) := by rw [← hforce]
    _ = (14 / 15 : ℝ) * β * torusP3 M β := by ring

lemma z4TakeGoodK_mem {limit : Nat} {f : Fin 4 → Bool} {k : Fin 4}
    (hk : k ∈ z4TakeGoodK limit f) : f k = true := by
  unfold z4TakeGoodK at hk
  suffices ∀ (xs : List (Fin 4)) (n : Nat), k ∈ z4TakeGoodK.go f xs n → f k = true from this _ _ hk
  intro xs; induction xs with
  | nil => intro n h; cases n <;> simp [z4TakeGoodK.go] at h
  | cons a rest ih =>
    intro n h; cases n with
    | zero => simp [z4TakeGoodK.go] at h
    | succ m =>
      simp only [z4TakeGoodK.go] at h
      split_ifs at h with hfa
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact hfa
        · exact ih m hrest
      · exact ih (m + 1) h

private lemma z4EdgeEq_iff (a b : Z4Edge) : z4EdgeEq a b = true ↔ a = b := by
  rcases a with ⟨⟨a0, a1, a2, a3⟩, μa⟩; rcases b with ⟨⟨b0, b1, b2, b3⟩, μb⟩
  simp only [z4EdgeEq, Bool.and_eq_true, beq_iff_eq, Z4Edge.mk.injEq, Z4Site.mk.injEq, Fin.ext_iff]
  tauto

private lemma z4Mem_eq_contains (e : Z4Edge) (l : List Z4Edge) : z4Mem e l = l.contains e := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [z4Mem, List.contains_cons, ih]
    congr 1
    exact Bool.eq_iff_iff.mpr (by rw [z4EdgeEq_iff, beq_iff_eq]; exact eq_comm)

private def z4AddSite (a b : Z4Site) : Z4Site := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
private def z4ShiftEdge (x : Z4Site) (e : Z4Edge) : Z4Edge := ⟨z4AddSite x e.s, e.μ⟩
private def z4ShiftPlaq (x : Z4Site) (ep : Z4EdgePlaq) : Z4EdgePlaq := ⟨z4AddSite x ep.x, ep.μ, ep.ν, ep.negDir⟩

private lemma z4ShiftPlaq_origin (rp : Z4EdgePlaq) :
    z4ShiftPlaq rp.x ⟨z4Origin, rp.μ, rp.ν, rp.negDir⟩ = rp := by
  rcases rp with ⟨⟨x0, x1, x2, x3⟩, μ, ν, neg⟩
  simp [z4ShiftPlaq, z4AddSite, z4Origin]

private lemma z4Step_add (x s : Z4Site) (μ : Axis) (d : Int) :
    z4Step (z4AddSite x s) μ d = z4AddSite x (z4Step s μ d) := by
  fin_cases μ <;> simp [z4Step, z4AddSite, Int.add_assoc]

private lemma z4EPEdge_shift (x : Z4Site) (ep : Z4EdgePlaq) (k : Fin 4) :
    z4EPEdge (z4ShiftPlaq x ep) k = z4ShiftEdge x (z4EPEdge ep k) := by
  cases h : ep.negDir <;> fin_cases k <;> simp [z4EPEdge, z4ShiftPlaq, z4ShiftEdge, z4Step_add, h]

private lemma z4Rebase_shift (x : Z4Site) (ep : Z4EdgePlaq) (k : Fin 4) :
    z4Rebase (z4ShiftPlaq x ep) k = z4ShiftPlaq x (z4Rebase ep k) := by
  cases h : ep.negDir <;> fin_cases k <;> simp [z4Rebase, z4ShiftPlaq, z4Step_add, h]

private lemma z4StarPlaq_shift (x : Z4Site) (ep : Z4EdgePlaq) (α : Fin 6) :
    z4StarPlaq (z4ShiftPlaq x ep) α = z4ShiftPlaq x (z4StarPlaq ep α) := by
  fin_cases α <;> rfl

private lemma z4EPEdges_shift (x : Z4Site) (ep : Z4EdgePlaq) :
    z4EPEdges (z4ShiftPlaq x ep) = (z4EPEdges ep).map (z4ShiftEdge x) := by
  simp [z4EPEdges, z4EPEdge_shift]

private lemma z4StarEdges_shift (x : Z4Site) (ep : Z4EdgePlaq) :
    z4StarEdges (z4ShiftPlaq x ep) = (z4StarEdges ep).map (z4ShiftEdge x) := by
  simp [z4StarEdges, List.map_append, z4EPEdges_shift, z4StarPlaq_shift]

private lemma z4ShiftEdge_inj (x : Z4Site) {e1 e2 : Z4Edge} (h : z4ShiftEdge x e1 = z4ShiftEdge x e2) : e1 = e2 := by
  rcases e1 with ⟨⟨a0, a1, a2, a3⟩, μ1⟩; rcases e2 with ⟨⟨b0, b1, b2, b3⟩, μ2⟩
  simp only [z4ShiftEdge, z4AddSite, Z4Edge.mk.injEq, Z4Site.mk.injEq] at h ⊢
  rcases h with ⟨⟨h0, h1, h2, h3⟩, hμ⟩
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, hμ⟩

private lemma z4Contains_map_shift (x : Z4Site) (l : List Z4Edge) (e : Z4Edge) :
    (l.map (z4ShiftEdge x)).contains (z4ShiftEdge x e) = l.contains e := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.contains_cons, ih]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨z4ShiftEdge_inj x, fun h => by rw [h]⟩)

private lemma z4PairClean_shift (x : Z4Site) (q1 q2 : Z4EdgePlaq) (k1 k2 : Fin 4) :
    z4PairClean (z4ShiftPlaq x q1) (z4ShiftPlaq x q2) k1 k2 = z4PairClean q1 q2 k1 k2 := by
  unfold z4PairClean; dsimp only
  rw [z4EPEdge_shift, z4EPEdge_shift, z4Rebase_shift, z4Rebase_shift,
    z4EPEdges_shift, z4EPEdges_shift, z4StarEdges_shift, z4StarEdges_shift,
    z4Contains_map_shift, z4Contains_map_shift, z4Contains_map_shift, z4Contains_map_shift]

private lemma z4StarOrigin_offset_bounds :
    ∀ (μ ν : Axis) (neg : Bool),
      ((μ == ν) ||
      (z4StarEdges ⟨z4Origin, μ, ν, neg⟩).all (fun e =>
        decide ((if (0 : Axis) == μ then 0 else -1) ≤ e.s.x0) && decide (e.s.x0 ≤ 1) &&
        decide ((if (1 : Axis) == μ then 0 else -1) ≤ e.s.x1) && decide (e.s.x1 ≤ 1) &&
        decide ((if (2 : Axis) == μ then 0 else -1) ≤ e.s.x2) && decide (e.s.x2 ≤ 1) &&
        decide ((if (3 : Axis) == μ then 0 else -1) ≤ e.s.x3) && decide (e.s.x3 ≤ 1))) = true := by
  decide

private lemma z4StarInBox_of_fast {rp : Z4EdgePlaq} (hμν : rp.μ ≠ rp.ν) (h : z4StarInBoxFast rp = true) :
    z4StarInBox rp = true := by
  unfold z4StarInBoxFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0l, h0u⟩, h1l⟩, h1u⟩, h2l⟩, h2u⟩, h3l⟩, h3u⟩
  have hoff := z4StarOrigin_offset_bounds rp.μ rp.ν rp.negDir
  have hne : (rp.μ == rp.ν) = false := beq_false_of_ne hμν
  rw [hne, Bool.false_or, List.all_eq_true] at hoff
  unfold z4StarInBox
  rw [← z4ShiftPlaq_origin rp, z4StarEdges_shift, List.all_map, List.all_eq_true]
  intro e he
  have hbe := hoff e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbe
  rcases hbe with ⟨⟨⟨⟨⟨⟨⟨e0l, e0u⟩, e1l⟩, e1u⟩, e2l⟩, e2u⟩, e3l⟩, e3u⟩
  simp only [Function.comp_apply, z4ShiftEdge, z4InBox, z4AddSite, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    (cases h0 : ((0 : Axis) == rp.μ) <;> cases h1 : ((1 : Axis) == rp.μ) <;>
     cases h2 : ((2 : Axis) == rp.μ) <;> cases h3 : ((3 : Axis) == rp.μ) <;>
     simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h0l h1l h2l h3l e0l e1l e2l e3l <;> omega)

private def z4PairCleanOriginCheck (μ : Axis) : Bool :=
  (List.finRange 4).all fun ν =>
    if μ == ν then true
    else ([false, true] : List Bool).all fun neg =>
      (List.finRange 5).all fun i =>
        (List.finRange 5).all fun j =>
          if i.val < j.val then
            ([1, 2, 3] : List (Fin 4)).all fun k1 =>
              ([1, 2, 3] : List (Fin 4)).all fun k2 =>
                !z4PairCleanFast i j k1 k2 ||
                z4PairClean (z4StarPlaq ⟨z4Origin, μ, ν, neg⟩ i.succ) (z4StarPlaq ⟨z4Origin, μ, ν, neg⟩ j.succ) k1 k2
          else true

private lemma z4PairCleanOrigin_0 : z4PairCleanOriginCheck 0 = true := by decide
private lemma z4PairCleanOrigin_1 : z4PairCleanOriginCheck 1 = true := by decide
private lemma z4PairCleanOrigin_2 : z4PairCleanOriginCheck 2 = true := by decide
private lemma z4PairCleanOrigin_3 : z4PairCleanOriginCheck 3 = true := by decide

private lemma z4PairClean_of_fast {rp : Z4EdgePlaq} (hμν : rp.μ ≠ rp.ν) {i j : Fin 5} (hij : i.val < j.val)
    {k1 k2 : Fin 4} (hk1 : k1 ∈ ([1, 2, 3] : List (Fin 4))) (hk2 : k2 ∈ ([1, 2, 3] : List (Fin 4)))
    (hf : z4PairCleanFast i j k1 k2 = true) :
    z4PairClean (z4StarPlaq rp i.succ) (z4StarPlaq rp j.succ) k1 k2 = true := by
  rw [← z4ShiftPlaq_origin rp, z4StarPlaq_shift, z4StarPlaq_shift, z4PairClean_shift]
  have hchk : z4PairCleanOriginCheck rp.μ = true := by
    have hall : ∀ μ : Axis, z4PairCleanOriginCheck μ = true := fun μ => by
      fin_cases μ
      · exact z4PairCleanOrigin_0
      · exact z4PairCleanOrigin_1
      · exact z4PairCleanOrigin_2
      · exact z4PairCleanOrigin_3
    exact hall rp.μ
  unfold z4PairCleanOriginCheck at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk rp.ν (List.mem_finRange rp.ν)
  rw [beq_false_of_ne hμν] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 rp.negDir (by cases rp.negDir <;> simp) i (List.mem_finRange i) j (List.mem_finRange j)
  simp only [hij, ↓reduceIte, List.all_eq_true] at h2
  have h3 := h2 k1 hk1 k2 hk2
  rw [hf] at h3
  simpa using h3

/-- **Master 1-Step `B₂` Shadow Recursion (`z4B2_oneStep_le`):**
Unpacks `z4B2Valid (d + 1) rp forb = true` to prove the exact 1-step contraction
`z4B2 M β rp M_obs ≤ (β²/36) * ((17/100) hm + 5 ho + (45/4) B_in + (15/2) hs)`. -/
theorem z4B2_oneStep_le (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (d : Nat) (rp : Z4EdgePlaq) (hμν : rp.μ ≠ rp.ν) (forb : List Z4Edge)
    (hV : z4B2Valid (d + 1) rp forb = true)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3} (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U) (hM_tr : ∀ U, (M_obs U).trace = 0)
    (hM_le : ∀ U, (M_obs U * M_obs U).trace.re / 3 ≤ 7 / 10)
    (hM_indep_base : ∀ U u, M_obs (Function.update U (embedSite M rp.x, rp.μ) u) = M_obs U)
    (hM_indep_out : ∀ e : Z4Edge, z4InBox e.s = true → (forb ++ z4EPEdges rp).contains e = false →
      ∀ U u, M_obs (Function.update U (embedEdge M e) u) = M_obs U)
    {hm hm2 hm1 ho hs B_in : ℝ}
    (hB_nn : 0 ≤ B_in) (hs_nn : 0 ≤ hs)
    (hEm : torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) ≤ hm)
    (hEm2 : torusExpect M β (fun U => ((M_obs U * M_obs U).trace.re / 3) ^ 2) ≤ hm2)
    (hHa_cap :
      ((4 / 9 : ℝ) * hm + Real.sqrt ((388 / 10000 : ℝ) * hm2 * (8 * β * torusP3 M β)) ≤ hm1) ∨
      ((1 / 2 : ℝ) * hm + Real.sqrt ((337 / 10000 : ℝ) * hm2 * (8 * β * torusP3 M β)) ≤ hm1))
    (hO_cap : (1 / 18 : ℝ) * hm1 + Real.sqrt ((243 / 10000 : ℝ) * ((7 / 10 : ℝ) * hm1) * (8 * β * torusP3 M β)) ≤ ho)
    (hS_cap : (17 / 100 : ℝ) * hm * B_in ≤ hs ^ 2)
    (hChild : ∀ (γ : Fin 5) (k : Fin 4),
      let q := z4StarPlaq rp γ.succ
      (forb ++ z4EPEdges rp).contains (z4EPEdge q k) = false →
      z4B2Valid d (z4Rebase q k) (forb ++ z4EPEdges rp) = true →
      z4B2 M β (z4Rebase q k) (fun U =>
        star (su3Mat (z4RebaseG M U q k)) * su3MatrixSymE (z4EPVal M U rp) (M_obs U) *
          su3Mat (z4RebaseG M U q k)) ≤ B_in) :
    z4B2 M β rp M_obs ≤ (β ^ 2 / 36 : ℝ) * ((17 / 100 : ℝ) * hm + 5 * ho + (45 / 4 : ℝ) * B_in + (15 / 2 : ℝ) * hs) := by
  -- Unpack `z4B2Valid (d + 1) rp forb = true` (`z4B2Step`)!
  unfold z4B2Valid z4B2Step at hV
  have hStarBoxFast : z4StarInBoxFast rp = true := by
    by_contra h; simp only [Bool.not_eq_true] at h; rw [h] at hV; simp at hV
  have hStarBox : z4StarInBox rp = true := z4StarInBox_of_fast hμν hStarBoxFast
  simp only [hStarBoxFast, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hV
  set forb_n := forb ++ z4EPEdges rp
  have hpick_prop (q : Z4EdgePlaq) {k : Fin 4} (hp : z4B2Pick (z4B2Valid d) forb_n q = some k) :
      k ∈ ([1, 2, 3] : List (Fin 4)) ∧
      forb_n.contains (z4EPEdge q k) = false ∧
      z4B2Valid d (z4Rebase q k) forb_n = true := by
    unfold z4B2Pick at hp
    split_ifs at hp with h2 h1 h3
    · cases hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', z4Mem_eq_contains] at h2
      exact ⟨by simp, h2.1, h2.2⟩
    · cases hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', z4Mem_eq_contains] at h1
      exact ⟨by simp, h1.1, h1.2⟩
    · cases hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', z4Mem_eq_contains] at h3
      exact ⟨by simp, h3.1, h3.2⟩
  cases hp0 : z4B2Pick (z4B2Valid d) forb_n (z4StarPlaq rp 1) with
  | none => rw [hp0] at hV; simp at hV
  | some k0 =>
  cases hp1 : z4B2Pick (z4B2Valid d) forb_n (z4StarPlaq rp 2) with
  | none => rw [hp0, hp1] at hV; simp at hV
  | some k1 =>
  cases hp2 : z4B2Pick (z4B2Valid d) forb_n (z4StarPlaq rp 3) with
  | none => rw [hp0, hp1, hp2] at hV; simp at hV
  | some k2 =>
  cases hp3 : z4B2Pick (z4B2Valid d) forb_n (z4StarPlaq rp 4) with
  | none => rw [hp0, hp1, hp2, hp3] at hV; simp at hV
  | some k3 =>
  cases hp4 : z4B2Pick (z4B2Valid d) forb_n (z4StarPlaq rp 5) with
  | none => rw [hp0, hp1, hp2, hp3, hp4] at hV; simp at hV
  | some k4 =>
  rw [hp0, hp1, hp2, hp3, hp4] at hV
  simp only [Bool.and_eq_true] at hV
  rcases hV with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  let kf (γ : Fin 5) : Fin 4 :=
    match γ with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | 4 => k4
  let gk (γ : Fin 5) : List (Fin 4) := [kf γ]
  have hgk_nonempty (γ : Fin 5) : ∃ k, k ∈ gk γ := ⟨kf γ, List.mem_cons_self⟩
  have hkf_prop (γ : Fin 5) :
      kf γ ∈ ([1, 2, 3] : List (Fin 4)) ∧
      forb_n.contains (z4EPEdge (z4StarPlaq rp γ.succ) (kf γ)) = false ∧
      z4B2Valid d (z4Rebase (z4StarPlaq rp γ.succ) (kf γ)) forb_n = true := by
    fin_cases γ
    · exact hpick_prop _ hp0
    · exact hpick_prop _ hp1
    · exact hpick_prop _ hp2
    · exact hpick_prop _ hp3
    · exact hpick_prop _ hp4
  have hgk_prop (γ : Fin 5) {k : Fin 4} (hk : k ∈ gk γ) :
      forb_n.contains (z4EPEdge (z4StarPlaq rp γ.succ) k) = false ∧
      z4B2Valid d (z4Rebase (z4StarPlaq rp γ.succ) k) forb_n = true := by
    simp only [gk, List.mem_singleton] at hk; subst hk
    exact ⟨(hkf_prop γ).2.1, (hkf_prop γ).2.2⟩
  have hpair_clean (i j : Fin 5) (hij : i.val < j.val) :
      ∃ k1 ∈ gk i, ∃ k2 ∈ gk j, z4PairClean (z4StarPlaq rp i.succ) (z4StarPlaq rp j.succ) k1 k2 = true := by
    refine ⟨kf i, List.mem_cons_self, kf j, List.mem_cons_self,
      z4PairClean_of_fast hμν hij (hkf_prop i).1 (hkf_prop j).1 ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only [kf] at * <;> first | exact absurd hij (by decide) | assumption
  -- Define `M_1 = su3MatrixSymE (z4EPVal rp) M_obs`, `X_self`, and `X_ext γ`!
  let M1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 := su3MatrixSymE (z4EPVal M U rp) (M_obs U)
  have cP := z4EPVal_continuous M rp
  have cU := su3Mat_continuous.comp cP
  have cM1 : Continuous M1 := by
    dsimp only [M1]; unfold su3MatrixSymE su3Em
    exact (((cU.mul cM).add (cM.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cM).matrix_trace)).div_const 3)).smul continuous_const)
  have hM1_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M1 U) = M1 U :=
    su3MatrixSymE_star _ (hM_star U)
  have hM1_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M1 U).trace = 0 :=
    su3MatrixSymE_trace _ (hM_star U)
  have hM1_sq_eq (U : Configuration su3GaugeGroup (evenSide M)) :
      (M1 U * M1 U).trace.re / 3 = su3Ha (z4EPVal M U rp) (M_obs U) :=
    (su3MatrixSymE_sq_trace_and_le _ (hM_star U)).1
  have hM1_le (U : Configuration su3GaugeGroup (evenSide M)) : (M1 U * M1 U).trace.re / 3 ≤ 7 / 10 := by
    have h1 := (su3MatrixSymE_sq_trace_and_le (z4EPVal M U rp) (hM_star U)).2.2
    linarith [hM1_sq_eq U, hM_le U]
  have hM1_nn (U : Configuration su3GaugeGroup (evenSide M)) : 0 ≤ (M1 U * M1 U).trace.re / 3 :=
    div_nonneg (herm_sq_trace_re_nonneg _ (hM1_star U)) (by norm_num)
  have hM1_indep_out (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : forb_n.contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M1 (Function.update U (embedEdge M e) u) = M1 U := by
    have hnot_rp : (z4EPEdges rp).contains e = false := by
      rw [z4_contains_false_iff] at hnot ⊢
      simp only [forb_n, List.mem_append, not_or] at hnot
      exact hnot.2
    dsimp only [M1]
    rw [z4EPVal_indep hM (z4StarInBox_imp_self hStarBox) heBox hnot_rp U u,
      hM_indep_out e heBox hnot U u]
  -- Bound `E[m_1] ≤ hm1` via `torusExpect_edge_PhiR_and_quad_bounds` (`W_{Ha2}` / `W_{Ha2,h}`)!
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  have hq_rp := torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rp.x) hμν rp.negDir cM hM_star hM_tr hM_indep_base
  have hEm1 : torusExpect M β (fun U => (M1 U * M1 U).trace.re / 3) ≤ hm1 := by
    have hrew : torusExpect M β (fun U => (M1 U * M1 U).trace.re / 3) =
        torusExpect M β (fun U => su3Ha (plaqAtEdge U (embedSite M rp.x) rp.μ rp.ν rp.negDir) (M_obs U)) :=
      congrArg (torusExpect M β) (funext hM1_sq_eq)
    rw [hrew]
    rcases hHa_cap with h1 | h2
    · have hsq : Real.sqrt ((388 / 10000 : ℝ) * torusExpect M β (fun U => ((M_obs U * M_obs U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) ≤
          Real.sqrt ((388 / 10000 : ℝ) * hm2 * (8 * β * torusP3 M β)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEm2 (by norm_num)) (by positivity))
      linarith [hq_rp.2.2.1, hEm, hsq, h1]
    · have hsq : Real.sqrt ((337 / 10000 : ℝ) * torusExpect M β (fun U => ((M_obs U * M_obs U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) ≤
          Real.sqrt ((337 / 10000 : ℝ) * hm2 * (8 * β * torusP3 M β)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEm2 (by norm_num)) (by positivity))
      linarith [hq_rp.2.2.2, hEm, hsq, h2]
  have hEm1_2 : torusExpect M β (fun U => ((M1 U * M1 U).trace.re / 3) ^ 2) ≤ (7 / 10 : ℝ) * hm1 := by
    have cM12 : Continuous (fun U => (M1 U * M1 U).trace.re / 3) :=
      (Complex.continuous_re.comp ((cM1.mul cM1).matrix_trace)).div_const 3
    have h1 := torusExpect_mono M β
      (F := fun U => ((M1 U * M1 U).trace.re / 3) ^ 2)
      (G := fun U => (7 / 10 : ℝ) * ((M1 U * M1 U).trace.re / 3))
      (cM12.pow 2) (continuous_const.mul cM12) fun U => by
        nlinarith [hM1_nn U, hM1_le U]
    rw [torusExpect_const_mul] at h1
    linarith
  -- Expand `z4Shadow = -(β/8) * (X_self + ∑ γ : Fin 5, X_ext γ)`!
  let Xself (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
    (M1 U * su3K (z4EPVal M U rp)).trace.re / 3
  let Xext (γ : Fin 5) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
    (M1 U * su3K (z4EPVal M U (z4StarPlaq rp γ.succ))).trace.re / 3
  have cXself : Continuous Xself :=
    (Complex.continuous_re.comp ((cM1.mul (su3K_continuous.comp cP)).matrix_trace)).div_const 3
  have cXext (γ : Fin 5) : Continuous (Xext γ) :=
    (Complex.continuous_re.comp ((cM1.mul (su3K_continuous.comp (z4EPVal_continuous M (z4StarPlaq rp γ.succ)))).matrix_trace)).div_const 3
  have hXself_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : forb_n.contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      Xself (Function.update U (embedEdge M e) u) = Xself U := by
    have hnot_rp : (z4EPEdges rp).contains e = false := by
      rw [z4_contains_false_iff] at hnot ⊢
      simp only [forb_n, List.mem_append, not_or] at hnot
      exact hnot.2
    dsimp only [Xself]
    rw [hM1_indep_out e heBox hnot U u, z4EPVal_indep hM (z4StarInBox_imp_self hStarBox) heBox hnot_rp U u]
  have hSh_eq (U : Configuration su3GaugeGroup (evenSide M)) :
      z4Shadow M β rp M_obs U = -(β / 8 : ℝ) * (Xself U + ∑ γ : Fin 5, Xext γ U) := by
    unfold z4Shadow
    rw [edgeStarKtot_eq_z4StarPlaq rp hμν U, Fin.sum_univ_succ, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re, add_div, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
    rfl
  -- Bound 1: Self-squared `E[Xself²] ≤ (17/100) * hm`!
  have hEXself_sq : torusExpect M β (fun U => Xself U ^ 2) ≤ (17 / 100 : ℝ) * hm := by
    have h1 := torusExpect_mono M β
      (F := fun U => Xself U ^ 2)
      (G := fun U => (17 / 100 : ℝ) * ((M_obs U * M_obs U).trace.re / 3))
      (cXself.pow 2)
      (continuous_const.mul ((Complex.continuous_re.comp ((cM.mul cM).matrix_trace)).div_const 3))
      fun U => (su3MatrixSymE_mul_su3K_eq_derivK (z4EPVal M U rp) (hM_star U) (hM_tr U)).2
    rw [torusExpect_const_mul] at h1; linarith
  -- Helper: in-box property of any edge of `z4StarPlaq rp γ.succ`
  have hqBox (γ : Fin 5) : z4EPInBox (z4StarPlaq rp γ.succ) = true :=
    z4StarInBox_imp_EPInBox hStarBox γ.succ
  have heBox_q (γ : Fin 5) (k : Fin 4) : z4InBox (z4EPEdge (z4StarPlaq rp γ.succ) k).s = true := by
    have hb := hqBox γ
    simp only [z4EPInBox, z4EPEdges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
    fin_cases k
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2
  -- Bound 2: Diagonal `E[(Xext γ)²] ≤ ho` for all `γ : Fin 5` via `W_{k2}` at clean `k ∈ gk γ`!
  have hEDiag (γ : Fin 5) : torusExpect M β (fun U => Xext γ U ^ 2) ≤ ho := by
    obtain ⟨k, hk⟩ := hgk_nonempty γ
    obtain ⟨hnot, _⟩ := hgk_prop γ hk
    set q := z4StarPlaq rp γ.succ
    set rq := z4Rebase q k
    have hq_μν := z4StarPlaq_mu_ne_nu hμν γ.succ
    have hbase_q : embedEdge M (z4EPEdge q k) = (embedSite M rq.x, rq.μ) := by
      rw [← z4Rebase_baseEdge q k]; unfold z4EPEdge embedEdge; cases rq.negDir <;> rfl
    let M1c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q k)) * M1 U * su3Mat (z4RebaseG M U q k)
    have cG := z4RebaseG_continuous M q k
    have cM1c : Continuous M1c :=
      ((continuous_star.comp (su3Mat_continuous.comp cG)).mul cM1).mul (su3Mat_continuous.comp cG)
    have hM1c_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M1c U) = M1c U := by
      dsimp only [M1c]; rw [star_mul, star_mul, star_star, hM1_star, Matrix.mul_assoc]
    have hM1c_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M1c U).trace = 0 := by
      dsimp only [M1c]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hM1_tr]
    have hM1c_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        M1c (Function.update U (embedSite M rq.x, rq.μ) u) = M1c U := by
      dsimp only [M1c]
      rw [← hbase_q, z4RebaseG_indep_of_not_mem hM (hqBox γ) k (heBox_q γ k)
        (fun e' he' => (z4RebaseGEdges_subset_and_ne hq_μν k e' he').2) U u,
        hM1_indep_out _ (heBox_q γ k) hnot U u]
    have hM1c_sq (U : Configuration su3GaugeGroup (evenSide M)) :
        (M1c U * M1c U).trace.re / 3 = (M1 U * M1 U).trace.re / 3 := by
      dsimp only [M1c]; congr 1; congr 1
      calc (star (su3Mat (z4RebaseG M U q k)) * M1 U * su3Mat (z4RebaseG M U q k) *
            (star (su3Mat (z4RebaseG M U q k)) * M1 U * su3Mat (z4RebaseG M U q k))).trace
          = (star (su3Mat (z4RebaseG M U q k)) * M1 U * ((su3Mat (z4RebaseG M U q k) *
              star (su3Mat (z4RebaseG M U q k))) * M1 U) * su3Mat (z4RebaseG M U q k)).trace := by
                simp only [Matrix.mul_assoc]
        _ = (su3Mat (z4RebaseG M U q k) * (star (su3Mat (z4RebaseG M U q k)) * (M1 U * M1 U))).trace := by
              rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((su3Mat (z4RebaseG M U q k) * star (su3Mat (z4RebaseG M U q k))) * (M1 U * M1 U)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (M1 U * M1 U).trace := by rw [su3Mat_mul_star, Matrix.one_mul]
    have hX_sq (U : Configuration su3GaugeGroup (evenSide M)) :
        Xext γ U ^ 2 = (su3Km (plaqAtEdge U (embedSite M rq.x) rq.μ rq.ν rq.negDir) (M1c U)) ^ 2 := by
      dsimp only [Xext]
      rw [Matrix.trace_mul_comm (M1 U), z4Rebase_eq M U q k]
      change ((su3K (z4RebaseG M U q k * (if z4RebaseIsInv q k then (z4EPVal M U rq)⁻¹ else z4EPVal M U rq) *
          (z4RebaseG M U q k)⁻¹) * M1 U).trace.re / 3) ^ 2 = (su3Km (z4EPVal M U rq) (M1c U)) ^ 2
      cases hinv : z4RebaseIsInv q k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [su3K_conj, su3Km_eq_trace_K _ (hM1c_star U) (hM1c_tr U)]
        congr 1; congr 1; congr 1; dsimp only [M1c]
        calc (su3Mat (z4RebaseG M U q k) * su3K (z4EPVal M U rq) * star (su3Mat (z4RebaseG M U q k)) * M1 U).trace
            = (su3K (z4EPVal M U rq) * star (su3Mat (z4RebaseG M U q k)) * M1 U * su3Mat (z4RebaseG M U q k)).trace := by
                rw [Matrix.mul_assoc (su3Mat (z4RebaseG M U q k)),
                  Matrix.mul_assoc (su3Mat (z4RebaseG M U q k)),
                  Matrix.trace_mul_comm (su3Mat (z4RebaseG M U q k))]
          _ = _ := by simp only [Matrix.mul_assoc]
      · simp only [↓reduceIte]
        rw [su3Km_conj_inv (z4RebaseG M U q k) (z4EPVal M U rq) (hM1_star U) (hM1_tr U)]
        dsimp only [M1c]; ring
    have hwk2 := (torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rq.x) (z4Rebase_mu_ne_nu hq_μν k)
      rq.negDir cM1c hM1c_star hM1c_tr hM1c_indep).2.1
    simp_rw [hX_sq, hM1c_sq] at hwk2 ⊢
    have hsq : Real.sqrt ((243 / 10000 : ℝ) * torusExpect M β (fun U => ((M1 U * M1 U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) ≤
        Real.sqrt ((243 / 10000 : ℝ) * ((7 / 10 : ℝ) * hm1) * (8 * β * torusP3 M β)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEm1_2 (by norm_num)) (by positivity))
    linarith [hwk2, hEm1, hsq, hO_cap]
  -- Bound 3: Cross terms `|E[Xself * Xext γ]| ≤ (3/4) * hs` for all `γ : Fin 5`!
  have hECross (γ : Fin 5) : torusExpect M β (fun U => Xself U * Xext γ U) ≤ (3 / 4 : ℝ) * hs := by
    obtain ⟨k, hk⟩ := hgk_nonempty γ
    obtain ⟨hnot, hVc⟩ := hgk_prop γ hk
    set q := z4StarPlaq rp γ.succ
    have hsd := z4Shadow_sd_rebase hM hβ q (z4StarPlaq_mu_ne_nu hμν γ.succ) (hqBox γ) k cXself
      (hXself_indep _ (heBox_q γ k) hnot) cM1 hM1_star hM1_tr (hM1_indep_out _ (heBox_q γ k) hnot)
    have hcomm : (fun U => Xself U * Xext γ U) = fun U => Xself U * ((su3K (z4EPVal M U q) * M1 U).trace.re / 3) :=
      funext fun U => by dsimp only [Xext]; rw [Matrix.trace_mul_comm]
    rw [hcomm, hsd]
    let M1c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q k)) * M1 U * su3Mat (z4RebaseG M U q k)
    have cG := z4RebaseG_continuous M q k
    have cM1c : Continuous M1c :=
      ((continuous_star.comp (su3Mat_continuous.comp cG)).mul cM1).mul (su3Mat_continuous.comp cG)
    have hcs := torusExpect_cs M β cXself (z4Shadow_continuous M β (z4Rebase q k) cM1c)
    have hB := hChild γ k hnot hVc
    have hSh2 : torusExpect M β (fun U => (z4Shadow M β (z4Rebase q k) M1c U) ^ 2) ≤ (9 / 16 : ℝ) * B_in := by
      unfold z4B2 at hB; linarith
    have hX2_nn : 0 ≤ torusExpect M β (fun U => Xself U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
    have hSh2_nn : 0 ≤ torusExpect M β (fun U => (z4Shadow M β (z4Rebase q k) M1c U) ^ 2) :=
      torusExpect_nonneg M β fun _ => sq_nonneg _
    have hprod : torusExpect M β (fun U => Xself U * z4Shadow M β (z4Rebase q k) M1c U) ^ 2 ≤ ((3 / 4 : ℝ) * hs) ^ 2 := by
      calc _ ≤ torusExpect M β (fun U => Xself U ^ 2) *
            torusExpect M β (fun U => (z4Shadow M β (z4Rebase q k) M1c U) ^ 2) := hcs
        _ ≤ ((17 / 100 : ℝ) * hm) * ((9 / 16 : ℝ) * B_in) :=
            mul_le_mul hEXself_sq hSh2 hSh2_nn (by linarith [hX2_nn, hEXself_sq])
        _ = (9 / 16 : ℝ) * ((17 / 100 : ℝ) * hm * B_in) := by ring
        _ ≤ (9 / 16 : ℝ) * hs ^ 2 := by nlinarith
        _ = ((3 / 4 : ℝ) * hs) ^ 2 := by ring
    have hsgn_sq : (if z4RebaseIsInv q k then (-1 : ℝ) else 1) ^ 2 = 1 := by cases z4RebaseIsInv q k <;> norm_num
    have hsq_all : ((if z4RebaseIsInv q k then (-1 : ℝ) else 1) *
        torusExpect M β (fun U => Xself U * z4Shadow M β (z4Rebase q k) M1c U)) ^ 2 ≤ ((3 / 4 : ℝ) * hs) ^ 2 := by
      rw [mul_pow, hsgn_sq, one_mul]; exact hprod
    nlinarith [sq_nonneg ((3 / 4 : ℝ) * hs - (if z4RebaseIsInv q k then (-1 : ℝ) else 1) *
      torusExpect M β (fun U => Xself U * z4Shadow M β (z4Rebase q k) M1c U))]
  -- Bound 4: Off-diagonal `E[Xext i * Xext j] ≤ (9/16) * B_in` for all `i ≠ j : Fin 5` via Double-SD!
  have hEOff_ord (i j : Fin 5) (k1 : Fin 4) (hk1 : k1 ∈ gk i) (k2 : Fin 4) (hk2 : k2 ∈ gk j)
      (hnot1 : (z4EPEdges (z4StarPlaq rp j.succ)).contains (z4EPEdge (z4StarPlaq rp i.succ) k1) = false)
      (hnot2 : (z4StarEdges (z4Rebase (z4StarPlaq rp i.succ) k1)).contains (z4EPEdge (z4StarPlaq rp j.succ) k2) = false) :
      torusExpect M β (fun U => Xext i U * Xext j U) ≤ (9 / 16 : ℝ) * B_in := by
    obtain ⟨hn1, hV1⟩ := hgk_prop i hk1
    obtain ⟨hn2, hV2⟩ := hgk_prop j hk2
    set q1 := z4StarPlaq rp i.succ; set q2 := z4StarPlaq rp j.succ
    set rp1 := z4Rebase q1 k1; set rp2 := z4Rebase q2 k2
    -- Step 1: SD on `q1` at `e1` (`Xext j` is independent of `e1`)!
    have hXj_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        Xext j (Function.update U (embedEdge M (z4EPEdge q1 k1)) u) = Xext j U := by
      dsimp only [Xext]
      rw [hM1_indep_out _ (heBox_q i k1) hn1 U u, z4EPVal_indep hM (hqBox j) (heBox_q i k1) hnot1 U u]
    have hsd1 := z4Shadow_sd_rebase hM hβ q1 (z4StarPlaq_mu_ne_nu hμν i.succ) (hqBox i) k1 (cXext j)
      hXj_indep cM1 hM1_star hM1_tr (hM1_indep_out _ (heBox_q i k1) hn1)
    let M1c1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q1 k1)) * M1 U * su3Mat (z4RebaseG M U q1 k1)
    let M1c2 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q2 k2)) * M1 U * su3Mat (z4RebaseG M U q2 k2)
    have cM1c1 : Continuous M1c1 :=
      ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1))).mul cM1).mul
        (su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1))
    have cM1c2 : Continuous M1c2 :=
      ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))).mul cM1).mul
        (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))
    -- Step 2: SD on `q2` at `e2` (`z4Shadow rp1 M1c1` is independent of `e2`)!
    have hStar1Box : z4StarInBox rp1 = true := by
      have hfast : z4StarInBoxFast rp1 = true := by
        cases d with
        | zero => exact hV1
        | succ d' =>
          unfold z4B2Valid z4B2Step at hV1
          by_contra h; simp only [Bool.not_eq_true] at h; rw [h] at hV1; simp at hV1
      exact z4StarInBox_of_fast (z4Rebase_mu_ne_nu (z4StarPlaq_mu_ne_nu hμν i.succ) k1) hfast
    have hnot2_rp1 : (z4EPEdges rp1).contains (z4EPEdge q2 k2) = false := by
      rw [z4_contains_false_iff] at hnot2 ⊢
      simp only [z4StarEdges, List.mem_append, not_or] at hnot2
      simpa only [z4StarPlaq_zero] using hnot2.1.1.1.1.1
    have hSh1_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        z4Shadow M β rp1 M1c1 (Function.update U (embedEdge M (z4EPEdge q2 k2)) u) = z4Shadow M β rp1 M1c1 U := by
      have hg1_ind : z4RebaseG M (Function.update U (embedEdge M (z4EPEdge q2 k2)) u) q1 k1 = z4RebaseG M U q1 k1 := by
        refine z4RebaseG_indep_of_not_mem hM (hqBox i) k1 (heBox_q j k2) (fun e' he' hc => ?_) U u
        have hmem_q1 : e' ∈ z4EPEdges q1 := (z4RebaseGEdges_subset_and_ne (z4StarPlaq_mu_ne_nu hμν i.succ) k1 e' he').1
        have hmem_rp1 : z4EPEdge q2 k2 ∈ z4EPEdges rp1 := (z4Rebase_edges_mem q1 k1 _).mpr (hc ▸ hmem_q1)
        exact (z4_contains_false_iff.mp hnot2_rp1) hmem_rp1
      unfold z4Shadow; dsimp only [M1c1]
      rw [z4EPVal_indep hM (z4StarInBox_imp_self hStar1Box) (heBox_q j k2) hnot2_rp1 U u,
        hg1_ind, hM1_indep_out _ (heBox_q j k2) hn2 U u,
        edgeStarKtot_indep_of_not_mem hM (z4Rebase_mu_ne_nu (z4StarPlaq_mu_ne_nu hμν i.succ) k1) hStar1Box
          (heBox_q j k2) hnot2 U u]
    have hsd2 := z4Shadow_sd_rebase hM hβ q2 (z4StarPlaq_mu_ne_nu hμν j.succ) (hqBox j) k2
      (z4Shadow_continuous M β rp1 cM1c1) hSh1_indep cM1 hM1_star hM1_tr (hM1_indep_out _ (heBox_q j k2) hn2)
    have heq_tot : torusExpect M β (fun U => Xext i U * Xext j U) =
        (if z4RebaseIsInv q1 k1 then (-1 : ℝ) else 1) * (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1) *
          torusExpect M β (fun U => z4Shadow M β rp1 M1c1 U * z4Shadow M β rp2 M1c2 U) := by
      have h1 : (fun U => Xext i U * Xext j U) =
          fun U => Xext j U * ((su3K (z4EPVal M U q1) * M1 U).trace.re / 3) :=
        funext fun U => by dsimp only [Xext]; rw [Matrix.trace_mul_comm (M1 U)]; ring
      have h2 : (fun U => Xext j U * z4Shadow M β rp1 M1c1 U) =
          fun U => z4Shadow M β rp1 M1c1 U * ((su3K (z4EPVal M U q2) * M1 U).trace.re / 3) :=
        funext fun U => by dsimp only [Xext]; rw [Matrix.trace_mul_comm (M1 U)]; ring
      rw [h1, hsd1, h2, hsd2]; ring
    rw [heq_tot]
    have hcs := torusExpect_cs M β (z4Shadow_continuous M β rp1 cM1c1) (z4Shadow_continuous M β rp2 cM1c2)
    have hB1 : torusExpect M β (fun U => (z4Shadow M β rp1 M1c1 U) ^ 2) ≤ (9 / 16 : ℝ) * B_in := by
      have h := hChild i k1 hn1 hV1; unfold z4B2 at h; linarith
    have hB2 : torusExpect M β (fun U => (z4Shadow M β rp2 M1c2 U) ^ 2) ≤ (9 / 16 : ℝ) * B_in := by
      have h := hChild j k2 hn2 hV2; unfold z4B2 at h; linarith
    have h1_nn : 0 ≤ torusExpect M β (fun U => (z4Shadow M β rp1 M1c1 U) ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
    have h2_nn : 0 ≤ torusExpect M β (fun U => (z4Shadow M β rp2 M1c2 U) ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
    have hprod : torusExpect M β (fun U => z4Shadow M β rp1 M1c1 U * z4Shadow M β rp2 M1c2 U) ^ 2 ≤ ((9 / 16 : ℝ) * B_in) ^ 2 := by
      have h := mul_le_mul hB1 hB2 h2_nn (by positivity)
      linarith [hcs, h]
    have hs1 : (if z4RebaseIsInv q1 k1 then (-1 : ℝ) else 1) ^ 2 = 1 := by cases z4RebaseIsInv q1 k1 <;> norm_num
    have hs2 : (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1) ^ 2 = 1 := by cases z4RebaseIsInv q2 k2 <;> norm_num
    have hsq_all : (((if z4RebaseIsInv q1 k1 then (-1 : ℝ) else 1) * (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1)) *
        torusExpect M β (fun U => z4Shadow M β rp1 M1c1 U * z4Shadow M β rp2 M1c2 U)) ^ 2 ≤ ((9 / 16 : ℝ) * B_in) ^ 2 := by
      rw [mul_pow, mul_pow, hs1, hs2, one_mul, one_mul]; exact hprod
    nlinarith [sq_nonneg ((9 / 16 : ℝ) * B_in - (if z4RebaseIsInv q1 k1 then (-1 : ℝ) else 1) *
      (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1) *
      torusExpect M β (fun U => z4Shadow M β rp1 M1c1 U * z4Shadow M β rp2 M1c2 U))]
  have hEOff (i j : Fin 5) (hij : i ≠ j) :
      torusExpect M β (fun U => Xext i U * Xext j U) ≤ (9 / 16 : ℝ) * B_in := by
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
    rcases hlt_or with hlt | hgt
    · obtain ⟨k1, hk1, k2, hk2, hcl⟩ := hpair_clean i j hlt
      simp only [z4PairClean, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcl
      rcases hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hEOff_ord i j k1 hk1 k2 hk2 h1 h2
      · have hcomm : (fun U => Xext i U * Xext j U) = fun U => Xext j U * Xext i U := funext fun U => mul_comm _ _
        rw [hcomm]; exact hEOff_ord j i k2 hk2 k1 hk1 h1 h2
    · obtain ⟨k1, hk1, k2, hk2, hcl⟩ := hpair_clean j i hgt
      simp only [z4PairClean, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcl
      rcases hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hcomm : (fun U => Xext i U * Xext j U) = fun U => Xext j U * Xext i U := funext fun U => mul_comm _ _
        rw [hcomm]; exact hEOff_ord j i k1 hk1 k2 hk2 h1 h2
      · exact hEOff_ord i j k2 hk2 k1 hk1 h1 h2
  -- Expand `(Xself + ∑ γ, Xext γ)² = Xself² + 2 ∑ γ, Xself*Xext γ + ∑ γ, (Xext γ)² + ∑_{i ≠ j} Xext i * Xext j`!
  have hsum_sq (U : Configuration su3GaugeGroup (evenSide M)) :
      (z4Shadow M β rp M_obs U) ^ 2 =
        (β ^ 2 / 64 : ℝ) * (Xself U ^ 2 + 2 * (∑ γ : Fin 5, Xself U * Xext γ U) +
          ∑ i : Fin 5, ∑ j : Fin 5, Xext i U * Xext j U) := by
    rw [hSh_eq U]
    have hexp : (Xself U + ∑ γ : Fin 5, Xext γ U) ^ 2 =
        Xself U ^ 2 + 2 * (∑ γ : Fin 5, Xself U * Xext γ U) +
          ∑ i : Fin 5, ∑ j : Fin 5, Xext i U * Xext j U := by
      rw [add_sq, sq (∑ γ : Fin 5, Xext γ U), Finset.sum_mul_sum, mul_assoc (2 : ℝ) (Xself U), Finset.mul_sum]
    have hpow : (-(β / 8 : ℝ) * (Xself U + ∑ γ : Fin 5, Xext γ U)) ^ 2 =
        (β ^ 2 / 64 : ℝ) * (Xself U + ∑ γ : Fin 5, Xext γ U) ^ 2 := by ring
    rw [hpow, hexp]
  have hE_sum (f : Fin 5 → Configuration su3GaugeGroup (evenSide M) → ℝ)
      (cf : ∀ a, Continuous (f a)) :
      torusExpect M β (fun U => ∑ a : Fin 5, f a U) = ∑ a : Fin 5, torusExpect M β (f a) := by
    haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
      su3WilsonLaw_isProbability (evenSide M) β
    unfold torusExpect
    exact integral_finsetSum Finset.univ fun a _ =>
      (cf a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE_expand : torusExpect M β (fun U => (z4Shadow M β rp M_obs U) ^ 2) =
      (β ^ 2 / 64 : ℝ) * (torusExpect M β (fun U => Xself U ^ 2) +
        2 * (∑ γ : Fin 5, torusExpect M β (fun U => Xself U * Xext γ U)) +
        ∑ i : Fin 5, ∑ j : Fin 5, torusExpect M β (fun U => Xext i U * Xext j U)) := by
    simp_rw [hsum_sq]
    rw [torusExpect_const_mul]
    congr 1
    have c1 : Continuous (fun U => Xself U ^ 2) := cXself.pow 2
    have c2 : Continuous (fun U => 2 * ∑ γ : Fin 5, Xself U * Xext γ U) :=
      continuous_const.mul (continuous_finsetSum _ fun γ _ => cXself.mul (cXext γ))
    have c3 : Continuous (fun U => ∑ i : Fin 5, ∑ j : Fin 5, Xext i U * Xext j U) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (cXext i).mul (cXext j)
    rw [torusExpect_add M β
        (F := fun U => Xself U ^ 2 + 2 * ∑ γ : Fin 5, Xself U * Xext γ U)
        (G := fun U => ∑ i : Fin 5, ∑ j : Fin 5, Xext i U * Xext j U) (c1.add c2) c3,
      torusExpect_add M β (F := fun U => Xself U ^ 2)
        (G := fun U => 2 * ∑ γ : Fin 5, Xself U * Xext γ U) c1 c2,
      torusExpect_const_mul,
      hE_sum (fun γ U => Xself U * Xext γ U) (fun γ => cXself.mul (cXext γ)),
      hE_sum (fun i U => ∑ j : Fin 5, Xext i U * Xext j U)
        (fun i => continuous_finsetSum _ fun j _ => (cXext i).mul (cXext j))]
    congr 1; exact Finset.sum_congr rfl fun i _ =>
      hE_sum (fun j U => Xext i U * Xext j U) (fun j => (cXext i).mul (cXext j))
  have hsum_cross : ∑ γ : Fin 5, torusExpect M β (fun U => Xself U * Xext γ U) ≤ 5 * ((3 / 4 : ℝ) * hs) := by
    calc _ ≤ ∑ _γ : Fin 5, ((3 / 4 : ℝ) * hs) := Finset.sum_le_sum fun γ _ => hECross γ
      _ = 5 * ((3 / 4 : ℝ) * hs) := by simp
  have hsum_dbl : ∑ i : Fin 5, ∑ j : Fin 5, torusExpect M β (fun U => Xext i U * Xext j U) ≤
      5 * ho + 20 * ((9 / 16 : ℝ) * B_in) := by
    have hsplit (i : Fin 5) :
        ∑ j : Fin 5, torusExpect M β (fun U => Xext i U * Xext j U) ≤ ho + 4 * ((9 / 16 : ℝ) * B_in) := by
      have h1 : ∑ j : Fin 5, torusExpect M β (fun U => Xext i U * Xext j U) =
          torusExpect M β (fun U => Xext i U ^ 2) +
            ∑ j ∈ Finset.univ.erase i, torusExpect M β (fun U => Xext i U * Xext j U) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
        exact congrArg (torusExpect M β) (funext fun U => (sq _).symm)
      rw [h1]
      have h2 : ∑ j ∈ Finset.univ.erase i, torusExpect M β (fun U => Xext i U * Xext j U) ≤
          ∑ _j ∈ Finset.univ.erase i, ((9 / 16 : ℝ) * B_in) :=
        Finset.sum_le_sum fun j hj => hEOff i j (Finset.ne_of_mem_erase hj).symm
      have hcard : (Finset.univ.erase i).card = 4 := by simp
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
      linarith [hEDiag i, h2]
    calc _ ≤ ∑ _i : Fin 5, (ho + 4 * ((9 / 16 : ℝ) * B_in)) := Finset.sum_le_sum fun i _ => hsplit i
      _ = 5 * ho + 20 * ((9 / 16 : ℝ) * B_in) := by simp; ring
  unfold z4B2; rw [hE_expand]
  nlinarith [sq_nonneg β, hEXself_sq, hsum_cross, hsum_dbl]

/-- **Theorem 4.1 (3-Step `B₁` Shadow Recursion from Pure-Integer `checkB1Witness`):**
For EVERY `M ≥ 4`, any `bcent`, any `(ek0N, ek02N, b1S, bS)` with `checkB1Witness = true`,
and ANY depth-3 valid `(rp, g)` around `z4P0`, proves `z4B2 M (bcent/100) rp (g* K(P_0) g) ≤ b1S / 72000`! -/
theorem z4B2_le_of_b1Witness (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat)
    (ek0N ek02N b1S bS h1 h2 h3 o1 o2 o3 s3 s2 s1 b3 b2 : Int)
    (hW : checkB1Witness bcent ek0N ek02N b1S bS h1 h2 h3 o1 o2 o3 s3 s2 s1 b3 b2 = true)
    (hP3 : torusP3 M ((bcent : ℝ) / 100) ≤ (bS : ℝ) / 72000)
    (hEk0 : torusExpect M ((bcent : ℝ) / 100) (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 0)).trace.re / 3) ≤
      (ek0N : ℝ) / 180000000000000)
    (hEk02 : torusExpect M ((bcent : ℝ) / 100) (fun U => ((su3K (torusPlaq M U 0) * su3K (torusPlaq M U 0)).trace.re / 3) ^ 2) ≤
      (ek02N : ℝ) / 180000000000000)
    (rp : Z4EdgePlaq) (hμν : rp.μ ≠ rp.ν) (hV : z4B2Valid 3 rp (z4EPEdges z4P0) = true)
    (M0 : Configuration su3GaugeGroup (evenSide M) → M3) (cM0 : Continuous M0)
    (hM0_star : ∀ U, star (M0 U) = M0 U) (hM0_tr : ∀ U, (M0 U).trace = 0)
    (hM0_sq : ∀ U, (M0 U * M0 U).trace.re / 3 = (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 0)).trace.re / 3)
    (hM0_indep_base : ∀ U u, M0 (Function.update U (embedSite M rp.x, rp.μ) u) = M0 U)
    (hM0_indep_out : ∀ e : Z4Edge, z4InBox e.s = true → (z4EPEdges z4P0 ++ z4EPEdges rp).contains e = false →
      ∀ U u, M0 (Function.update U (embedEdge M e) u) = M0 U) :
    z4B2 M ((bcent : ℝ) / 100) rp M0 ≤ (b1S : ℝ) / 72000 := by
  set β : ℝ := (bcent : ℝ) / 100
  have hβ : 0 ≤ β := by positivity
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  -- Unpack `checkB1Witness` into real inequalities (all exact casts, zero rounding!).
  unfold checkB1Witness at hW
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hW
  rcases hW with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnn, hH0⟩, hH2⟩, hH3⟩, hO1⟩, hO2⟩, hO3⟩, hS3⟩, hB3⟩, hS2⟩, hB2⟩, hS1⟩, hFin⟩
  rcases hnn with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh1_nn, hh2_nn⟩, hh3_nn⟩, _ho1_nn⟩, _ho2_nn⟩, _ho3_nn⟩, hs3_nn⟩, hs2_nn⟩, hs1_nn⟩, hb3_nn⟩, hb2_nn⟩, hbS_nn⟩, _hek0_nn⟩, hek02_nn⟩
  have hh1R : 0 ≤ (h1 : ℝ) := by exact_mod_cast hh1_nn
  have hh2R : 0 ≤ (h2 : ℝ) := by exact_mod_cast hh2_nn
  have hh3R : 0 ≤ (h3 : ℝ) := by exact_mod_cast hh3_nn
  have hs3R : 0 ≤ (s3 : ℝ) := by exact_mod_cast hs3_nn
  have hs2R : 0 ≤ (s2 : ℝ) := by exact_mod_cast hs2_nn
  have hs1R : 0 ≤ (s1 : ℝ) := by exact_mod_cast hs1_nn
  have hb3R : 0 ≤ (b3 : ℝ) := by exact_mod_cast hb3_nn
  have hb2R : 0 ≤ (b2 : ℝ) := by exact_mod_cast hb2_nn
  have hbSR : 0 ≤ (bS : ℝ) := by exact_mod_cast hbS_nn
  have hek02R : 0 ≤ (ek02N : ℝ) := by exact_mod_cast hek02_nn
  set S : ℝ := 1000000
  set DEN : ℝ := 180000000000000
  set H1 : ℝ := (h1 : ℝ) / S; set H2 : ℝ := (h2 : ℝ) / S; set H3 : ℝ := (h3 : ℝ) / S
  set O1 : ℝ := (o1 : ℝ) / S; set O2 : ℝ := (o2 : ℝ) / S; set O3 : ℝ := (o3 : ℝ) / S
  set S3 : ℝ := (s3 : ℝ) / S; set S2 : ℝ := (s2 : ℝ) / S; set S1 : ℝ := (s1 : ℝ) / S
  set B3 : ℝ := (b3 : ℝ) / S; set B2 : ℝ := (b2 : ℝ) / S
  set B0 : ℝ := (14 / 15 : ℝ) * β * ((bS : ℝ) / 72000)
  have hbp8_le : 8 * β * torusP3 M β ≤ (bcent : ℝ) * (bS : ℝ) / 900000 := by
    have : 8 * β * ((bS : ℝ) / 72000) = (bcent : ℝ) * (bS : ℝ) / 900000 := by dsimp only [β]; ring
    nlinarith [hP3, hβ]
  -- Helper: real inequalities from `checkB1H0`, `checkB1H`, `checkB1O`!
  have hHa1 : ((4 / 9 : ℝ) * ((ek0N : ℝ) / DEN) + Real.sqrt ((388 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β)) ≤ H1) ∨
      ((1 / 2 : ℝ) * ((ek0N : ℝ) / DEN) + Real.sqrt ((337 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β)) ≤ H1) := by
    unfold checkB1H0 at hH0; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hH0
    rcases hH0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have haR : (4 : ℝ) * (ek0N : ℝ) * S ≤ 9 * (h1 : ℝ) * DEN := by
        simpa only [S, DEN, Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr ha
      have hbR : (81 * 388 : ℝ) * (ek02N : ℝ) * DEN * (bcent : ℝ) * (bS : ℝ) * S * S ≤
          (9 * (h1 : ℝ) * DEN - 4 * (ek0N : ℝ) * S) ^ 2 * 9000000000 := by
        simpa only [S, DEN, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using
          (Int.cast_le (R := ℝ)).mpr hb
      have hdiff_nn : 0 ≤ H1 - (4 / 9 : ℝ) * ((ek0N : ℝ) / DEN) := by
        have hdiv := div_le_div_of_nonneg_right haR (by positivity : (0 : ℝ) ≤ 9 * S * DEN)
        dsimp only [H1, S, DEN] at hdiv ⊢; linarith only [hdiv]
      have hsq : (388 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β) ≤
          (H1 - (4 / 9 : ℝ) * ((ek0N : ℝ) / DEN)) ^ 2 := by
        have h1_le : (388 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β) ≤
            (388 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * ((bcent : ℝ) * (bS : ℝ) / 900000) :=
          mul_le_mul_of_nonneg_left hbp8_le (by positivity)
        have h2_le : (388 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * ((bcent : ℝ) * (bS : ℝ) / 900000) ≤
            (H1 - (4 / 9 : ℝ) * ((ek0N : ℝ) / DEN)) ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hbR (by positivity : (0 : ℝ) ≤ 81 * S ^ 2 * DEN ^ 2 * 9000000000)
          have hL : (81 * 388 : ℝ) * (ek02N : ℝ) * DEN * (bcent : ℝ) * (bS : ℝ) * S * S / (81 * S ^ 2 * DEN ^ 2 * 9000000000) =
              (388 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * ((bcent : ℝ) * (bS : ℝ) / 900000) := by
            dsimp only [S, DEN]; ring
          have hR : (9 * (h1 : ℝ) * DEN - 4 * (ek0N : ℝ) * S) ^ 2 * 9000000000 / (81 * S ^ 2 * DEN ^ 2 * 9000000000) =
              (H1 - (4 / 9 : ℝ) * ((ek0N : ℝ) / DEN)) ^ 2 := by
            dsimp only [H1, S, DEN]; ring
          rwa [hL, hR] at hdiv
        exact h1_le.trans h2_le
      linarith only [Real.sqrt_le_iff.mpr ⟨hdiff_nn, hsq⟩]
    · right
      have haR : (ek0N : ℝ) * S ≤ 2 * (h1 : ℝ) * DEN := by
        simpa only [S, DEN, Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr ha
      have hbR : (4 * 337 : ℝ) * (ek02N : ℝ) * DEN * (bcent : ℝ) * (bS : ℝ) * S * S ≤
          (2 * (h1 : ℝ) * DEN - (ek0N : ℝ) * S) ^ 2 * 9000000000 := by
        simpa only [S, DEN, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using
          (Int.cast_le (R := ℝ)).mpr hb
      have hdiff_nn : 0 ≤ H1 - (1 / 2 : ℝ) * ((ek0N : ℝ) / DEN) := by
        have hdiv := div_le_div_of_nonneg_right haR (by positivity : (0 : ℝ) ≤ 2 * S * DEN)
        dsimp only [H1, S, DEN] at hdiv ⊢; linarith only [hdiv]
      have hsq : (337 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β) ≤
          (H1 - (1 / 2 : ℝ) * ((ek0N : ℝ) / DEN)) ^ 2 := by
        have h1_le : (337 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β) ≤
            (337 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * ((bcent : ℝ) * (bS : ℝ) / 900000) :=
          mul_le_mul_of_nonneg_left hbp8_le (by positivity)
        have h2_le : (337 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * ((bcent : ℝ) * (bS : ℝ) / 900000) ≤
            (H1 - (1 / 2 : ℝ) * ((ek0N : ℝ) / DEN)) ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hbR (by positivity : (0 : ℝ) ≤ 4 * S ^ 2 * DEN ^ 2 * 9000000000)
          have hL : (4 * 337 : ℝ) * (ek02N : ℝ) * DEN * (bcent : ℝ) * (bS : ℝ) * S * S / (4 * S ^ 2 * DEN ^ 2 * 9000000000) =
              (337 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * ((bcent : ℝ) * (bS : ℝ) / 900000) := by
            dsimp only [S, DEN]; ring
          have hR : (2 * (h1 : ℝ) * DEN - (ek0N : ℝ) * S) ^ 2 * 9000000000 / (4 * S ^ 2 * DEN ^ 2 * 9000000000) =
              (H1 - (1 / 2 : ℝ) * ((ek0N : ℝ) / DEN)) ^ 2 := by
            dsimp only [H1, S, DEN]; ring
          rwa [hL, hR] at hdiv
        exact h1_le.trans h2_le
      linarith only [Real.sqrt_le_iff.mpr ⟨hdiff_nn, hsq⟩]
  have hHa_step (hn hp : Int) (hhp : 0 ≤ (hp : ℝ)) (hchk : checkB1H hn hp (Int.ofNat bcent) bS = true) :
      ((4 / 9 : ℝ) * ((hp : ℝ) / S) + Real.sqrt ((388 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * (8 * β * torusP3 M β)) ≤ (hn : ℝ) / S) ∨
      ((1 / 2 : ℝ) * ((hp : ℝ) / S) + Real.sqrt ((337 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * (8 * β * torusP3 M β)) ≤ (hn : ℝ) / S) := by
    unfold checkB1H at hchk; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have haR : (4 : ℝ) * (hp : ℝ) ≤ 9 * (hn : ℝ) := by
        simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr ha
      have hbR : (81 * 388 * 7 : ℝ) * (hp : ℝ) * S * (bcent : ℝ) * (bS : ℝ) ≤
          (9 * (hn : ℝ) - 4 * (hp : ℝ)) ^ 2 * 90000000000 := by
        simpa only [S, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using
          (Int.cast_le (R := ℝ)).mpr hb
      have hdiff_nn : 0 ≤ (hn : ℝ) / S - (4 / 9 : ℝ) * ((hp : ℝ) / S) := by
        have hdiv := div_le_div_of_nonneg_right haR (by positivity : (0 : ℝ) ≤ 9 * S)
        dsimp only [S] at hdiv ⊢; linarith only [hdiv]
      have hsq : (388 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * (8 * β * torusP3 M β) ≤
          ((hn : ℝ) / S - (4 / 9 : ℝ) * ((hp : ℝ) / S)) ^ 2 := by
        have h1_le : (388 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * (8 * β * torusP3 M β) ≤
            (388 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) :=
          mul_le_mul_of_nonneg_left hbp8_le (by positivity)
        have h2_le : (388 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) ≤
            ((hn : ℝ) / S - (4 / 9 : ℝ) * ((hp : ℝ) / S)) ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hbR (by positivity : (0 : ℝ) ≤ 81 * S ^ 2 * 90000000000)
          have hL : (81 * 388 * 7 : ℝ) * (hp : ℝ) * S * (bcent : ℝ) * (bS : ℝ) / (81 * S ^ 2 * 90000000000) =
              (388 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) := by
            dsimp only [S]; ring
          have hR : (9 * (hn : ℝ) - 4 * (hp : ℝ)) ^ 2 * 90000000000 / (81 * S ^ 2 * 90000000000) =
              ((hn : ℝ) / S - (4 / 9 : ℝ) * ((hp : ℝ) / S)) ^ 2 := by
            dsimp only [S]; ring
          rwa [hL, hR] at hdiv
        exact h1_le.trans h2_le
      linarith only [Real.sqrt_le_iff.mpr ⟨hdiff_nn, hsq⟩]
    · right
      have haR : (hp : ℝ) ≤ 2 * (hn : ℝ) := by
        simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr ha
      have hbR : (4 * 337 * 7 : ℝ) * (hp : ℝ) * S * (bcent : ℝ) * (bS : ℝ) ≤
          (2 * (hn : ℝ) - (hp : ℝ)) ^ 2 * 90000000000 := by
        simpa only [S, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using
          (Int.cast_le (R := ℝ)).mpr hb
      have hdiff_nn : 0 ≤ (hn : ℝ) / S - (1 / 2 : ℝ) * ((hp : ℝ) / S) := by
        have hdiv := div_le_div_of_nonneg_right haR (by positivity : (0 : ℝ) ≤ 2 * S)
        dsimp only [S] at hdiv ⊢; linarith only [hdiv]
      have hsq : (337 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * (8 * β * torusP3 M β) ≤
          ((hn : ℝ) / S - (1 / 2 : ℝ) * ((hp : ℝ) / S)) ^ 2 := by
        have h1_le : (337 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * (8 * β * torusP3 M β) ≤
            (337 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) :=
          mul_le_mul_of_nonneg_left hbp8_le (by positivity)
        have h2_le : (337 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) ≤
            ((hn : ℝ) / S - (1 / 2 : ℝ) * ((hp : ℝ) / S)) ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hbR (by positivity : (0 : ℝ) ≤ 4 * S ^ 2 * 90000000000)
          have hL : (4 * 337 * 7 : ℝ) * (hp : ℝ) * S * (bcent : ℝ) * (bS : ℝ) / (4 * S ^ 2 * 90000000000) =
              (337 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hp : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) := by
            dsimp only [S]; ring
          have hR : (2 * (hn : ℝ) - (hp : ℝ)) ^ 2 * 90000000000 / (4 * S ^ 2 * 90000000000) =
              ((hn : ℝ) / S - (1 / 2 : ℝ) * ((hp : ℝ) / S)) ^ 2 := by
            dsimp only [S]; ring
          rwa [hL, hR] at hdiv
        exact h1_le.trans h2_le
      linarith only [Real.sqrt_le_iff.mpr ⟨hdiff_nn, hsq⟩]
  have hO_step (ok hk : Int) (hhk : 0 ≤ (hk : ℝ)) (hchk : checkB1O ok hk (Int.ofNat bcent) bS = true) :
      (1 / 18 : ℝ) * ((hk : ℝ) / S) +
        Real.sqrt ((243 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hk : ℝ) / S)) * (8 * β * torusP3 M β)) ≤ (ok : ℝ) / S := by
    unfold checkB1O at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have haR : (hk : ℝ) ≤ 18 * (ok : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hchk.1
    have hbR : (324 * 243 * 7 : ℝ) * (hk : ℝ) * S * (bcent : ℝ) * (bS : ℝ) ≤
        (18 * (ok : ℝ) - (hk : ℝ)) ^ 2 * 90000000000 := by
      simpa only [S, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using
        (Int.cast_le (R := ℝ)).mpr hchk.2
    have hdiff_nn : 0 ≤ (ok : ℝ) / S - (1 / 18 : ℝ) * ((hk : ℝ) / S) := by
      have hdiv := div_le_div_of_nonneg_right haR (by positivity : (0 : ℝ) ≤ 18 * S)
      dsimp only [S] at hdiv ⊢; linarith only [hdiv]
    have hsq : (243 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hk : ℝ) / S)) * (8 * β * torusP3 M β) ≤
        ((ok : ℝ) / S - (1 / 18 : ℝ) * ((hk : ℝ) / S)) ^ 2 := by
      have h1_le : (243 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hk : ℝ) / S)) * (8 * β * torusP3 M β) ≤
          (243 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hk : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) :=
        mul_le_mul_of_nonneg_left hbp8_le (by positivity)
      have h2_le : (243 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hk : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) ≤
          ((ok : ℝ) / S - (1 / 18 : ℝ) * ((hk : ℝ) / S)) ^ 2 := by
        have hdiv := div_le_div_of_nonneg_right hbR (by positivity : (0 : ℝ) ≤ 324 * S ^ 2 * 90000000000)
        have hL : (324 * 243 * 7 : ℝ) * (hk : ℝ) * S * (bcent : ℝ) * (bS : ℝ) / (324 * S ^ 2 * 90000000000) =
            (243 / 10000 : ℝ) * ((7 / 10 : ℝ) * ((hk : ℝ) / S)) * ((bcent : ℝ) * (bS : ℝ) / 900000) := by
          dsimp only [S]; ring
        have hR : (18 * (ok : ℝ) - (hk : ℝ)) ^ 2 * 90000000000 / (324 * S ^ 2 * 90000000000) =
            ((ok : ℝ) / S - (1 / 18 : ℝ) * ((hk : ℝ) / S)) ^ 2 := by
          dsimp only [S]; ring
        rwa [hL, hR] at hdiv
      exact h1_le.trans h2_le
    linarith only [Real.sqrt_le_iff.mpr ⟨hdiff_nn, hsq⟩]
  have hHa2 := hHa_step h2 h1 hh1R hH2
  have hHa3 := hHa_step h3 h2 hh2R hH3
  have hOo1 := hO_step o1 h1 hh1R hO1
  have hOo2 := hO_step o2 h2 hh2R hO2
  have hOo3 := hO_step o3 h3 hh3R hO3
  have hS3_r : (17 / 100 : ℝ) * H2 * B0 ≤ S3 ^ 2 := by
    have h : (17 * 7 : ℝ) * (h2 : ℝ) * (bcent : ℝ) * (bS : ℝ) * S ≤ (s3 : ℝ) * (s3 : ℝ) * 5400000000 := by
      simpa only [S, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hS3
    have hdiv := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 5400000000 * S ^ 2)
    have hL : (17 * 7 : ℝ) * (h2 : ℝ) * (bcent : ℝ) * (bS : ℝ) * S / (5400000000 * S ^ 2) = (17 / 100 : ℝ) * H2 * B0 := by
      dsimp only [H2, B0, β, S]; ring
    have hR : (s3 : ℝ) * (s3 : ℝ) * 5400000000 / (5400000000 * S ^ 2) = S3 ^ 2 := by dsimp only [S3, S]; ring
    rwa [hL, hR] at hdiv
  have hS2_r : (17 / 100 : ℝ) * H1 * B3 ≤ S2 ^ 2 := by
    have h : (17 : ℝ) * (h1 : ℝ) * (b3 : ℝ) ≤ (s2 : ℝ) * (s2 : ℝ) * 100 := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hS2
    have hdiv := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 100 * S ^ 2)
    have hL : (17 : ℝ) * (h1 : ℝ) * (b3 : ℝ) / (100 * S ^ 2) = (17 / 100 : ℝ) * H1 * B3 := by dsimp only [H1, B3, S]; ring
    have hR : (s2 : ℝ) * (s2 : ℝ) * 100 / (100 * S ^ 2) = S2 ^ 2 := by dsimp only [S2, S]; ring
    rwa [hL, hR] at hdiv
  have hS1_r : (17 / 100 : ℝ) * ((ek0N : ℝ) / DEN) * B2 ≤ S1 ^ 2 := by
    have h : (17 : ℝ) * (ek0N : ℝ) * (b2 : ℝ) * S ≤ (s1 : ℝ) * (s1 : ℝ) * 100 * DEN := by
      simpa only [S, DEN, Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hS1
    have hdiv := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 100 * S ^ 2 * DEN)
    have hL : (17 : ℝ) * (ek0N : ℝ) * (b2 : ℝ) * S / (100 * S ^ 2 * DEN) = (17 / 100 : ℝ) * ((ek0N : ℝ) / DEN) * B2 := by
      dsimp only [B2, S, DEN]; ring
    have hR : (s1 : ℝ) * (s1 : ℝ) * 100 * DEN / (100 * S ^ 2 * DEN) = S1 ^ 2 := by dsimp only [S1, S, DEN]; ring
    rwa [hL, hR] at hdiv
  -- Helper: conjugating a Hermitian traceless matrix preserves `star`, `trace`, norm², and pointwise `≤ 7/10`!
  have hconj_sq (g : G3) (X : M3) :
      (star (su3Mat g) * X * su3Mat g * (star (su3Mat g) * X * su3Mat g)).trace.re / 3 = (X * X).trace.re / 3 := by
    congr 1; congr 1
    calc _ = (star (su3Mat g) * X * ((su3Mat g * star (su3Mat g)) * X) * su3Mat g).trace := by simp only [Matrix.mul_assoc]
      _ = (su3Mat g * (star (su3Mat g) * (X * X))).trace := by
            rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((su3Mat g * star (su3Mat g)) * (X * X)).trace := by simp only [Matrix.mul_assoc]
      _ = (X * X).trace := by rw [su3Mat_mul_star, Matrix.one_mul]
  have hM0_le (U : Configuration su3GaugeGroup (evenSide M)) : (M0 U * M0 U).trace.re / 3 ≤ 7 / 10 := by
    rw [hM0_sq U]; exact su3_k0_le_seven_tenths (torusPlaq M U 0)
  have hEm0 : torusExpect M β (fun U => (M0 U * M0 U).trace.re / 3) ≤ (ek0N : ℝ) / DEN := by
    simp_rw [hM0_sq]; exact hEk0
  have hEm02 : torusExpect M β (fun U => ((M0 U * M0 U).trace.re / 3) ^ 2) ≤ (ek02N : ℝ) / DEN := by
    simp_rw [hM0_sq]; exact hEk02
  -- Extract `z4StarInBox` at depth `dd + 1` cleanly!
  have hStarBox_of_valid {dd : Nat} {q : Z4EdgePlaq} (hq : q.μ ≠ q.ν) {fb : List Z4Edge} (h : z4B2Valid (dd + 1) q fb = true) :
      z4StarInBox q = true := by
    unfold z4B2Valid z4B2Step at h
    have hf : z4StarInBoxFast q = true := by
      by_contra hc; simp only [Bool.not_eq_true] at hc; rw [hc] at h; simp at h
    exact z4StarInBox_of_fast hq hf
  -- Step 1 (Depth 3 → Depth 2): Apply `z4B2_oneStep_le` at `d = 2`!
  have hstep3 := z4B2_oneStep_le M hM hβ 2 rp hμν (z4EPEdges z4P0) hV cM0 hM0_star hM0_tr hM0_le
    hM0_indep_base hM0_indep_out (div_nonneg hb2R (by norm_num)) (div_nonneg hs1R (by norm_num))
    hEm0 hEm02 hHa1 hOo1 hS1_r ?_
  · have hFinR : (bcent : ℝ) * (bcent : ℝ) * (17 * (ek0N : ℝ) * S + (500 * (o1 : ℝ) + 1125 * (b2 : ℝ) + 750 * (s1 : ℝ)) * DEN) ≤
        (b1S : ℝ) * 500 * S * DEN := by
      simpa only [S, DEN, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] using
        (Int.cast_le (R := ℝ)).mpr hFin
    have hle_b1 : (β ^ 2 / 36 : ℝ) * ((17 / 100 : ℝ) * ((ek0N : ℝ) / DEN) + 5 * O1 + (45 / 4 : ℝ) * B2 + (15 / 2 : ℝ) * S1) ≤
        (b1S : ℝ) / 72000 := by
      have hdiv := div_le_div_of_nonneg_right hFinR (by positivity : (0 : ℝ) ≤ 36000000 * S * DEN)
      have hL : (bcent : ℝ) * (bcent : ℝ) * (17 * (ek0N : ℝ) * S + (500 * (o1 : ℝ) + 1125 * (b2 : ℝ) + 750 * (s1 : ℝ)) * DEN) /
            (36000000 * S * DEN) =
          (β ^ 2 / 36 : ℝ) * ((17 / 100 : ℝ) * ((ek0N : ℝ) / DEN) + 5 * O1 + (45 / 4 : ℝ) * B2 + (15 / 2 : ℝ) * S1) := by
        dsimp only [β, O1, B2, S1, S, DEN]; ring
      have hR : (b1S : ℝ) * 500 * S * DEN / (36000000 * S * DEN) = (b1S : ℝ) / 72000 := by
        dsimp only [S, DEN]; ring
      rwa [hL, hR] at hdiv
    exact hstep3.trans hle_b1
  · -- Child bound at Depth 2 (`z4B2 ≤ B2`)!
    intro γ1 k1 q1 hnot1 hV2
    set forb1 := z4EPEdges z4P0 ++ z4EPEdges rp
    set rp1 := z4Rebase q1 k1
    have hq1_μν := z4StarPlaq_mu_ne_nu hμν γ1.succ
    have hq1Box := z4StarInBox_imp_EPInBox (hStarBox_of_valid hμν hV) γ1.succ
    have he1Box : z4InBox (z4EPEdge q1 k1).s = true := by
      simp only [z4EPInBox, z4EPEdges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq1Box
      match k1 with
      | 0 => exact hq1Box.1
      | 1 => exact hq1Box.2.1
      | 2 => exact hq1Box.2.2.1
      | 3 => exact hq1Box.2.2.2
    let M1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q1 k1)) * su3MatrixSymE (z4EPVal M U rp) (M0 U) * su3Mat (z4RebaseG M U q1 k1)
    have cSym0 : Continuous (fun U => su3MatrixSymE (z4EPVal M U rp) (M0 U)) := by
      unfold su3MatrixSymE su3Em
      have cU0 := su3Mat_continuous.comp (z4EPVal_continuous M rp)
      exact (((cU0.mul cM0).add (cM0.mul (continuous_star.comp cU0))).const_smul (1 / 2 : ℂ)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU0.mul cM0).matrix_trace)).div_const 3)).smul continuous_const)
    have cM1 : Continuous M1 :=
      ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1))).mul cSym0).mul
        (su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1))
    have hM1_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M1 U) = M1 U := by
      dsimp only [M1]; rw [star_mul, star_mul, star_star, su3MatrixSymE_star _ (hM0_star U), ← Matrix.mul_assoc]
    have hM1_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M1 U).trace = 0 := by
      dsimp only [M1]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3MatrixSymE_trace _ (hM0_star U)]
    have hM1_sq (U : Configuration su3GaugeGroup (evenSide M)) :
        (M1 U * M1 U).trace.re / 3 = su3Ha (z4EPVal M U rp) (M0 U) := by
      dsimp only [M1]; rw [hconj_sq, (su3MatrixSymE_sq_trace_and_le _ (hM0_star U)).1]
    have hM1_le (U : Configuration su3GaugeGroup (evenSide M)) : (M1 U * M1 U).trace.re / 3 ≤ 7 / 10 := by
      rw [hM1_sq U]; exact (su3MatrixSymE_sq_trace_and_le _ (hM0_star U)).2.2.trans (hM0_le U)
    -- If `B2 ≥ B0`, base bound `z4B2_base_le` closes immediately!
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hB2
    rcases hB2 with hB2_b0 | hB2_rec
    · have h1 : (7 : ℝ) * (bcent : ℝ) * (bS : ℝ) * S ≤ (b2 : ℝ) * 54000000 := by
        simpa only [S, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hB2_b0
      have h2 := z4B2_base_le M hβ rp1 cM1 hM1_star hM1_le
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 54000000 * S)
      have hL : (7 : ℝ) * (bcent : ℝ) * (bS : ℝ) * S / (54000000 * S) = (14 / 15 : ℝ) * β * ((bS : ℝ) / 72000) := by
        dsimp only [β, S]; ring
      have hR : (b2 : ℝ) * 54000000 / (54000000 * S) = B2 := by dsimp only [B2, S]; ring
      rw [hL, hR] at hdiv
      have h3 : (14 / 15 : ℝ) * β * torusP3 M β ≤ (14 / 15 : ℝ) * β * ((bS : ℝ) / 72000) :=
        mul_le_mul_of_nonneg_left hP3 (by positivity)
      exact h2.trans (h3.trans hdiv)
    · -- Depth 2 step!
      have hM1_indep_base (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
          M1 (Function.update U (embedSite M rp1.x, rp1.μ) u) = M1 U := by
        have hbase1 : (embedSite M rp1.x, rp1.μ) = embedEdge M (z4EPEdge q1 k1) := by
          rw [← z4Rebase_baseEdge q1 k1]; unfold z4EPEdge embedEdge; cases rp1.negDir <;> rfl
        have hnot1_rp : (z4EPEdges rp).contains (z4EPEdge q1 k1) = false := by
          rw [z4_contains_false_iff] at hnot1 ⊢
          simp only [forb1, List.mem_append, not_or] at hnot1; exact hnot1.2
        dsimp only [M1]; rw [hbase1,
          z4RebaseG_indep_of_not_mem hM hq1Box k1 he1Box (fun e' he' => (z4RebaseGEdges_subset_and_ne hq1_μν k1 e' he').2) U u,
          z4EPVal_indep hM (z4StarInBox_imp_self (hStarBox_of_valid hμν hV)) he1Box hnot1_rp U u,
          hM0_indep_out _ he1Box hnot1 U u]
      have hM1_indep_out (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (forb1 ++ z4EPEdges rp1).contains e = false)
          (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
          M1 (Function.update U (embedEdge M e) u) = M1 U := by
        rw [z4_contains_false_iff] at hnot
        simp only [List.mem_append, not_or] at hnot
        have hnot_f1 : forb1.contains e = false := z4_contains_false_iff.mpr hnot.1
        have hnot_rp : (z4EPEdges rp).contains e = false := by
          rw [z4_contains_false_iff]; simp only [forb1, List.mem_append, not_or] at hnot; exact hnot.1.2
        have hg_ind : z4RebaseG M (Function.update U (embedEdge M e) u) q1 k1 = z4RebaseG M U q1 k1 := by
          refine z4RebaseG_indep_of_not_mem hM hq1Box k1 heBox (fun e' he' hc => ?_) U u
          have hmem := (z4Rebase_edges_mem q1 k1 e).mpr (hc ▸ (z4RebaseGEdges_subset_and_ne hq1_μν k1 e' he').1)
          exact hnot.2 hmem
        dsimp only [M1]
        rw [hg_ind, z4EPVal_indep hM (z4StarInBox_imp_self (hStarBox_of_valid hμν hV)) heBox hnot_rp U u,
          hM0_indep_out e heBox hnot_f1 U u]
      have hEm1 : torusExpect M β (fun U => (M1 U * M1 U).trace.re / 3) ≤ H1 := by
        simp_rw [hM1_sq]
        have hq0 := torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rp.x) hμν rp.negDir cM0 hM0_star hM0_tr hM0_indep_base
        dsimp only [z4EPVal] at hq0 ⊢
        rcases hHa1 with ha | hb
        · have hsq : Real.sqrt ((388 / 10000 : ℝ) * torusExpect M β (fun U => ((M0 U * M0 U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) ≤
              Real.sqrt ((388 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEm02 (by norm_num)) (by positivity))
          linarith only [hq0.2.2.1, hEm0, hsq, ha]
        · have hsq : Real.sqrt ((337 / 10000 : ℝ) * torusExpect M β (fun U => ((M0 U * M0 U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) ≤
              Real.sqrt ((337 / 10000 : ℝ) * ((ek02N : ℝ) / DEN) * (8 * β * torusP3 M β)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEm02 (by norm_num)) (by positivity))
          linarith only [hq0.2.2.2, hEm0, hsq, hb]
      have hEm1_2 : torusExpect M β (fun U => ((M1 U * M1 U).trace.re / 3) ^ 2) ≤ (7 / 10 : ℝ) * H1 := by
        have cM12 : Continuous (fun U => (M1 U * M1 U).trace.re / 3) :=
          (Complex.continuous_re.comp ((cM1.mul cM1).matrix_trace)).div_const 3
        have h1 := torusExpect_mono M β
          (F := fun U => ((M1 U * M1 U).trace.re / 3) ^ 2)
          (G := fun U => (7 / 10 : ℝ) * ((M1 U * M1 U).trace.re / 3))
          (cM12.pow 2) (continuous_const.mul cM12) fun U => by
            have hnn : 0 ≤ (M1 U * M1 U).trace.re / 3 := div_nonneg (herm_sq_trace_re_nonneg _ (hM1_star U)) (by norm_num)
            nlinarith [hM1_le U]
        rw [torusExpect_const_mul] at h1; linarith only [h1, hEm1]
      have hstep2 := z4B2_oneStep_le M hM hβ 1 rp1 (z4Rebase_mu_ne_nu hq1_μν k1) forb1 hV2 cM1 hM1_star hM1_tr hM1_le
        hM1_indep_base hM1_indep_out (div_nonneg hb3R (by norm_num)) (div_nonneg hs2R (by norm_num))
        hEm1 hEm1_2 hHa2 hOo2 hS2_r ?_
      · have hB2R : (bcent : ℝ) * (bcent : ℝ) * (17 * (h1 : ℝ) + 500 * (o2 : ℝ) + 1125 * (b3 : ℝ) + 750 * (s2 : ℝ)) ≤
            (b2 : ℝ) * 36000000 := by
          simpa only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] using
            (Int.cast_le (R := ℝ)).mpr hB2_rec
        have hle_b2 : (β ^ 2 / 36 : ℝ) * ((17 / 100 : ℝ) * H1 + 5 * O2 + (45 / 4 : ℝ) * B3 + (15 / 2 : ℝ) * S2) ≤ B2 := by
          have hdiv := div_le_div_of_nonneg_right hB2R (by positivity : (0 : ℝ) ≤ 36000000 * S)
          have hL : (bcent : ℝ) * (bcent : ℝ) * (17 * (h1 : ℝ) + 500 * (o2 : ℝ) + 1125 * (b3 : ℝ) + 750 * (s2 : ℝ)) /
                (36000000 * S) =
              (β ^ 2 / 36 : ℝ) * ((17 / 100 : ℝ) * H1 + 5 * O2 + (45 / 4 : ℝ) * B3 + (15 / 2 : ℝ) * S2) := by
            dsimp only [β, H1, O2, B3, S2, S]; ring
          have hR : (b2 : ℝ) * 36000000 / (36000000 * S) = B2 := by dsimp only [B2, S]; ring
          rwa [hL, hR] at hdiv
        exact hstep2.trans hle_b2
      · -- Child bound at Depth 1 (`z4B2 ≤ B3`)!
        intro γ2 k2 q2 hnot2 hV1
        set forb2 := forb1 ++ z4EPEdges rp1
        set rp2 := z4Rebase q2 k2
        have hq2_μν := z4StarPlaq_mu_ne_nu (z4Rebase_mu_ne_nu hq1_μν k1) γ2.succ
        have hq2Box := z4StarInBox_imp_EPInBox (hStarBox_of_valid (z4Rebase_mu_ne_nu hq1_μν k1) hV2) γ2.succ
        have he2Box : z4InBox (z4EPEdge q2 k2).s = true := by
          simp only [z4EPInBox, z4EPEdges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq2Box
          match k2 with
          | 0 => exact hq2Box.1
          | 1 => exact hq2Box.2.1
          | 2 => exact hq2Box.2.2.1
          | 3 => exact hq2Box.2.2.2
        let M2 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
          star (su3Mat (z4RebaseG M U q2 k2)) * su3MatrixSymE (z4EPVal M U rp1) (M1 U) * su3Mat (z4RebaseG M U q2 k2)
        have cSym1 : Continuous (fun U => su3MatrixSymE (z4EPVal M U rp1) (M1 U)) := by
          unfold su3MatrixSymE su3Em
          have cU1 := su3Mat_continuous.comp (z4EPVal_continuous M rp1)
          exact (((cU1.mul cM1).add (cM1.mul (continuous_star.comp cU1))).const_smul (1 / 2 : ℂ)).sub
            ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU1.mul cM1).matrix_trace)).div_const 3)).smul continuous_const)
        have cM2 : Continuous M2 :=
          ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))).mul cSym1).mul
            (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))
        have hM2_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M2 U) = M2 U := by
          dsimp only [M2]; rw [star_mul, star_mul, star_star, su3MatrixSymE_star _ (hM1_star U), ← Matrix.mul_assoc]
        have hM2_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M2 U).trace = 0 := by
          dsimp only [M2]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3MatrixSymE_trace _ (hM1_star U)]
        have hM2_sq (U : Configuration su3GaugeGroup (evenSide M)) :
            (M2 U * M2 U).trace.re / 3 = su3Ha (z4EPVal M U rp1) (M1 U) := by
          dsimp only [M2]; rw [hconj_sq, (su3MatrixSymE_sq_trace_and_le _ (hM1_star U)).1]
        have hM2_le (U : Configuration su3GaugeGroup (evenSide M)) : (M2 U * M2 U).trace.re / 3 ≤ 7 / 10 := by
          rw [hM2_sq U]; exact (su3MatrixSymE_sq_trace_and_le _ (hM1_star U)).2.2.trans (hM1_le U)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hB3
        rcases hB3 with hB3_b0 | hB3_rec
        · have h1 : (7 : ℝ) * (bcent : ℝ) * (bS : ℝ) * S ≤ (b3 : ℝ) * 54000000 := by
            simpa only [S, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hB3_b0
          have h2 := z4B2_base_le M hβ rp2 cM2 hM2_star hM2_le
          have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 54000000 * S)
          have hL : (7 : ℝ) * (bcent : ℝ) * (bS : ℝ) * S / (54000000 * S) = (14 / 15 : ℝ) * β * ((bS : ℝ) / 72000) := by
            dsimp only [β, S]; ring
          have hR : (b3 : ℝ) * 54000000 / (54000000 * S) = B3 := by dsimp only [B3, S]; ring
          rw [hL, hR] at hdiv
          have h3 : (14 / 15 : ℝ) * β * torusP3 M β ≤ (14 / 15 : ℝ) * β * ((bS : ℝ) / 72000) :=
            mul_le_mul_of_nonneg_left hP3 (by positivity)
          exact h2.trans (h3.trans hdiv)
        · -- Depth 1 step (children bounded by base `B0`)!
          have hM2_indep_base (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
              M2 (Function.update U (embedSite M rp2.x, rp2.μ) u) = M2 U := by
            have hbase2 : (embedSite M rp2.x, rp2.μ) = embedEdge M (z4EPEdge q2 k2) := by
              rw [← z4Rebase_baseEdge q2 k2]; unfold z4EPEdge embedEdge; cases rp2.negDir <;> rfl
            have hnot2_rp1 : (z4EPEdges rp1).contains (z4EPEdge q2 k2) = false := by
              rw [z4_contains_false_iff] at hnot2 ⊢
              simp only [forb2, List.mem_append, not_or] at hnot2; exact hnot2.2
            dsimp only [M2]; rw [hbase2,
              z4RebaseG_indep_of_not_mem hM hq2Box k2 he2Box (fun e' he' => (z4RebaseGEdges_subset_and_ne hq2_μν k2 e' he').2) U u,
              z4EPVal_indep hM (z4StarInBox_imp_self (hStarBox_of_valid (z4Rebase_mu_ne_nu hq1_μν k1) hV2)) he2Box hnot2_rp1 U u,
              hM1_indep_out _ he2Box hnot2 U u]
          have hM2_indep_out (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (forb2 ++ z4EPEdges rp2).contains e = false)
              (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
              M2 (Function.update U (embedEdge M e) u) = M2 U := by
            rw [z4_contains_false_iff] at hnot
            simp only [List.mem_append, not_or] at hnot
            have hnot_f2 : forb2.contains e = false := z4_contains_false_iff.mpr hnot.1
            have hnot_rp1 : (z4EPEdges rp1).contains e = false := by
              rw [z4_contains_false_iff]; simp only [forb2, List.mem_append, not_or] at hnot; exact hnot.1.2
            have hg_ind : z4RebaseG M (Function.update U (embedEdge M e) u) q2 k2 = z4RebaseG M U q2 k2 := by
              refine z4RebaseG_indep_of_not_mem hM hq2Box k2 heBox (fun e' he' hc => ?_) U u
              have hmem := (z4Rebase_edges_mem q2 k2 e).mpr (hc ▸ (z4RebaseGEdges_subset_and_ne hq2_μν k2 e' he').1)
              exact hnot.2 hmem
            dsimp only [M2]
            rw [hg_ind, z4EPVal_indep hM (z4StarInBox_imp_self (hStarBox_of_valid (z4Rebase_mu_ne_nu hq1_μν k1) hV2)) heBox hnot_rp1 U u,
              hM1_indep_out e heBox hnot_f2 U u]
          have hEm2 : torusExpect M β (fun U => (M2 U * M2 U).trace.re / 3) ≤ H2 := by
            simp_rw [hM2_sq]
            have hq1 := torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rp1.x) (z4Rebase_mu_ne_nu hq1_μν k1)
              rp1.negDir cM1 hM1_star hM1_tr hM1_indep_base
            dsimp only [z4EPVal] at hq1 ⊢
            rcases hHa2 with ha | hb
            · have hsq : Real.sqrt ((388 / 10000 : ℝ) * torusExpect M β (fun U => ((M1 U * M1 U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) ≤
                  Real.sqrt ((388 / 10000 : ℝ) * ((7 / 10 : ℝ) * H1) * (8 * β * torusP3 M β)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEm1_2 (by norm_num)) (by positivity))
              dsimp only [H1, H2] at hEm1 hsq ⊢
              linarith only [hq1.2.2.1, hEm1, hsq, ha]
            · have hsq : Real.sqrt ((337 / 10000 : ℝ) * torusExpect M β (fun U => ((M1 U * M1 U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) ≤
                  Real.sqrt ((337 / 10000 : ℝ) * ((7 / 10 : ℝ) * H1) * (8 * β * torusP3 M β)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEm1_2 (by norm_num)) (by positivity))
              dsimp only [H1, H2] at hEm1 hsq ⊢
              linarith only [hq1.2.2.2, hEm1, hsq, hb]
          have hEm2_2 : torusExpect M β (fun U => ((M2 U * M2 U).trace.re / 3) ^ 2) ≤ (7 / 10 : ℝ) * H2 := by
            have cM22 : Continuous (fun U => (M2 U * M2 U).trace.re / 3) :=
              (Complex.continuous_re.comp ((cM2.mul cM2).matrix_trace)).div_const 3
            have h1 := torusExpect_mono M β
              (F := fun U => ((M2 U * M2 U).trace.re / 3) ^ 2)
              (G := fun U => (7 / 10 : ℝ) * ((M2 U * M2 U).trace.re / 3))
              (cM22.pow 2) (continuous_const.mul cM22) fun U => by
                have hnn : 0 ≤ (M2 U * M2 U).trace.re / 3 := div_nonneg (herm_sq_trace_re_nonneg _ (hM2_star U)) (by norm_num)
                nlinarith [hM2_le U]
            rw [torusExpect_const_mul] at h1; linarith only [h1, hEm2]
          have hstep1 := z4B2_oneStep_le M hM hβ 0 rp2 (z4Rebase_mu_ne_nu hq2_μν k2) forb2 hV1 cM2 hM2_star hM2_tr hM2_le
            hM2_indep_base hM2_indep_out (by dsimp only [B0, β]; positivity) (div_nonneg hs3R (by norm_num))
            hEm2 hEm2_2 hHa3 hOo3 hS3_r fun γ3 k3 _ _ => by
              set q3 := z4StarPlaq rp2 γ3.succ
              have cSym2 : Continuous (fun U => su3MatrixSymE (z4EPVal M U rp2) (M2 U)) := by
                unfold su3MatrixSymE su3Em
                have cU2 := su3Mat_continuous.comp (z4EPVal_continuous M rp2)
                exact (((cU2.mul cM2).add (cM2.mul (continuous_star.comp cU2))).const_smul (1 / 2 : ℂ)).sub
                  ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU2.mul cM2).matrix_trace)).div_const 3)).smul continuous_const)
              have cM3 : Continuous (fun U => star (su3Mat (z4RebaseG M U q3 k3)) *
                  su3MatrixSymE (z4EPVal M U rp2) (M2 U) * su3Mat (z4RebaseG M U q3 k3)) :=
                ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q3 k3))).mul cSym2).mul
                  (su3Mat_continuous.comp (z4RebaseG_continuous M q3 k3))
              have hM3_st (U : Configuration su3GaugeGroup (evenSide M)) :
                  star (star (su3Mat (z4RebaseG M U q3 k3)) * su3MatrixSymE (z4EPVal M U rp2) (M2 U) *
                    su3Mat (z4RebaseG M U q3 k3)) =
                  star (su3Mat (z4RebaseG M U q3 k3)) * su3MatrixSymE (z4EPVal M U rp2) (M2 U) *
                    su3Mat (z4RebaseG M U q3 k3) := by
                rw [star_mul, star_mul, star_star, su3MatrixSymE_star _ (hM2_star U), ← Matrix.mul_assoc]
              have hM3_le (U : Configuration su3GaugeGroup (evenSide M)) :
                  ((star (su3Mat (z4RebaseG M U q3 k3)) * su3MatrixSymE (z4EPVal M U rp2) (M2 U) *
                      su3Mat (z4RebaseG M U q3 k3)) *
                    (star (su3Mat (z4RebaseG M U q3 k3)) * su3MatrixSymE (z4EPVal M U rp2) (M2 U) *
                      su3Mat (z4RebaseG M U q3 k3))).trace.re / 3 ≤ 7 / 10 := by
                rw [hconj_sq, (su3MatrixSymE_sq_trace_and_le _ (hM2_star U)).1]
                exact (su3MatrixSymE_sq_trace_and_le _ (hM2_star U)).2.2.trans (hM2_le U)
              have hbase := z4B2_base_le M hβ (z4Rebase q3 k3) cM3 hM3_st hM3_le
              have h3 : (14 / 15 : ℝ) * β * torusP3 M β ≤ B0 := by
                dsimp only [B0]; exact mul_le_mul_of_nonneg_left hP3 (by positivity)
              exact hbase.trans h3
          have hB3R : (bcent : ℝ) * (bcent : ℝ) *
                (54000000 * (17 * (h2 : ℝ) + 500 * (o3 : ℝ) + 750 * (s3 : ℝ)) + 1125 * 7 * (bcent : ℝ) * (bS : ℝ) * S) ≤
              (b3 : ℝ) * 36000000 * 54000000 := by
            simpa only [S, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] using
              (Int.cast_le (R := ℝ)).mpr hB3_rec
          have hle_b3 : (β ^ 2 / 36 : ℝ) * ((17 / 100 : ℝ) * H2 + 5 * O3 + (45 / 4 : ℝ) * B0 + (15 / 2 : ℝ) * S3) ≤ B3 := by
            have hdiv := div_le_div_of_nonneg_right hB3R (by positivity : (0 : ℝ) ≤ 36000000 * 54000000 * S)
            have hL : (bcent : ℝ) * (bcent : ℝ) *
                  (54000000 * (17 * (h2 : ℝ) + 500 * (o3 : ℝ) + 750 * (s3 : ℝ)) + 1125 * 7 * (bcent : ℝ) * (bS : ℝ) * S) /
                  (36000000 * 54000000 * S) =
                (β ^ 2 / 36 : ℝ) * ((17 / 100 : ℝ) * H2 + 5 * O3 + (45 / 4 : ℝ) * B0 + (15 / 2 : ℝ) * S3) := by
              dsimp only [β, H2, O3, B0, S3, S]; ring
            have hR : (b3 : ℝ) * 36000000 * 54000000 / (36000000 * 54000000 * S) = B3 := by dsimp only [B3, S]; ring
            rwa [hL, hR] at hdiv
          exact hstep1.trans hle_b3

private lemma z4B2Valid_slice_0_0 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 0) γ.succ) 1) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_0_1 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 0) γ.succ) 2) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_0_2 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 0) γ.succ) 3) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_1_0 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 1) γ.succ) 1) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_1_1 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 1) γ.succ) 2) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_1_2 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 1) γ.succ) 3) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_2_0 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) γ.succ) 1) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_2_1 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) γ.succ) 2) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_2_2 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) γ.succ) 3) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_3_0 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 3) γ.succ) 1) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_3_1 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 3) γ.succ) 2) (z4EPEdges z4P0) = true := by decide
private lemma z4B2Valid_slice_3_2 : ∀ γ : Fin 5, z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 3) γ.succ) 3) (z4EPEdges z4P0) = true := by decide

/-- All `60` neighbor-edge pairs `(k0 ∈ Fin 4, γ ∈ Fin 5, ke ∈ {1, 2, 3})` around `z4P0` satisfy
    the hereditary depth-3 `z4B2Valid 3` box & cleanliness certificate inside `[-3, 4]⁴` (`by decide`, `0` sorry)! -/
theorem z4B2Valid_all_sixty_neighbors :
    ∀ (k0 : Fin 4) (γ : Fin 5) (ke : Fin 3),
      z4B2Valid 3 (z4Rebase (z4StarPlaq (z4Rebase z4P0 k0) γ.succ) ke.succ) (z4EPEdges z4P0) = true := by
  intro k0 γ ke
  match k0, ke with
  | 0, 0 => exact z4B2Valid_slice_0_0 γ
  | 0, 1 => exact z4B2Valid_slice_0_1 γ
  | 0, 2 => exact z4B2Valid_slice_0_2 γ
  | 1, 0 => exact z4B2Valid_slice_1_0 γ
  | 1, 1 => exact z4B2Valid_slice_1_1 γ
  | 1, 2 => exact z4B2Valid_slice_1_2 γ
  | 2, 0 => exact z4B2Valid_slice_2_0 γ
  | 2, 1 => exact z4B2Valid_slice_2_1 γ
  | 2, 2 => exact z4B2Valid_slice_2_2 γ
  | 3, 0 => exact z4B2Valid_slice_3_0 γ
  | 3, 1 => exact z4B2Valid_slice_3_1 γ
  | 3, 2 => exact z4B2Valid_slice_3_2 γ

/-! ### Section 4C: Universal Depth-2 & Depth-(2,1) `|R_{0,0}|` Bounds on `(2M)⁴` (`M ≥ 4`)

Here I prove:
1. Universal `SU(3)` `Φ_R` IBP & adjoint-contraction double-SD helpers (`z4_self_self_le`,
   `z4_self_T_ext_le`, `z4_linear_contraction_double_sd_le`, `z4_two_sided_sd_expand`),
2. **Depth-2 (`wilsonTorus_r00_depth2_bound`):** `|R_{0,0}| ≤ (20345/10000) β³ P_3` for all `M ≥ 4`, `β ≥ 0`,
3. **Unconditional low-β plaquette cap (`wilsonTorus_p3_le_223_1000`):** `P_3(β) ≤ 223/1000` for all `M ≥ 4`, `bcent ≤ 120`,
4. **Depth-(2,1) (`wilsonTorus_r00_depth21_bound`):**
   `|R_{0,0}| ≤ (5695/10000) β³ P_3 + (10731/10000) β⁴ P_3 + (40/10000) β³ √(β P_3)` for all `M ≥ 4`, `bcent ≤ 120`,
   via 3-step `W_{Ha2}` (`7/10 → 513/1000 → 401/1000 → 343/1000`) on the single singly-clean `orth` triple!
5. **`wilsonTorus_r00_of_checkD21AMGM` & `wilsonTorus_feasibleSysM3Torus_d21`**: exact pure-integer AM-GM bridge into `FeasibleSysM3Torus ℝ`! -/

lemma z4EPVal_starP0_eq_torusPlaq (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (α : Fin 6) :
    z4EPVal M U (z4StarPlaq z4P0 α) = torusPlaq M U α := by
  have hsym := torusPlaq_edgeDirSym_eq_z4StarPlaq z4P0 (by decide : z4P0.μ ≠ z4P0.ν) α U
  rw [← hsym]
  have hid : edgeDirSym (embedSite M z4P0.x) z4P0.μ z4P0.ν z4P0.negDir U = U := by
    funext ⟨y, κ⟩
    have hperm : axisPerm01 (0 : Axis) 1 = 1 := by ext a; fin_cases a <;> decide
    have hsite0 : embedSite M z4P0.x = 0 := by
      funext a; fin_cases a <;> (change ((0 : Int) : ZMod (evenSide M).val) = 0; exact Int.cast_zero)
    rw [hsite0]
    change edgeDirSym 0 0 1 false U (y, κ) = U (y, κ)
    unfold edgeDirSym; simp only [Bool.false_eq_true, ↓reduceIte, hperm, permConfig, shiftVec_apply,
      Equiv.Perm.one_apply, add_zero]
    have hp : permSite (1 : Equiv.Perm Axis) y = y := by funext a; rfl
    rw [hp]
  rw [hid]

lemma z4_su3K_rebase_trace (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (ep : Z4EdgePlaq) (k : Fin 4) {B : M3} (hBs : star B = B) (hBt : B.trace = 0) :
    (su3K (z4EPVal M U ep) * B).trace.re / 3 =
      (if z4RebaseIsInv ep k then (-1 : ℝ) else 1) *
        su3Km (z4EPVal M U (z4Rebase ep k))
          (star (su3Mat (z4RebaseG M U ep k)) * B * su3Mat (z4RebaseG M U ep k)) := by
  have hrb := z4Rebase_eq M U ep k
  cases hinv : z4RebaseIsInv ep k
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte, one_mul] at hrb ⊢
    rw [hrb, su3K_conj]
    have htr : (su3Mat (z4RebaseG M U ep k) * su3K (z4EPVal M U (z4Rebase ep k)) *
        star (su3Mat (z4RebaseG M U ep k)) * B).trace =
        (su3K (z4EPVal M U (z4Rebase ep k)) *
          (star (su3Mat (z4RebaseG M U ep k)) * B * su3Mat (z4RebaseG M U ep k))).trace := by
      calc _ = (su3Mat (z4RebaseG M U ep k) * (su3K (z4EPVal M U (z4Rebase ep k)) *
            (star (su3Mat (z4RebaseG M U ep k)) * B))).trace := by simp only [Matrix.mul_assoc]
        _ = (su3K (z4EPVal M U (z4Rebase ep k)) * (star (su3Mat (z4RebaseG M U ep k)) * B) *
            su3Mat (z4RebaseG M U ep k)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have hBs' : star (star (su3Mat (z4RebaseG M U ep k)) * B * su3Mat (z4RebaseG M U ep k)) =
        star (su3Mat (z4RebaseG M U ep k)) * B * su3Mat (z4RebaseG M U ep k) := by
      rw [star_mul, star_mul, star_star, hBs, Matrix.mul_assoc]
    have hBt' : (star (su3Mat (z4RebaseG M U ep k)) * B * su3Mat (z4RebaseG M U ep k)).trace = 0 := by
      rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hBt]
    rw [htr, ← su3Km_eq_trace_K _ hBs' hBt']
  · simp only [hinv, ↓reduceIte, neg_one_mul] at hrb ⊢
    rw [hrb, su3Km_conj_inv _ _ hBs hBt]

lemma su3DerivK_star_and_trace (U : G3) {X : M3} (hX : star X = -X) :
    star (su3DerivK U X) = su3DerivK U X ∧ (su3DerivK U X).trace = 0 := by
  have htr_st : (star (su3Mat U) * X).trace = -starRingEnd ℂ (X * su3Mat U).trace := by
    have hc : (Matrix.conjTranspose (X * su3Mat U)).trace = starRingEnd ℂ (X * su3Mat U).trace :=
      Matrix.trace_conjTranspose _
    have h1 : (star (su3Mat U) * (-X)).trace = starRingEnd ℂ (X * su3Mat U).trace := by
      simpa only [← Matrix.star_eq_conjTranspose, star_mul, hX] using hc
    rw [Matrix.mul_neg, Matrix.trace_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1
  constructor
  · unfold su3DerivK
    simp only [star_sub, star_smul, star_add, star_mul, star_star, hX, Matrix.mul_neg, Matrix.neg_mul,
      Complex.star_def, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal, star_one]
    ext i j; simp; ring
  · have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    unfold su3DerivK
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, htr_st, Matrix.trace_smul, htr1]
    apply Complex.ext
    · simp; ring
    · simp

lemma su3DerivEtl_star_and_trace (U : G3) {X : M3} (hX : star X = -X) :
    star (su3DerivEtl U X) = su3DerivEtl U X ∧ (su3DerivEtl U X).trace = 0 := by
  have htr_st : (star (su3Mat U) * X).trace = -starRingEnd ℂ (X * su3Mat U).trace := by
    have hc : (Matrix.conjTranspose (X * su3Mat U)).trace = starRingEnd ℂ (X * su3Mat U).trace :=
      Matrix.trace_conjTranspose _
    have h1 : (star (su3Mat U) * (-X)).trace = starRingEnd ℂ (X * su3Mat U).trace := by
      simpa only [← Matrix.star_eq_conjTranspose, star_mul, hX] using hc
    rw [Matrix.mul_neg, Matrix.trace_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1
  constructor
  · unfold su3DerivEtl
    simp only [star_sub, star_smul, star_mul, star_star, hX, Matrix.mul_neg, Matrix.neg_mul,
      Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, star_one]
    ext i j; simp; ring
  · have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    unfold su3DerivEtl
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, htr_st, Matrix.trace_smul, htr1]
    apply Complex.ext
    · simp; ring
    · simp

lemma su3DerivPhiR_star_and_trace (U : G3) {X : M3} (hX : star X = -X) :
    star (su3DerivPhiR U X) = su3DerivPhiR U X ∧ (su3DerivPhiR U X).trace = 0 := by
  obtain ⟨hKs, hKt⟩ := su3DerivK_star_and_trace U hX
  obtain ⟨hEs, hEt⟩ := su3DerivEtl_star_and_trace U hX
  constructor
  · unfold su3DerivPhiR
    simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, hKs, hEs, su3K_star, su3Etl_star]
  · unfold su3DerivPhiR
    simp only [Matrix.trace_add, Matrix.trace_smul, hKt, hEt, su3K_trace, su3Etl_trace, smul_zero, add_zero]

lemma torusExpect_hermitian_mul_sq_le (M : ℕ+) (β : ℝ)
    {A B : Configuration su3GaugeGroup (evenSide M) → M3}
    (cA : Continuous A) (cB : Continuous B)
    (hAs : ∀ U, star (A U) = A U) (hBs : ∀ U, star (B U) = B U) :
    (torusExpect M β (fun U => (A U * B U).trace.re / 3)) ^ 2 ≤
      torusExpect M β (fun U => (A U * A U).trace.re / 3) *
        torusExpect M β (fun U => (B U * B U).trace.re / 3) := by
  set ea := torusExpect M β (fun U => (A U * A U).trace.re / 3)
  set eb := torusExpect M β (fun U => (B U * B U).trace.re / 3)
  set eab := torusExpect M β (fun U => (A U * B U).trace.re / 3)
  have cAA : Continuous (fun U => (A U * A U).trace.re / 3) := (Complex.continuous_re.comp ((cA.mul cA).matrix_trace)).div_const 3
  have cBB : Continuous (fun U => (B U * B U).trace.re / 3) := (Complex.continuous_re.comp ((cB.mul cB).matrix_trace)).div_const 3
  have cAB : Continuous (fun U => (A U * B U).trace.re / 3) := (Complex.continuous_re.comp ((cA.mul cB).matrix_trace)).div_const 3
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * ea - 2 * t * eab + eb := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        0 ≤ t ^ 2 * ((A U * A U).trace.re / 3) - 2 * t * ((A U * B U).trace.re / 3) + ((B U * B U).trace.re / 3) := by
      set C : M3 := (t : ℂ) • A U - B U
      have hCs : star C = C := by
        dsimp only [C]; rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, hAs, hBs]
      have hnn := hermitian_sq_trace_re_nonneg hCs
      have hCC : (C * C).trace.re =
          t ^ 2 * (A U * A U).trace.re - 2 * t * (A U * B U).trace.re + (B U * B U).trace.re := by
        dsimp only [C]
        have htr_ba : (B U * A U).trace = (A U * B U).trace := Matrix.trace_mul_comm (B U) (A U)
        have ht2_im : (((t : ℂ) * (t : ℂ)).im) = 0 := by simp [Complex.mul_im]
        have ht2_re : (((t : ℂ) * (t : ℂ)).re) = t ^ 2 := by simp [Complex.mul_re]; ring
        rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr_ba]
        simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ht2_re, ht2_im]
        ring
      linarith
    have hE := torusExpect_nonneg M β hpt
    rw [torusExpect_add M β (F := fun U => t ^ 2 * ((A U * A U).trace.re / 3) - 2 * t * ((A U * B U).trace.re / 3))
        (G := fun U => (B U * B U).trace.re / 3) ((continuous_const.mul cAA).sub (continuous_const.mul cAB)) cBB,
      torusExpect_sub M β (F := fun U => t ^ 2 * ((A U * A U).trace.re / 3))
        (G := fun U => 2 * t * ((A U * B U).trace.re / 3)) (continuous_const.mul cAA) (continuous_const.mul cAB),
      torusExpect_const_mul, torusExpect_const_mul] at hE
    exact hE
  have hea_nn : 0 ≤ ea := torusExpect_nonneg M β fun U => by linarith [hermitian_sq_trace_re_nonneg (hAs U)]
  by_cases ha0 : ea = 0
  · have hlin (t : ℝ) : 0 ≤ -2 * t * eab + eb := by simpa [ha0] using hquad t
    by_contra hlt
    push Not at hlt
    have heab_ne : eab ≠ 0 := by intro h; rw [h, ha0] at hlt; linarith
    have hbad := hlin ((eb + 1) / (2 * eab))
    have : -2 * ((eb + 1) / (2 * eab)) * eab + eb = -1 := by field_simp [heab_ne]; ring
    linarith
  · have hap : 0 < ea := lt_of_le_of_ne hea_nn (Ne.symm ha0)
    have h0 := hquad (eab / ea)
    have hrew : (eab / ea) ^ 2 * ea - 2 * (eab / ea) * eab + eb = (ea * eb - eab ^ 2) / ea := by
      field_simp [hap.ne']; ring
    rw [hrew, div_nonneg_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

lemma su3DerivPhiR_continuous_z4 (M : ℕ+) (β : ℝ) (ep : Z4EdgePlaq) :
    Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      su3DerivPhiR (z4EPVal M U ep)
        ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir))) := by
  unfold su3DerivPhiR su3DerivK su3DerivEtl
  let cP := z4EPVal_continuous M ep
  let cU0 := su3Mat_continuous.comp cP
  let cX := su3X_continuous.comp cP
  let cY := su3Y_continuous.comp cP
  let cK := su3K_continuous.comp cP
  let cE := su3Etl_continuous.comp cP
  have cKt : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir) :=
    continuous_finsetSum _ fun γ _ => su3K_continuous.comp
      ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (embedSite M ep.x) ep.μ ep.ν ep.negDir))
  let cXarg := (cKt.const_smul Complex.I).const_smul (-(β / 3 : ℝ) : ℂ)
  let cXU := cXarg.mul cU0
  let cUsX := (continuous_star.comp cU0).mul cXarg
  let cdK : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      (-(1 / 2 : ℂ) * Complex.I) •
        ((((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir)) * su3Mat (z4EPVal M U ep)) +
          (star (su3Mat (z4EPVal M U ep)) * ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir)))) -
      ((((((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir)) * su3Mat (z4EPVal M U ep)).trace.im / 3 : ℝ) : ℂ) • (1 : M3))) :=
    ((cXU.add cUsX).const_smul (-(1 / 2 : ℂ) * Complex.I)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp cXU.matrix_trace).div_const 3)).smul continuous_const)
  let cdE : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      (1 / 2 : ℂ) •
        ((((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir)) * su3Mat (z4EPVal M U ep)) -
          (star (su3Mat (z4EPVal M U ep)) * ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir)))) -
      ((((((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir)) * su3Mat (z4EPVal M U ep)).trace.re / 3 : ℝ) : ℂ) • (1 : M3))) :=
    ((cXU.sub cUsX).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp cXU.matrix_trace).div_const 3)).smul continuous_const)
  exact ((((Complex.continuous_ofReal.comp ((continuous_const.mul cX).sub continuous_const)).smul cdK).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul cY)).smul cdE)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul ((Complex.continuous_re.comp cXU.matrix_trace).div_const 3))).smul cK)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul ((Complex.continuous_im.comp cXU.matrix_trace).div_const 3))).smul cE)

lemma su3_derivPhiR_expect_sq_le (M : ℕ+) {β : ℝ} (_hβ : 0 ≤ β) (ep : Z4EdgePlaq) :
    let D (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      su3DerivPhiR (z4EPVal M U ep)
        ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir))
    torusExpect M β (fun U => (D U * D U).trace.re / 3) ≤ (1612 / 675 : ℝ) * β * torusP3 M β := by
  intro D
  have hKt_st (U : Configuration su3GaugeGroup (evenSide M)) :
      star (edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir) =
        edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir := by
    unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
  have hX_skew (U : Configuration su3GaugeGroup (evenSide M)) :
      star (((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir))) =
        -((((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir)))) := by
    rw [star_smul, star_smul, hKt_st U]
    simp only [Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg]
  have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
      (D U * D U).trace.re / 3 ≤
        (403 / 8100 : ℝ) * β ^ 2 *
          ((edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir *
            edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir).trace.re / 3) := by
    have hDs := (su3DerivPhiR_star_and_trace (z4EPVal M U ep) (hX_skew U)).1
    have hfb := (su3_deriv_K_and_PhiR_frob_bounds (z4EPVal M U ep) _ (hX_skew U)).2
    rw [← hermitian_sq_trace_re_eq_norm_sq hDs] at hfb
    have hnormX : ‖((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir))‖ ^ 2 =
        (β ^ 2 / 9 : ℝ) * (edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir *
          edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir).trace.re := by
      rw [norm_smul, norm_smul, norm_neg, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs,
        mul_pow, sq_abs, ← hermitian_sq_trace_re_eq_norm_sq (hKt_st U)]
      ring
    rw [hnormX] at hfb; linarith
  have cD : Continuous D := su3DerivPhiR_continuous_z4 M β ep
  have cKt : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir) :=
    continuous_finsetSum _ fun γ _ => su3K_continuous.comp
      ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (embedSite M ep.x) ep.μ ep.ν ep.negDir))
  have hmono := torusExpect_mono M β
    (F := fun U => (D U * D U).trace.re / 3)
    (G := fun U => (403 / 8100 : ℝ) * β ^ 2 * ((edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir *
      edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir).trace.re / 3))
    ((Complex.continuous_re.comp ((cD.mul cD).matrix_trace)).div_const 3)
    (continuous_const.mul ((Complex.continuous_re.comp ((cKt.mul cKt).matrix_trace)).div_const 3)) hpt
  rw [torusExpect_const_mul] at hmono
  have hforce := torusExpect_edge_force_sq M β (embedSite M ep.x) ep.μ ep.ν ep.negDir
  have hrew : (403 / 8100 : ℝ) * β ^ 2 *
      torusExpect M β (fun U => (edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir *
        edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir).trace.re / 3) =
      (403 / 8100 : ℝ) * β * (β * torusExpect M β (fun U =>
        (edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir *
          edgeStarKtot U (embedSite M ep.x) ep.μ ep.ν ep.negDir).trace.re / 3)) := by ring
  rw [hrew, ← hforce] at hmono
  linarith

/-- Universal Double-SD bound `≤ (3/4) β P_3` for ANY adjoint contraction pair `(T, Tadj)` between two `su3K` plaquettes! -/
theorem z4_linear_contraction_double_sd_le (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (q1 q2 : Z4EdgePlaq) (hq1 : q1.μ ≠ q1.ν) (hq2 : q2.μ ≠ q2.ν)
    (hq1Box : z4EPInBox q1 = true) (hq2Box : z4EPInBox q2 = true)
    (k1 k2 : Fin 4)
    (hStar1 : z4StarInBox (z4Rebase q1 k1) = true)
    (hclean1 : (z4EPEdges q2).contains (z4EPEdge (z4Rebase q1 k1) 0) = false)
    (hclean2 : (z4StarEdges (z4Rebase q1 k1) ++ z4EPEdges q1).contains (z4EPEdge (z4Rebase q2 k2) 0) = false)
    (T Tadj : Configuration su3GaugeGroup (evenSide M) → M3 → M3)
    (hAdj : ∀ U X Y, star X = X → X.trace = 0 → star Y = Y → Y.trace = 0 →
      (X * T U Y).trace = (Tadj U X * Y).trace)
    (hT_st : ∀ U X, star X = X → star (T U X) = T U X ∧ (T U X).trace = 0)
    (hTa_st : ∀ U X, star X = X → star (Tadj U X) = Tadj U X ∧ (Tadj U X).trace = 0 ∧
      (Tadj U X * Tadj U X).trace.re / 3 ≤ (X * X).trace.re / 3)
    (hT_cont : ∀ {F : Configuration su3GaugeGroup (evenSide M) → M3}, Continuous F → Continuous (fun U => T U (F U)))
    (hTa_cont : ∀ {F : Configuration su3GaugeGroup (evenSide M) → M3}, Continuous F → Continuous (fun U => Tadj U (F U)))
    (hT_indep1 : ∀ U u X, T (Function.update U (embedEdge M (z4EPEdge (z4Rebase q1 k1) 0)) u) X = T U X)
    (hTa_indep2 : ∀ U u X, Tadj (Function.update U (embedEdge M (z4EPEdge (z4Rebase q2 k2) 0)) u) X = Tadj U X) :
    |torusExpect M β (fun U => (su3K (z4EPVal M U q1) * T U (su3K (z4EPVal M U q2))).trace.re / 3)| ≤
      (3 / 4 : ℝ) * β * torusP3 M β := by
  set rq1 := z4Rebase q1 k1
  set rq2 := z4Rebase q2 k2
  set e1 := z4EPEdge rq1 0
  set e2 := z4EPEdge rq2 0
  have hrq1_μν : rq1.μ ≠ rq1.ν := z4Rebase_mu_ne_nu hq1 k1
  have hrq2_μν : rq2.μ ≠ rq2.ν := z4Rebase_mu_ne_nu hq2 k2
  have he1Box : z4InBox e1.s = true := z4EPInBox_base (z4StarInBox_imp_self hStar1)
  have he2Box : z4InBox e2.s = true := z4EPInBox_rebase_base hq2Box k2
  have he1_eq : embedEdge M e1 = (embedSite M rq1.x, rq1.μ) := by
    dsimp only [e1, embedEdge]; unfold z4EPEdge; cases rq1.negDir <;> rfl
  have he2_eq : embedEdge M e2 = (embedSite M rq2.x, rq2.μ) := by
    dsimp only [e2, embedEdge]; unfold z4EPEdge; cases rq2.negDir <;> rfl
  -- Step 1: Single-SD at `rq1`!
  let M1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (z4RebaseG M U q1 k1)) * T U (su3K (z4EPVal M U q2)) * su3Mat (z4RebaseG M U q1 k1)
  have cM1 : Continuous M1 :=
    ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1))).mul
      (hT_cont (su3K_continuous.comp (z4EPVal_continuous M q2)))).mul
      (su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1))
  have hM1_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M1 U) = M1 U := by
    dsimp only [M1]; rw [star_mul, star_mul, star_star, (hT_st U _ (su3K_star _)).1, Matrix.mul_assoc]
  have hM1_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M1 U).trace = 0 := by
    dsimp only [M1]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, (hT_st U _ (su3K_star _)).2]
  have hM1_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M1 (Function.update U (embedSite M rq1.x, rq1.μ) u) = M1 U := by
    rw [← he1_eq]; dsimp only [M1]
    have hg1 : z4RebaseG M (Function.update U (embedEdge M e1) u) q1 k1 = z4RebaseG M U q1 k1 :=
      z4RebaseG_indep_base hM hq1 hq1Box k1 he1Box U u
    have hq2i : z4EPVal M (Function.update U (embedEdge M e1) u) q2 = z4EPVal M U q2 :=
      z4EPVal_indep hM hq2Box he1Box hclean1 U u
    rw [hg1, hq2i, hT_indep1]
  have hstep1 : torusExpect M β (fun U => (su3K (z4EPVal M U q1) * T U (su3K (z4EPVal M U q2))).trace.re / 3) =
      (if z4RebaseIsInv q1 k1 then (-1 : ℝ) else 1) * (-(β / 8 : ℝ)) *
        torusExpect M β (fun U => (su3MatrixSymE (z4EPVal M U rq1) (M1 U) *
          edgeStarKtot U (embedSite M rq1.x) rq1.μ rq1.ν rq1.negDir).trace.re / 3) := by
    have hrew : (fun U => (su3K (z4EPVal M U q1) * T U (su3K (z4EPVal M U q2))).trace.re / 3) =
        fun U => (if z4RebaseIsInv q1 k1 then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rq1) (M1 U) :=
      funext fun U => z4_su3K_rebase_trace M U q1 k1 (hT_st U _ (su3K_star _)).1 (hT_st U _ (su3K_star _)).2
    have hsd1 := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rq1.x) hrq1_μν rq1.negDir cM1 hM1_st hM1_indep).1
    dsimp only [z4EPVal] at hrew ⊢
    rw [hrew, torusExpect_const_mul, hsd1]
    ring
  -- Adjoint rewrite to expose `su3K (z4EPVal M U q2)`!
  let Kt1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    edgeStarKtot U (embedSite M rq1.x) rq1.μ rq1.ν rq1.negDir
  let W1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3Mat (z4RebaseG M U q1 k1) * su3MatrixSymEAdj (z4EPVal M U rq1) (Kt1 U) * star (su3Mat (z4RebaseG M U q1 k1))
  let M2 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (z4RebaseG M U q2 k2)) * Tadj U (W1 U) * su3Mat (z4RebaseG M U q2 k2)
  have hKt1_st (U : Configuration su3GaugeGroup (evenSide M)) : star (Kt1 U) = Kt1 U := by
    unfold Kt1 edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
  have hKt1_tr (U : Configuration su3GaugeGroup (evenSide M)) : (Kt1 U).trace = 0 := by
    unfold Kt1 edgeStarKtot; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun _ _ => su3K_trace _
  have hW1_st (U : Configuration su3GaugeGroup (evenSide M)) : star (W1 U) = W1 U := by
    dsimp only [W1]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ (hKt1_st U), Matrix.mul_assoc]
  have hW1_tr (U : Configuration su3GaugeGroup (evenSide M)) : (W1 U).trace = 0 := by
    dsimp only [W1]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ (hKt1_st U)]
  have hadj_pt (U : Configuration su3GaugeGroup (evenSide M)) :
      (su3MatrixSymE (z4EPVal M U rq1) (M1 U) * Kt1 U).trace.re / 3 =
        (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rq2) (M2 U) := by
    rw [su3MatrixSymE_adjoint _ (hM1_tr U) (hKt1_tr U)]
    have htr1 : (M1 U * su3MatrixSymEAdj (z4EPVal M U rq1) (Kt1 U)).trace =
        (W1 U * T U (su3K (z4EPVal M U q2))).trace := by
      dsimp only [M1, W1]
      calc _ = (star (su3Mat (z4RebaseG M U q1 k1)) * (T U (su3K (z4EPVal M U q2)) *
            (su3Mat (z4RebaseG M U q1 k1) * su3MatrixSymEAdj (z4EPVal M U rq1) (Kt1 U)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (T U (su3K (z4EPVal M U q2)) * (su3Mat (z4RebaseG M U q1 k1) *
            su3MatrixSymEAdj (z4EPVal M U rq1) (Kt1 U)) * star (su3Mat (z4RebaseG M U q1 k1))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (T U (su3K (z4EPVal M U q2)) * (su3Mat (z4RebaseG M U q1 k1) *
            su3MatrixSymEAdj (z4EPVal M U rq1) (Kt1 U) * star (su3Mat (z4RebaseG M U q1 k1)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = _ := Matrix.trace_mul_comm _ _
    rw [htr1, hAdj U (W1 U) (su3K (z4EPVal M U q2)) (hW1_st U) (hW1_tr U) (su3K_star _) (su3K_trace _),
      Matrix.trace_mul_comm]
    exact z4_su3K_rebase_trace M U q2 k2 (hTa_st U _ (hW1_st U)).1 (hTa_st U _ (hW1_st U)).2.1
  -- Step 2: Single-SD bound at `rq2`!
  have cKt1 : Continuous Kt1 :=
    continuous_finsetSum _ fun γ _ => su3K_continuous.comp
      ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (embedSite M rq1.x) rq1.μ rq1.ν rq1.negDir))
  have cSymAdj1 : Continuous (fun U => su3MatrixSymEAdj (z4EPVal M U rq1) (Kt1 U)) := by
    unfold su3MatrixSymEAdj su3Em
    have cU1 := su3Mat_continuous.comp (z4EPVal_continuous M rq1)
    exact (((cKt1.mul cU1).add ((continuous_star.comp cU1).mul cKt1)).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU1.mul cKt1).matrix_trace)).div_const 3)).smul continuous_const)
  have cW1 : Continuous W1 :=
    ((su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1)).mul cSymAdj1).mul
      (continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q1 k1)))
  have cM2 : Continuous M2 :=
    ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))).mul (hTa_cont cW1)).mul
      (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))
  have hM2_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M2 U) = M2 U := by
    dsimp only [M2]; rw [star_mul, star_mul, star_star, (hTa_st U _ (hW1_st U)).1, Matrix.mul_assoc]
  have hclean2_star : (z4StarEdges rq1).contains e2 = false := by
    rw [z4_contains_false_iff] at hclean2 ⊢; exact fun h => hclean2 (List.mem_append_left _ h)
  have hclean2_q1 : (z4EPEdges q1).contains e2 = false := by
    rw [z4_contains_false_iff] at hclean2 ⊢; exact fun h => hclean2 (List.mem_append_right _ h)
  have hM2_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M2 (Function.update U (embedSite M rq2.x, rq2.μ) u) = M2 U := by
    rw [← he2_eq]; dsimp only [M2]
    have hg2 : z4RebaseG M (Function.update U (embedEdge M e2) u) q2 k2 = z4RebaseG M U q2 k2 :=
      z4RebaseG_indep_base hM hq2 hq2Box k2 he2Box U u
    have hW1i : W1 (Function.update U (embedEdge M e2) u) = W1 U := by
      dsimp only [W1, Kt1]
      have hg1 : z4RebaseG M (Function.update U (embedEdge M e2) u) q1 k1 = z4RebaseG M U q1 k1 :=
        z4RebaseG_indep_of_ep_clean hM hq1 hq1Box k1 he2Box hclean2_q1 U u
      have hrq1i : z4EPVal M (Function.update U (embedEdge M e2) u) rq1 = z4EPVal M U rq1 :=
        z4EPVal_indep hM (z4StarInBox_imp_self hStar1) he2Box (by
          rw [z4_contains_false_iff] at hclean2_star ⊢
          intro hm; apply hclean2_star; unfold z4StarEdges
          simp only [List.mem_append]; left; left; left; left; left; rwa [z4StarPlaq_zero]) U u
      have hkti : edgeStarKtot (Function.update U (embedEdge M e2) u) (embedSite M rq1.x) rq1.μ rq1.ν rq1.negDir =
          edgeStarKtot U (embedSite M rq1.x) rq1.μ rq1.ν rq1.negDir :=
        edgeStarKtot_indep_of_not_mem hM hrq1_μν hStar1 he2Box hclean2_star U u
      rw [hg1, hrq1i, hkti]
    rw [hg2, hTa_indep2, hW1i]
  have hsd2 := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rq2.x) hrq2_μν rq2.negDir cM2 hM2_st hM2_indep).2
  have hM2_le (U : Configuration su3GaugeGroup (evenSide M)) :
      (M2 U * M2 U).trace.re / 3 ≤ (Kt1 U * Kt1 U).trace.re / 3 := by
    have hconj1 (g : G3) (X : M3) :
        (star (su3Mat g) * X * su3Mat g * (star (su3Mat g) * X * su3Mat g)).trace = (X * X).trace := by
      calc _ = (star (su3Mat g) * X * ((su3Mat g * star (su3Mat g)) * X) * su3Mat g).trace := by simp only [Matrix.mul_assoc]
        _ = (su3Mat g * (star (su3Mat g) * (X * X))).trace := by
              rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((su3Mat g * star (su3Mat g)) * (X * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * X).trace := by rw [su3Mat_mul_star, Matrix.one_mul]
    have hconj2 (g : G3) (X : M3) :
        (su3Mat g * X * star (su3Mat g) * (su3Mat g * X * star (su3Mat g))).trace = (X * X).trace := by
      calc _ = (su3Mat g * X * ((star (su3Mat g) * su3Mat g) * X) * star (su3Mat g)).trace := by simp only [Matrix.mul_assoc]
        _ = (star (su3Mat g) * (su3Mat g * (X * X))).trace := by
              rw [su3Mat_star_mul, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((star (su3Mat g) * su3Mat g) * (X * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * X).trace := by rw [su3Mat_star_mul, Matrix.one_mul]
    dsimp only [M2]; rw [hconj1]
    have h1 := (hTa_st U (W1 U) (hW1_st U)).2.2
    have h2 : (W1 U * W1 U).trace.re / 3 ≤ (Kt1 U * Kt1 U).trace.re / 3 := by
      dsimp only [W1]; rw [hconj2]
      have hbd := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rq1) (hKt1_st U)
      linarith [hbd.2.1, hbd.2.2]
    exact h1.trans h2
  have hM2_E_le : torusExpect M β (fun U => (M2 U * M2 U).trace.re / 3) ≤
      torusExpect M β (fun U => (Kt1 U * Kt1 U).trace.re / 3) :=
    torusExpect_mono M β ((Complex.continuous_re.comp ((cM2.mul cM2).matrix_trace)).div_const 3)
      ((Complex.continuous_re.comp ((cKt1.mul cKt1).matrix_trace)).div_const 3) hM2_le
  have hforce := torusExpect_edge_force_sq M β (embedSite M rq1.x) rq1.μ rq1.ν rq1.negDir
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  -- Combine `hstep1`, `hadj_pt`, `hsd2`, `hM2_E_le`, `hforce`!
  rw [hstep1, show (fun U => (su3MatrixSymE (z4EPVal M U rq1) (M1 U) * Kt1 U).trace.re / 3) =
      fun U => (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rq2) (M2 U) from funext hadj_pt,
    torusExpect_const_mul]
  have hsign1 : |(if z4RebaseIsInv q1 k1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  have hsign2 : |(if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  rw [abs_mul, abs_mul, abs_mul, hsign1, hsign2, one_mul, one_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hsq : ((β / 8 : ℝ) * |torusExpect M β (fun U => su3Km (z4EPVal M U rq2) (M2 U))|) ^ 2 ≤
      ((3 / 4 : ℝ) * β * torusP3 M β) ^ 2 := by
    rw [mul_pow, sq_abs]
    have h1 : (β / 8 : ℝ) ^ 2 * (torusExpect M β (fun U => su3Km (z4EPVal M U rq2) (M2 U))) ^ 2 ≤
        (β / 8 : ℝ) ^ 2 * ((3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (M2 U * M2 U).trace.re / 3)) :=
      mul_le_mul_of_nonneg_left hsd2 (sq_nonneg _)
    have h2 : (β / 8 : ℝ) ^ 2 * ((3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (M2 U * M2 U).trace.re / 3)) ≤
        (β / 8 : ℝ) ^ 2 * ((3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (Kt1 U * Kt1 U).trace.re / 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2_E_le (by positivity)) (sq_nonneg _)
    have h3 : (β / 8 : ℝ) ^ 2 * ((3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (Kt1 U * Kt1 U).trace.re / 3)) =
        (3 / 256 : ℝ) * β ^ 2 * torusP3 M β * (β * torusExpect M β (fun U => (Kt1 U * Kt1 U).trace.re / 3)) := by ring
    rw [h3, ← hforce] at h2
    nlinarith [h1, h2]
  nlinarith [sq_nonneg ((β / 8 : ℝ) * |torusExpect M β (fun U => su3Km (z4EPVal M U rq2) (M2 U))|),
    mul_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) (mul_nonneg hβ hP3_nn),
    mul_nonneg (show (0 : ℝ) ≤ β / 8 by positivity) (abs_nonneg (torusExpect M β (fun U => su3Km (z4EPVal M U rq2) (M2 U))))]

/-- Universal `(self, ext)` bound `≤ (√403 / 30) β P_3` via `Φ_R` IBP at `rpA` + Single-SD at `z4Rebase q2 k2`! -/
theorem z4_self_T_ext_le (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (rpA q2 : Z4EdgePlaq) (hA : rpA.μ ≠ rpA.ν) (hq2 : q2.μ ≠ q2.ν)
    (hStarA : z4StarInBox rpA = true) (hq2Box : z4EPInBox q2 = true)
    (k2 : Fin 4)
    (hcleanA : (z4EPEdges q2).contains (z4EPEdge rpA 0) = false)
    (hclean2 : (z4StarEdges rpA).contains (z4EPEdge (z4Rebase q2 k2) 0) = false)
    (T Tadj : Configuration su3GaugeGroup (evenSide M) → M3 → M3)
    (hAdj : ∀ U X Y, star X = X → X.trace = 0 → star Y = Y → Y.trace = 0 →
      (X * T U Y).trace = (Tadj U X * Y).trace)
    (hT_st : ∀ U X, star X = X → star (T U X) = T U X ∧ (T U X).trace = 0)
    (hTa_st : ∀ U X, star X = X → star (Tadj U X) = Tadj U X ∧ (Tadj U X).trace = 0 ∧
      (Tadj U X * Tadj U X).trace.re / 3 ≤ (X * X).trace.re / 3)
    (hT_cont : ∀ {F : Configuration su3GaugeGroup (evenSide M) → M3}, Continuous F → Continuous (fun U => T U (F U)))
    (hTa_cont : ∀ {F : Configuration su3GaugeGroup (evenSide M) → M3}, Continuous F → Continuous (fun U => Tadj U (F U)))
    (hT_indepA : ∀ U u X, T (Function.update U (embedEdge M (z4EPEdge rpA 0)) u) X = T U X)
    (hTa_indep2 : ∀ U u X, Tadj (Function.update U (embedEdge M (z4EPEdge (z4Rebase q2 k2) 0)) u) X = Tadj U X) :
    |torusExpect M β (fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) *
        T U (su3K (z4EPVal M U q2))).trace.re / 3)| ≤ (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β := by
  set rq2 := z4Rebase q2 k2
  set eA := z4EPEdge rpA 0
  set e2 := z4EPEdge rq2 0
  have hrq2_μν : rq2.μ ≠ rq2.ν := z4Rebase_mu_ne_nu hq2 k2
  have heABox : z4InBox eA.s = true := z4EPInBox_base (z4StarInBox_imp_self hStarA)
  have he2Box : z4InBox e2.s = true := z4EPInBox_rebase_base hq2Box k2
  have heA_eq : embedEdge M eA = (embedSite M rpA.x, rpA.μ) := by
    dsimp only [eA, embedEdge]; unfold z4EPEdge; cases rpA.negDir <;> rfl
  have he2_eq : embedEdge M e2 = (embedSite M rq2.x, rq2.μ) := by
    dsimp only [e2, embedEdge]; unfold z4EPEdge; cases rq2.negDir <;> rfl
  -- Step 1: `Φ_R` IBP at `rpA`!
  let M_A (U : Configuration su3GaugeGroup (evenSide M)) : M3 := T U (su3K (z4EPVal M U q2))
  have cMA : Continuous M_A := hT_cont (su3K_continuous.comp (z4EPVal_continuous M q2))
  have hMA_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M_A U) = M_A U := (hT_st U _ (su3K_star _)).1
  have hMA_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M_A U).trace = 0 := (hT_st U _ (su3K_star _)).2
  have hMA_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M_A (Function.update U (embedSite M rpA.x, rpA.μ) u) = M_A U := by
    rw [← heA_eq]; dsimp only [M_A]; rw [z4EPVal_indep hM hq2Box heABox hcleanA U u, hT_indepA]
  have hphi := (torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rpA.x) hA rpA.negDir cMA hMA_st hMA_tr hMA_indep).1
  -- Step 2: Adjoint + Single-SD bound at `rq2`!
  let DA (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3DerivPhiR (z4EPVal M U rpA)
      ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir))
  have hDA_st_tr (U : Configuration su3GaugeGroup (evenSide M)) : star (DA U) = DA U ∧ (DA U).trace = 0 := by
    have hKt_st : star (edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir) =
        edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir := by
      unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
    exact su3DerivPhiR_star_and_trace _ (by
      rw [star_smul, star_smul, hKt_st]; simp only [Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg])
  let M2 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (z4RebaseG M U q2 k2)) * Tadj U (DA U) * su3Mat (z4RebaseG M U q2 k2)
  have hrew2 (U : Configuration su3GaugeGroup (evenSide M)) :
      (DA U * M_A U).trace.re / 3 =
        (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rq2) (M2 U) := by
    dsimp only [M_A]
    rw [hAdj U (DA U) (su3K (z4EPVal M U q2)) (hDA_st_tr U).1 (hDA_st_tr U).2 (su3K_star _) (su3K_trace _),
      Matrix.trace_mul_comm]
    exact z4_su3K_rebase_trace M U q2 k2 (hTa_st U _ (hDA_st_tr U).1).1 (hTa_st U _ (hDA_st_tr U).1).2.1
  have cDA : Continuous DA := su3DerivPhiR_continuous_z4 M β rpA
  have cM2 : Continuous M2 :=
    ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))).mul (hTa_cont cDA)).mul
      (su3Mat_continuous.comp (z4RebaseG_continuous M q2 k2))
  have hM2_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M2 U) = M2 U := by
    dsimp only [M2]; rw [star_mul, star_mul, star_star, (hTa_st U _ (hDA_st_tr U).1).1, Matrix.mul_assoc]
  have hM2_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M2 (Function.update U (embedSite M rq2.x, rq2.μ) u) = M2 U := by
    rw [← he2_eq]; dsimp only [M2]
    have hg2 : z4RebaseG M (Function.update U (embedEdge M e2) u) q2 k2 = z4RebaseG M U q2 k2 :=
      z4RebaseG_indep_base hM hq2 hq2Box k2 he2Box U u
    have hDAi : DA (Function.update U (embedEdge M e2) u) = DA U := by
      dsimp only [DA]
      have hp : z4EPVal M (Function.update U (embedEdge M e2) u) rpA = z4EPVal M U rpA :=
        z4EPVal_indep hM (z4StarInBox_imp_self hStarA) he2Box (by
          rw [z4_contains_false_iff] at hclean2 ⊢; intro hm; apply hclean2; unfold z4StarEdges
          simp only [List.mem_append]; left; left; left; left; left; rwa [z4StarPlaq_zero]) U u
      have hkt := edgeStarKtot_indep_of_not_mem hM hA hStarA he2Box hclean2 U u
      rw [hp, hkt]
    rw [hg2, hTa_indep2, hDAi]
  have hsd2 := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rq2.x) hrq2_μν rq2.negDir cM2 hM2_st hM2_indep).2
  have hM2_le (U : Configuration su3GaugeGroup (evenSide M)) :
      (M2 U * M2 U).trace.re / 3 ≤ (DA U * DA U).trace.re / 3 := by
    have hconj1 (g : G3) (X : M3) :
        (star (su3Mat g) * X * su3Mat g * (star (su3Mat g) * X * su3Mat g)).trace = (X * X).trace := by
      calc _ = (star (su3Mat g) * X * ((su3Mat g * star (su3Mat g)) * X) * su3Mat g).trace := by simp only [Matrix.mul_assoc]
        _ = (su3Mat g * (star (su3Mat g) * (X * X))).trace := by
              rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((su3Mat g * star (su3Mat g)) * (X * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * X).trace := by rw [su3Mat_mul_star, Matrix.one_mul]
    dsimp only [M2]; rw [hconj1]; exact (hTa_st U (DA U) (hDA_st_tr U).1).2.2
  have hM2_E : torusExpect M β (fun U => (M2 U * M2 U).trace.re / 3) ≤ (1612 / 675 : ℝ) * β * torusP3 M β :=
    (torusExpect_mono M β ((Complex.continuous_re.comp ((cM2.mul cM2).matrix_trace)).div_const 3)
      ((Complex.continuous_re.comp ((cDA.mul cDA).matrix_trace)).div_const 3) hM2_le).trans
      (su3_derivPhiR_expect_sq_le M hβ rpA)
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  change |torusExpect M β (fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * M_A U).trace.re / 3)| ≤ _
  have hphi' : torusExpect M β (fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * M_A U).trace.re / 3) =
      (1 / 2 : ℝ) * torusExpect M β (fun U => (DA U * M_A U).trace.re / 3) := hphi
  rw [hphi', show (fun U => (DA U * M_A U).trace.re / 3) =
      fun U => (if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rq2) (M2 U) from funext hrew2,
    torusExpect_const_mul]
  have hsign2 : |(if z4RebaseIsInv q2 k2 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  rw [abs_mul, abs_mul, hsign2, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsq : ((1 / 2 : ℝ) * |torusExpect M β (fun U => su3Km (z4EPVal M U rq2) (M2 U))|) ^ 2 ≤
      ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) ^ 2 := by
    rw [mul_pow, sq_abs]
    have h1 : (1 / 2 : ℝ) ^ 2 * (torusExpect M β (fun U => su3Km (z4EPVal M U rq2) (M2 U))) ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 * ((3 / 4 : ℝ) * β * torusP3 M β * ((1612 / 675 : ℝ) * β * torusP3 M β)) :=
      mul_le_mul_of_nonneg_left (hsd2.trans (mul_le_mul_of_nonneg_left hM2_E (by positivity))) (by positivity)
    have hsq403 : Real.sqrt 403 ^ 2 = 403 := Real.sq_sqrt (by norm_num)
    have hR : ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) ^ 2 = (403 / 900 : ℝ) * β ^ 2 * torusP3 M β ^ 2 := by
      calc _ = (Real.sqrt 403 ^ 2 / 900 : ℝ) * β ^ 2 * torusP3 M β ^ 2 := by ring
        _ = _ := by rw [hsq403]
    rw [hR]; linarith
  have hR_nn : 0 ≤ (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β := by positivity
  nlinarith [abs_nonneg (torusExpect M β (fun U => su3Km (z4EPVal M U rq2) (M2 U)))]

/-- Universal `(self, self)` bound `≤ (403/675) β P_3` via double `Φ_R` IBP at `rpA` and `rpB`! -/
theorem z4_self_self_le (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (rpA rpB : Z4EdgePlaq) (hA : rpA.μ ≠ rpA.ν) (hB : rpB.μ ≠ rpB.ν)
    (hStarA : z4StarInBox rpA = true) (hStarB : z4StarInBox rpB = true)
    (G : Configuration su3GaugeGroup (evenSide M) → G3) (cG : Continuous G)
    (hG_indepA : ∀ U u, G (Function.update U (embedEdge M (z4EPEdge rpA 0)) u) = G U)
    (hG_indepB : ∀ U u, G (Function.update U (embedEdge M (z4EPEdge rpB 0)) u) = G U)
    (hcleanA : (z4EPEdges rpB).contains (z4EPEdge rpA 0) = false)
    (hcleanB : (z4StarEdges rpA).contains (z4EPEdge rpB 0) = false) :
    |torusExpect M β (fun U =>
        (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) *
          (su3Mat (G U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) *
            star (su3Mat (G U)))).trace.re / 3)| ≤ (403 / 675 : ℝ) * β * torusP3 M β := by
  set eA := z4EPEdge rpA 0
  set eB := z4EPEdge rpB 0
  have heABox : z4InBox eA.s = true := z4EPInBox_base (z4StarInBox_imp_self hStarA)
  have heBBox : z4InBox eB.s = true := z4EPInBox_base (z4StarInBox_imp_self hStarB)
  have heA_eq : embedEdge M eA = (embedSite M rpA.x, rpA.μ) := by
    dsimp only [eA, embedEdge]; unfold z4EPEdge; cases rpA.negDir <;> rfl
  have heB_eq : embedEdge M eB = (embedSite M rpB.x, rpB.μ) := by
    dsimp only [eB, embedEdge]; unfold z4EPEdge; cases rpB.negDir <;> rfl
  let DK_B (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB))
  have hDKB_st_tr (U : Configuration su3GaugeGroup (evenSide M)) : star (DK_B U) = DK_B U ∧ (DK_B U).trace = 0 :=
    su3DerivK_star_and_trace _ (by rw [star_smul, su3K_star]; simp only [Complex.star_def, Complex.conj_I, neg_smul])
  have cDKB : Continuous DK_B := by
    have hrew : DK_B = fun U => su3MatrixSymE (z4EPVal M U rpB) (su3K (z4EPVal M U rpB)) :=
      funext fun U => (su3MatrixSymE_su3K_eq _).1.symm
    rw [hrew]; unfold su3MatrixSymE su3Em
    have cU := su3Mat_continuous.comp (z4EPVal_continuous M rpB)
    have cK := su3K_continuous.comp (z4EPVal_continuous M rpB)
    exact (((cU.mul cK).add (cK.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cK).matrix_trace)).div_const 3)).smul continuous_const)
  let M_A (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3Mat (G U) * DK_B U * star (su3Mat (G U))
  have cMA : Continuous M_A := ((su3Mat_continuous.comp cG).mul cDKB).mul (continuous_star.comp (su3Mat_continuous.comp cG))
  have hMA_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M_A U) = M_A U := by
    dsimp only [M_A]; rw [star_mul, star_mul, star_star, (hDKB_st_tr U).1, Matrix.mul_assoc]
  have hMA_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M_A U).trace = 0 := by
    dsimp only [M_A]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, (hDKB_st_tr U).2]
  have hMA_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M_A (Function.update U (embedSite M rpA.x, rpA.μ) u) = M_A U := by
    rw [← heA_eq]; dsimp only [M_A, DK_B]
    rw [hG_indepA, z4EPVal_indep hM (z4StarInBox_imp_self hStarB) heABox hcleanA U u]
  have hphiA := (torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rpA.x) hA rpA.negDir cMA hMA_st hMA_tr hMA_indep).1
  let DA (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3DerivPhiR (z4EPVal M U rpA)
      ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir))
  let DB (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3DerivPhiR (z4EPVal M U rpB)
      ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir))
  have hDA_st_tr (U : Configuration su3GaugeGroup (evenSide M)) : star (DA U) = DA U ∧ (DA U).trace = 0 := by
    have hKt : star (edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir) =
        edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir := by
      unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
    exact su3DerivPhiR_star_and_trace _ (by rw [star_smul, star_smul, hKt]; simp only [Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg])
  have hDB_st_tr (U : Configuration su3GaugeGroup (evenSide M)) : star (DB U) = DB U ∧ (DB U).trace = 0 := by
    have hKt : star (edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir) =
        edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir := by
      unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
    exact su3DerivPhiR_star_and_trace _ (by rw [star_smul, star_smul, hKt]; simp only [Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg])
  let M_B (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (G U)) * DA U * su3Mat (G U)
  have cDA : Continuous DA := su3DerivPhiR_continuous_z4 M β rpA
  have cDB : Continuous DB := su3DerivPhiR_continuous_z4 M β rpB
  have cMB : Continuous M_B := ((continuous_star.comp (su3Mat_continuous.comp cG)).mul cDA).mul (su3Mat_continuous.comp cG)
  have hMB_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M_B U) = M_B U := by
    dsimp only [M_B]; rw [star_mul, star_mul, star_star, (hDA_st_tr U).1, Matrix.mul_assoc]
  have hMB_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M_B U).trace = 0 := by
    dsimp only [M_B]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, (hDA_st_tr U).2]
  have hMB_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M_B (Function.update U (embedSite M rpB.x, rpB.μ) u) = M_B U := by
    rw [← heB_eq]; dsimp only [M_B, DA]
    have hp : z4EPVal M (Function.update U (embedEdge M eB) u) rpA = z4EPVal M U rpA :=
      z4EPVal_indep hM (z4StarInBox_imp_self hStarA) heBBox (by
        rw [z4_contains_false_iff] at hcleanB ⊢; intro hm; apply hcleanB; unfold z4StarEdges
        simp only [List.mem_append]; left; left; left; left; left; rwa [z4StarPlaq_zero]) U u
    rw [hG_indepB, hp, edgeStarKtot_indep_of_not_mem hM hA hStarA heBBox hcleanB U u]
  have hphiB := (torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rpB.x) hB rpB.negDir cMB hMB_st hMB_tr hMB_indep).1
  have hswap (U : Configuration su3GaugeGroup (evenSide M)) :
      (DA U * M_A U).trace.re / 3 = (DK_B U * M_B U).trace.re / 3 := by
    dsimp only [M_A, M_B]
    have htr : (DA U * (su3Mat (G U) * DK_B U * star (su3Mat (G U)))).trace =
        (DK_B U * (star (su3Mat (G U)) * DA U * su3Mat (G U))).trace := by
      calc _ = (DA U * su3Mat (G U) * DK_B U * star (su3Mat (G U))).trace := by simp only [Matrix.mul_assoc]
        _ = (star (su3Mat (G U)) * (DA U * su3Mat (G U) * DK_B U)).trace := Matrix.trace_mul_comm _ _
        _ = ((star (su3Mat (G U)) * DA U * su3Mat (G U)) * DK_B U).trace := by simp only [Matrix.mul_assoc]
        _ = _ := Matrix.trace_mul_comm _ _
    rw [htr]
  have hcs := torusExpect_hermitian_mul_sq_le M β cDB cMB (fun U => (hDB_st_tr U).1) hMB_st
  have hMB_sq (U : Configuration su3GaugeGroup (evenSide M)) :
      (M_B U * M_B U).trace.re / 3 = (DA U * DA U).trace.re / 3 := by
    dsimp only [M_B]
    have htr : (star (su3Mat (G U)) * DA U * su3Mat (G U) * (star (su3Mat (G U)) * DA U * su3Mat (G U))).trace =
        (DA U * DA U).trace := by
      calc _ = (star (su3Mat (G U)) * DA U * ((su3Mat (G U) * star (su3Mat (G U))) * DA U) * su3Mat (G U)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (su3Mat (G U) * (star (su3Mat (G U)) * (DA U * DA U))).trace := by
            rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((su3Mat (G U) * star (su3Mat (G U))) * (DA U * DA U)).trace := by simp only [Matrix.mul_assoc]
        _ = (DA U * DA U).trace := by rw [su3Mat_mul_star, Matrix.one_mul]
    rw [htr]
  simp_rw [hMB_sq] at hcs
  have hEA := su3_derivPhiR_expect_sq_le M hβ rpA
  have hEB := su3_derivPhiR_expect_sq_le M hβ rpB
  have hEA_nn : 0 ≤ torusExpect M β (fun U => (DA U * DA U).trace.re / 3) :=
    torusExpect_nonneg M β fun U => by linarith [hermitian_sq_trace_re_nonneg (hDA_st_tr U).1]
  have hEB_nn : 0 ≤ torusExpect M β (fun U => (DB U * DB U).trace.re / 3) :=
    torusExpect_nonneg M β fun U => by linarith [hermitian_sq_trace_re_nonneg (hDB_st_tr U).1]
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  have hcs_le : |torusExpect M β (fun U => (DB U * M_B U).trace.re / 3)| ≤ (1612 / 675 : ℝ) * β * torusP3 M β := by
    have hsq : (torusExpect M β (fun U => (DB U * M_B U).trace.re / 3)) ^ 2 ≤ ((1612 / 675 : ℝ) * β * torusP3 M β) ^ 2 := by
      calc _ ≤ torusExpect M β (fun U => (DB U * DB U).trace.re / 3) *
            torusExpect M β (fun U => (DA U * DA U).trace.re / 3) := hcs
        _ ≤ ((1612 / 675 : ℝ) * β * torusP3 M β) * ((1612 / 675 : ℝ) * β * torusP3 M β) :=
            mul_le_mul hEB hEA hEA_nn (by positivity)
        _ = _ := by ring
    nlinarith [sq_abs (torusExpect M β (fun U => (DB U * M_B U).trace.re / 3)),
      abs_nonneg (torusExpect M β (fun U => (DB U * M_B U).trace.re / 3)),
      mul_nonneg (show (0 : ℝ) ≤ 1612 / 675 by norm_num) (mul_nonneg hβ hP3_nn)]
  change |torusExpect M β (fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * M_A U).trace.re / 3)| ≤ _
  have hphiA' : torusExpect M β (fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * M_A U).trace.re / 3) =
      (1 / 2 : ℝ) * torusExpect M β (fun U => (DA U * M_A U).trace.re / 3) := hphiA
  have hphiB' : torusExpect M β (fun U => (DK_B U * M_B U).trace.re / 3) =
      (1 / 2 : ℝ) * torusExpect M β (fun U => (DB U * M_B U).trace.re / 3) := hphiB
  rw [hphiA', show (fun U => (DA U * M_A U).trace.re / 3) = fun U => (DK_B U * M_B U).trace.re / 3 from funext hswap,
    hphiB', ← mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2) * (1 / 2))]
  linarith

/-- Step 1–2 of the two-sided SD expansion: rebases `epA` and `epB` at `k = 2` into `E[(Atot * Btot).trace.re / 3]`. -/
private lemma z4_two_sided_sd_step12 (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (epA epB : Z4EdgePlaq) (hA : epA.μ ≠ epA.ν) (hB : epB.μ ≠ epB.ν)
    (hABox : z4EPInBox epA = true) (hBBox : z4EPInBox epB = true)
    (hStarA : z4StarInBox (z4Rebase epA 2) = true) (hStarB : z4StarInBox (z4Rebase epB 2) = true)
    (hcleanA : (z4EPEdges epB).contains (z4EPEdge (z4Rebase epA 2) 0) = false)
    (hcleanB : (z4StarEdges (z4Rebase epA 2) ++ z4EPEdges epA).contains (z4EPEdge (z4Rebase epB 2) 0) = false) :
    let rpA := z4Rebase epA 2
    let rpB := z4Rebase epB 2
    let gA (U : Configuration su3GaugeGroup (evenSide M)) := z4RebaseG M U epA 2
    let gB (U : Configuration su3GaugeGroup (evenSide M)) := z4RebaseG M U epB 2
    let Atot (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir) * star (su3Mat (gA U))
    let Btot (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir) * star (su3Mat (gB U))
    torusExpect M β (fun U => (su3K (z4EPVal M U epA) * su3K (z4EPVal M U epB)).trace.re / 3) =
      (β ^ 2 / 64 : ℝ) * torusExpect M β (fun U => (Atot U * Btot U).trace.re / 3) := by
  intro rpA rpB gA gB Atot Btot
  have hrA_μν : rpA.μ ≠ rpA.ν := z4Rebase_mu_ne_nu hA 2
  have hrB_μν : rpB.μ ≠ rpB.ν := z4Rebase_mu_ne_nu hB 2
  set eA := z4EPEdge rpA 0
  set eB := z4EPEdge rpB 0
  have heABox : z4InBox eA.s = true := z4EPInBox_base (z4StarInBox_imp_self hStarA)
  have heBBox : z4InBox eB.s = true := z4EPInBox_base (z4StarInBox_imp_self hStarB)
  have heA_eq : embedEdge M eA = (embedSite M rpA.x, rpA.μ) := by
    dsimp only [eA, embedEdge]; unfold z4EPEdge; cases rpA.negDir <;> rfl
  have heB_eq : embedEdge M eB = (embedSite M rpB.x, rpB.μ) := by
    dsimp only [eB, embedEdge]; unfold z4EPEdge; cases rpB.negDir <;> rfl
  have hinvA : z4RebaseIsInv epA 2 = true := by cases h : epA.negDir <;> simp [z4RebaseIsInv, h]
  have hinvB : z4RebaseIsInv epB 2 = true := by cases h : epB.negDir <;> simp [z4RebaseIsInv, h]
  let MA (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (gA U)) * su3K (z4EPVal M U epB) * su3Mat (gA U)
  have cMA : Continuous MA :=
    ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M epA 2))).mul
      (su3K_continuous.comp (z4EPVal_continuous M epB))).mul
      (su3Mat_continuous.comp (z4RebaseG_continuous M epA 2))
  have hMA_st (U : Configuration su3GaugeGroup (evenSide M)) : star (MA U) = MA U := by
    dsimp only [MA]; rw [star_mul, star_mul, star_star, su3K_star, Matrix.mul_assoc]
  have hMA_tr (U : Configuration su3GaugeGroup (evenSide M)) : (MA U).trace = 0 := by
    dsimp only [MA]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3K_trace]
  have hMA_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      MA (Function.update U (embedSite M rpA.x, rpA.μ) u) = MA U := by
    rw [← heA_eq]; dsimp only [MA, gA]
    rw [z4RebaseG_indep_base hM hA hABox 2 heABox U u,
      z4EPVal_indep hM hBBox heABox hcleanA U u]
  have hsdA := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rpA.x) hrA_μν rpA.negDir cMA hMA_st hMA_indep).1
  let KtA (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir
  let KtB (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir
  have hKtA_st (U : Configuration su3GaugeGroup (evenSide M)) : star (KtA U) = KtA U := by
    unfold KtA edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
  have hKtA_tr (U : Configuration su3GaugeGroup (evenSide M)) : (KtA U).trace = 0 := by
    unfold KtA edgeStarKtot; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun _ _ => su3K_trace _
  have hKtB_st (U : Configuration su3GaugeGroup (evenSide M)) : star (KtB U) = KtB U := by
    unfold KtB edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
  have hKtB_tr (U : Configuration su3GaugeGroup (evenSide M)) : (KtB U).trace = 0 := by
    unfold KtB edgeStarKtot; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun _ _ => su3K_trace _
  have hAtot_st (U : Configuration su3GaugeGroup (evenSide M)) : star (Atot U) = Atot U := by
    dsimp only [Atot]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ (hKtA_st U), Matrix.mul_assoc]
  have hAtot_tr (U : Configuration su3GaugeGroup (evenSide M)) : (Atot U).trace = 0 := by
    dsimp only [Atot]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ (hKtA_st U)]
  let MB (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (gB U)) * Atot U * su3Mat (gB U)
  have cKtA : Continuous KtA :=
    continuous_finsetSum _ fun γ _ => su3K_continuous.comp
      ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir))
  have cSymAdjA : Continuous (fun U => su3MatrixSymEAdj (z4EPVal M U rpA) (KtA U)) := by
    unfold su3MatrixSymEAdj su3Em
    have cU := su3Mat_continuous.comp (z4EPVal_continuous M rpA)
    exact (((cKtA.mul cU).add ((continuous_star.comp cU).mul cKtA)).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cKtA).matrix_trace)).div_const 3)).smul continuous_const)
  have cAtot : Continuous Atot :=
    ((su3Mat_continuous.comp (z4RebaseG_continuous M epA 2)).mul cSymAdjA).mul
      (continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M epA 2)))
  have cMB : Continuous MB :=
    ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M epB 2))).mul cAtot).mul
      (su3Mat_continuous.comp (z4RebaseG_continuous M epB 2))
  have hMB_st (U : Configuration su3GaugeGroup (evenSide M)) : star (MB U) = MB U := by
    dsimp only [MB]; rw [star_mul, star_mul, star_star, hAtot_st U, ← Matrix.mul_assoc]
  have hMB_tr (U : Configuration su3GaugeGroup (evenSide M)) : (MB U).trace = 0 := by
    dsimp only [MB]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hAtot_tr U]
  have hcleanB_star : (z4StarEdges rpA).contains eB = false := by
    rw [z4_contains_false_iff] at hcleanB ⊢; exact fun h => hcleanB (List.mem_append_left _ h)
  have hcleanB_epA : (z4EPEdges epA).contains eB = false := by
    rw [z4_contains_false_iff] at hcleanB ⊢; exact fun h => hcleanB (List.mem_append_right _ h)
  have hMB_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      MB (Function.update U (embedSite M rpB.x, rpB.μ) u) = MB U := by
    rw [← heB_eq]; dsimp only [MB, Atot, gA, gB]
    have hgB : z4RebaseG M (Function.update U (embedEdge M eB) u) epB 2 = z4RebaseG M U epB 2 :=
      z4RebaseG_indep_base hM hB hBBox 2 heBBox U u
    have hgA : z4RebaseG M (Function.update U (embedEdge M eB) u) epA 2 = z4RebaseG M U epA 2 :=
      z4RebaseG_indep_of_ep_clean hM hA hABox 2 heBBox hcleanB_epA U u
    have hrpA : z4EPVal M (Function.update U (embedEdge M eB) u) rpA = z4EPVal M U rpA :=
      z4EPVal_indep hM (z4StarInBox_imp_self hStarA) heBBox (by
        rw [z4_contains_false_iff] at hcleanB_star ⊢; intro hm; apply hcleanB_star; unfold z4StarEdges
        simp only [List.mem_append]; left; left; left; left; left; rwa [z4StarPlaq_zero]) U u
    have hkt := edgeStarKtot_indep_of_not_mem hM hrA_μν hStarA heBBox hcleanB_star U u
    rw [hgB, hgA, hrpA, hkt]
  have hsdB := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rpB.x) hrB_μν rpB.negDir cMB hMB_st hMB_indep).1
  have h1 : (fun U => (su3K (z4EPVal M U epA) * su3K (z4EPVal M U epB)).trace.re / 3) =
      fun U => (-1 : ℝ) * su3Km (z4EPVal M U rpA) (MA U) := funext fun U => by
    have hz := z4_su3K_rebase_trace M U epA 2 (su3K_star (z4EPVal M U epB)) (su3K_trace (z4EPVal M U epB))
    simp only [hinvA, ↓reduceIte] at hz
    exact hz
  have h2 : (fun U => (su3MatrixSymE (z4EPVal M U rpA) (MA U) * KtA U).trace.re / 3) =
      fun U => (-1 : ℝ) * su3Km (z4EPVal M U rpB) (MB U) := funext fun U => by
    rw [su3MatrixSymE_adjoint _ (hMA_tr U) (hKtA_tr U)]
    have htr : (MA U * su3MatrixSymEAdj (z4EPVal M U rpA) (KtA U)).trace =
        (su3K (z4EPVal M U epB) * Atot U).trace := by
      dsimp only [MA, Atot, KtA]
      calc _ = (star (su3Mat (gA U)) * (su3K (z4EPVal M U epB) *
            (su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (su3K (z4EPVal M U epB) * (su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir)) *
            star (su3Mat (gA U))).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [htr]
    have hz := z4_su3K_rebase_trace M U epB 2 (hAtot_st U) (hAtot_tr U)
    simp only [hinvB, ↓reduceIte] at hz
    exact hz
  have h3 : (fun U => (su3MatrixSymE (z4EPVal M U rpB) (MB U) * KtB U).trace.re / 3) =
      fun U => (Atot U * Btot U).trace.re / 3 := funext fun U => by
    rw [su3MatrixSymE_adjoint _ (hMB_tr U) (hKtB_tr U)]
    have htr : (MB U * su3MatrixSymEAdj (z4EPVal M U rpB) (KtB U)).trace = (Atot U * Btot U).trace := by
      dsimp only [MB, Btot, KtB]
      calc _ = (star (su3Mat (gB U)) * (Atot U * (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Atot U * (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir)) * star (su3Mat (gB U))).trace :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [htr]
  have hsdA' : torusExpect M β (fun U => su3Km (z4EPVal M U rpA) (MA U)) =
      -(β / 8 : ℝ) * torusExpect M β (fun U => (su3MatrixSymE (z4EPVal M U rpA) (MA U) * KtA U).trace.re / 3) := hsdA
  have hsdB' : torusExpect M β (fun U => su3Km (z4EPVal M U rpB) (MB U)) =
      -(β / 8 : ℝ) * torusExpect M β (fun U => (su3MatrixSymE (z4EPVal M U rpB) (MB U) * KtB U).trace.re / 3) := hsdB
  rw [h1, torusExpect_const_mul, hsdA', h2, torusExpect_const_mul, hsdB', h3]
  set E := torusExpect M β (fun U => (Atot U * Btot U).trace.re / 3)
  clear_value E
  ring

private lemma z4_mat_sum_expand (a0 b0 : M3) (aE bE : Fin 5 → M3) :
    ((a0 + ∑ ia : Fin 5, aE ia) * (b0 + ∑ ib : Fin 5, bE ib)).trace.re / 3 =
      (a0 * b0).trace.re / 3 +
      (∑ ib : Fin 5, (a0 * bE ib).trace.re / 3) +
      (∑ ia : Fin 5, (aE ia * b0).trace.re / 3) +
      (∑ ia : Fin 5, ∑ ib : Fin 5, (aE ia * bE ib).trace.re / 3) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum, add_div, Finset.sum_div, add_assoc]

private lemma z4_torusExpect_finsetSum (M : ℕ+) (β : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → Configuration su3GaugeGroup (evenSide M) → ℝ)
    (cf : ∀ i ∈ s, Continuous (f i)) :
    torusExpect M β (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, torusExpect M β (f i) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  unfold torusExpect
  exact integral_finsetSum s fun i hi =>
    (cf i hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma z4_torusExpect_bilinear_expand (M : ℕ+) (β : ℝ)
    (Atot Btot Aself Bself : Configuration su3GaugeGroup (evenSide M) → M3)
    (Aext Bext : Fin 5 → Configuration su3GaugeGroup (evenSide M) → M3)
    (hAtot_eq : ∀ U, Atot U = Aself U + ∑ ia : Fin 5, Aext ia U)
    (hBtot_eq : ∀ U, Btot U = Bself U + ∑ ib : Fin 5, Bext ib U)
    (cAs : Continuous Aself) (cBs : Continuous Bself)
    (cAe : ∀ ia, Continuous (Aext ia)) (cBe : ∀ ib, Continuous (Bext ib)) :
    torusExpect M β (fun U => (Atot U * Btot U).trace.re / 3) =
      torusExpect M β (fun U => (Aself U * Bself U).trace.re / 3) +
      (∑ ib : Fin 5, torusExpect M β (fun U => (Aself U * Bext ib U).trace.re / 3)) +
      (∑ ia : Fin 5, torusExpect M β (fun U => (Aext ia U * Bself U).trace.re / 3)) +
      (∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U => (Aext ia U * Bext ib U).trace.re / 3)) := by
  have hexp_pt : (fun U => (Atot U * Btot U).trace.re / 3) =
      fun U =>
        (Aself U * Bself U).trace.re / 3 +
        (∑ ib : Fin 5, (Aself U * Bext ib U).trace.re / 3) +
        (∑ ia : Fin 5, (Aext ia U * Bself U).trace.re / 3) +
        (∑ ia : Fin 5, ∑ ib : Fin 5, (Aext ia U * Bext ib U).trace.re / 3) :=
    funext fun U => by
      rw [hAtot_eq U, hBtot_eq U]
      exact z4_mat_sum_expand (Aself U) (Bself U) (fun ia => Aext ia U) (fun ib => Bext ib U)
  have hse_eq := z4_torusExpect_finsetSum M β Finset.univ (fun ib U => (Aself U * Bext ib U).trace.re / 3)
    (fun ib _ => (Complex.continuous_re.comp ((cAs.mul (cBe ib)).matrix_trace)).div_const 3)
  have hes_eq := z4_torusExpect_finsetSum M β Finset.univ (fun ia U => (Aext ia U * Bself U).trace.re / 3)
    (fun ia _ => (Complex.continuous_re.comp (((cAe ia).mul cBs).matrix_trace)).div_const 3)
  have hee_eq : torusExpect M β (fun U => ∑ ia : Fin 5, ∑ ib : Fin 5, (Aext ia U * Bext ib U).trace.re / 3) =
      ∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U => (Aext ia U * Bext ib U).trace.re / 3) := by
    rw [z4_torusExpect_finsetSum M β Finset.univ (fun ia U => ∑ ib : Fin 5, (Aext ia U * Bext ib U).trace.re / 3)
      (fun ia _ => continuous_finsetSum _ fun ib _ =>
        (Complex.continuous_re.comp (((cAe ia).mul (cBe ib)).matrix_trace)).div_const 3)]
    exact Finset.sum_congr rfl fun ia _ =>
      z4_torusExpect_finsetSum M β Finset.univ (fun ib U => (Aext ia U * Bext ib U).trace.re / 3)
        (fun ib _ => (Complex.continuous_re.comp (((cAe ia).mul (cBe ib)).matrix_trace)).div_const 3)
  rw [hexp_pt,
    torusExpect_add M β
      (F := fun U => (Aself U * Bself U).trace.re / 3 + (∑ ib : Fin 5, (Aself U * Bext ib U).trace.re / 3) +
        (∑ ia : Fin 5, (Aext ia U * Bself U).trace.re / 3))
      (G := fun U => ∑ ia : Fin 5, ∑ ib : Fin 5, (Aext ia U * Bext ib U).trace.re / 3)
      ((((Complex.continuous_re.comp ((cAs.mul cBs).matrix_trace)).div_const 3).add
        (continuous_finsetSum _ fun ib _ => (Complex.continuous_re.comp ((cAs.mul (cBe ib)).matrix_trace)).div_const 3)).add
        (continuous_finsetSum _ fun ia _ => (Complex.continuous_re.comp (((cAe ia).mul cBs).matrix_trace)).div_const 3))
      (continuous_finsetSum _ fun ia _ => continuous_finsetSum _ fun ib _ =>
        (Complex.continuous_re.comp (((cAe ia).mul (cBe ib)).matrix_trace)).div_const 3),
    torusExpect_add M β
      (F := fun U => (Aself U * Bself U).trace.re / 3 + (∑ ib : Fin 5, (Aself U * Bext ib U).trace.re / 3))
      (G := fun U => ∑ ia : Fin 5, (Aext ia U * Bself U).trace.re / 3)
      (((Complex.continuous_re.comp ((cAs.mul cBs).matrix_trace)).div_const 3).add
        (continuous_finsetSum _ fun ib _ => (Complex.continuous_re.comp ((cAs.mul (cBe ib)).matrix_trace)).div_const 3))
      (continuous_finsetSum _ fun ia _ => (Complex.continuous_re.comp (((cAe ia).mul cBs).matrix_trace)).div_const 3),
    torusExpect_add M β
      (F := fun U => (Aself U * Bself U).trace.re / 3)
      (G := fun U => ∑ ib : Fin 5, (Aself U * Bext ib U).trace.re / 3)
      ((Complex.continuous_re.comp ((cAs.mul cBs).matrix_trace)).div_const 3)
      (continuous_finsetSum _ fun ib _ => (Complex.continuous_re.comp ((cAs.mul (cBe ib)).matrix_trace)).div_const 3),
    hse_eq, hes_eq, hee_eq]

/-- Exact two-sided Schwinger–Dyson expansion of `E[(1/3) Re Tr(K(epA) K(epB))]` at their opposite edges `k = 2`! -/
theorem z4_two_sided_sd_expand (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (epA epB : Z4EdgePlaq) (hA : epA.μ ≠ epA.ν) (hB : epB.μ ≠ epB.ν)
    (hABox : z4EPInBox epA = true) (hBBox : z4EPInBox epB = true)
    (hStarA : z4StarInBox (z4Rebase epA 2) = true) (hStarB : z4StarInBox (z4Rebase epB 2) = true)
    (hcleanA : (z4EPEdges epB).contains (z4EPEdge (z4Rebase epA 2) 0) = false)
    (hcleanB : (z4StarEdges (z4Rebase epA 2) ++ z4EPEdges epA).contains (z4EPEdge (z4Rebase epB 2) 0) = false) :
    let rpA := z4Rebase epA 2
    let rpB := z4Rebase epB 2
    let gA (U : Configuration su3GaugeGroup (evenSide M)) := z4RebaseG M U epA 2
    let gB (U : Configuration su3GaugeGroup (evenSide M)) := z4RebaseG M U epB 2
    let Aself (U : Configuration su3GaugeGroup (evenSide M)) :=
      su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))
    let Bself (U : Configuration su3GaugeGroup (evenSide M)) :=
      su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U))
    let Aext (ia : Fin 5) (U : Configuration su3GaugeGroup (evenSide M)) :=
      su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))
    let Bext (ib : Fin 5) (U : Configuration su3GaugeGroup (evenSide M)) :=
      su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U))
    torusExpect M β (fun U => (su3K (z4EPVal M U epA) * su3K (z4EPVal M U epB)).trace.re / 3) =
      (β ^ 2 / 64 : ℝ) * (
        torusExpect M β (fun U => (Aself U * Bself U).trace.re / 3) +
        (∑ ib : Fin 5, torusExpect M β (fun U => (Aself U * Bext ib U).trace.re / 3)) +
        (∑ ia : Fin 5, torusExpect M β (fun U => (Aext ia U * Bself U).trace.re / 3)) +
        (∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U => (Aext ia U * Bext ib U).trace.re / 3))) := by
  intro rpA rpB gA gB Aself Bself Aext Bext
  have hrA_μν : rpA.μ ≠ rpA.ν := z4Rebase_mu_ne_nu hA 2
  have hrB_μν : rpB.μ ≠ rpB.ν := z4Rebase_mu_ne_nu hB 2
  let KtA (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    edgeStarKtot U (embedSite M rpA.x) rpA.μ rpA.ν rpA.negDir
  let KtB (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    edgeStarKtot U (embedSite M rpB.x) rpB.μ rpB.ν rpB.negDir
  let Atot (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (KtA U) * star (su3Mat (gA U))
  let Btot (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (KtB U) * star (su3Mat (gB U))
  have hstep12 := z4_two_sided_sd_step12 M hM hβ epA epB hA hB hABox hBBox hStarA hStarB hcleanA hcleanB
  dsimp only at hstep12
  have hsymAdj_sum (V : G3) {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → M3) :
      su3MatrixSymEAdj V (∑ i ∈ s, f i) = ∑ i ∈ s, su3MatrixSymEAdj V (f i) := by
    induction s using Finset.induction_on with
    | empty => unfold su3MatrixSymEAdj su3Em; simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      unfold su3MatrixSymEAdj su3Em
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re, add_div,
        Complex.ofReal_add, add_smul, smul_add]
      abel
  have hAtot_eq (U : Configuration su3GaugeGroup (evenSide M)) :
      Atot U = Aself U + ∑ ia : Fin 5, Aext ia U := by
    dsimp only [Atot, Aself, Aext, KtA]
    rw [edgeStarKtot_eq_z4StarPlaq rpA hrA_μν U,
      hsymAdj_sum (z4EPVal M U rpA) Finset.univ (fun α : Fin 6 => su3K (z4EPVal M U (z4StarPlaq rpA α))),
      Fin.sum_univ_succ, z4StarPlaq_zero,
      (su3MatrixSymE_su3K_eq _).2, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
  have hBtot_eq (U : Configuration su3GaugeGroup (evenSide M)) :
      Btot U = Bself U + ∑ ib : Fin 5, Bext ib U := by
    dsimp only [Btot, Bself, Bext, KtB]
    rw [edgeStarKtot_eq_z4StarPlaq rpB hrB_μν U,
      hsymAdj_sum (z4EPVal M U rpB) Finset.univ (fun α : Fin 6 => su3K (z4EPVal M U (z4StarPlaq rpB α))),
      Fin.sum_univ_succ, z4StarPlaq_zero,
      (su3MatrixSymE_su3K_eq _).2, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
  have cSymAdj (ep q : Z4EdgePlaq) : Continuous (fun U => su3MatrixSymEAdj (z4EPVal M U ep) (su3K (z4EPVal M U q))) := by
    unfold su3MatrixSymEAdj su3Em
    have cU := su3Mat_continuous.comp (z4EPVal_continuous M ep)
    have cK := su3K_continuous.comp (z4EPVal_continuous M q)
    exact (((cK.mul cU).add ((continuous_star.comp cU).mul cK)).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cK).matrix_trace)).div_const 3)).smul continuous_const)
  have cAs : Continuous Aself := by
    have hrew : Aself = fun U => su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U rpA)) * star (su3Mat (gA U)) :=
      funext fun U => by dsimp only [Aself]; rw [(su3MatrixSymE_su3K_eq _).2]
    rw [hrew]
    exact ((su3Mat_continuous.comp (z4RebaseG_continuous M epA 2)).mul (cSymAdj rpA rpA)).mul
      (continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M epA 2)))
  have cBs : Continuous Bself := by
    have hrew : Bself = fun U => su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)) :=
      funext fun U => by dsimp only [Bself]; rw [(su3MatrixSymE_su3K_eq _).2]
    rw [hrew]
    exact ((su3Mat_continuous.comp (z4RebaseG_continuous M epB 2)).mul (cSymAdj rpB rpB)).mul
      (continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M epB 2)))
  have cAe (ia : Fin 5) : Continuous (Aext ia) :=
    ((su3Mat_continuous.comp (z4RebaseG_continuous M epA 2)).mul (cSymAdj rpA (z4StarPlaq rpA ia.succ))).mul
      (continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M epA 2)))
  have cBe (ib : Fin 5) : Continuous (Bext ib) :=
    ((su3Mat_continuous.comp (z4RebaseG_continuous M epB 2)).mul (cSymAdj rpB (z4StarPlaq rpB ib.succ))).mul
      (continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M epB 2)))
  rw [hstep12]
  exact congrArg ((β ^ 2 / 64 : ℝ) * ·)
    (z4_torusExpect_bilinear_expand M β Atot Btot Aself Bself Aext Bext hAtot_eq hBtot_eq cAs cBs cAe cBe)

/-- Computable Depth-2 cleanliness certificate for `epB = z4StarPlaq z4P0 α` (`α ∈ {1, 2}`). -/
def z4D2CleanFor (α : Fin 6) : Bool :=
  let epA := z4P0
  let epB := z4StarPlaq z4P0 α
  let rpA := z4Rebase epA 2
  let rpB := z4Rebase epB 2
  let eA := z4EPEdge rpA 0
  let eB := z4EPEdge rpB 0
  let fins4 : List (Fin 4) := [0, 1, 2, 3]
  let fins5 : List (Fin 5) := [0, 1, 2, 3, 4]
  z4EPInBox epA && z4EPInBox epB && z4StarInBox rpA && z4StarInBox rpB &&
  !(z4EPEdges epB).contains eA &&
  !(z4StarEdges rpA ++ z4EPEdges epA).contains eB &&
  (fins5.all fun ib =>
    let qb := z4StarPlaq rpB ib.succ
    !(z4EPEdges qb).contains eA &&
    fins4.any fun kb => !(z4StarEdges rpA ++ z4EPEdges epA ++ z4EPEdges epB).contains (z4EPEdge (z4Rebase qb kb) 0)) &&
  (fins5.all fun ia =>
    let qa := z4StarPlaq rpA ia.succ
    fins4.any fun ka => !(z4StarEdges rpB ++ z4EPEdges epA ++ z4EPEdges epB).contains (z4EPEdge (z4Rebase qa ka) 0)) &&
  (fins5.all fun ia =>
    let qa := z4StarPlaq rpA ia.succ
    fins5.all fun ib =>
      let qb := z4StarPlaq rpB ib.succ
      fins4.any fun ka =>
        let rqa := z4Rebase qa ka
        let eqa := z4EPEdge rqa 0
        z4StarInBox rqa &&
        !(z4EPEdges epA ++ z4EPEdges epB ++ z4EPEdges qb).contains eqa &&
        fins4.any fun kb =>
          !(z4StarEdges rqa ++ z4EPEdges qa ++ z4EPEdges epA ++ z4EPEdges epB).contains (z4EPEdge (z4Rebase qb kb) 0))

theorem z4D2Clean_opp_and_orth : z4D2CleanFor 1 = true ∧ z4D2CleanFor 2 = true := by decide

/-- **Theorem 4.2 (Unconditional Depth-2 `|R_{0,0}| ≤ (20345/10000) β³ P_3` on `(2M)⁴`, `M ≥ 4`):** -/
theorem wilsonTorus_r00_depth2_bound (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β) :
    |torusRExt M β 0 0| ≤ (20345 / 10000 : ℝ) * β ^ 3 * torusP3 M β := by
  have hsingle (α : Fin 6) (hα : α = 1 ∨ α = 2) (hC : z4D2CleanFor α = true) :
      |torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3)| ≤
        (β ^ 2 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ) + 25 * (3 / 4 : ℝ)) * β * torusP3 M β := by
    let epA := z4P0
    let epB := z4StarPlaq z4P0 α
    let rpA := z4Rebase epA 2
    let rpB := z4Rebase epB 2
    have hA : epA.μ ≠ epA.ν := by decide
    have hB : epB.μ ≠ epB.ν := z4StarPlaq_mu_ne_nu hA α
    have hrA : rpA.μ ≠ rpA.ν := z4Rebase_mu_ne_nu hA 2
    have hrB : rpB.μ ≠ rpB.ν := z4Rebase_mu_ne_nu hB 2
    unfold z4D2CleanFor at hC
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true] at hC
    rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨hABox, hBBox⟩, hStarA⟩, hStarB⟩, hclA⟩, hclB⟩, hSE⟩, hES⟩, hEE⟩
    have hrew_pl : (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3) =
        fun U => (su3K (z4EPVal M U epA) * su3K (z4EPVal M U epB)).trace.re / 3 := funext fun U => by
      have h0 := z4EPVal_starP0_eq_torusPlaq M U 0
      rw [z4StarPlaq_zero] at h0
      rw [h0, z4EPVal_starP0_eq_torusPlaq M U α]
    rw [hrew_pl, z4_two_sided_sd_expand M hM hβ epA epB hA hB hABox hBBox hStarA hStarB hclA hclB]
    set gA := fun U => z4RebaseG M U epA 2
    set gB := fun U => z4RebaseG M U epB 2
    have cgA : Continuous gA := z4RebaseG_continuous M epA 2
    have cgB : Continuous gB := z4RebaseG_continuous M epB 2
    have heABox : z4InBox (z4EPEdge rpA 0).s = true := z4EPInBox_base (z4StarInBox_imp_self hStarA)
    have heBBox : z4InBox (z4EPEdge rpB 0).s = true := z4EPInBox_base (z4StarInBox_imp_self hStarB)
    have hnot_mem_cat {l1 l2 : List Z4Edge} {e : Z4Edge} (h : (l1 ++ l2).contains e = false) :
        l1.contains e = false ∧ l2.contains e = false := by
      rw [z4_contains_false_iff] at h; rw [z4_contains_false_iff, z4_contains_false_iff]
      exact ⟨fun hm => h (List.mem_append_left _ hm), fun hm => h (List.mem_append_right _ hm)⟩
    have hgA_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epA).contains e = false)
        (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        gA (Function.update U (embedEdge M e) u) = gA U :=
      z4RebaseG_indep_of_ep_clean hM hA hABox 2 heBox hnot U u
    have hgB_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epB).contains e = false)
        (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        gB (Function.update U (embedEdge M e) u) = gB U :=
      z4RebaseG_indep_of_ep_clean hM hB hBBox 2 heBox hnot U u
    have hgA_indepA (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        gA (Function.update U (embedEdge M (z4EPEdge rpA 0)) u) = gA U :=
      z4RebaseG_indep_base hM hA hABox 2 heABox U u
    have hgB_indepB (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        gB (Function.update U (embedEdge M (z4EPEdge rpB 0)) u) = gB U :=
      z4RebaseG_indep_base hM hB hBBox 2 heBBox U u
    have hrpA_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epA).contains e = false)
        (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        z4EPVal M (Function.update U (embedEdge M e) u) rpA = z4EPVal M U rpA :=
      z4EPVal_indep hM (z4StarInBox_imp_self hStarA) heBox (by
        rw [z4_contains_false_iff] at hnot ⊢; exact fun hm => hnot ((z4Rebase_edges_mem epA 2 e).mp hm)) U u
    have hrpB_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epB).contains e = false)
        (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        z4EPVal M (Function.update U (embedEdge M e) u) rpB = z4EPVal M U rpB :=
      z4EPVal_indep hM (z4StarInBox_imp_self hStarB) heBox (by
        rw [z4_contains_false_iff] at hnot ⊢; exact fun hm => hnot ((z4Rebase_edges_mem epB 2 e).mp hm)) U u
    have hconj_tr (U1 U2 : G3) (X Y : M3) :
        ((su3Mat U1 * X * star (su3Mat U1)) * (su3Mat U2 * Y * star (su3Mat U2))).trace =
        (X * (su3Mat (U1⁻¹ * U2) * Y * star (su3Mat (U1⁻¹ * U2)))).trace := by
      have hU : su3Mat (U1⁻¹ * U2) = star (su3Mat U1) * su3Mat U2 := by
        rw [su3Mat_mul, su3Mat_inv]
      have hUs : star (su3Mat (U1⁻¹ * U2)) = star (su3Mat U2) * su3Mat U1 := by
        rw [hU, star_mul, star_star]
      rw [hUs, hU]
      calc _ = (su3Mat U1 * (X * (star (su3Mat U1) * su3Mat U2 * Y * star (su3Mat U2)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (X * (star (su3Mat U1) * su3Mat U2 * Y * star (su3Mat U2)) * su3Mat U1).trace :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have hconj_sq1 (g : G3) (X : M3) :
        (star (su3Mat g) * X * su3Mat g * (star (su3Mat g) * X * su3Mat g)).trace = (X * X).trace := by
      calc _ = (star (su3Mat g) * X * ((su3Mat g * star (su3Mat g)) * X) * su3Mat g).trace := by simp only [Matrix.mul_assoc]
        _ = (su3Mat g * (star (su3Mat g) * (X * X))).trace := by
              rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((su3Mat g * star (su3Mat g)) * (X * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * X).trace := by rw [su3Mat_mul_star, Matrix.one_mul]
    have hconj_sq2 (g : G3) (X : M3) :
        (su3Mat g * X * star (su3Mat g) * (su3Mat g * X * star (su3Mat g))).trace = (X * X).trace := by
      calc _ = (su3Mat g * X * ((star (su3Mat g) * su3Mat g) * X) * star (su3Mat g)).trace := by simp only [Matrix.mul_assoc]
        _ = (star (su3Mat g) * (su3Mat g * (X * X))).trace := by
              rw [su3Mat_star_mul, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((star (su3Mat g) * su3Mat g) * (X * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * X).trace := by rw [su3Mat_star_mul, Matrix.one_mul]
    have cSymE (ep : Z4EdgePlaq) {F : Configuration su3GaugeGroup (evenSide M) → M3} (cF : Continuous F) :
        Continuous (fun U => su3MatrixSymE (z4EPVal M U ep) (F U)) := by
      unfold su3MatrixSymE su3Em
      have cU := su3Mat_continuous.comp (z4EPVal_continuous M ep)
      exact (((cU.mul cF).add (cF.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cF).matrix_trace)).div_const 3)).smul continuous_const)
    have cSymAdj (ep : Z4EdgePlaq) {F : Configuration su3GaugeGroup (evenSide M) → M3} (cF : Continuous F) :
        Continuous (fun U => su3MatrixSymEAdj (z4EPVal M U ep) (F U)) := by
      unfold su3MatrixSymEAdj su3Em
      have cU := su3Mat_continuous.comp (z4EPVal_continuous M ep)
      exact (((cF.mul cU).add ((continuous_star.comp cU).mul cF)).const_smul (1 / 2 : ℂ)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cF).matrix_trace)).div_const 3)).smul continuous_const)
    -- 1. `(self, self)` bound `≤ (403/675) β P_3`
    have hSS : |torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        (403 / 675 : ℝ) * β * torusP3 M β := by
      have hrew : (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) =
          fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) *
            (su3Mat ((gA U)⁻¹ * gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) *
              star (su3Mat ((gA U)⁻¹ * gB U)))).trace.re / 3 := funext fun U => by rw [hconj_tr]
      rw [hrew]
      exact z4_self_self_le M hM hβ rpA rpB hrA hrB hStarA hStarB (fun U => (gA U)⁻¹ * gB U)
        ((ContinuousInv.continuous_inv.comp cgA).mul cgB)
        (fun U u => by rw [hgA_indepA, hgB_indep _ heABox hclA])
        (fun U u => by rw [hgA_indep _ heBBox (hnot_mem_cat hclB).2, hgB_indepB])
        (by rw [z4_contains_false_iff] at hclA ⊢; exact fun hm => hclA ((z4Rebase_edges_mem epB 2 _).mp hm))
        (hnot_mem_cat hclB).1
    -- 2. `(self, ext)` bound `≤ 5 * (√403 / 30) β P_3`
    have hSE_bd (ib : Fin 5) : |torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β := by
      have hib_mem : ib ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases ib <;> simp
      obtain ⟨hclAqb, ⟨kb, _, hclKb⟩⟩ := hSE ib hib_mem
      set qb := z4StarPlaq rpB ib.succ
      have hqbBox : z4EPInBox qb = true := z4StarInBox_imp_EPInBox hStarB ib.succ
      have hekbBox : z4InBox (z4EPEdge (z4Rebase qb kb) 0).s = true := z4EPInBox_rebase_base hqbBox kb
      have hcl1 := hnot_mem_cat hclKb
      have hcl2 := hnot_mem_cat hcl1.1
      have hrew : (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U qb)) * star (su3Mat (gB U)))).trace.re / 3) =
          fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) *
            (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U qb)) *
              star (su3Mat ((gA U)⁻¹ * gB U)))).trace.re / 3 := funext fun U => by rw [hconj_tr]
      rw [hrew]
      let T (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) : M3 :=
        su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))
      let Tadj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
        su3MatrixSymE (z4EPVal M U rpB) (star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U))
      exact z4_self_T_ext_le M hM hβ rpA qb hrA (z4StarPlaq_mu_ne_nu hrB ib.succ) hStarA hqbBox kb
        hclAqb hcl2.1 T Tadj
        (fun U X Y _ hXt _ hYt => by
          dsimp only [T, Tadj]
          have h1 : (X * (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y *
              star (su3Mat ((gA U)⁻¹ * gB U)))).trace =
              ((star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U)) *
                su3MatrixSymEAdj (z4EPVal M U rpB) Y).trace := by
            calc _ = (X * su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y *
                  star (su3Mat ((gA U)⁻¹ * gB U))).trace := by simp only [Matrix.mul_assoc]
              _ = (star (su3Mat ((gA U)⁻¹ * gB U)) * (X * su3Mat ((gA U)⁻¹ * gB U) *
                  su3MatrixSymEAdj (z4EPVal M U rpB) Y)).trace := Matrix.trace_mul_comm _ _
              _ = _ := by simp only [Matrix.mul_assoc]
          have htr_c : (star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U)).trace = 0 := by
            rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hXt]
          rw [h1, ← su3MatrixSymE_adjoint _ htr_c hYt])
        (fun U X hXs => ⟨by dsimp only [T]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hXs, Matrix.mul_assoc],
          by dsimp only [T]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ hXs]⟩)
        (fun U X hXs => by
          have hcs : star (star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U)) =
              star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U) := by
            rw [star_mul, star_mul, star_star, hXs, Matrix.mul_assoc]
          refine ⟨su3MatrixSymE_star _ hcs, su3MatrixSymE_trace _ hcs, ?_⟩
          have hbd := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpB) hcs
          dsimp only [Tadj]; rw [hbd.1]
          exact hbd.2.2.trans (by rw [hconj_sq1]))
        (fun cF => ((su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB)).mul (cSymAdj rpB cF)).mul
          (continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))))
        (fun cF => cSymE rpB (((continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))).mul cF).mul
          (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))))
        (fun U u X => by dsimp only [T]; rw [hgA_indepA, hgB_indep _ heABox hclA, hrpB_indep _ heABox hclA])
        (fun U u X => by dsimp only [Tadj]; rw [hgA_indep _ hekbBox hcl2.2, hgB_indep _ hekbBox hcl1.2, hrpB_indep _ hekbBox hcl1.2])
    -- 3. `(ext, self)` bound `≤ 5 * (√403 / 30) β P_3`
    have hES_bd (ia : Fin 5) : |torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β := by
      have hia_mem : ia ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases ia <;> simp
      obtain ⟨ka, _, hclKa⟩ := hES ia hia_mem
      set qa := z4StarPlaq rpA ia.succ
      have hqaBox : z4EPInBox qa = true := z4StarInBox_imp_EPInBox hStarA ia.succ
      have hekaBox : z4InBox (z4EPEdge (z4Rebase qa ka) 0).s = true := z4EPInBox_rebase_base hqaBox ka
      have hcl1 := hnot_mem_cat hclKa
      have hcl2 := hnot_mem_cat hcl1.1
      have hclBqa : (z4EPEdges qa).contains (z4EPEdge rpB 0) = false := by
        have hst := (hnot_mem_cat hclB).1
        rw [z4_contains_false_iff] at hst ⊢
        intro hm; apply hst; unfold z4StarEdges
        simp only [List.mem_append]
        fin_cases ia
        · left; left; left; left; right; exact hm
        · left; left; left; right; exact hm
        · left; left; right; exact hm
        · left; right; exact hm
        · right; exact hm
      have hrew : (fun U =>
          ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U qa)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) =
          fun U => (su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) *
            (su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U qa)) *
              star (su3Mat ((gB U)⁻¹ * gA U)))).trace.re / 3 := funext fun U => by
        rw [Matrix.trace_mul_comm, hconj_tr]
      rw [hrew]
      let T (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) : M3 :=
        su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) Y * star (su3Mat ((gB U)⁻¹ * gA U))
      let Tadj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
        su3MatrixSymE (z4EPVal M U rpA) (star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U))
      exact z4_self_T_ext_le M hM hβ rpB qa hrB (z4StarPlaq_mu_ne_nu hrA ia.succ) hStarB hqaBox ka
        hclBqa hcl2.1 T Tadj
        (fun U X Y _ hXt _ hYt => by
          dsimp only [T, Tadj]
          have h1 : (X * (su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) Y *
              star (su3Mat ((gB U)⁻¹ * gA U)))).trace =
              ((star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U)) *
                su3MatrixSymEAdj (z4EPVal M U rpA) Y).trace := by
            calc _ = (X * su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) Y *
                  star (su3Mat ((gB U)⁻¹ * gA U))).trace := by simp only [Matrix.mul_assoc]
              _ = (star (su3Mat ((gB U)⁻¹ * gA U)) * (X * su3Mat ((gB U)⁻¹ * gA U) *
                  su3MatrixSymEAdj (z4EPVal M U rpA) Y)).trace := Matrix.trace_mul_comm _ _
              _ = _ := by simp only [Matrix.mul_assoc]
          have htr_c : (star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U)).trace = 0 := by
            rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hXt]
          rw [h1, ← su3MatrixSymE_adjoint _ htr_c hYt])
        (fun U X hXs => ⟨by dsimp only [T]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hXs, Matrix.mul_assoc],
          by dsimp only [T]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ hXs]⟩)
        (fun U X hXs => by
          have hcs : star (star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U)) =
              star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U) := by
            rw [star_mul, star_mul, star_star, hXs, Matrix.mul_assoc]
          refine ⟨su3MatrixSymE_star _ hcs, su3MatrixSymE_trace _ hcs, ?_⟩
          have hbd := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpA) hcs
          dsimp only [Tadj]; rw [hbd.1]
          exact hbd.2.2.trans (by rw [hconj_sq1]))
        (fun cF => ((su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgB).mul cgA)).mul (cSymAdj rpA cF)).mul
          (continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgB).mul cgA))))
        (fun cF => cSymE rpA (((continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgB).mul cgA))).mul cF).mul
          (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgB).mul cgA))))
        (fun U u X => by dsimp only [T]; rw [hgB_indepB, hgA_indep _ heBBox (hnot_mem_cat hclB).2, hrpA_indep _ heBBox (hnot_mem_cat hclB).2])
        (fun U u X => by dsimp only [Tadj]; rw [hgB_indep _ hekaBox hcl1.2, hgA_indep _ hekaBox hcl2.2, hrpA_indep _ hekaBox hcl2.2])
    -- 4. `(ext, ext)` bound `≤ 25 * (3/4) β P_3`
    have hEE_bd (ia ib : Fin 5) : |torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        (3 / 4 : ℝ) * β * torusP3 M β := by
      have hia_mem : ia ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases ia <;> simp
      have hib_mem : ib ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases ib <;> simp
      obtain ⟨ka, _, ⟨hStarQA, hclKa⟩, ⟨kb, _, hclKb⟩⟩ := hEE ia hia_mem ib hib_mem
      set qa := z4StarPlaq rpA ia.succ
      set qb := z4StarPlaq rpB ib.succ
      have hqaBox : z4EPInBox qa = true := z4StarInBox_imp_EPInBox hStarA ia.succ
      have hqbBox : z4EPInBox qb = true := z4StarInBox_imp_EPInBox hStarB ib.succ
      have hekaBox : z4InBox (z4EPEdge (z4Rebase qa ka) 0).s = true := z4EPInBox_base (z4StarInBox_imp_self hStarQA)
      have hekbBox : z4InBox (z4EPEdge (z4Rebase qb kb) 0).s = true := z4EPInBox_rebase_base hqbBox kb
      have hKa1 := hnot_mem_cat hclKa; have hKa2 := hnot_mem_cat hKa1.1
      have hKb1 := hnot_mem_cat hclKb; have hKb2 := hnot_mem_cat hKb1.1
      let T (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) : M3 :=
        su3MatrixSymE (z4EPVal M U rpA)
          (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U)))
      let Tadj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
        su3MatrixSymE (z4EPVal M U rpB)
          (star (su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpA) X * su3Mat ((gA U)⁻¹ * gB U))
      have hrew : (fun U =>
          ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U qa)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U qb)) * star (su3Mat (gB U)))).trace.re / 3) =
          fun U => (su3K (z4EPVal M U qa) * T U (su3K (z4EPVal M U qb))).trace.re / 3 := funext fun U => by
        rw [hconj_tr]
        set Z := su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U qb)) *
          star (su3Mat ((gA U)⁻¹ * gB U))
        have hZt : Z.trace = 0 := by
          dsimp only [Z]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ (su3K_star _)]
        have h1 : (su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U qa)) * Z).trace =
            (su3K (z4EPVal M U qa) * su3MatrixSymE (z4EPVal M U rpA) Z).trace := by
          rw [Matrix.trace_mul_comm, ← su3MatrixSymE_adjoint _ hZt (su3K_trace _), Matrix.trace_mul_comm]
        rw [h1]
      rw [hrew]
      exact z4_linear_contraction_double_sd_le M hM hβ qa qb
        (z4StarPlaq_mu_ne_nu hrA ia.succ) (z4StarPlaq_mu_ne_nu hrB ib.succ) hqaBox hqbBox ka kb
        hStarQA hKa1.2 hKb2.1 T Tadj
        (fun U X Y hXs hXt hYs hYt => by
          dsimp only [T, Tadj]
          set Z := su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))
          have hZt : Z.trace = 0 := by
            dsimp only [Z]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ hYs]
          have hW_tr : (star (su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpA) X *
              su3Mat ((gA U)⁻¹ * gB U)).trace = 0 := by
            rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3MatrixSymEAdj_trace _ hXs]
          calc (X * su3MatrixSymE (z4EPVal M U rpA) Z).trace
              = (su3MatrixSymE (z4EPVal M U rpA) Z * X).trace := Matrix.trace_mul_comm _ _
            _ = (Z * su3MatrixSymEAdj (z4EPVal M U rpA) X).trace := su3MatrixSymE_adjoint _ hZt hXt
            _ = (su3MatrixSymEAdj (z4EPVal M U rpA) X * Z).trace := Matrix.trace_mul_comm _ _
            _ = ((star (su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpA) X *
                  su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpB) Y).trace := by
                  dsimp only [Z]
                  calc _ = (su3MatrixSymEAdj (z4EPVal M U rpA) X * su3Mat ((gA U)⁻¹ * gB U) *
                        su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))).trace := by simp only [Matrix.mul_assoc]
                    _ = (star (su3Mat ((gA U)⁻¹ * gB U)) * (su3MatrixSymEAdj (z4EPVal M U rpA) X *
                        su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y)).trace := Matrix.trace_mul_comm _ _
                    _ = _ := by simp only [Matrix.mul_assoc]
            _ = _ := (su3MatrixSymE_adjoint _ hW_tr hYt).symm)
        (fun U X hXs => by
          have hZs : star (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) X *
              star (su3Mat ((gA U)⁻¹ * gB U))) =
              su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) X * star (su3Mat ((gA U)⁻¹ * gB U)) := by
            rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hXs, Matrix.mul_assoc]
          exact ⟨su3MatrixSymE_star _ hZs, su3MatrixSymE_trace _ hZs⟩)
        (fun U X hXs => by
          have hWs : star (star (su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpA) X *
              su3Mat ((gA U)⁻¹ * gB U)) =
              star (su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpA) X * su3Mat ((gA U)⁻¹ * gB U) := by
            rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hXs, Matrix.mul_assoc]
          refine ⟨su3MatrixSymE_star _ hWs, su3MatrixSymE_trace _ hWs, ?_⟩
          have hb1 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpB) hWs
          have hb2 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpA) hXs
          dsimp only [Tadj]; rw [hb1.1]
          calc su3Ha (z4EPVal M U rpB) _ ≤ _ := hb1.2.2
            _ = (su3MatrixSymEAdj (z4EPVal M U rpA) X * su3MatrixSymEAdj (z4EPVal M U rpA) X).trace.re / 3 := by rw [hconj_sq1]
            _ = su3Ha (z4EPVal M U rpA) X := hb2.2.1
            _ ≤ _ := hb2.2.2)
        (fun cF => cSymE rpA (((su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB)).mul (cSymAdj rpB cF)).mul
          (continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB)))))
        (fun cF => cSymE rpB (((continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))).mul
          (cSymAdj rpA cF)).mul (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))))
        (fun U u X => by dsimp only [T]; rw [hrpA_indep _ hekaBox hKa2.1, hgA_indep _ hekaBox hKa2.1, hgB_indep _ hekaBox hKa2.2, hrpB_indep _ hekaBox hKa2.2])
        (fun U u X => by dsimp only [Tadj]; rw [hrpB_indep _ hekbBox hKb1.2, hgB_indep _ hekbBox hKb1.2, hgA_indep _ hekbBox hKb2.2, hrpA_indep _ hekbBox hKb2.2])
    -- Triangle inequality over `1 + 5 + 5 + 25` terms!
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β ^ 2 / 64)]
    have hsum_se : |∑ ib : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        5 * ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := by
      calc _ ≤ ∑ ib : Fin 5, |torusExpect M β _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ib : Fin 5, ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := Finset.sum_le_sum fun ib _ => hSE_bd ib
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_es : |∑ ia : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        5 * ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := by
      calc _ ≤ ∑ ia : Fin 5, |torusExpect M β _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ia : Fin 5, ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := Finset.sum_le_sum fun ia _ => hES_bd ia
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_ee : |∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        25 * ((3 / 4 : ℝ) * β * torusP3 M β) := by
      calc _ ≤ ∑ ia : Fin 5, |∑ ib : Fin 5, torusExpect M β _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ia : Fin 5, ∑ ib : Fin 5, |torusExpect M β _| := Finset.sum_le_sum fun ia _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ia : Fin 5, ∑ _ib : Fin 5, ((3 / 4 : ℝ) * β * torusP3 M β) :=
            Finset.sum_le_sum fun ia _ => Finset.sum_le_sum fun ib _ => hEE_bd ia ib
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have htot : |torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) +
        (∑ ib : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)) +
        (∑ ia : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)) +
        (∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3))| ≤
        ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ) + 25 * (3 / 4 : ℝ)) * β * torusP3 M β := by
      have ha1 := abs_add_le
        (torusExpect M β (fun U =>
            ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
             (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) +
          (∑ ib : Fin 5, torusExpect M β (fun U =>
            ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
             (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)) +
          (∑ ia : Fin 5, torusExpect M β (fun U =>
            ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
             (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)))
        (∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3))
      have ha2 := abs_add_le
        (torusExpect M β (fun U =>
            ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
             (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) +
          (∑ ib : Fin 5, torusExpect M β (fun U =>
            ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
             (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)))
        (∑ ia : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3))
      have ha3 := abs_add_le
        (torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3))
        (∑ ib : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3))
      linarith [ha1, ha2, ha3, hSS, hsum_se, hsum_es, hsum_ee]
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ β ^ 2 / 64)
    linarith
  have hopp := hsingle 1 (Or.inl rfl) z4D2Clean_opp_and_orth.1
  have horth := hsingle 2 (Or.inr rfl) z4D2Clean_opp_and_orth.2
  have hrext : torusRExt M β 0 0 = torusRSite M β 0 0 + 4 * torusRDiag M β 0 0 :=
    torusRExt_eq_site_add_four_diag M β 0 0
  have hsqrt403 : Real.sqrt 403 ≤ (20075 / 1000 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  have hcoef : 5 * ((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ) + 25 * (3 / 4 : ℝ))) ≤
      (20345 / 10000 : ℝ) := by linarith
  rw [hrext]
  have htri : |torusRSite M β 0 0 + 4 * torusRDiag M β 0 0| ≤
      |torusRSite M β 0 0| + 4 * |torusRDiag M β 0 0| := by
    calc _ ≤ |torusRSite M β 0 0| + |4 * torusRDiag M β 0 0| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  change |torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 1)).trace.re / 3)| ≤ _ at hopp
  change |torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 2)).trace.re / 3)| ≤ _ at horth
  have hs_eq : torusRSite M β 0 0 = torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 1)).trace.re / 3) := rfl
  have hd_eq : torusRDiag M β 0 0 = torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 2)).trace.re / 3) := rfl
  rw [hs_eq, hd_eq] at htri ⊢
  have hb3_nn : 0 ≤ β ^ 3 * torusP3 M β := by positivity
  have hrew_b3 : (β ^ 2 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ) + 25 * (3 / 4 : ℝ)) * β * torusP3 M β =
      ((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ) + 25 * (3 / 4 : ℝ))) * (β ^ 3 * torusP3 M β) := by ring
  rw [hrew_b3] at hopp horth
  have h1 : |torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 1)).trace.re / 3) +
        4 * torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 2)).trace.re / 3)| ≤
      (5 * ((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ) + 25 * (3 / 4 : ℝ)))) * (β ^ 3 * torusP3 M β) := by
    have h1' : |torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 1)).trace.re / 3) +
          4 * torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 2)).trace.re / 3)| ≤
        5 * (((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ) + 25 * (3 / 4 : ℝ))) * (β ^ 3 * torusP3 M β)) := by
      linarith [htri, hopp, horth]
    linarith
  calc _ ≤ _ := h1
    _ ≤ (20345 / 10000 : ℝ) * (β ^ 3 * torusP3 M β) := mul_le_mul_of_nonneg_right hcoef hb3_nn
    _ = _ := by ring

/-- **Theorem 4.3 (Unconditional Low-`β` Plaquette Cap `P_3(β) ≤ 223/1000` for ALL `M ≥ 4`, `bcent ≤ 120`):**
    6-line consequence of MM Equation 0 (`8 P_3 = β (E[k_0] + R_{0,0})`), `k_0 ≤ 7/10`, and Depth-2! -/
theorem wilsonTorus_p3_le_223_1000 (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat) (hb : bcent ≤ 120) :
    torusP3 M ((bcent : ℝ) / 100) ≤ (223 / 1000 : ℝ) := by
  set β : ℝ := (bcent : ℝ) / 100
  have hβ_nn : 0 ≤ β := by positivity
  have hβ_le : β ≤ 6 / 5 := by
    have : (bcent : ℝ) ≤ 120 := by exact_mod_cast hb
    dsimp only [β]; linarith
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ_nn).1.1
  -- Extract MM Equation 0: `8 P_3 = β (E[k_0] + R_{0,0})`!
  have heq0 := wilsonTorus_m3_six_eqs M bcent (M3Dual.sysM3Eqs bcent |>.head (by simp [M3Dual.sysM3Eqs])) (by simp [M3Dual.sysM3Eqs])
  have hbS_int : (M3Dual.SM_INT * Int.ofNat bcent) / 100 = 720 * Int.ofNat bcent := by unfold M3Dual.SM_INT; omega
  have hbS_neg_half : (-(720 * Int.ofNat bcent)) / 2 = -(360 * Int.ofNat bcent) := by omega
  have hbS_3half : (3 * (720 * Int.ofNat bcent)) / 2 = 1080 * Int.ofNat bcent := by omega
  have hv0 : torusSysAVec M β 0 = 1 := (wilsonTorus_deltoid_and_localizers_psd M β).1
  have hv1 : torusSysAVec M β 1 = torusP3 M β := by
    unfold torusSysAVec torusP3 torusSpatialPlaq; congr 1; funext U
    simp only [sysAEntry, show (1 : Nat) < 16 by decide, ↓reduceIte, plaqMon, Pi.single_zero]; rw [← torusPlaq_zero_eq]; rfl
  have hv16 : torusSysAVec M β (M3Dual.rExtVar 0 0) = torusRExt M β 0 0 := torusSysAVec_rExt M β 0 0 (by decide)
  have hEk0_eq : torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) =
      (1 + 2 * torusSysAVec M β 1 - 3 * torusSysAVec M β 2 + torusSysAVec M β 3) / 2 := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        su3K0 (torusPlaq M U 0) = (1 / 2 : ℝ) * (1 : ℝ) + su3X (torusPlaq M U 0) -
          (3 / 2 : ℝ) * (su3X (torusPlaq M U 0) ^ 2) + (1 / 2 : ℝ) * (su3Y (torusPlaq M U 0) ^ 2) := by
      unfold su3K0; linarith [(su3_channel_traces_exact (torusPlaq M U 0)).1]
    have cx := su3X_continuous.comp (torusPlaq_continuous M 0)
    have cy := su3Y_continuous.comp (torusPlaq_continuous M 0)
    rw [show (fun U => su3K0 (torusPlaq M U 0)) = _ from funext hpt,
      torusExpect_add M β
        (F := fun U => (1 / 2 : ℝ) * (1 : ℝ) + su3X (torusPlaq M U 0) - (3 / 2 : ℝ) * (su3X (torusPlaq M U 0) ^ 2))
        (G := fun U => (1 / 2 : ℝ) * (su3Y (torusPlaq M U 0) ^ 2))
        ((continuous_const.add cx).sub (continuous_const.mul (cx.pow 2))) (continuous_const.mul (cy.pow 2)),
      torusExpect_sub M β
        (F := fun U => (1 / 2 : ℝ) * (1 : ℝ) + su3X (torusPlaq M U 0))
        (G := fun U => (3 / 2 : ℝ) * (su3X (torusPlaq M U 0) ^ 2))
        (continuous_const.add cx) (continuous_const.mul (cx.pow 2)),
      torusExpect_add M β (F := fun _ => (1 / 2 : ℝ) * (1 : ℝ)) (G := fun U => su3X (torusPlaq M U 0)) continuous_const cx,
      torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul]
    have h1 : torusExpect M β (fun _ => (1 : ℝ)) = 1 := torusExpect_const M β 1
    rw [h1]
    have hx1 : torusExpect M β (fun U => su3X (torusPlaq M U 0)) = torusSysAVec M β 1 := rfl
    have hx2 : torusExpect M β (fun U => su3X (torusPlaq M U 0) ^ 2) = torusSysAVec M β 2 := rfl
    have hy2 : torusExpect M β (fun U => su3Y (torusPlaq M U 0) ^ 2) = torusSysAVec M β 3 := rfl
    rw [hx1, hx2, hy2]; ring
  have hEk0_le : torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) ≤ 7 / 10 := by
    have hmono := torusExpect_mono M β
      (F := fun U => su3K0 (torusPlaq M U 0)) (G := fun _ => (7 / 10 : ℝ))
      ((Complex.continuous_re.comp (((su3K_continuous.comp (torusPlaq_continuous M 0)).mul
        (su3K_continuous.comp (torusPlaq_continuous M 0))).matrix_trace)).div_const 3)
      continuous_const (fun U => su3_k0_le_seven_tenths (torusPlaq M U 0))
    rwa [torusExpect_const M β (7 / 10 : ℝ)] at hmono
  simp only [M3Dual.sysM3Eqs, List.head_cons, M3Dual.evalLin, m3_zero_real, m3_add_real, m3_mul_real,
    m3_ofInt_real, M3Dual.SM_INT] at heq0
  have hbS_int' : (72000 * Int.ofNat bcent) / 100 = 720 * Int.ofNat bcent := hbS_int
  change _ at heq0
  rw [hbS_int', hbS_neg_half, hbS_3half, hv0, hv1, hv16, Int.ofNat_eq_natCast] at heq0
  push_cast at heq0
  have h8P3 : 8 * torusP3 M β = β * (torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + torusRExt M β 0 0) := by
    rw [hEk0_eq, hv1]; dsimp only [β] at heq0 ⊢; linarith
  have hr2 := (abs_le.mp (wilsonTorus_r00_depth2_bound M hM hβ_nn)).2
  have hb4 : β ^ 4 ≤ (6 / 5 : ℝ) ^ 4 := by
    have h2 : β ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hstep : 8 * torusP3 M β ≤ (7 / 10 : ℝ) * (6 / 5 : ℝ) + (20345 / 10000 : ℝ) * (6 / 5 : ℝ) ^ 4 * torusP3 M β := by
    have h1 : β * (torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + torusRExt M β 0 0) ≤
        β * (7 / 10 + (20345 / 10000 : ℝ) * β ^ 3 * torusP3 M β) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ_nn
    have h2 : β * ((20345 / 10000 : ℝ) * β ^ 3 * torusP3 M β) = (20345 / 10000 : ℝ) * β ^ 4 * torusP3 M β := by ring
    have h3 : (20345 / 10000 : ℝ) * β ^ 4 * torusP3 M β ≤ (20345 / 10000 : ℝ) * (6 / 5 : ℝ) ^ 4 * torusP3 M β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb4 (by norm_num)) hP3_nn
    nlinarith
  linarith

/-- Exact invariance of `su3Ha` under rebasing to ANY edge `k : Fin 4` (both `isInv = false` and `isInv = true`)! -/
lemma su3Ha_z4Rebase_eq (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (ep : Z4EdgePlaq) (k : Fin 4) {B : M3} (hBs : star B = B) :
    su3Ha (z4EPVal M U ep) B =
      su3Ha (z4EPVal M U (z4Rebase ep k))
        (star (su3Mat (z4RebaseG M U ep k)) * B * su3Mat (z4RebaseG M U ep k)) := by
  set g := z4RebaseG M U ep k
  set V := z4EPVal M U (z4Rebase ep k)
  set B' := star (su3Mat g) * B * su3Mat g
  have hB's : star B' = B' := by dsimp only [B']; rw [star_mul, star_mul, star_star, hBs, Matrix.mul_assoc]
  have hconj_ha (W : G3) : su3Ha (g * W * g⁻¹) B = su3Ha W B' := by
    have hsym : su3MatrixSymE (g * W * g⁻¹) B = su3Mat g * su3MatrixSymE W B' * star (su3Mat g) := by
      have hem : su3Em (g * W * g⁻¹) B = su3Em W B' := by
        unfold su3Em; rw [su3Mat_mul, su3Mat_mul, su3Mat_inv]; dsimp only [B']
        have htr : (su3Mat g * su3Mat W * star (su3Mat g) * B).trace =
            (su3Mat W * (star (su3Mat g) * B * su3Mat g)).trace := by
          calc _ = (su3Mat g * (su3Mat W * (star (su3Mat g) * B))).trace := by simp only [Matrix.mul_assoc]
            _ = (su3Mat W * (star (su3Mat g) * B) * su3Mat g).trace := Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [htr]
      unfold su3MatrixSymE
      rw [hem, su3Mat_mul, su3Mat_mul, su3Mat_inv, star_mul, star_mul, star_star,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, su3Mat_mul_star, Matrix.mul_add, Matrix.add_mul]
      dsimp only [B']
      have h1 : su3Mat g * (su3Mat W * (star (su3Mat g) * B * su3Mat g)) * star (su3Mat g) =
          su3Mat g * su3Mat W * star (su3Mat g) * B := by
        calc _ = su3Mat g * su3Mat W * star (su3Mat g) * B * (su3Mat g * star (su3Mat g)) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [su3Mat_mul_star, Matrix.mul_one]
      have h2 : su3Mat g * (star (su3Mat g) * B * su3Mat g * star (su3Mat W)) * star (su3Mat g) =
          B * (su3Mat g * (star (su3Mat W) * star (su3Mat g))) := by
        calc _ = (su3Mat g * star (su3Mat g)) * B * (su3Mat g * (star (su3Mat W) * star (su3Mat g))) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [su3Mat_mul_star, Matrix.one_mul]
      rw [h1, h2]
    rw [← (su3MatrixSymE_sq_trace_and_le (g * W * g⁻¹) hBs).1, hsym,
      ← (su3MatrixSymE_sq_trace_and_le W hB's).1]
    have htr : (su3Mat g * su3MatrixSymE W B' * star (su3Mat g) *
        (su3Mat g * su3MatrixSymE W B' * star (su3Mat g))).trace =
        (su3MatrixSymE W B' * su3MatrixSymE W B').trace := by
      calc _ = (su3Mat g * su3MatrixSymE W B' * ((star (su3Mat g) * su3Mat g) * su3MatrixSymE W B') * star (su3Mat g)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (star (su3Mat g) * (su3Mat g * (su3MatrixSymE W B' * su3MatrixSymE W B'))).trace := by
            rw [su3Mat_star_mul, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((star (su3Mat g) * su3Mat g) * (su3MatrixSymE W B' * su3MatrixSymE W B')).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [su3Mat_star_mul, Matrix.one_mul]
    rw [htr]
  have hinv_ha : su3Ha V⁻¹ B' = su3Ha V B' := by
    have hsym : su3MatrixSymE V⁻¹ B' = su3MatrixSymEAdj V B' := by
      have hem : su3Em V⁻¹ B' = su3Em V B' := by
        unfold su3Em; rw [su3Mat_inv]
        have hc : (Matrix.conjTranspose (su3Mat V * B')).trace = starRingEnd ℂ (su3Mat V * B').trace :=
          Matrix.trace_conjTranspose _
        rw [← Matrix.star_eq_conjTranspose, star_mul, hB's, Matrix.trace_mul_comm] at hc
        have hre := congrArg Complex.re hc
        simp only [Complex.conj_re] at hre; rw [hre]
      unfold su3MatrixSymE su3MatrixSymEAdj
      rw [hem, su3Mat_inv, star_star, add_comm]
    rw [← (su3MatrixSymE_sq_trace_and_le V⁻¹ hB's).1, hsym, (su3MatrixSymE_sq_trace_and_le V hB's).2.1]
  have hrb := z4Rebase_eq M U ep k
  cases hinv : z4RebaseIsInv ep k
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hrb
    rw [hrb]; exact hconj_ha V
  · simp only [hinv, ↓reduceIte] at hrb
    rw [hrb, hconj_ha V⁻¹, hinv_ha]

/-- 1-step `W_{Ha2}` contraction on a rebased clean edge `k` of `ep` when `0 ≤ (M*M).trace.re/3 ≤ 7/10`! -/
lemma z4_wha2_step_le (M : ℕ+) (hM : 4 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β)
    (ep : Z4EdgePlaq) (hep : ep.μ ≠ ep.ν) (hBox : z4EPInBox ep = true) (k : Fin 4)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3} (cM : Continuous M_obs)
    (hM_st : ∀ U, star (M_obs U) = M_obs U) (hM_tr : ∀ U, (M_obs U).trace = 0)
    (hM_indep : ∀ U u, M_obs (Function.update U (embedEdge M (z4EPEdge (z4Rebase ep k) 0)) u) = M_obs U)
    (hM_cap : ∀ U, (M_obs U * M_obs U).trace.re / 3 ≤ 7 / 10)
    {mHi : ℝ} (hM_E : torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) ≤ mHi) :
    torusExpect M β (fun U => su3Ha (z4EPVal M U ep) (M_obs U)) ≤
      (4 / 9 : ℝ) * mHi + Real.sqrt ((388 / 10000 : ℝ) * ((7 / 10 : ℝ) * mHi) * (8 * β * torusP3 M β)) := by
  set rp := z4Rebase ep k
  set e := z4EPEdge rp 0
  have hrp_μν : rp.μ ≠ rp.ν := z4Rebase_mu_ne_nu hep k
  have heBox : z4InBox e.s = true := z4EPInBox_rebase_base hBox k
  have he_eq : embedEdge M e = (embedSite M rp.x, rp.μ) := by
    dsimp only [e, embedEdge]; unfold z4EPEdge; cases rp.negDir <;> rfl
  let M' (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (z4RebaseG M U ep k)) * M_obs U * su3Mat (z4RebaseG M U ep k)
  have cM' : Continuous M' :=
    ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M ep k))).mul cM).mul
      (su3Mat_continuous.comp (z4RebaseG_continuous M ep k))
  have hM'_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M' U) = M' U := by
    dsimp only [M']; rw [star_mul, star_mul, star_star, hM_st U, ← Matrix.mul_assoc]
  have hM'_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M' U).trace = 0 := by
    dsimp only [M']; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hM_tr U]
  have hM'_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M' (Function.update U (embedSite M rp.x, rp.μ) u) = M' U := by
    rw [← he_eq]; dsimp only [M']
    rw [z4RebaseG_indep_base hM hep hBox k heBox U u, hM_indep]
  have hbd := (torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rp.x) hrp_μν rp.negDir cM' hM'_st hM'_tr hM'_indep).2.2.1
  have hM'_sq (U : Configuration su3GaugeGroup (evenSide M)) :
      (M' U * M' U).trace.re / 3 = (M_obs U * M_obs U).trace.re / 3 := by
    dsimp only [M']
    have htr : (star (su3Mat (z4RebaseG M U ep k)) * M_obs U * su3Mat (z4RebaseG M U ep k) *
        (star (su3Mat (z4RebaseG M U ep k)) * M_obs U * su3Mat (z4RebaseG M U ep k))).trace =
        (M_obs U * M_obs U).trace := by
      calc _ = (star (su3Mat (z4RebaseG M U ep k)) * M_obs U * ((su3Mat (z4RebaseG M U ep k) *
            star (su3Mat (z4RebaseG M U ep k))) * M_obs U) * su3Mat (z4RebaseG M U ep k)).trace := by simp only [Matrix.mul_assoc]
        _ = (su3Mat (z4RebaseG M U ep k) * (star (su3Mat (z4RebaseG M U ep k)) * (M_obs U * M_obs U))).trace := by
            rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((su3Mat (z4RebaseG M U ep k) * star (su3Mat (z4RebaseG M U ep k))) * (M_obs U * M_obs U)).trace := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [su3Mat_mul_star, Matrix.one_mul]
    rw [htr]
  have hha_eq : (fun U => su3Ha (z4EPVal M U ep) (M_obs U)) =
      fun U => su3Ha (z4EPVal M U rp) (M' U) := funext fun U => su3Ha_z4Rebase_eq M U ep k (hM_st U)
  have hm2_le : torusExpect M β (fun U => ((M_obs U * M_obs U).trace.re / 3) ^ 2) ≤ (7 / 10 : ℝ) * mHi := by
    have cm : Continuous (fun U => (M_obs U * M_obs U).trace.re / 3) :=
      (Complex.continuous_re.comp ((cM.mul cM).matrix_trace)).div_const 3
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        ((M_obs U * M_obs U).trace.re / 3) ^ 2 ≤ (7 / 10 : ℝ) * ((M_obs U * M_obs U).trace.re / 3) := by
      have hnn : 0 ≤ (M_obs U * M_obs U).trace.re / 3 := by linarith [hermitian_sq_trace_re_nonneg (hM_st U)]
      nlinarith [hM_cap U]
    have h1 := torusExpect_mono M β
      (F := fun U => ((M_obs U * M_obs U).trace.re / 3) ^ 2)
      (G := fun U => (7 / 10 : ℝ) * ((M_obs U * M_obs U).trace.re / 3))
      (cm.pow 2) (continuous_const.mul cm) hpt
    rw [torusExpect_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hM_E (by norm_num))
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  rw [hha_eq]
  simp_rw [hM'_sq] at hbd
  calc torusExpect M β (fun U => su3Ha (z4EPVal M U rp) (M' U))
      ≤ (4 / 9 : ℝ) * torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) +
          Real.sqrt ((388 / 10000 : ℝ) * torusExpect M β (fun U => ((M_obs U * M_obs U).trace.re / 3) ^ 2) * (8 * β * torusP3 M β)) := hbd
    _ ≤ (4 / 9 : ℝ) * mHi + Real.sqrt ((388 / 10000 : ℝ) * ((7 / 10 : ℝ) * mHi) * (8 * β * torusP3 M β)) :=
        add_le_add (mul_le_mul_of_nonneg_left hM_E (by norm_num))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2_le (by norm_num)) (by positivity)))

/-- Computable Depth-(2,1) cleanliness certificate for `opp` (`isOrth = false`, `125/125` doubly clean)
    and `orth` (`isOrth = true`, `124/125` doubly clean + `1` singly-clean triple `(1, 1, 2)` with `ka=1, kb=3, krq=1, kr0=2, krB=0`)! -/
def z4D21CleanFor (α : Fin 6) (isOrth : Bool) : Bool :=
  let epA := z4P0
  let epB := z4StarPlaq z4P0 α
  let rpA := z4Rebase epA 2
  let rpB := z4Rebase epB 2
  let fins4 : List (Fin 4) := [0, 1, 2, 3]
  let fins5 : List (Fin 5) := [0, 1, 2, 3, 4]
  z4D2CleanFor α &&
  (fins5.all fun ia =>
    let qa := z4StarPlaq rpA ia.succ
    fins5.all fun ib =>
      let qb := z4StarPlaq rpB ib.succ
      fins4.any fun ka =>
        let rqa := z4Rebase qa ka
        let eqa := z4EPEdge rqa 0
        z4StarInBox rqa &&
        !(z4EPEdges epA ++ z4EPEdges epB ++ z4EPEdges qb).contains eqa &&
        (fins4.any fun kb0 =>
          !(z4StarEdges rqa ++ z4EPEdges qa ++ z4EPEdges epA ++ z4EPEdges epB).contains (z4EPEdge (z4Rebase qb kb0) 0)) &&
        (fins5.all fun id_ =>
          let qd := z4StarPlaq rqa id_.succ
          let dbl1 := fins4.any fun kd =>
            let rqd := z4Rebase qd kd
            let eqd := z4EPEdge rqd 0
            z4StarInBox rqd &&
            !(z4EPEdges rqa ++ z4EPEdges qa ++ z4EPEdges epA ++ z4EPEdges epB ++ z4EPEdges qb).contains eqd &&
            fins4.any fun kb =>
              !(z4StarEdges rqd ++ z4EPEdges qd ++ z4EPEdges rqa ++ z4EPEdges qa ++ z4EPEdges epA ++ z4EPEdges epB).contains
                (z4EPEdge (z4Rebase qb kb) 0)
          let dbl2 := fins4.any fun kb =>
            let rqb := z4Rebase qb kb
            let eqb := z4EPEdge rqb 0
            z4StarInBox rqb &&
            !(z4EPEdges rqa ++ z4EPEdges qa ++ z4EPEdges epA ++ z4EPEdges epB ++ z4EPEdges qd).contains eqb &&
            fins4.any fun kd =>
              !(z4StarEdges rqb ++ z4EPEdges qb ++ z4EPEdges rqa ++ z4EPEdges qa ++ z4EPEdges epA ++ z4EPEdges epB).contains
                (z4EPEdge (z4Rebase qd kd) 0)
          if isOrth && ia == 1 && ib == 1 && id_ == 2 then
            ka == 1 &&
            !(z4EPEdges qd ++ z4EPEdges rqa ++ z4EPEdges qa ++ z4EPEdges epA ++ z4EPEdges epB).contains (z4EPEdge (z4Rebase qb 3) 0) &&
            !(z4EPEdges qd).contains (z4EPEdge (z4Rebase rqa 1) 0) &&
            !(z4EPEdges qd ++ z4EPEdges qa).contains (z4EPEdge (z4Rebase rpA 2) 0) &&
            !(z4EPEdges qd ++ z4EPEdges qa ++ z4EPEdges epA ++ z4RebaseGEdges epB 2).contains (z4EPEdge (z4Rebase rpB 0) 0)
          else
            dbl1 || dbl2))

theorem z4D21Clean_opp_and_orth : z4D21CleanFor 1 false = true ∧ z4D21CleanFor 2 true = true := by decide

lemma z4_not_mem_cat {l1 l2 : List Z4Edge} {e : Z4Edge} (h : (l1 ++ l2).contains e = false) :
    l1.contains e = false ∧ l2.contains e = false := by
  rw [z4_contains_false_iff] at h; rw [z4_contains_false_iff, z4_contains_false_iff]
  exact ⟨fun hm => h (List.mem_append_left _ hm), fun hm => h (List.mem_append_right _ hm)⟩

private lemma su3_conj_trace_mul (U1 U2 : G3) (X Y : M3) :
    ((su3Mat U1 * X * star (su3Mat U1)) * (su3Mat U2 * Y * star (su3Mat U2))).trace =
    (X * (su3Mat (U1⁻¹ * U2) * Y * star (su3Mat (U1⁻¹ * U2)))).trace := by
  have hU : su3Mat (U1⁻¹ * U2) = star (su3Mat U1) * su3Mat U2 := by rw [su3Mat_mul, su3Mat_inv]
  have hUs : star (su3Mat (U1⁻¹ * U2)) = star (su3Mat U2) * su3Mat U1 := by rw [hU, star_mul, star_star]
  rw [hUs, hU]
  calc _ = (su3Mat U1 * (X * (star (su3Mat U1) * su3Mat U2 * Y * star (su3Mat U2)))).trace := by simp only [Matrix.mul_assoc]
    _ = (X * (star (su3Mat U1) * su3Mat U2 * Y * star (su3Mat U2)) * su3Mat U1).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma su3_conj_sq_trace_left (g : G3) (X : M3) :
    (star (su3Mat g) * X * su3Mat g * (star (su3Mat g) * X * su3Mat g)).trace = (X * X).trace := by
  calc _ = (star (su3Mat g) * X * ((su3Mat g * star (su3Mat g)) * X) * su3Mat g).trace := by simp only [Matrix.mul_assoc]
    _ = (su3Mat g * (star (su3Mat g) * (X * X))).trace := by
          rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = ((su3Mat g * star (su3Mat g)) * (X * X)).trace := by simp only [Matrix.mul_assoc]
    _ = (X * X).trace := by rw [su3Mat_mul_star, Matrix.one_mul]

private lemma su3_conj_sq_trace_right (g : G3) (X : M3) :
    (su3Mat g * X * star (su3Mat g) * (su3Mat g * X * star (su3Mat g))).trace = (X * X).trace := by
  calc _ = (su3Mat g * X * ((star (su3Mat g) * su3Mat g) * X) * star (su3Mat g)).trace := by simp only [Matrix.mul_assoc]
    _ = (star (su3Mat g) * (su3Mat g * (X * X))).trace := by
          rw [su3Mat_star_mul, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = ((star (su3Mat g) * su3Mat g) * (X * X)).trace := by simp only [Matrix.mul_assoc]
    _ = (X * X).trace := by rw [su3Mat_star_mul, Matrix.one_mul]

private lemma continuous_su3MatrixSymE_z4 (M : ℕ+) (ep : Z4EdgePlaq)
    {F : Configuration su3GaugeGroup (evenSide M) → M3} (cF : Continuous F) :
    Continuous (fun U => su3MatrixSymE (z4EPVal M U ep) (F U)) := by
  unfold su3MatrixSymE su3Em
  have cU := su3Mat_continuous.comp (z4EPVal_continuous M ep)
  exact (((cU.mul cF).add (cF.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
    ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cF).matrix_trace)).div_const 3)).smul continuous_const)

private lemma continuous_su3MatrixSymEAdj_z4 (M : ℕ+) (ep : Z4EdgePlaq)
    {F : Configuration su3GaugeGroup (evenSide M) → M3} (cF : Continuous F) :
    Continuous (fun U => su3MatrixSymEAdj (z4EPVal M U ep) (F U)) := by
  unfold su3MatrixSymEAdj su3Em
  have cU := su3Mat_continuous.comp (z4EPVal_continuous M ep)
  exact (((cF.mul cU).add ((continuous_star.comp cU).mul cF)).const_smul (1 / 2 : ℂ)).sub
    ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cF).matrix_trace)).div_const 3)).smul continuous_const)

private lemma z4_d21_sgl_cascade (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat) (hb : bcent ≤ 120)
    (α : Fin 6)
    (hABox : z4EPInBox z4P0 = true) (hBBox : z4EPInBox (z4StarPlaq z4P0 α) = true)
    (hStarA : z4StarInBox (z4Rebase z4P0 2) = true)
    (hStarB : z4StarInBox (z4Rebase (z4StarPlaq z4P0 α) 2) = true)
    (ia ib : Fin 5) (ka : Fin 4)
    (hStarQA : z4StarInBox (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ka) = true)
    (id_ : Fin 5)
    (hclKb3 : (z4EPEdges (z4StarPlaq (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ka) id_.succ) ++
        z4EPEdges (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ka) ++
        z4EPEdges (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ++ z4EPEdges z4P0 ++ z4EPEdges (z4StarPlaq z4P0 α)).contains
      (z4EPEdge (z4Rebase (z4StarPlaq (z4Rebase (z4StarPlaq z4P0 α) 2) ib.succ) 3) 0) = false)
    (hclKrq : (z4EPEdges (z4StarPlaq (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ka) id_.succ)).contains
      (z4EPEdge (z4Rebase (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ka) 1) 0) = false)
    (hclKr0 : (z4EPEdges (z4StarPlaq (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ka) id_.succ) ++
        z4EPEdges (z4StarPlaq (z4Rebase z4P0 2) ia.succ)).contains
      (z4EPEdge (z4Rebase (z4Rebase z4P0 2) 2) 0) = false)
    (hclKrB : (z4EPEdges (z4StarPlaq (z4Rebase (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ka) id_.succ) ++
        z4EPEdges (z4StarPlaq (z4Rebase z4P0 2) ia.succ) ++ z4EPEdges z4P0 ++
        z4RebaseGEdges (z4StarPlaq z4P0 α) 2).contains
      (z4EPEdge (z4Rebase (z4Rebase (z4StarPlaq z4P0 α) 2) 0) 0) = false) :
    let β : ℝ := (bcent : ℝ) / 100
    let epA := z4P0
    let epB := z4StarPlaq z4P0 α
    let rpA := z4Rebase epA 2
    let rpB := z4Rebase epB 2
    let qa := z4StarPlaq rpA ia.succ
    let qb := z4StarPlaq rpB ib.succ
    let rqa := z4Rebase qa ka
    let qd := z4StarPlaq rqa id_.succ
    let gA := fun U => z4RebaseG M U epA 2
    let gB := fun U => z4RebaseG M U epB 2
    let gqa := fun U => z4RebaseG M U qa ka
    let T3adj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
      su3MatrixSymE (z4EPVal M U rpB)
        (star (su3Mat ((gA U)⁻¹ * gB U)) *
          su3MatrixSymEAdj (z4EPVal M U rpA)
            (su3Mat (gqa U) * su3MatrixSymEAdj (z4EPVal M U rqa) X * star (su3Mat (gqa U))) *
          su3Mat ((gA U)⁻¹ * gB U))
    |torusExpect M β (fun U => (su3K (z4EPVal M U qb) * T3adj U (su3K (z4EPVal M U qd))).trace.re / 3)| ≤
      Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) := by
  intro β epA epB rpA rpB qa qb rqa qd gA gB gqa T3adj
  have hβ : 0 ≤ β := by positivity
  have hβ_le : β ≤ 6 / 5 := by
    have : (bcent : ℝ) ≤ 120 := by exact_mod_cast hb
    dsimp only [β]; linarith
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  have hP3_cap : torusP3 M β ≤ 223 / 1000 := wilsonTorus_p3_le_223_1000 M hM bcent hb
  have hbp8_le : 8 * β * torusP3 M β ≤ 8 * (6 / 5 : ℝ) * (223 / 1000 : ℝ) := by nlinarith
  have hA : epA.μ ≠ epA.ν := by decide
  have hB : epB.μ ≠ epB.ν := z4StarPlaq_mu_ne_nu hA α
  have hrA : rpA.μ ≠ rpA.ν := z4Rebase_mu_ne_nu hA 2
  have hrB : rpB.μ ≠ rpB.ν := z4Rebase_mu_ne_nu hB 2
  have hqa_μν : qa.μ ≠ qa.ν := z4StarPlaq_mu_ne_nu hrA ia.succ
  have hqb_μν : qb.μ ≠ qb.ν := z4StarPlaq_mu_ne_nu hrB ib.succ
  have hrqa_μν : rqa.μ ≠ rqa.ν := z4Rebase_mu_ne_nu hqa_μν ka
  have hqaBox : z4EPInBox qa = true := z4StarInBox_imp_EPInBox hStarA ia.succ
  have hqbBox : z4EPInBox qb = true := z4StarInBox_imp_EPInBox hStarB ib.succ
  have hrqaBox : z4EPInBox rqa = true := z4StarInBox_imp_self hStarQA
  have hqdBox : z4EPInBox qd = true := z4StarInBox_imp_EPInBox hStarQA id_.succ
  have hrpABox : z4EPInBox rpA = true := z4StarInBox_imp_self hStarA
  have hrpBBox : z4EPInBox rpB = true := z4StarInBox_imp_self hStarB
  have heBBox : z4InBox (z4EPEdge rpB 0).s = true := z4EPInBox_base hrpBBox
  have cgA : Continuous gA := z4RebaseG_continuous M epA 2
  have cgB : Continuous gB := z4RebaseG_continuous M epB 2
  have cgqa : Continuous gqa := z4RebaseG_continuous M qa ka
  have hrz0 : z4Rebase rpB 0 = rpB := by unfold z4Rebase; cases rpB.negDir <;> rfl
  have hS1 := z4_not_mem_cat hclKb3; have hS2 := z4_not_mem_cat hS1.1
  have hS3 := z4_not_mem_cat hS2.1; have hS4 := z4_not_mem_cat hS3.1
  set rqb3 := z4Rebase qb 3
  have hrqb3_μν : rqb3.μ ≠ rqb3.ν := z4Rebase_mu_ne_nu hqb_μν 3
  have hekb3Box : z4InBox (z4EPEdge rqb3 0).s = true := z4EPInBox_rebase_base hqbBox 3
  have hekb3_eq : embedEdge M (z4EPEdge rqb3 0) = (embedSite M rqb3.x, rqb3.μ) := by
    unfold embedEdge z4EPEdge; cases rqb3.negDir <;> rfl
  let A1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U qd))
  let B1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3Mat (gqa U) * A1 U * star (su3Mat (gqa U))
  let A2 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    su3MatrixSymEAdj (z4EPVal M U rpA) (B1 U)
  let B2 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat ((gA U)⁻¹ * gB U)) * A2 U * su3Mat ((gA U)⁻¹ * gB U)
  let M3s (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
    star (su3Mat (z4RebaseG M U qb 3)) * T3adj U (su3K (z4EPVal M U qd)) * su3Mat (z4RebaseG M U qb 3)
  have hB1_sq (U : Configuration su3GaugeGroup (evenSide M)) : (B1 U * B1 U).trace.re / 3 = (A1 U * A1 U).trace.re / 3 := by
    dsimp only [B1]; rw [su3_conj_sq_trace_right]
  have hB1_st (U : Configuration su3GaugeGroup (evenSide M)) : star (B1 U) = B1 U := by
    dsimp only [B1]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ (su3K_star _), ← Matrix.mul_assoc]
  have hB1_tr (U : Configuration su3GaugeGroup (evenSide M)) : (B1 U).trace = 0 := by
    dsimp only [B1]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ (su3K_star _)]
  have hB2_sq (U : Configuration su3GaugeGroup (evenSide M)) : (B2 U * B2 U).trace.re / 3 = (A2 U * A2 U).trace.re / 3 := by
    dsimp only [B2]; rw [su3_conj_sq_trace_left]
  have hB2_st (U : Configuration su3GaugeGroup (evenSide M)) : star (B2 U) = B2 U := by
    dsimp only [B2]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ (hB1_st U), ← Matrix.mul_assoc]
  have hB2_tr (U : Configuration su3GaugeGroup (evenSide M)) : (B2 U).trace = 0 := by
    dsimp only [B2]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3MatrixSymEAdj_trace _ (hB1_st U)]
  have hT3a_st (U : Configuration su3GaugeGroup (evenSide M)) :
      star (T3adj U (su3K (z4EPVal M U qd))) = T3adj U (su3K (z4EPVal M U qd)) ∧
      (T3adj U (su3K (z4EPVal M U qd))).trace = 0 :=
    ⟨su3MatrixSymE_star _ (hB2_st U), su3MatrixSymE_trace _ (hB2_st U)⟩
  have cB1 : Continuous B1 :=
    ((su3Mat_continuous.comp cgqa).mul (continuous_su3MatrixSymEAdj_z4 M rqa (su3K_continuous.comp (z4EPVal_continuous M qd)))).mul
      (continuous_star.comp (su3Mat_continuous.comp cgqa))
  have cB2 : Continuous B2 :=
    ((continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))).mul
      (continuous_su3MatrixSymEAdj_z4 M rpA cB1)).mul
      (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))
  have cM3s : Continuous M3s :=
    ((continuous_star.comp (su3Mat_continuous.comp (z4RebaseG_continuous M qb 3))).mul
      (continuous_su3MatrixSymE_z4 M rpB cB2)).mul
      (su3Mat_continuous.comp (z4RebaseG_continuous M qb 3))
  have hM3s_st (U : Configuration su3GaugeGroup (evenSide M)) : star (M3s U) = M3s U := by
    dsimp only [M3s]; rw [star_mul, star_mul, star_star, (hT3a_st U).1, ← Matrix.mul_assoc]
  have hM3s_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M3s (Function.update U (embedSite M rqb3.x, rqb3.μ) u) = M3s U := by
    rw [← hekb3_eq]; dsimp only [M3s, T3adj, gA, gB, gqa]
    have h1 := z4RebaseG_indep_base hM hqb_μν hqbBox 3 hekb3Box U u
    have h2 := z4EPVal_indep hM hrpBBox hekb3Box (by
      rw [z4_contains_false_iff]; exact fun hm => (z4_contains_false_iff.mp hS1.2) ((z4Rebase_edges_mem epB 2 _).mp hm)) U u
    have h3 := z4RebaseG_indep_of_ep_clean hM hA hABox 2 hekb3Box hS2.2 U u
    have h4 := z4RebaseG_indep_of_ep_clean hM hB hBBox 2 hekb3Box hS1.2 U u
    have h5 := z4EPVal_indep hM hrpABox hekb3Box (by
      rw [z4_contains_false_iff]; exact fun hm => (z4_contains_false_iff.mp hS2.2) ((z4Rebase_edges_mem epA 2 _).mp hm)) U u
    have h6 := z4RebaseG_indep_of_ep_clean hM hqa_μν hqaBox ka hekb3Box hS3.2 U u
    have h7 := z4EPVal_indep hM hrqaBox hekb3Box hS4.2 U u
    have h8 := z4EPVal_indep hM hqdBox hekb3Box hS4.1 U u
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have hsd3 := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rqb3.x) hrqb3_μν rqb3.negDir cM3s hM3s_st hM3s_indep).2
  -- Step 1 (`rqa` at `krq = 1`): `0.7 → 0.513`
  have hA1_cap (U : Configuration su3GaugeGroup (evenSide M)) : (A1 U * A1 U).trace.re / 3 ≤ 7 / 10 := by
    have hbd := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rqa) (su3K_star (z4EPVal M U qd))
    dsimp only [A1]; rw [hbd.2.1]; exact hbd.2.2.trans (su3_k0_le_seven_tenths _)
  have hE_A1 : torusExpect M β (fun U => (A1 U * A1 U).trace.re / 3) ≤ 513 / 1000 := by
    have hrew1 : (fun U => (A1 U * A1 U).trace.re / 3) = fun U => su3Ha (z4EPVal M U rqa) (su3K (z4EPVal M U qd)) :=
      funext fun U => (su3MatrixSymE_sq_trace_and_le (z4EPVal M U rqa) (su3K_star _)).2.1
    have hekrqBox : z4InBox (z4EPEdge (z4Rebase rqa 1) 0).s = true := z4EPInBox_rebase_base hrqaBox 1
    have hE_qd : torusExpect M β (fun U => (su3K (z4EPVal M U qd) * su3K (z4EPVal M U qd)).trace.re / 3) ≤ 7 / 10 := by
      have hm := torusExpect_mono M β
        (F := fun U => (su3K (z4EPVal M U qd) * su3K (z4EPVal M U qd)).trace.re / 3) (G := fun _ => (7 / 10 : ℝ))
        ((Complex.continuous_re.comp (((su3K_continuous.comp (z4EPVal_continuous M qd)).mul
          (su3K_continuous.comp (z4EPVal_continuous M qd))).matrix_trace)).div_const 3)
        continuous_const (fun U => su3_k0_le_seven_tenths (z4EPVal M U qd))
      rwa [torusExpect_const M β (7 / 10 : ℝ)] at hm
    rw [hrew1]
    have hst := z4_wha2_step_le M hM hβ rqa hrqa_μν hrqaBox 1
      (M_obs := fun U => su3K (z4EPVal M U qd))
      (su3K_continuous.comp (z4EPVal_continuous M qd)) (fun _ => su3K_star _) (fun _ => su3K_trace _)
      (fun U u => by rw [z4EPVal_indep hM hqdBox hekrqBox hclKrq U u])
      (fun U => su3_k0_le_seven_tenths _) hE_qd
    have hsq : Real.sqrt ((388 / 10000 : ℝ) * ((7 / 10 : ℝ) * (7 / 10)) * (8 * (6 / 5 : ℝ) * (223 / 1000 : ℝ))) ≤
        513 / 1000 - (4 / 9 : ℝ) * (7 / 10) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hmon := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbp8_le (by norm_num : (0 : ℝ) ≤ (388 / 10000) * ((7 / 10) * (7 / 10))))
    linarith
  -- Step 2 (`rpA` at `kr0 = 2`): `0.513 → 0.401`
  have hA2_cap (U : Configuration su3GaugeGroup (evenSide M)) : (A2 U * A2 U).trace.re / 3 ≤ 7 / 10 := by
    have hbd := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpA) (hB1_st U)
    dsimp only [A2]; rw [hbd.2.1]; exact hbd.2.2.trans (by rw [hB1_sq]; exact hA1_cap U)
  have hE_A2 : torusExpect M β (fun U => (A2 U * A2 U).trace.re / 3) ≤ 401 / 1000 := by
    have hrew2 : (fun U => (A2 U * A2 U).trace.re / 3) = fun U => su3Ha (z4EPVal M U rpA) (B1 U) :=
      funext fun U => (su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpA) (hB1_st U)).2.1
    have hekr0Box : z4InBox (z4EPEdge (z4Rebase rpA 2) 0).s = true := z4EPInBox_rebase_base hrpABox 2
    have hkr0 := z4_not_mem_cat hclKr0
    rw [hrew2]
    have hst := z4_wha2_step_le M hM hβ rpA hrA hrpABox 2 cB1 hB1_st hB1_tr
      (fun U u => by
        dsimp only [B1, A1, gqa]
        have hgqa' := z4RebaseG_indep_of_ep_clean hM hqa_μν hqaBox ka hekr0Box hkr0.2 U u
        have hrqa' := z4EPVal_indep hM hrqaBox hekr0Box (by
          rw [z4_contains_false_iff]; exact fun hm => (z4_contains_false_iff.mp hkr0.2) ((z4Rebase_edges_mem qa ka _).mp hm)) U u
        have hqd' := z4EPVal_indep hM hqdBox hekr0Box hkr0.1 U u
        rw [hgqa', hrqa', hqd'])
      (fun U => by rw [hB1_sq]; exact hA1_cap U)
      (by simpa only [hB1_sq] using hE_A1)
    have hsq : Real.sqrt ((388 / 10000 : ℝ) * ((7 / 10 : ℝ) * (513 / 1000)) * (8 * (6 / 5 : ℝ) * (223 / 1000 : ℝ))) ≤
        401 / 1000 - (4 / 9 : ℝ) * (513 / 1000) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hmon := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbp8_le (by norm_num : (0 : ℝ) ≤ (388 / 10000) * ((7 / 10) * (513 / 1000))))
    linarith
  -- Step 3 (`rpB` at `krB = 0`): `0.401 → 0.343`
  have hE_M3s : torusExpect M β (fun U => (M3s U * M3s U).trace.re / 3) ≤ 343 / 1000 := by
    have hrew3 : (fun U => (M3s U * M3s U).trace.re / 3) = fun U => su3Ha (z4EPVal M U rpB) (B2 U) := funext fun U => by
      dsimp only [M3s, T3adj]; rw [su3_conj_sq_trace_left]
      exact (su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpB) (hB2_st U)).1
    have hclKrB' : (z4EPEdges qd ++ z4EPEdges qa ++ z4EPEdges epA ++ z4RebaseGEdges epB 2).contains (z4EPEdge rpB 0) = false := by
      have hrz0' : z4Rebase (z4Rebase (z4StarPlaq z4P0 α) 2) 0 = z4Rebase (z4StarPlaq z4P0 α) 2 := hrz0
      dsimp only [qd, qa, rqa, epA, epB, rpA, rpB]; simpa only [hrz0'] using hclKrB
    have hkrB1 := z4_not_mem_cat hclKrB'; have hkrB2 := z4_not_mem_cat hkrB1.1; have hkrB3 := z4_not_mem_cat hkrB2.1
    rw [hrew3]
    have hst := z4_wha2_step_le M hM hβ rpB hrB hrpBBox 0 cB2 hB2_st hB2_tr
      (fun U u => by
        dsimp only [B2, A2, B1, A1, gA, gB, gqa]
        rw [hrz0]
        have hgA' := z4RebaseG_indep_of_ep_clean hM hA hABox 2 heBBox hkrB2.2 U u
        have hgB' := z4RebaseG_indep_of_g_clean hM hBBox 2 heBBox hkrB1.2 U u
        have hrpA' := z4EPVal_indep hM hrpABox heBBox (by
          rw [z4_contains_false_iff]; exact fun hm => (z4_contains_false_iff.mp hkrB2.2) ((z4Rebase_edges_mem epA 2 _).mp hm)) U u
        have hgqa' := z4RebaseG_indep_of_ep_clean hM hqa_μν hqaBox ka heBBox hkrB3.2 U u
        have hrqa' := z4EPVal_indep hM hrqaBox heBBox (by
          rw [z4_contains_false_iff]; exact fun hm => (z4_contains_false_iff.mp hkrB3.2) ((z4Rebase_edges_mem qa ka _).mp hm)) U u
        have hqd' := z4EPVal_indep hM hqdBox heBBox hkrB3.1 U u
        rw [hgA', hgB', hrpA', hgqa', hrqa', hqd'])
      (fun U => by rw [hB2_sq]; exact hA2_cap U)
      (by simpa only [hB2_sq] using hE_A2)
    have hsq : Real.sqrt ((388 / 10000 : ℝ) * ((7 / 10 : ℝ) * (401 / 1000)) * (8 * (6 / 5 : ℝ) * (223 / 1000 : ℝ))) ≤
        343 / 1000 - (4 / 9 : ℝ) * (401 / 1000) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hmon := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbp8_le (by norm_num : (0 : ℝ) ≤ (388 / 10000) * ((7 / 10) * (401 / 1000))))
    linarith
  have hrew_sgl : (fun U => (su3K (z4EPVal M U qb) * T3adj U (su3K (z4EPVal M U qd))).trace.re / 3) =
      fun U => (if z4RebaseIsInv qb 3 then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rqb3) (M3s U) := funext fun U =>
    z4_su3K_rebase_trace M U qb 3 (hT3a_st U).1 (hT3a_st U).2
  rw [hrew_sgl, torusExpect_const_mul, abs_mul]
  have hsign : |(if z4RebaseIsInv qb 3 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  rw [hsign, one_mul]
  have hsq : (torusExpect M β (fun U => su3Km (z4EPVal M U rqb3) (M3s U))) ^ 2 ≤
      (3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β := by
    calc _ ≤ (3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (M3s U * M3s U).trace.re / 3) := hsd3
      _ ≤ (3 / 4 : ℝ) * β * torusP3 M β * (343 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hE_M3s (by positivity)
      _ = _ := by ring
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at h1

private lemma z4_d21_ext_ext_pair (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat) (hb : bcent ≤ 120)
    (α : Fin 6) (isOrth : Bool) (hC21 : z4D21CleanFor α isOrth = true) (ia ib : Fin 5) :
    let β : ℝ := (bcent : ℝ) / 100
    let epA := z4P0
    let epB := z4StarPlaq z4P0 α
    let rpA := z4Rebase epA 2
    let rpB := z4Rebase epB 2
    let gA := fun U => z4RebaseG M U epA 2
    let gB := fun U => z4RebaseG M U epB 2
    |torusExpect M β (fun U =>
      ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
      (Real.sqrt 403 / 240 : ℝ) * β ^ 2 * torusP3 M β +
      (∑ id_ : Fin 5,
        if isOrth && ia == 1 && ib == 1 && id_ == 2 then
          (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β)
        else
          (3 / 32 : ℝ) * β ^ 2 * torusP3 M β) := by
  intro β epA epB rpA rpB gA gB
  have hβ : 0 ≤ β := by positivity
  have hA : epA.μ ≠ epA.ν := by decide
  have hB : epB.μ ≠ epB.ν := z4StarPlaq_mu_ne_nu hA α
  have hrA : rpA.μ ≠ rpA.ν := z4Rebase_mu_ne_nu hA 2
  have hrB : rpB.μ ≠ rpB.ν := z4Rebase_mu_ne_nu hB 2
  unfold z4D21CleanFor at hC21
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hC21
  obtain ⟨hC, hEE21⟩ := hC21
  unfold z4D2CleanFor at hC
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true] at hC
  rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨hABox, hBBox⟩, hStarA⟩, hStarB⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have cgA : Continuous gA := z4RebaseG_continuous M epA 2
  have cgB : Continuous gB := z4RebaseG_continuous M epB 2
  have hgA_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epA).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      gA (Function.update U (embedEdge M e) u) = gA U :=
    z4RebaseG_indep_of_ep_clean hM hA hABox 2 heBox hnot U u
  have hgB_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epB).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      gB (Function.update U (embedEdge M e) u) = gB U :=
    z4RebaseG_indep_of_ep_clean hM hB hBBox 2 heBox hnot U u
  have hrpA_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epA).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      z4EPVal M (Function.update U (embedEdge M e) u) rpA = z4EPVal M U rpA :=
    z4EPVal_indep hM (z4StarInBox_imp_self hStarA) heBox (by
      rw [z4_contains_false_iff] at hnot ⊢; exact fun hm => hnot ((z4Rebase_edges_mem epA 2 e).mp hm)) U u
  have hrpB_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epB).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      z4EPVal M (Function.update U (embedEdge M e) u) rpB = z4EPVal M U rpB :=
    z4EPVal_indep hM (z4StarInBox_imp_self hStarB) heBox (by
      rw [z4_contains_false_iff] at hnot ⊢; exact fun hm => hnot ((z4Rebase_edges_mem epB 2 e).mp hm)) U u
  obtain ⟨ka, _, ⟨⟨hStarQA, hclKa⟩, ⟨kb0, _, hclKb0⟩⟩, hIds⟩ :=
    hEE21 ia (by fin_cases ia <;> simp) ib (by fin_cases ib <;> simp)
  simp only [Bool.not_eq_true'] at hclKa hclKb0
  set qa := z4StarPlaq rpA ia.succ
  set qb := z4StarPlaq rpB ib.succ
  set rqa := z4Rebase qa ka
  have hqa_μν : qa.μ ≠ qa.ν := z4StarPlaq_mu_ne_nu hrA ia.succ
  have hqb_μν : qb.μ ≠ qb.ν := z4StarPlaq_mu_ne_nu hrB ib.succ
  have hrqa_μν : rqa.μ ≠ rqa.ν := z4Rebase_mu_ne_nu hqa_μν ka
  have hqaBox : z4EPInBox qa = true := z4StarInBox_imp_EPInBox hStarA ia.succ
  have hqbBox : z4EPInBox qb = true := z4StarInBox_imp_EPInBox hStarB ib.succ
  have hrqaBox : z4EPInBox rqa = true := z4StarInBox_imp_self hStarQA
  have hekaBox : z4InBox (z4EPEdge rqa 0).s = true := z4EPInBox_base hrqaBox
  have heka_eq : embedEdge M (z4EPEdge rqa 0) = (embedSite M rqa.x, rqa.μ) := by
    unfold embedEdge z4EPEdge; cases rqa.negDir <;> rfl
  have hKa1 := z4_not_mem_cat hclKa; have hKa2 := z4_not_mem_cat hKa1.1
  set gqa := fun U => z4RebaseG M U qa ka
  have cgqa : Continuous gqa := z4RebaseG_continuous M qa ka
  let T2 (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) : M3 :=
    star (su3Mat (gqa U)) *
      su3MatrixSymE (z4EPVal M U rpA)
        (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))) *
      su3Mat (gqa U)
  let T2adj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
    su3MatrixSymE (z4EPVal M U rpB)
      (star (su3Mat ((gA U)⁻¹ * gB U)) *
        su3MatrixSymEAdj (z4EPVal M U rpA) (su3Mat (gqa U) * X * star (su3Mat (gqa U))) *
        su3Mat ((gA U)⁻¹ * gB U))
  have hT2_adj (U : Configuration su3GaugeGroup (evenSide M)) (X Y : M3) (hXs : star X = X) (hXt : X.trace = 0)
      (hYs : star Y = Y) (hYt : Y.trace = 0) :
      (X * T2 U Y).trace = (T2adj U X * Y).trace := by
    dsimp only [T2, T2adj]
    set Z := su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))
    set Xg := su3Mat (gqa U) * X * star (su3Mat (gqa U))
    have hZt : Z.trace = 0 := by
      dsimp only [Z]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ hYs]
    have hXgs : star Xg = Xg := by dsimp only [Xg]; rw [star_mul, star_mul, star_star, hXs, Matrix.mul_assoc]
    have hXgt : Xg.trace = 0 := by dsimp only [Xg]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, hXt]
    have hWt : (star (su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpA) Xg *
        su3Mat ((gA U)⁻¹ * gB U)).trace = 0 := by
      rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3MatrixSymEAdj_trace _ hXgs]
    calc (X * (star (su3Mat (gqa U)) * su3MatrixSymE (z4EPVal M U rpA) Z * su3Mat (gqa U))).trace
        = (Xg * su3MatrixSymE (z4EPVal M U rpA) Z).trace := by
            dsimp only [Xg]
            calc _ = (X * star (su3Mat (gqa U)) * su3MatrixSymE (z4EPVal M U rpA) Z * su3Mat (gqa U)).trace := by
                  simp only [Matrix.mul_assoc]
              _ = (su3Mat (gqa U) * (X * star (su3Mat (gqa U)) * su3MatrixSymE (z4EPVal M U rpA) Z)).trace :=
                  Matrix.trace_mul_comm _ _
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = (su3MatrixSymE (z4EPVal M U rpA) Z * Xg).trace := Matrix.trace_mul_comm _ _
      _ = (Z * su3MatrixSymEAdj (z4EPVal M U rpA) Xg).trace := su3MatrixSymE_adjoint _ hZt hXgt
      _ = (su3MatrixSymEAdj (z4EPVal M U rpA) Xg * Z).trace := Matrix.trace_mul_comm _ _
      _ = ((star (su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpA) Xg *
            su3Mat ((gA U)⁻¹ * gB U)) * su3MatrixSymEAdj (z4EPVal M U rpB) Y).trace := by
            dsimp only [Z]
            calc _ = (su3MatrixSymEAdj (z4EPVal M U rpA) Xg * su3Mat ((gA U)⁻¹ * gB U) *
                  su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))).trace := by simp only [Matrix.mul_assoc]
              _ = (star (su3Mat ((gA U)⁻¹ * gB U)) * (su3MatrixSymEAdj (z4EPVal M U rpA) Xg *
                  su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y)).trace := Matrix.trace_mul_comm _ _
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := (su3MatrixSymE_adjoint _ hWt hYt).symm
  have hT2_st (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) (hYs : star Y = Y) :
      star (T2 U Y) = T2 U Y ∧ (T2 U Y).trace = 0 := by
    have hZs : star (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))) =
        su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U)) := by
      rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hYs, Matrix.mul_assoc]
    refine ⟨by dsimp only [T2]; rw [star_mul, star_mul, star_star, su3MatrixSymE_star _ hZs, ← Matrix.mul_assoc],
      by dsimp only [T2]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3MatrixSymE_trace _ hZs]⟩
  have hT2a_st (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) (hXs : star X = X) :
      star (T2adj U X) = T2adj U X ∧ (T2adj U X).trace = 0 ∧
      (T2adj U X * T2adj U X).trace.re / 3 ≤ (X * X).trace.re / 3 := by
    have hXgs : star (su3Mat (gqa U) * X * star (su3Mat (gqa U))) = su3Mat (gqa U) * X * star (su3Mat (gqa U)) := by
      rw [star_mul, star_mul, star_star, hXs, ← Matrix.mul_assoc]
    have hWs : star (star (su3Mat ((gA U)⁻¹ * gB U)) *
        su3MatrixSymEAdj (z4EPVal M U rpA) (su3Mat (gqa U) * X * star (su3Mat (gqa U))) *
        su3Mat ((gA U)⁻¹ * gB U)) =
        star (su3Mat ((gA U)⁻¹ * gB U)) *
        su3MatrixSymEAdj (z4EPVal M U rpA) (su3Mat (gqa U) * X * star (su3Mat (gqa U))) *
        su3Mat ((gA U)⁻¹ * gB U) := by
      rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hXgs, ← Matrix.mul_assoc]
    refine ⟨su3MatrixSymE_star _ hWs, su3MatrixSymE_trace _ hWs, ?_⟩
    have hb1 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpB) hWs
    have hb2 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpA) hXgs
    dsimp only [T2adj]; rw [hb1.1]
    calc su3Ha (z4EPVal M U rpB) _ ≤ _ := hb1.2.2
      _ = (su3MatrixSymEAdj (z4EPVal M U rpA) (su3Mat (gqa U) * X * star (su3Mat (gqa U))) *
          su3MatrixSymEAdj (z4EPVal M U rpA) (su3Mat (gqa U) * X * star (su3Mat (gqa U)))).trace.re / 3 := by rw [su3_conj_sq_trace_left]
      _ = su3Ha (z4EPVal M U rpA) _ := hb2.2.1
      _ ≤ _ := hb2.2.2
      _ = _ := by rw [su3_conj_sq_trace_right]
  have cT2 {F : Configuration su3GaugeGroup (evenSide M) → M3} (cF : Continuous F) :
      Continuous (fun U => T2 U (F U)) :=
    ((continuous_star.comp (su3Mat_continuous.comp cgqa)).mul
      (continuous_su3MatrixSymE_z4 M rpA (((su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB)).mul
        (continuous_su3MatrixSymEAdj_z4 M rpB cF)).mul
        (continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB)))))).mul
      (su3Mat_continuous.comp cgqa)
  have cT2a {F : Configuration su3GaugeGroup (evenSide M) → M3} (cF : Continuous F) :
      Continuous (fun U => T2adj U (F U)) :=
    continuous_su3MatrixSymE_z4 M rpB (((continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))).mul
      (continuous_su3MatrixSymEAdj_z4 M rpA (((su3Mat_continuous.comp cgqa).mul cF).mul
        (continuous_star.comp (su3Mat_continuous.comp cgqa))))).mul
      (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB)))
  let Mqa (U : Configuration su3GaugeGroup (evenSide M)) : M3 := T2 U (su3K (z4EPVal M U qb))
  have cMqa : Continuous Mqa := cT2 (su3K_continuous.comp (z4EPVal_continuous M qb))
  have hMqa_st (U : Configuration su3GaugeGroup (evenSide M)) : star (Mqa U) = Mqa U := (hT2_st U _ (su3K_star _)).1
  have hMqa_tr (U : Configuration su3GaugeGroup (evenSide M)) : (Mqa U).trace = 0 := (hT2_st U _ (su3K_star _)).2
  have hMqa_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      Mqa (Function.update U (embedSite M rqa.x, rqa.μ) u) = Mqa U := by
    rw [← heka_eq]; dsimp only [Mqa, T2, gqa]
    rw [z4RebaseG_indep_base hM hqa_μν hqaBox ka hekaBox U u,
      hrpA_indep _ hekaBox hKa2.1, hgA_indep _ hekaBox hKa2.1, hgB_indep _ hekaBox hKa2.2,
      hrpB_indep _ hekaBox hKa2.2, z4EPVal_indep hM hqbBox hekaBox hKa1.2 U u]
  have hsd_rqa := (torusExpect_edge_kM_sd_and_bound M hβ (embedSite M rqa.x) hrqa_μν rqa.negDir cMqa hMqa_st hMqa_indep).1
  have hrew_qa : (fun U =>
      ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U qa)) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U qb)) * star (su3Mat (gB U)))).trace.re / 3) =
      fun U => (if z4RebaseIsInv qa ka then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rqa) (Mqa U) := funext fun U => by
    rw [su3_conj_trace_mul]
    set Z := su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U qb)) * star (su3Mat ((gA U)⁻¹ * gB U))
    have hZs : star Z = Z := by dsimp only [Z]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ (su3K_star _), Matrix.mul_assoc]
    have hZt : Z.trace = 0 := by dsimp only [Z]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ (su3K_star _)]
    have h1 : (su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U qa)) * Z).trace =
        (su3K (z4EPVal M U qa) * su3MatrixSymE (z4EPVal M U rpA) Z).trace := by
      rw [Matrix.trace_mul_comm, ← su3MatrixSymE_adjoint _ hZt (su3K_trace _), Matrix.trace_mul_comm]
    rw [h1]
    exact z4_su3K_rebase_trace M U qa ka (su3MatrixSymE_star _ hZs) (su3MatrixSymE_trace _ hZs)
  have hexpand_rqa : torusExpect M β (fun U =>
      (su3MatrixSymE (z4EPVal M U rqa) (Mqa U) * edgeStarKtot U (embedSite M rqa.x) rqa.μ rqa.ν rqa.negDir).trace.re / 3) =
      torusExpect M β (fun U => (su3DerivK (z4EPVal M U rqa) (Complex.I • su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3) +
      ∑ id_ : Fin 5, torusExpect M β (fun U =>
        (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U (z4StarPlaq rqa id_.succ))) * Mqa U).trace.re / 3) := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (su3MatrixSymE (z4EPVal M U rqa) (Mqa U) * edgeStarKtot U (embedSite M rqa.x) rqa.μ rqa.ν rqa.negDir).trace.re / 3 =
        (su3DerivK (z4EPVal M U rqa) (Complex.I • su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3 +
        ∑ id_ : Fin 5, (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U (z4StarPlaq rqa id_.succ))) * Mqa U).trace.re / 3 := by
      set m : M3 := Mqa U
      have hm_tr : m.trace = 0 := hMqa_tr U
      clear_value m
      rw [edgeStarKtot_eq_z4StarPlaq rqa hrqa_μν U, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
        Finset.sum_div, Fin.sum_univ_succ, z4StarPlaq_zero]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [su3MatrixSymE_adjoint _ hm_tr (su3K_trace _), (su3MatrixSymE_su3K_eq _).2, Matrix.trace_mul_comm]
      · refine Finset.sum_congr rfl fun id_ _ => ?_
        rw [su3MatrixSymE_adjoint _ hm_tr (su3K_trace _), Matrix.trace_mul_comm]
    rw [funext hpt]
    haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
      su3WilsonLaw_isProbability (evenSide M) β
    have c0 : Continuous (fun U => (su3DerivK (z4EPVal M U rqa) (Complex.I • su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3) := by
      rw [show (fun U => (su3DerivK (z4EPVal M U rqa) (Complex.I • su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3) =
          fun U => (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3 from
          funext fun U => by rw [← (su3MatrixSymE_su3K_eq _).2]]
      exact (Complex.continuous_re.comp (((continuous_su3MatrixSymEAdj_z4 M rqa (su3K_continuous.comp (z4EPVal_continuous M rqa))).mul cMqa).matrix_trace)).div_const 3
    have csum (id_ : Fin 5) : Continuous (fun U =>
        (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U (z4StarPlaq rqa id_.succ))) * Mqa U).trace.re / 3) :=
      (Complex.continuous_re.comp (((continuous_su3MatrixSymEAdj_z4 M rqa (su3K_continuous.comp (z4EPVal_continuous M (z4StarPlaq rqa id_.succ)))).mul cMqa).matrix_trace)).div_const 3
    rw [torusExpect_add M β
      (F := fun U => (su3DerivK (z4EPVal M U rqa) (Complex.I • su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3)
      (G := fun U => ∑ id_ : Fin 5, (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U (z4StarPlaq rqa id_.succ))) * Mqa U).trace.re / 3)
      c0 (continuous_finsetSum _ fun id_ _ => csum id_)]
    apply congrArg (_ + ·)
    unfold torusExpect
    exact MeasureTheory.integral_finsetSum Finset.univ fun id_ _ =>
      (csum id_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hself_rqa : |torusExpect M β (fun U => (su3DerivK (z4EPVal M U rqa) (Complex.I • su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3)| ≤
      (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β := by
    have hKb0_1 := z4_not_mem_cat hclKb0; have hKb0_2 := z4_not_mem_cat hKb0_1.1; have hKb0_3 := z4_not_mem_cat hKb0_2.1
    have hekb0Box : z4InBox (z4EPEdge (z4Rebase qb kb0) 0).s = true := z4EPInBox_rebase_base hqbBox kb0
    exact z4_self_T_ext_le M hM hβ rqa qb hrqa_μν hqb_μν hStarQA hqbBox kb0 hKa1.2 hKb0_3.1
      T2 T2adj hT2_adj hT2_st hT2a_st (fun cF => cT2 cF) (fun cF => cT2a cF)
      (fun U u X => by
        dsimp only [T2, gqa]
        rw [z4RebaseG_indep_base hM hqa_μν hqaBox ka hekaBox U u,
          hrpA_indep _ hekaBox hKa2.1, hgA_indep _ hekaBox hKa2.1, hgB_indep _ hekaBox hKa2.2, hrpB_indep _ hekaBox hKa2.2])
      (fun U u X => by
        dsimp only [T2adj, gqa]
        rw [hrpB_indep _ hekb0Box hKb0_1.2, hgB_indep _ hekb0Box hKb0_1.2, hgA_indep _ hekb0Box hKb0_2.2,
          hrpA_indep _ hekb0Box hKb0_2.2,
          z4RebaseG_indep_of_ep_clean hM hqa_μν hqaBox ka hekb0Box hKb0_3.2 U u])
  have hext_rqa (id_ : Fin 5) :
      |torusExpect M β (fun U =>
        (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U (z4StarPlaq rqa id_.succ))) * Mqa U).trace.re / 3)| ≤
      if isOrth && ia == 1 && ib == 1 && id_ == 2 then
        Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β)
      else
        (3 / 4 : ℝ) * β * torusP3 M β := by
    have hid_mem : id_ ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases id_ <;> simp
    have hId := hIds id_ hid_mem
    set qd := z4StarPlaq rqa id_.succ
    have hqd_μν : qd.μ ≠ qd.ν := z4StarPlaq_mu_ne_nu hrqa_μν id_.succ
    have hqdBox : z4EPInBox qd = true := z4StarInBox_imp_EPInBox hStarQA id_.succ
    let T3 (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) : M3 :=
      su3MatrixSymE (z4EPVal M U rqa) (T2 U Y)
    let T3adj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
      T2adj U (su3MatrixSymEAdj (z4EPVal M U rqa) X)
    have hT3_adj (U : Configuration su3GaugeGroup (evenSide M)) (X Y : M3) (hXs : star X = X) (hXt : X.trace = 0)
        (hYs : star Y = Y) (hYt : Y.trace = 0) :
        (X * T3 U Y).trace = (T3adj U X * Y).trace := by
      dsimp only [T3, T3adj]
      calc (X * su3MatrixSymE (z4EPVal M U rqa) (T2 U Y)).trace
          = (su3MatrixSymE (z4EPVal M U rqa) (T2 U Y) * X).trace := Matrix.trace_mul_comm _ _
        _ = (T2 U Y * su3MatrixSymEAdj (z4EPVal M U rqa) X).trace :=
              su3MatrixSymE_adjoint _ (hT2_st U Y hYs).2 hXt
        _ = (su3MatrixSymEAdj (z4EPVal M U rqa) X * T2 U Y).trace := Matrix.trace_mul_comm _ _
        _ = _ := hT2_adj U _ Y (su3MatrixSymEAdj_star _ hXs) (su3MatrixSymEAdj_trace _ hXs) hYs hYt
    have hT3_st (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) (hYs : star Y = Y) :
        star (T3 U Y) = T3 U Y ∧ (T3 U Y).trace = 0 :=
      ⟨su3MatrixSymE_star _ (hT2_st U Y hYs).1, su3MatrixSymE_trace _ (hT2_st U Y hYs).1⟩
    have hT3a_st (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) (hXs : star X = X) :
        star (T3adj U X) = T3adj U X ∧ (T3adj U X).trace = 0 ∧
        (T3adj U X * T3adj U X).trace.re / 3 ≤ (X * X).trace.re / 3 := by
      have h1 := hT2a_st U (su3MatrixSymEAdj (z4EPVal M U rqa) X) (su3MatrixSymEAdj_star _ hXs)
      have h2 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rqa) hXs
      refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩; linarith [h2.2.1, h2.2.2]
    have hT3_st_norm (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) (hYs : star Y = Y) :
        (T3 U Y * T3 U Y).trace.re / 3 ≤ (Y * Y).trace.re / 3 := by
      have h1 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rqa) (hT2_st U Y hYs).1
      have hZs : star (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))) =
          su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U)) := by
        rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hYs, Matrix.mul_assoc]
      have h2 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpA) hZs
      have h3 := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpB) hYs
      dsimp only [T3, T2]; rw [h1.1]
      calc su3Ha (z4EPVal M U rqa) _ ≤ _ := h1.2.2
        _ = (su3MatrixSymE (z4EPVal M U rpA) _ * su3MatrixSymE (z4EPVal M U rpA) _).trace.re / 3 := by rw [su3_conj_sq_trace_left]
        _ = su3Ha (z4EPVal M U rpA) _ := h2.1
        _ ≤ _ := h2.2.2
        _ = (su3MatrixSymEAdj (z4EPVal M U rpB) Y * su3MatrixSymEAdj (z4EPVal M U rpB) Y).trace.re / 3 := by rw [su3_conj_sq_trace_right]
        _ = su3Ha (z4EPVal M U rpB) Y := h3.2.1
        _ ≤ _ := h3.2.2
    have hrew_id : (fun U => (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U qd)) * Mqa U).trace.re / 3) =
        fun U => (su3K (z4EPVal M U qd) * T3 U (su3K (z4EPVal M U qb))).trace.re / 3 := funext fun U => by
      dsimp only [T3, Mqa]
      rw [Matrix.trace_mul_comm, ← su3MatrixSymE_adjoint _ (hT2_st U _ (su3K_star _)).2 (su3K_trace _), Matrix.trace_mul_comm]
    have hT3_indep (e : Z4Edge) (heBox : z4InBox e.s = true)
        (hrqa : (z4EPEdges rqa).contains e = false) (hqa : (z4EPEdges qa).contains e = false)
        (hepA : (z4EPEdges epA).contains e = false) (hepB : (z4EPEdges epB).contains e = false)
        (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) (Y : M3) :
        T3 (Function.update U (embedEdge M e) u) Y = T3 U Y ∧
        T3adj (Function.update U (embedEdge M e) u) Y = T3adj U Y := by
      have hgqa' : gqa (Function.update U (embedEdge M e) u) = gqa U :=
        z4RebaseG_indep_of_ep_clean hM hqa_μν hqaBox ka heBox hqa U u
      have hrqa' : z4EPVal M (Function.update U (embedEdge M e) u) rqa = z4EPVal M U rqa :=
        z4EPVal_indep hM hrqaBox heBox hrqa U u
      constructor
      · dsimp only [T3, T2]
        rw [hrqa', hgqa', hrpA_indep _ heBox hepA, hgA_indep _ heBox hepA, hgB_indep _ heBox hepB, hrpB_indep _ heBox hepB]
      · dsimp only [T3adj, T2adj]
        rw [hrqa', hgqa', hrpA_indep _ heBox hepA, hgA_indep _ heBox hepA, hgB_indep _ heBox hepB, hrpB_indep _ heBox hepB]
    simp only [Bool.and_eq_true]
    split_ifs at hId ⊢
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hId
      rcases hId with ⟨⟨⟨⟨_hka1, hclKb3⟩, hclKrq⟩, hclKr0⟩, hclKrB⟩
      have hswap_pt : (fun U => (su3K (z4EPVal M U qd) * T3 U (su3K (z4EPVal M U qb))).trace.re / 3) =
          fun U => (su3K (z4EPVal M U qb) * T3adj U (su3K (z4EPVal M U qd))).trace.re / 3 := funext fun U => by
        rw [hT3_adj U _ _ (su3K_star _) (su3K_trace _) (su3K_star _) (su3K_trace _), Matrix.trace_mul_comm]
      rw [hrew_id, hswap_pt]
      exact z4_d21_sgl_cascade M hM bcent hb α hABox hBBox hStarA hStarB ia ib ka hStarQA id_
        hclKb3 hclKrq hclKr0 hclKrB
    · simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hId
      rcases hId with ⟨kd, _, ⟨hStarQD, hclKd⟩, ⟨kb, _, hclKb⟩⟩ | ⟨kb, _, ⟨hStarQB, hclKb⟩, ⟨kd, _, hclKd⟩⟩
      · have hD1 := z4_not_mem_cat hclKd; have hD2 := z4_not_mem_cat hD1.1
        have hD3 := z4_not_mem_cat hD2.1; have hD4 := z4_not_mem_cat hD3.1
        have hB1 := z4_not_mem_cat hclKb; have hB2 := z4_not_mem_cat hB1.1
        have hB3 := z4_not_mem_cat hB2.1; have hB4 := z4_not_mem_cat hB3.1
        have hekdBox : z4InBox (z4EPEdge (z4Rebase qd kd) 0).s = true := z4EPInBox_base (z4StarInBox_imp_self hStarQD)
        have hekbBox : z4InBox (z4EPEdge (z4Rebase qb kb) 0).s = true := z4EPInBox_rebase_base hqbBox kb
        rw [hrew_id]
        exact z4_linear_contraction_double_sd_le M hM hβ qd qb hqd_μν hqb_μν hqdBox hqbBox kd kb
          hStarQD hD1.2 hB4.1 T3 T3adj hT3_adj hT3_st hT3a_st
          (fun cF => continuous_su3MatrixSymE_z4 M rqa (cT2 cF))
          (fun cF => cT2a (continuous_su3MatrixSymEAdj_z4 M rqa cF))
          (fun U u Y => (hT3_indep _ hekdBox hD4.1 hD4.2 hD3.2 hD2.2 U u Y).1)
          (fun U u X => (hT3_indep _ hekbBox hB4.2 hB3.2 hB2.2 hB1.2 U u X).2)
      · have hB1 := z4_not_mem_cat hclKb; have hB2 := z4_not_mem_cat hB1.1
        have hB3 := z4_not_mem_cat hB2.1; have hB4 := z4_not_mem_cat hB3.1
        have hD1 := z4_not_mem_cat hclKd; have hD2 := z4_not_mem_cat hD1.1
        have hD3 := z4_not_mem_cat hD2.1; have hD4 := z4_not_mem_cat hD3.1
        have hekbBox : z4InBox (z4EPEdge (z4Rebase qb kb) 0).s = true := z4EPInBox_base (z4StarInBox_imp_self hStarQB)
        have hekdBox : z4InBox (z4EPEdge (z4Rebase qd kd) 0).s = true := z4EPInBox_rebase_base hqdBox kd
        have hswap_pt : (fun U => (su3K (z4EPVal M U qd) * T3 U (su3K (z4EPVal M U qb))).trace.re / 3) =
            fun U => (su3K (z4EPVal M U qb) * T3adj U (su3K (z4EPVal M U qd))).trace.re / 3 := funext fun U => by
          rw [hT3_adj U _ _ (su3K_star _) (su3K_trace _) (su3K_star _) (su3K_trace _), Matrix.trace_mul_comm]
        rw [hrew_id, hswap_pt]
        exact z4_linear_contraction_double_sd_le M hM hβ qb qd hqb_μν hqd_μν hqbBox hqdBox kb kd
          hStarQB hB1.2 hD4.1 T3adj T3
          (fun U X Y hXs hXt hYs hYt => by
            rw [Matrix.trace_mul_comm, ← hT3_adj U Y X hYs hYt hXs hXt, Matrix.trace_mul_comm])
          (fun U X hXs => ⟨(hT3a_st U X hXs).1, (hT3a_st U X hXs).2.1⟩)
          (fun U Y hYs => ⟨(hT3_st U Y hYs).1, (hT3_st U Y hYs).2, hT3_st_norm U Y hYs⟩)
          (fun cF => cT2a (continuous_su3MatrixSymEAdj_z4 M rqa cF))
          (fun cF => continuous_su3MatrixSymE_z4 M rqa (cT2 cF))
          (fun U u X => (hT3_indep _ hekbBox hB4.1 hB4.2 hB3.2 hB2.2 U u X).2)
          (fun U u Y => (hT3_indep _ hekdBox hD4.2 hD3.2 hD2.2 hD1.2 U u Y).1)
  have hsd_rqa' : torusExpect M β (fun U => su3Km (z4EPVal M U rqa) (Mqa U)) =
      -(β / 8 : ℝ) * torusExpect M β (fun U => (su3MatrixSymE (z4EPVal M U rqa) (Mqa U) *
        edgeStarKtot U (embedSite M rqa.x) rqa.μ rqa.ν rqa.negDir).trace.re / 3) := hsd_rqa
  rw [hrew_qa, torusExpect_const_mul, hsd_rqa', hexpand_rqa]
  have hsign : |(if z4RebaseIsInv qa ka then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  rw [abs_mul, abs_mul, hsign, one_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β / 8)]
  have htri : |torusExpect M β (fun U => (su3DerivK (z4EPVal M U rqa) (Complex.I • su3K (z4EPVal M U rqa)) * Mqa U).trace.re / 3) +
      ∑ id_ : Fin 5, torusExpect M β (fun U => (su3MatrixSymEAdj (z4EPVal M U rqa) (su3K (z4EPVal M U (z4StarPlaq rqa id_.succ))) * Mqa U).trace.re / 3)| ≤
      (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β +
      ∑ id_ : Fin 5, (if isOrth && ia == 1 && ib == 1 && id_ == 2 then
        Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) else (3 / 4 : ℝ) * β * torusP3 M β) :=
    (abs_add_le _ _).trans (add_le_add hself_rqa
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun id_ _ => hext_rqa id_)))
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ β / 8)
  rw [mul_add, Finset.mul_sum] at hmul
  have hL : (β / 8 : ℝ) * ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) = (Real.sqrt 403 / 240 : ℝ) * β ^ 2 * torusP3 M β := by ring
  have hR : ∑ id_ : Fin 5, (β / 8 : ℝ) * (if isOrth && ia == 1 && ib == 1 && id_ == 2 then
      Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) else (3 / 4 : ℝ) * β * torusP3 M β) =
      ∑ id_ : Fin 5, (if isOrth && ia == 1 && ib == 1 && id_ == 2 then
        (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) else (3 / 32 : ℝ) * β ^ 2 * torusP3 M β) := by
    refine Finset.sum_congr rfl fun id_ _ => ?_
    split_ifs <;> ring
  rwa [hL, hR] at hmul

private lemma z4_d21_single_alpha (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat) (hb : bcent ≤ 120)
    (α : Fin 6) (isOrth : Bool) (hC21 : z4D21CleanFor α isOrth = true) :
    let β : ℝ := (bcent : ℝ) / 100
    |torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3)| ≤
      (β ^ 2 / 64 : ℝ) * (
        ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ)) * β * torusP3 M β +
        (25 * (Real.sqrt 403 / 240 : ℝ) + (if isOrth then (124 : ℝ) else 125) * (3 / 32 : ℝ)) * β ^ 2 * torusP3 M β +
        (if isOrth then (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) else 0)) := by
  intro β
  have hβ : 0 ≤ β := by positivity
  let epA := z4P0
  let epB := z4StarPlaq z4P0 α
  let rpA := z4Rebase epA 2
  let rpB := z4Rebase epB 2
  have hA : epA.μ ≠ epA.ν := by decide
  have hB : epB.μ ≠ epB.ν := z4StarPlaq_mu_ne_nu hA α
  have hrA : rpA.μ ≠ rpA.ν := z4Rebase_mu_ne_nu hA 2
  have hrB : rpB.μ ≠ rpB.ν := z4Rebase_mu_ne_nu hB 2
  have hC21_orig := hC21
  unfold z4D21CleanFor at hC21
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hC21
  obtain ⟨hC, _⟩ := hC21
  unfold z4D2CleanFor at hC
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true] at hC
  rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨hABox, hBBox⟩, hStarA⟩, hStarB⟩, hclA⟩, hclB⟩, hSE⟩, hES⟩, _⟩
  have hrew_pl : (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3) =
      fun U => (su3K (z4EPVal M U epA) * su3K (z4EPVal M U epB)).trace.re / 3 := funext fun U => by
    have h0 := z4EPVal_starP0_eq_torusPlaq M U 0; rw [z4StarPlaq_zero] at h0
    rw [h0, z4EPVal_starP0_eq_torusPlaq M U α]
  rw [hrew_pl, z4_two_sided_sd_expand M hM hβ epA epB hA hB hABox hBBox hStarA hStarB hclA hclB]
  set gA := fun U => z4RebaseG M U epA 2
  set gB := fun U => z4RebaseG M U epB 2
  have cgA : Continuous gA := z4RebaseG_continuous M epA 2
  have cgB : Continuous gB := z4RebaseG_continuous M epB 2
  have heABox : z4InBox (z4EPEdge rpA 0).s = true := z4EPInBox_base (z4StarInBox_imp_self hStarA)
  have heBBox : z4InBox (z4EPEdge rpB 0).s = true := z4EPInBox_base (z4StarInBox_imp_self hStarB)
  have hgA_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epA).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      gA (Function.update U (embedEdge M e) u) = gA U :=
    z4RebaseG_indep_of_ep_clean hM hA hABox 2 heBox hnot U u
  have hgB_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epB).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      gB (Function.update U (embedEdge M e) u) = gB U :=
    z4RebaseG_indep_of_ep_clean hM hB hBBox 2 heBox hnot U u
  have hgA_indepA (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      gA (Function.update U (embedEdge M (z4EPEdge rpA 0)) u) = gA U :=
    z4RebaseG_indep_base hM hA hABox 2 heABox U u
  have hgB_indepB (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      gB (Function.update U (embedEdge M (z4EPEdge rpB 0)) u) = gB U :=
    z4RebaseG_indep_base hM hB hBBox 2 heBBox U u
  have hrpA_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epA).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      z4EPVal M (Function.update U (embedEdge M e) u) rpA = z4EPVal M U rpA :=
    z4EPVal_indep hM (z4StarInBox_imp_self hStarA) heBox (by
      rw [z4_contains_false_iff] at hnot ⊢; exact fun hm => hnot ((z4Rebase_edges_mem epA 2 e).mp hm)) U u
  have hrpB_indep (e : Z4Edge) (heBox : z4InBox e.s = true) (hnot : (z4EPEdges epB).contains e = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      z4EPVal M (Function.update U (embedEdge M e) u) rpB = z4EPVal M U rpB :=
    z4EPVal_indep hM (z4StarInBox_imp_self hStarB) heBox (by
      rw [z4_contains_false_iff] at hnot ⊢; exact fun hm => hnot ((z4Rebase_edges_mem epB 2 e).mp hm)) U u
  have hSS : |torusExpect M β (fun U =>
      ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)| ≤
      (403 / 675 : ℝ) * β * torusP3 M β := by
    rw [show (fun U => _) = fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) *
        (su3Mat ((gA U)⁻¹ * gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) *
          star (su3Mat ((gA U)⁻¹ * gB U)))).trace.re / 3 from funext fun U => by rw [su3_conj_trace_mul]]
    exact z4_self_self_le M hM hβ rpA rpB hrA hrB hStarA hStarB (fun U => (gA U)⁻¹ * gB U)
      ((ContinuousInv.continuous_inv.comp cgA).mul cgB)
      (fun U u => by rw [hgA_indepA, hgB_indep _ heABox hclA])
      (fun U u => by rw [hgA_indep _ heBBox (z4_not_mem_cat hclB).2, hgB_indepB])
      (by rw [z4_contains_false_iff] at hclA ⊢; exact fun hm => hclA ((z4Rebase_edges_mem epB 2 _).mp hm))
      (z4_not_mem_cat hclB).1
  have hSE_bd (ib : Fin 5) : |torusExpect M β (fun U =>
      ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
      (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β := by
    have hib_mem : ib ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases ib <;> simp
    obtain ⟨hclAqb, ⟨kb, _, hclKb⟩⟩ := hSE ib hib_mem
    set qb := z4StarPlaq rpB ib.succ
    have hqbBox : z4EPInBox qb = true := z4StarInBox_imp_EPInBox hStarB ib.succ
    have hekbBox : z4InBox (z4EPEdge (z4Rebase qb kb) 0).s = true := z4EPInBox_rebase_base hqbBox kb
    have hcl1 := z4_not_mem_cat hclKb; have hcl2 := z4_not_mem_cat hcl1.1
    rw [show (fun U => _) = fun U => (su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) *
        (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U qb)) *
          star (su3Mat ((gA U)⁻¹ * gB U)))).trace.re / 3 from funext fun U => by rw [su3_conj_trace_mul]]
    let T (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) : M3 :=
      su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y * star (su3Mat ((gA U)⁻¹ * gB U))
    let Tadj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
      su3MatrixSymE (z4EPVal M U rpB) (star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U))
    exact z4_self_T_ext_le M hM hβ rpA qb hrA (z4StarPlaq_mu_ne_nu hrB ib.succ) hStarA hqbBox kb
      hclAqb hcl2.1 T Tadj
      (fun U X Y _ hXt _ hYt => by
        dsimp only [T, Tadj]
        have h1 : (X * (su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y *
            star (su3Mat ((gA U)⁻¹ * gB U)))).trace =
            ((star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U)) *
              su3MatrixSymEAdj (z4EPVal M U rpB) Y).trace := by
          calc _ = (X * su3Mat ((gA U)⁻¹ * gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) Y *
                star (su3Mat ((gA U)⁻¹ * gB U))).trace := by simp only [Matrix.mul_assoc]
            _ = (star (su3Mat ((gA U)⁻¹ * gB U)) * (X * su3Mat ((gA U)⁻¹ * gB U) *
                su3MatrixSymEAdj (z4EPVal M U rpB) Y)).trace := Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
        have htr_c : (star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U)).trace = 0 := by
          rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hXt]
        rw [h1, ← su3MatrixSymE_adjoint _ htr_c hYt])
      (fun U X hXs => ⟨by dsimp only [T]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hXs, Matrix.mul_assoc],
        by dsimp only [T]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ hXs]⟩)
      (fun U X hXs => by
        have hcs : star (star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U)) =
            star (su3Mat ((gA U)⁻¹ * gB U)) * X * su3Mat ((gA U)⁻¹ * gB U) := by
          rw [star_mul, star_mul, star_star, hXs, Matrix.mul_assoc]
        refine ⟨su3MatrixSymE_star _ hcs, su3MatrixSymE_trace _ hcs, ?_⟩
        have hbd := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpB) hcs
        dsimp only [Tadj]; rw [hbd.1]; exact hbd.2.2.trans (by rw [su3_conj_sq_trace_left]))
      (fun cF => ((su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB)).mul
        (continuous_su3MatrixSymEAdj_z4 M rpB cF)).mul
        (continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))))
      (fun cF => continuous_su3MatrixSymE_z4 M rpB (((continuous_star.comp (su3Mat_continuous.comp
        ((ContinuousInv.continuous_inv.comp cgA).mul cgB))).mul cF).mul
        (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgA).mul cgB))))
      (fun U u X => by dsimp only [T]; rw [hgA_indepA, hgB_indep _ heABox hclA, hrpB_indep _ heABox hclA])
      (fun U u X => by dsimp only [Tadj]; rw [hgA_indep _ hekbBox hcl2.2, hgB_indep _ hekbBox hcl1.2, hrpB_indep _ hekbBox hcl1.2])
  have hES_bd (ia : Fin 5) : |torusExpect M β (fun U =>
      ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)| ≤
      (Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β := by
    have hia_mem : ia ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases ia <;> simp
    obtain ⟨ka, _, hclKa⟩ := hES ia hia_mem
    set qa := z4StarPlaq rpA ia.succ
    have hqaBox : z4EPInBox qa = true := z4StarInBox_imp_EPInBox hStarA ia.succ
    have hekaBox : z4InBox (z4EPEdge (z4Rebase qa ka) 0).s = true := z4EPInBox_rebase_base hqaBox ka
    have hcl1 := z4_not_mem_cat hclKa; have hcl2 := z4_not_mem_cat hcl1.1
    have hclBqa : (z4EPEdges qa).contains (z4EPEdge rpB 0) = false := by
      have hst := (z4_not_mem_cat hclB).1; rw [z4_contains_false_iff] at hst ⊢
      intro hm; apply hst; unfold z4StarEdges; simp only [List.mem_append]
      fin_cases ia
      · left; left; left; left; right; exact hm
      · left; left; left; right; exact hm
      · left; left; right; exact hm
      · left; right; exact hm
      · right; exact hm
    rw [show (fun U => _) = fun U => (su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) *
        (su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U qa)) *
          star (su3Mat ((gB U)⁻¹ * gA U)))).trace.re / 3 from funext fun U => by rw [Matrix.trace_mul_comm, su3_conj_trace_mul]]
    let T (U : Configuration su3GaugeGroup (evenSide M)) (Y : M3) : M3 :=
      su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) Y * star (su3Mat ((gB U)⁻¹ * gA U))
    let Tadj (U : Configuration su3GaugeGroup (evenSide M)) (X : M3) : M3 :=
      su3MatrixSymE (z4EPVal M U rpA) (star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U))
    exact z4_self_T_ext_le M hM hβ rpB qa hrB (z4StarPlaq_mu_ne_nu hrA ia.succ) hStarB hqaBox ka
      hclBqa hcl2.1 T Tadj
      (fun U X Y _ hXt _ hYt => by
        dsimp only [T, Tadj]
        have h1 : (X * (su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) Y *
            star (su3Mat ((gB U)⁻¹ * gA U)))).trace =
            ((star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U)) *
              su3MatrixSymEAdj (z4EPVal M U rpA) Y).trace := by
          calc _ = (X * su3Mat ((gB U)⁻¹ * gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) Y *
                star (su3Mat ((gB U)⁻¹ * gA U))).trace := by simp only [Matrix.mul_assoc]
            _ = (star (su3Mat ((gB U)⁻¹ * gA U)) * (X * su3Mat ((gB U)⁻¹ * gA U) *
                su3MatrixSymEAdj (z4EPVal M U rpA) Y)).trace := Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
        have htr_c : (star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U)).trace = 0 := by
          rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hXt]
        rw [h1, ← su3MatrixSymE_adjoint _ htr_c hYt])
      (fun U X hXs => ⟨by dsimp only [T]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hXs, Matrix.mul_assoc],
        by dsimp only [T]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ hXs]⟩)
      (fun U X hXs => by
        have hcs : star (star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U)) =
            star (su3Mat ((gB U)⁻¹ * gA U)) * X * su3Mat ((gB U)⁻¹ * gA U) := by
          rw [star_mul, star_mul, star_star, hXs, Matrix.mul_assoc]
        refine ⟨su3MatrixSymE_star _ hcs, su3MatrixSymE_trace _ hcs, ?_⟩
        have hbd := su3MatrixSymE_sq_trace_and_le (z4EPVal M U rpA) hcs
        dsimp only [Tadj]; rw [hbd.1]; exact hbd.2.2.trans (by rw [su3_conj_sq_trace_left]))
      (fun cF => ((su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgB).mul cgA)).mul
        (continuous_su3MatrixSymEAdj_z4 M rpA cF)).mul
        (continuous_star.comp (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgB).mul cgA))))
      (fun cF => continuous_su3MatrixSymE_z4 M rpA (((continuous_star.comp (su3Mat_continuous.comp
        ((ContinuousInv.continuous_inv.comp cgB).mul cgA))).mul cF).mul
        (su3Mat_continuous.comp ((ContinuousInv.continuous_inv.comp cgB).mul cgA))))
      (fun U u X => by dsimp only [T]; rw [hgB_indepB, hgA_indep _ heBBox (z4_not_mem_cat hclB).2, hrpA_indep _ heBBox (z4_not_mem_cat hclB).2])
      (fun U u X => by dsimp only [Tadj]; rw [hgB_indep _ hekaBox hcl1.2, hgA_indep _ hekaBox hcl2.2, hrpA_indep _ hekaBox hcl2.2])
  have hEE21_bd (ia ib : Fin 5) :=
    z4_d21_ext_ext_pair M hM bcent hb α isOrth hC21_orig ia ib
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β ^ 2 / 64)]
  have hsum_se : |∑ ib : Fin 5, torusExpect M β (fun U =>
      ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
      5 * ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := by
    calc _ ≤ ∑ ib : Fin 5, |torusExpect M β _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ib : Fin 5, ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := Finset.sum_le_sum fun ib _ => hSE_bd ib
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_es : |∑ ia : Fin 5, torusExpect M β (fun U =>
      ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)| ≤
      5 * ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := by
    calc _ ≤ ∑ ia : Fin 5, |torusExpect M β _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ia : Fin 5, ((Real.sqrt 403 / 30 : ℝ) * β * torusP3 M β) := Finset.sum_le_sum fun ia _ => hES_bd ia
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_ee : |∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U =>
      ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
       (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
      (25 * (Real.sqrt 403 / 240 : ℝ) + (if isOrth then (124 : ℝ) else 125) * (3 / 32 : ℝ)) * β ^ 2 * torusP3 M β +
      (if isOrth then (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) else 0) := by
    have h1 : |∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| ≤
        ∑ ia : Fin 5, ∑ ib : Fin 5,
          ((Real.sqrt 403 / 240 : ℝ) * β ^ 2 * torusP3 M β +
            ∑ id_ : Fin 5, if isOrth && ia == 1 && ib == 1 && id_ == 2 then
              (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β)
            else (3 / 32 : ℝ) * β ^ 2 * torusP3 M β) := by
      calc _ ≤ ∑ ia : Fin 5, |∑ ib : Fin 5, torusExpect M β (fun U =>
            ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
             (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ia : Fin 5, ∑ ib : Fin 5, |torusExpect M β (fun U =>
            ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
             (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)| :=
            Finset.sum_le_sum fun ia _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun ia _ => Finset.sum_le_sum fun ib _ => hEE21_bd ia ib
    have hcnt : ∑ ia : Fin 5, ∑ ib : Fin 5,
        ((Real.sqrt 403 / 240 : ℝ) * β ^ 2 * torusP3 M β +
          ∑ id_ : Fin 5, if isOrth && ia == 1 && ib == 1 && id_ == 2 then
            (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β)
          else (3 / 32 : ℝ) * β ^ 2 * torusP3 M β) =
        (25 * (Real.sqrt 403 / 240 : ℝ) + (if isOrth then (124 : ℝ) else 125) * (3 / 32 : ℝ)) * β ^ 2 * torusP3 M β +
        (if isOrth then (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) else 0) := by
      set cA : ℝ := (Real.sqrt 403 / 240 : ℝ) * β ^ 2 * torusP3 M β
      set cS : ℝ := (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β)
      set cD : ℝ := (3 / 32 : ℝ) * β ^ 2 * torusP3 M β
      cases isOrth
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [cA, cD]; ring
      · have hpt (ia ib id_ : Fin 5) :
            (if (true && ia == 1 && ib == 1 && id_ == 2) = true then cS else cD) =
            cD + if ia = 1 ∧ ib = 1 ∧ id_ = 2 then cS - cD else 0 := by
          simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq, and_assoc]
          split_ifs <;> ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hind : (∑ ia : Fin 5, ∑ ib : Fin 5, ∑ id_ : Fin 5, if ia = 1 ∧ ib = 1 ∧ id_ = 2 then cS - cD else 0) = cS - cD := by
          have h1 (ia ib : Fin 5) : (∑ id_ : Fin 5, if ia = 1 ∧ ib = 1 ∧ id_ = 2 then cS - cD else 0) =
              if ia = 1 ∧ ib = 1 then cS - cD else 0 := by
            by_cases h : ia = 1 ∧ ib = 1
            · simp [h]
            · simp [← and_assoc, h]
          simp_rw [h1]
          have h2 (ia : Fin 5) : (∑ ib : Fin 5, if ia = 1 ∧ ib = 1 then cS - cD else 0) =
              if ia = 1 then cS - cD else 0 := by
            by_cases h : ia = 1
            · simp [h]
            · simp [h]
          simp_rw [h2]; simp
        rw [hind]; simp only [↓reduceIte]; dsimp only [cA, cS, cD]; ring
    linarith
  have htot : |torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) +
      (∑ ib : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)) +
      (∑ ia : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)) +
      (∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3))| ≤
      ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ)) * β * torusP3 M β +
      (25 * (Real.sqrt 403 / 240 : ℝ) + (if isOrth then (124 : ℝ) else 125) * (3 / 32 : ℝ)) * β ^ 2 * torusP3 M β +
      (if isOrth then (1 / 8 : ℝ) * β * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) else 0) := by
    have ha1 := abs_add_le
      (torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) +
        (∑ ib : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)) +
        (∑ ia : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3)))
      (∑ ia : Fin 5, ∑ ib : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3))
    have ha2 := abs_add_le
      (torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3) +
        (∑ ib : Fin 5, torusExpect M β (fun U =>
          ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
           (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3)))
      (∑ ia : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3MatrixSymEAdj (z4EPVal M U rpA) (su3K (z4EPVal M U (z4StarPlaq rpA ia.succ))) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3))
    have ha3 := abs_add_le
      (torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3DerivK (z4EPVal M U rpB) (Complex.I • su3K (z4EPVal M U rpB)) * star (su3Mat (gB U)))).trace.re / 3))
      (∑ ib : Fin 5, torusExpect M β (fun U =>
        ((su3Mat (gA U) * su3DerivK (z4EPVal M U rpA) (Complex.I • su3K (z4EPVal M U rpA)) * star (su3Mat (gA U))) *
         (su3Mat (gB U) * su3MatrixSymEAdj (z4EPVal M U rpB) (su3K (z4EPVal M U (z4StarPlaq rpB ib.succ))) * star (su3Mat (gB U)))).trace.re / 3))
    linarith [ha1, ha2, ha3, hSS, hsum_se, hsum_es, hsum_ee]
  exact mul_le_mul_of_nonneg_left htot (by positivity)

/-- **Theorem 4.4 (Unconditional Depth-(2,1) `|R_{0,0}|` Bound for ALL `M ≥ 4`, `bcent ≤ 120`):**
    `|R_{0,0}| ≤ (5695/10000) β³ P_3 + (10731/10000) β⁴ P_3 + (40/10000) β³ √(β P_3)`! -/
theorem wilsonTorus_r00_depth21_bound (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat) (hb : bcent ≤ 120) :
    let β : ℝ := (bcent : ℝ) / 100
    |torusRExt M β 0 0| ≤
      (5695 / 10000 : ℝ) * β ^ 3 * torusP3 M β +
      (10731 / 10000 : ℝ) * β ^ 4 * torusP3 M β +
      (40 / 10000 : ℝ) * β ^ 3 * Real.sqrt (β * torusP3 M β) := by
  intro β
  have hβ : 0 ≤ β := by positivity
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  have hopp := z4_d21_single_alpha M hM bcent hb 1 false z4D21Clean_opp_and_orth.1
  have horth := z4_d21_single_alpha M hM bcent hb 2 true z4D21Clean_opp_and_orth.2
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hopp horth
  have hsqrt403 : Real.sqrt 403 ≤ (20075 / 1000 : ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hsqrt_sgl : Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ)) ≤ 51 / 100 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hsqrt_fac : Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β) =
      Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ)) * Real.sqrt (β * torusP3 M β) := by
    rw [show (3 / 4 : ℝ) * (343 / 1000 : ℝ) * β * torusP3 M β = ((3 / 4 : ℝ) * (343 / 1000 : ℝ)) * (β * torusP3 M β) by ring,
      Real.sqrt_mul (by norm_num)]
  rw [hsqrt_fac] at horth
  have hrext : torusRExt M β 0 0 = torusRSite M β 0 0 + 4 * torusRDiag M β 0 0 :=
    torusRExt_eq_site_add_four_diag M β 0 0
  have htri : |torusRExt M β 0 0| ≤ |torusRSite M β 0 0| + 4 * |torusRDiag M β 0 0| := by
    rw [hrext]; calc _ ≤ |torusRSite M β 0 0| + |4 * torusRDiag M β 0 0| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hs_eq : torusRSite M β 0 0 = torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 1)).trace.re / 3) := rfl
  have hd_eq : torusRDiag M β 0 0 = torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 2)).trace.re / 3) := rfl
  rw [hs_eq, hd_eq] at htri
  have hc1 : (5 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ)) ≤ 5695 / 10000 := by linarith
  have hc2 : (1 / 64 : ℝ) * (125 * (Real.sqrt 403 / 240 : ℝ) + 621 * (3 / 32 : ℝ)) ≤ 10731 / 10000 := by linarith
  have hc3 : (4 / 64 : ℝ) * (1 / 8 : ℝ) * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ)) ≤ 40 / 10000 := by linarith
  have hrew_opp : (β ^ 2 / 64 : ℝ) *
      (((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ)) * β * torusP3 M β +
        (25 * (Real.sqrt 403 / 240 : ℝ) + 125 * (3 / 32 : ℝ)) * β ^ 2 * torusP3 M β) =
      ((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
      ((1 / 64 : ℝ) * (25 * (Real.sqrt 403 / 240 : ℝ) + 125 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β) := by ring
  have hrew_orth : (β ^ 2 / 64 : ℝ) *
      (((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ)) * β * torusP3 M β +
        (25 * (Real.sqrt 403 / 240 : ℝ) + 124 * (3 / 32 : ℝ)) * β ^ 2 * torusP3 M β +
        (1 / 8 : ℝ) * β * (Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ)) * Real.sqrt (β * torusP3 M β))) =
      ((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
      ((1 / 64 : ℝ) * (25 * (Real.sqrt 403 / 240 : ℝ) + 124 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β) +
      ((1 / 64 : ℝ) * (1 / 8 : ℝ) * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ))) * (β ^ 3 * Real.sqrt (β * torusP3 M β)) := by ring
  rw [hrew_opp] at hopp
  rw [hrew_orth] at horth
  have hcomb : |torusRExt M β 0 0| ≤
      ((5 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
      ((1 / 64 : ℝ) * (125 * (Real.sqrt 403 / 240 : ℝ) + 621 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β) +
      ((4 / 64 : ℝ) * (1 / 8 : ℝ) * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ))) * (β ^ 3 * Real.sqrt (β * torusP3 M β)) := by
    have hcomb' : |torusRExt M β 0 0| ≤
        (((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
          ((1 / 64 : ℝ) * (25 * (Real.sqrt 403 / 240 : ℝ) + 125 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β)) +
        4 * (((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
          ((1 / 64 : ℝ) * (25 * (Real.sqrt 403 / 240 : ℝ) + 124 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β) +
          ((1 / 64 : ℝ) * (1 / 8 : ℝ) * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ))) * (β ^ 3 * Real.sqrt (β * torusP3 M β))) := by
      linarith [htri, hopp, horth]
    have hEqR : (((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
          ((1 / 64 : ℝ) * (25 * (Real.sqrt 403 / 240 : ℝ) + 125 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β)) +
        4 * (((1 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
          ((1 / 64 : ℝ) * (25 * (Real.sqrt 403 / 240 : ℝ) + 124 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β) +
          ((1 / 64 : ℝ) * (1 / 8 : ℝ) * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ))) * (β ^ 3 * Real.sqrt (β * torusP3 M β))) =
        ((5 / 64 : ℝ) * ((403 / 675 : ℝ) + 10 * (Real.sqrt 403 / 30 : ℝ))) * (β ^ 3 * torusP3 M β) +
        ((1 / 64 : ℝ) * (125 * (Real.sqrt 403 / 240 : ℝ) + 621 * (3 / 32 : ℝ))) * (β ^ 4 * torusP3 M β) +
        ((4 / 64 : ℝ) * (1 / 8 : ℝ) * Real.sqrt ((3 / 4 : ℝ) * (343 / 1000 : ℝ))) * (β ^ 3 * Real.sqrt (β * torusP3 M β)) := by ring
    linarith [hcomb', hEqR]
  have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ β ^ 3 * torusP3 M β)
  have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : (0 : ℝ) ≤ β ^ 4 * torusP3 M β)
  have h3 := mul_le_mul_of_nonneg_right hc3 (by positivity : (0 : ℝ) ≤ β ^ 3 * Real.sqrt (β * torusP3 M β))
  linarith

/-- Bridge from pure-integer `checkD21AMGM` directly to the linear `|R_{0,0}| ≤ cCst + cSlp * P_3` envelope! -/
theorem wilsonTorus_r00_of_checkD21AMGM (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat) (cCstS cSlpS : Int)
    (hW : checkD21AMGM bcent cCstS cSlpS = true) :
    let β : ℝ := (bcent : ℝ) / 100
    |torusRExt M β 0 0| ≤ (cCstS : ℝ) / 72000 + ((cSlpS : ℝ) / 72000) * torusP3 M β := by
  intro β
  unfold checkD21AMGM at hW
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hW
  rcases hW with ⟨⟨⟨hb, hcCst_nn⟩, hdiff_nn⟩, hamgm⟩
  have hβ : 0 ≤ β := by positivity
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  have hd21 := wilsonTorus_r00_depth21_bound M hM bcent hb
  set cLin : ℝ := (5695 / 10000 : ℝ) * β ^ 3 + (10731 / 10000 : ℝ) * β ^ 4
  set cSgl : ℝ := (40 / 10000 : ℝ) * β ^ 3
  set cCst : ℝ := (cCstS : ℝ) / 72000
  set cSlp : ℝ := (cSlpS : ℝ) / 72000
  have hcCstR : 0 ≤ cCst := by dsimp only [cCst]; exact div_nonneg (by exact_mod_cast hcCst_nn) (by norm_num)
  have hdiffR : 0 ≤ cSlp - cLin := by
    have hd : (0 : ℝ) ≤ (cSlpS : ℝ) * 1000000000000 -
        72000 * (569500 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) +
          10731 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ))) := by
      simpa only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] using
        (Int.cast_nonneg (R := ℝ) hdiff_nn)
    have hdiv := div_nonneg hd (by positivity : (0 : ℝ) ≤ 72000 * 1000000000000)
    have heq : ((cSlpS : ℝ) * 1000000000000 -
        72000 * (569500 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) +
          10731 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)))) / (72000 * 1000000000000) = cSlp - cLin := by
      dsimp only [cSlp, cLin, β]; ring
    rwa [heq] at hdiv
  have hamgmR : cSgl ^ 2 * β ≤ 4 * cCst * (cSlp - cLin) := by
    have hR : 1600 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) *
          (bcent : ℝ) * (72000 * 72000) ≤
        4 * (cCstS : ℝ) *
          ((cSlpS : ℝ) * 1000000000000 -
            72000 * (569500 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) +
              10731 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)))) * 10000000000 := by
      simpa only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] using
        (Int.cast_le (R := ℝ)).mpr hamgm
    have hdiv := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (72000 * 72000) * (1000000000000 * 10000000000))
    have hL : 1600 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) *
          (bcent : ℝ) * (72000 * 72000) / ((72000 * 72000) * (1000000000000 * 10000000000)) = cSgl ^ 2 * β := by
      dsimp only [cSgl, β]; ring
    have hRi : 4 * (cCstS : ℝ) *
          ((cSlpS : ℝ) * 1000000000000 -
            72000 * (569500 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)) +
              10731 * ((bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ) * (bcent : ℝ)))) * 10000000000 /
          ((72000 * 72000) * (1000000000000 * 10000000000)) = 4 * cCst * (cSlp - cLin) := by
      dsimp only [cCst, cSlp, cLin, β]; ring
    rwa [hL, hRi] at hdiv
  have hsgl_le : cSgl * Real.sqrt (β * torusP3 M β) ≤ cCst + (cSlp - cLin) * torusP3 M β := by
    have hsq : (cSgl * Real.sqrt (β * torusP3 M β)) ^ 2 ≤ (cCst + (cSlp - cLin) * torusP3 M β) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (cCst - (cSlp - cLin) * torusP3 M β), mul_le_mul_of_nonneg_right hamgmR hP3_nn]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ cSgl by dsimp only [cSgl]; positivity) (Real.sqrt_nonneg (β * torusP3 M β)),
      add_nonneg hcCstR (mul_nonneg hdiffR hP3_nn)]
  dsimp only [cLin, cSgl, cCst, cSlp, β] at hsgl_le hd21 ⊢
  linarith [hd21, hsgl_le]

/-- Unconditional Depth-(2,1) `FeasibleSysM3Torus ℝ` constructor from `checkD21AMGM` (for `M ≥ 4`, `bcent ≤ 120`)! -/
theorem wilsonTorus_feasibleSysM3Torus_d21 (M : ℕ+) (hM : 4 ≤ M.val)
    (bcent : Nat) (cCstS cSlpS b1S aS bS : Int)
    (hD21 : checkD21AMGM bcent cCstS cSlpS = true)
    (hb1_nn : 0 ≤ b1S)
    (hB1 : b1S > 0 →
      torusRExt M ((bcent : ℝ) / 100) 0 1 ^ 2 ≤
        ((15 / 4 : ℝ) * torusSysAVec M ((bcent : ℝ) / 100) 2) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000) ∧
      torusRExt M ((bcent : ℝ) / 100) 0 3 ^ 2 ≤
        ((15 / 4 : ℝ) * torusSysAVec M ((bcent : ℝ) / 100) 6) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000) ∧
      torusRExt M ((bcent : ℝ) / 100) 0 4 ^ 2 ≤
        ((15 / 4 : ℝ) * torusSysAVec M ((bcent : ℝ) / 100) 8) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000))
    (hSlice : bS > 0 →
      (aS : ℝ) / 72000 ≤ torusP3 M ((bcent : ℝ) / 100) ∧
      torusP3 M ((bcent : ℝ) / 100) ≤ (bS : ℝ) / 72000) :
    M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS b1S aS bS (torusSysAVec M ((bcent : ℝ) / 100)) := by
  have hcCst_nn : 0 ≤ cCstS := by
    unfold checkD21AMGM at hD21; simp only [Bool.and_eq_true, decide_eq_true_eq] at hD21; exact hD21.1.1.2
  exact wilsonTorus_mk_feasibleSysM3Torus M (by omega) bcent cCstS cSlpS b1S aS bS
    hcCst_nn hb1_nn (wilsonTorus_r00_of_checkD21AMGM M hM bcent cCstS cSlpS hD21) hB1 hSlice


end

end YangMills.SU3MakeenkoMigdalM3
