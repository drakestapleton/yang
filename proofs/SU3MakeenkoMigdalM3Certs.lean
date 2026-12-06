-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-
  proofs/SU3MakeenkoMigdalM3Certs.lean

  Self-contained 64-slot BTree Dual-SOS Rational Certificate Engine for the 4D SU(3)
  Milestone 3 Makeenko–Migdal + Casimir–Laplacian Inverse-Preimage + Finite-Depth-3 Z^4
  Double Schwinger–Dyson Bootstrap, instantiated directly over Mathlib `ℝ`.

  TWO HONESTLY SEPARATED SYSTEMS (104 exact integer Cholesky certificates, SM=72000, QL=50000, D=1.8e14):
  1. `SysM3Torus` (70 certs, 100% GENUINE Zero-Diagonal-RP for EVERY periodic even torus `(2M)^4`, `2M ≥ 8`):
     Replaces Paper #398's `br1 : R_ext ⪰ 0` (which hides Diagonal-RP `R_orth ⪰ 0`) with the
     unconditional `star(e_0)` Gram sum-of-squares block `M_0 + R_ext ⪰ 0`. Certifies:
       - All 15 canyon two-sided plaquette brackets (`β ∈ [0.50, 6.00]`), including the tightened
         periodic-torus `β = 6.0` ceiling `P_3(6.0) ≤ 0.892175` (`E[1 - P_3] ≥ 0.107825`);
       - Strict `t = 1` & `t = 2` transfer-matrix contraction across `β ∈ {0.50, 0.70, 0.80, 0.90, 1.00, 1.10}`
         (shattering Paper #390 `ADV_110`: `ρ_1(1.00) ≤ 0.350`, `ρ_1(1.10) ≤ 0.692`) + `t = 2` at `β = 1.15` (`ρ_2 ≤ 0.968`).
  2. `SysM3InfVol` (34 certs, exact Mathlib `ℝ` lift of Paper #398's `R_ext ⪰ 0` system for `L = ∞` / `[-N, N]^4`):
     Certifies `β ∈ {1.00, 1.10, 1.15, 1.18, 6.00}` (`ρ_1(1.00) ≤ 0.288`, `ρ_1(1.18) ≤ 0.972`, `ρ_2(1.18) ≤ 0.917`).

  Zero `sorry`, zero `native_decide`, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`).

  Author: M. Drake Stapleton (AIEN / Omega Principia, ORCID 0009-0002-6890-7111)
-/

import Mathlib.Data.Real.Basic

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace YangMills.SU3MakeenkoMigdal.M3Dual

/-! ## Section 1: Ordered Commutative Ring Engine & 64-Slot `BTree` Dual-SOS Soundness -/

class M3Ring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  neg : R → R
  le : R → R → Prop
  ofInt : Int → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_sub : ∀ m n, ofInt (m - n) = sub (ofInt m) (ofInt n)
  ofInt_mul : ∀ m n, ofInt (m * n) = mul (ofInt m) (ofInt n)
  ofInt_neg : ∀ m, ofInt (-m) = neg (ofInt m)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  ofInt_nonneg : ∀ m : Int, (0 : Int) ≤ m → le zero (ofInt m)

instance instM3RingInt : M3Ring Int where
  zero := 0
  one := 1
  add := Int.add
  sub := Int.sub
  mul := Int.mul
  neg := Int.neg
  le := fun a b => a ≤ b
  ofInt := fun m => m
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_sub := fun _ _ => rfl
  ofInt_mul := fun _ _ => rfl
  ofInt_neg := fun _ => rfl
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  add_le_add_left := fun _ _ _ h => Int.add_le_add_left h _
  mul_nonneg := fun _ _ ha hb => Int.mul_nonneg ha hb
  ofInt_nonneg := fun _ h => h

section RingLemmas
variable {R : Type} [O : M3Ring R]

local notation "Z0" => M3Ring.zero (R := R)
local notation "Z1" => M3Ring.one (R := R)
local infixl:65 " ⊞ " => M3Ring.add
local infixl:65 " ⊟ " => M3Ring.sub
local infixl:70 " ⊠ " => M3Ring.mul
local prefix:75 "⊖₁" => M3Ring.neg
local infix:50 " ≼ " => M3Ring.le
local notation "ι" => M3Ring.ofInt (R := R)

private theorem zero_add (a : R) : Z0 ⊞ a = a := by rw [O.add_comm, O.add_zero]
private theorem neg_add_cancel (a : R) : (⊖₁a) ⊞ a = Z0 := by rw [O.add_comm, O.add_neg_cancel]
private theorem one_mul (a : R) : Z1 ⊠ a = a := by rw [O.mul_comm, O.mul_one]
private theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [O.mul_comm, O.left_distrib, O.mul_comm c a, O.mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 : (⊖₁c) ⊞ (c ⊞ a) = (⊖₁c) ⊞ (c ⊞ b) := congrArg (fun x => (⊖₁c) ⊞ x) h
  rw [← O.add_assoc, ← O.add_assoc, neg_add_cancel, zero_add, zero_add] at h1; exact h1
private theorem mul_zero (a : R) : a ⊠ Z0 = Z0 := by
  have h : (a ⊠ Z0) ⊞ (a ⊠ Z0) = (a ⊠ Z0) ⊞ Z0 := by rw [← O.left_distrib, O.add_zero, O.add_zero]
  exact add_left_cancel h
private theorem zero_mul (a : R) : Z0 ⊠ a = Z0 := by rw [O.mul_comm, mul_zero]
private theorem neg_unique {a b : R} (h : a ⊞ b = Z0) : b = ⊖₁a := by
  have h1 : a ⊞ b = a ⊞ (⊖₁a) := by rw [h, O.add_neg_cancel]
  exact add_left_cancel h1
private theorem neg_neg (a : R) : ⊖₁(⊖₁a) = a := by symm; exact neg_unique (neg_add_cancel a)
private theorem mul_neg (a b : R) : a ⊠ (⊖₁b) = ⊖₁(a ⊠ b) := by
  apply neg_unique; rw [← O.left_distrib, O.add_neg_cancel, mul_zero]
private theorem neg_mul (a b : R) : (⊖₁a) ⊠ b = ⊖₁(a ⊠ b) := by rw [O.mul_comm, mul_neg, O.mul_comm]
private theorem neg_add (a b : R) : ⊖₁(a ⊞ b) = (⊖₁a) ⊞ (⊖₁b) := by
  symm; apply neg_unique
  calc (a ⊞ b) ⊞ ((⊖₁a) ⊞ (⊖₁b))
      = a ⊞ (b ⊞ ((⊖₁b) ⊞ (⊖₁a))) := by rw [O.add_assoc, O.add_comm (⊖₁a) (⊖₁b)]
    _ = a ⊞ ((b ⊞ (⊖₁b)) ⊞ (⊖₁a)) := by rw [O.add_assoc]
    _ = a ⊞ (Z0 ⊞ (⊖₁a)) := by rw [O.add_neg_cancel]
    _ = a ⊞ (⊖₁a) := by rw [zero_add]
    _ = Z0 := O.add_neg_cancel a
private theorem sub_add_cancel (a b : R) : (a ⊟ b) ⊞ b = a := by
  rw [O.sub_eq_add_neg, O.add_assoc, neg_add_cancel, O.add_zero]
private theorem add_le_add_right {a b : R} (c : R) (h : a ≼ b) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [O.add_comm a c, O.add_comm b c]; exact O.add_le_add_left a b c h
private theorem add_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  O.le_trans _ (b ⊞ c) _ (add_le_add_right c h1) (O.add_le_add_left c d b h2)
private theorem sub_nonneg_of_le {a b : R} (h : a ≼ b) : Z0 ≼ (b ⊟ a) := by
  have h1 := add_le_add_right (⊖₁a) h; rw [O.add_neg_cancel, ← O.sub_eq_add_neg] at h1; exact h1
private theorem le_of_sub_nonneg {a b : R} (h : Z0 ≼ (b ⊟ a)) : a ≼ b := by
  have h1 := add_le_add_right a h; rw [zero_add, sub_add_cancel] at h1; exact h1
private theorem neg_le_neg {a b : R} (h : a ≼ b) : (⊖₁b) ≼ (⊖₁a) := by
  apply le_of_sub_nonneg
  have h1 := sub_nonneg_of_le h
  have eq1 : (⊖₁a) ⊟ (⊖₁b) = b ⊟ a := by rw [O.sub_eq_add_neg, neg_neg, O.add_comm, ← O.sub_eq_add_neg]
  rw [eq1]; exact h1
private theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : Z0 ≼ c) (hab : a ≼ b) :
    (c ⊠ a) ≼ (c ⊠ b) := by
  apply le_of_sub_nonneg
  have h1 : (c ⊠ b) ⊟ (c ⊠ a) = c ⊠ (b ⊟ a) := by
    rw [O.sub_eq_add_neg, ← mul_neg, ← O.left_distrib, ← O.sub_eq_add_neg]
  rw [h1]; exact O.mul_nonneg c (b ⊟ a) hc (sub_nonneg_of_le hab)
private theorem ofInt_le_ofInt {m n : Int} (h : m ≤ n) : ι m ≼ ι n := by
  apply le_of_sub_nonneg; rw [← O.ofInt_sub]; exact O.ofInt_nonneg (n - m) (Int.sub_nonneg.mpr h)
private theorem le_add_of_nonneg_left {a b c : R} (hc : Z0 ≼ c) (hab : a ≼ b) : a ≼ (c ⊞ b) := by
  have h := add_le_add hc hab; rw [zero_add] at h; exact h
private theorem le_add_of_nonneg_right {a b c : R} (hc : Z0 ≼ c) (hab : a ≼ b) : a ≼ (b ⊞ c) := by
  rw [O.add_comm b c]; exact le_add_of_nonneg_left hc hab
private theorem sq_nonneg_of_tot {a : R} (htot : Z0 ≼ a ∨ a ≼ Z0) : Z0 ≼ (a ⊠ a) := by
  cases htot with
  | inl h => exact O.mul_nonneg a a h h
  | inr h =>
    have hn : Z0 ≼ (⊖₁a) := by
      have h1 := neg_le_neg h
      have hz : ⊖₁Z0 = Z0 := by symm; exact neg_unique (O.add_zero Z0)
      rw [hz] at h1; exact h1
    have h2 := O.mul_nonneg (⊖₁a) (⊖₁a) hn hn
    rw [neg_mul, mul_neg, neg_neg] at h2; exact h2

private theorem abs_box_lower_bound (c u : Int) (x : R)
    (hLo : (⊖₁(ι u)) ≼ x) (hHi : x ≼ ι u) :
    ι (-(Int.ofNat c.natAbs * u)) ≼ (ι c ⊠ x) := by
  cases c with
  | ofNat n =>
    have hnn : Z0 ≼ ι (Int.ofNat n) := O.ofInt_nonneg (Int.ofNat n) (Int.natCast_nonneg n)
    have hm := mul_le_mul_of_nonneg_left hnn hLo
    have eqL : ι (-(Int.ofNat (Int.ofNat n).natAbs * u)) = ι (Int.ofNat n) ⊠ (⊖₁(ι u)) := by
      have hn : (Int.ofNat n).natAbs = n := rfl
      rw [hn, O.ofInt_neg, O.ofInt_mul, mul_neg]
    rw [eqL]; exact hm
  | negSucc n =>
    have hnn : Z0 ≼ ι (Int.ofNat (n + 1)) := O.ofInt_nonneg (Int.ofNat (n + 1)) (Int.natCast_nonneg (n + 1))
    have hm := mul_le_mul_of_nonneg_left hnn hHi
    have hneg := neg_le_neg hm
    have eqL : ι (-(Int.ofNat (Int.negSucc n).natAbs * u)) = ⊖₁(ι (Int.ofNat (n + 1)) ⊠ ι u) := by
      have hn : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [hn, O.ofInt_neg, O.ofInt_mul]
    have eqR : ⊖₁(ι (Int.ofNat (n + 1)) ⊠ x) = ι (Int.negSucc n) ⊠ x := by
      have hns : Int.negSucc n = -Int.ofNat (n + 1) := rfl
      rw [hns, O.ofInt_neg, neg_mul]
    rw [eqL, ← eqR]; exact hneg

end RingLemmas

/-! ### Balanced 64-Slot Binary Tree (`BTree`, Depth 6) Dual Residual Accumulator -/

inductive BTree where
  | leaf (v : Int)
  | node (l r : BTree)

def BTree.zero : Nat → BTree
  | 0 => .leaf 0
  | d + 1 => .node (BTree.zero d) (BTree.zero d)

def BTree.isFull : Nat → BTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => BTree.isFull d l ∧ BTree.isFull d r
  | _, _ => False

def BTree.subAt : Nat → Nat → BTree → Nat → Int → BTree
  | 0, _, .leaf v, _, delta => .leaf (v - delta)
  | d + 1, half, .node l r, j, delta =>
      if j < half then .node (BTree.subAt d (half / 2) l j delta) r
      else .node l (BTree.subAt d (half / 2) r (j - half) delta)
  | _, _, t, _, _ => t

def BTree.eval (R : Type) [M3Ring R] : Nat → Nat → BTree → Nat → (Nat → R) → R
  | 0, _, .leaf c, base, v => M3Ring.mul (M3Ring.ofInt c) (v base)
  | d + 1, half, .node l r, base, v =>
      M3Ring.add (BTree.eval R d (half / 2) l base v)
        (BTree.eval R d (half / 2) r (base + half) v)
  | _, _, _, _, _ => M3Ring.zero

def BTree.boundAcc : Nat → Nat → BTree → Nat → (Nat → Int) → Int
  | 0, _, .leaf c, base, u =>
      if base == 0 then c else -(Int.ofNat c.natAbs * u base)
  | d + 1, half, .node l r, base, u =>
      BTree.boundAcc d (half / 2) l base u + BTree.boundAcc d (half / 2) r (base + half) u
  | _, _, _, _, _ => 0

private theorem BTree.isFull_zero : ∀ d, BTree.isFull d (BTree.zero d)
  | 0 => trivial
  | d + 1 => ⟨BTree.isFull_zero d, BTree.isFull_zero d⟩

private theorem BTree.isFull_subAt : ∀ d half t j delta,
    BTree.isFull d t → BTree.isFull d (BTree.subAt d half t j delta)
  | 0, _, .leaf _, _, _, _ => trivial
  | d + 1, half, .node l r, j, delta, ⟨hl, hr⟩ => by
      simp only [BTree.subAt]; split
      · exact ⟨BTree.isFull_subAt d (half / 2) l j delta hl, hr⟩
      · exact ⟨hl, BTree.isFull_subAt d (half / 2) r (j - half) delta hr⟩
  | 0, _, .node _ _, _, _, h => False.elim h
  | _ + 1, _, .leaf _, _, _, h => False.elim h

private theorem BTree.eval_zero (R : Type) [O : M3Ring R] :
    ∀ d half base (v : Nat → R), BTree.eval R d half (BTree.zero d) base v = O.zero
  | 0, _, _, _ => by simp only [BTree.zero, BTree.eval]; rw [O.ofInt_zero, zero_mul]
  | d + 1, half, base, v => by
      simp only [BTree.zero, BTree.eval]
      rw [BTree.eval_zero R d (half / 2) base v, BTree.eval_zero R d (half / 2) (base + half) v, O.add_zero]

private theorem pow2_div2 (d : Nat) : (2 ^ (d + 1)) / 2 = 2 ^ d := by
  have h : 2 ^ (d + 1) = 2 ^ d * 2 := rfl
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem BTree.eval_subAt (R : Type) [O : M3Ring R] (v : Nat → R) :
    ∀ d t base j delta,
      BTree.isFull d t → j < 2 ^ d →
      O.add (BTree.eval R d (2 ^ (d - 1)) (BTree.subAt d (2 ^ (d - 1)) t j delta) base v)
            (O.mul (O.ofInt delta) (v (base + j))) =
      BTree.eval R d (2 ^ (d - 1)) t base v
  | 0, .leaf c, base, j, delta, _, hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
      simp only [BTree.subAt, BTree.eval, Nat.add_zero]
      rw [O.ofInt_sub, O.sub_eq_add_neg, right_distrib, neg_mul, O.add_assoc, neg_add_cancel, O.add_zero]
  | d + 1, .node l r, base, j, delta, ⟨hl, hr⟩, hj => by
      have hhalf : 2 ^ (d + 1 - 1) = 2 ^ d := rfl; rw [hhalf]; simp only [BTree.subAt]
      cases d with
      | zero =>
        simp only [Nat.pow_zero] at hj ⊢; split
        · rename_i hlt; simp only [BTree.eval]
          have ih := BTree.eval_subAt R v 0 l base j delta hl hlt
          have hdiv : (1 : Nat) / 2 = 0 := rfl; rw [hdiv]
          have heqL : BTree.eval R 0 0 (BTree.subAt 0 0 l j delta) base v =
              BTree.eval R 0 1 (BTree.subAt 0 1 l j delta) base v := by cases l <;> rfl
          have heqL2 : BTree.eval R 0 0 l base v = BTree.eval R 0 1 l base v := by cases l <;> rfl
          have h01 : 2 ^ (0 - 1) = 1 := rfl; rw [h01] at ih
          rw [heqL, heqL2, O.add_assoc, O.add_comm (BTree.eval R 0 0 r (base + 1) v), ← O.add_assoc, ih]
        · rename_i hge
          have hj1 : j = 1 := by
            cases j with
            | zero => exact False.elim (hge (by decide))
            | succ k =>
              cases k with
              | zero => rfl
              | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hj)
          subst hj1; simp only [BTree.eval]
          have ih := BTree.eval_subAt R v 0 r (base + 1) 0 delta hr (by decide)
          have h01 : 2 ^ (0 - 1) = 1 := rfl
          rw [h01, Nat.add_zero] at ih
          have hdiv : (1 : Nat) / 2 = 0 := rfl; rw [hdiv]
          have heqR : BTree.eval R 0 0 (BTree.subAt 0 0 r 0 delta) (base + 1) v =
              BTree.eval R 0 1 (BTree.subAt 0 1 r 0 delta) (base + 1) v := by cases r <;> rfl
          have heqR2 : BTree.eval R 0 0 r (base + 1) v = BTree.eval R 0 1 r (base + 1) v := by cases r <;> rfl
          rw [heqR, heqR2, O.add_assoc, ih]
      | succ d' =>
        have hdiv : 2 ^ (d' + 1) / 2 = 2 ^ d' := pow2_div2 d'; split
        · rename_i hlt; simp only [BTree.eval]; rw [hdiv]
          have ih := BTree.eval_subAt R v (d' + 1) l base j delta hl hlt
          simp only [Nat.add_sub_cancel] at ih
          calc O.add (O.add (BTree.eval R (d' + 1) (2 ^ d') (BTree.subAt (d' + 1) (2 ^ d') l j delta) base v)
                            (BTree.eval R (d' + 1) (2 ^ d') r (base + 2 ^ (d' + 1)) v))
                     (O.mul (O.ofInt delta) (v (base + j)))
              = O.add (O.add (BTree.eval R (d' + 1) (2 ^ d') (BTree.subAt (d' + 1) (2 ^ d') l j delta) base v)
                             (O.mul (O.ofInt delta) (v (base + j))))
                      (BTree.eval R (d' + 1) (2 ^ d') r (base + 2 ^ (d' + 1)) v) := by
                  rw [O.add_assoc, O.add_comm (BTree.eval R (d' + 1) (2 ^ d') r _ v), ← O.add_assoc]
            _ = O.add (BTree.eval R (d' + 1) (2 ^ d') l base v)
                      (BTree.eval R (d' + 1) (2 ^ d') r (base + 2 ^ (d' + 1)) v) := by rw [ih]
        · rename_i hge; simp only [BTree.eval]; rw [hdiv]
          have hle : 2 ^ (d' + 1) ≤ j := Nat.le_of_not_lt hge
          have hlt2 : j - 2 ^ (d' + 1) < 2 ^ (d' + 1) := by
            have hp : 2 ^ (d' + 1 + 1) = 2 ^ (d' + 1) + 2 ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_two]
            rw [hp] at hj; exact Nat.sub_lt_left_of_lt_add hle hj
          have ih := BTree.eval_subAt R v (d' + 1) r (base + 2 ^ (d' + 1)) (j - 2 ^ (d' + 1)) delta hr hlt2
          simp only [Nat.add_sub_cancel] at ih
          have heq : base + 2 ^ (d' + 1) + (j - 2 ^ (d' + 1)) = base + j := by
            rw [Nat.add_assoc, Nat.add_sub_of_le hle]
          rw [heq] at ih; rw [O.add_assoc, ih]
  | 0, .node _ _, _, _, _, h, _ => False.elim h
  | _ + 1, .leaf _, _, _, _, h, _ => False.elim h

private theorem BTree.boundAcc_le_eval (R : Type) [O : M3Ring R] (v : Nat → R) (u : Nat → Int)
    (h0 : v 0 = O.one)
    (hBox : ∀ j, 1 ≤ j → j < 64 →
      O.le (O.neg (O.ofInt (u j))) (v j) ∧ O.le (v j) (O.ofInt (u j))) :
    ∀ d t base,
      BTree.isFull d t → base + 2 ^ d ≤ 64 →
      O.le (O.ofInt (BTree.boundAcc d (2 ^ (d - 1)) t base u))
           (BTree.eval R d (2 ^ (d - 1)) t base v)
  | 0, .leaf c, base, _, hle => by
      simp only [BTree.boundAcc, BTree.eval]
      cases base with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte]; rw [h0, O.mul_one]; exact O.le_refl _
      | succ k =>
        have hne : ((k + 1) == 0) = false := rfl; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hLo, hHi⟩ := hBox (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hle
        exact abs_box_lower_bound c (u (k + 1)) (v (k + 1)) hLo hHi
  | d + 1, .node l r, base, ⟨hl, hr⟩, hle => by
      have hhalf : 2 ^ (d + 1 - 1) = 2 ^ d := rfl; rw [hhalf]; simp only [BTree.boundAcc, BTree.eval]
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      have hleL : base + 2 ^ d ≤ 64 := Nat.le_trans (Nat.add_le_add_left (by rw [hp]; exact Nat.le_add_right _ _) base) hle
      have hleR : (base + 2 ^ d) + 2 ^ d ≤ 64 := by rw [Nat.add_assoc, ← hp]; exact hle
      cases d with
      | zero =>
        simp only [Nat.pow_zero]
        have hdiv : (1 : Nat) / 2 = 0 := rfl; rw [hdiv, O.ofInt_add]
        have hbL : BTree.boundAcc 0 0 l base u = BTree.boundAcc 0 1 l base u := by cases l <;> rfl
        have heL : BTree.eval R 0 0 l base v = BTree.eval R 0 1 l base v := by cases l <;> rfl
        have hbR : BTree.boundAcc 0 0 r (base + 1) u = BTree.boundAcc 0 1 r (base + 1) u := by cases r <;> rfl
        have heR : BTree.eval R 0 0 r (base + 1) v = BTree.eval R 0 1 r (base + 1) v := by cases r <;> rfl
        rw [hbL, heL, hbR, heR]
        have ihL : O.le (O.ofInt (BTree.boundAcc 0 1 l base u)) (BTree.eval R 0 1 l base v) :=
          BTree.boundAcc_le_eval R v u h0 hBox 0 l base hl hleL
        have ihR : O.le (O.ofInt (BTree.boundAcc 0 1 r (base + 1) u)) (BTree.eval R 0 1 r (base + 1) v) :=
          BTree.boundAcc_le_eval R v u h0 hBox 0 r (base + 1) hr hleR
        exact add_le_add ihL ihR
      | succ d' =>
        have hdiv : 2 ^ (d' + 1) / 2 = 2 ^ d' := pow2_div2 d'; rw [hdiv, O.ofInt_add]
        have ihL := BTree.boundAcc_le_eval R v u h0 hBox (d' + 1) l base hl hleL
        have ihR := BTree.boundAcc_le_eval R v u h0 hBox (d' + 1) r (base + 2 ^ (d' + 1)) hr hleR
        simp only [Nat.add_sub_cancel] at ihL ihR; exact add_le_add ihL ihR
  | 0, .node _ _, _, h, _ => False.elim h
  | _ + 1, .leaf _, _, h, _ => False.elim h

def getI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getI xs n

abbrev LinTerms := List (Nat × Int)
abbrev BlkTerms := List (Nat × Nat × Nat × Int)

def symTerm (r c j : Nat) (f : Int) : BlkTerms :=
  if r == c then [(r, c, j, f)] else [(r, c, j, f), (c, r, j, f)]

def dotCols (cols : List (List Int)) (r c : Nat) : Int :=
  cols.foldl (fun acc col => acc + getI col r * getI col c) 0

def evalLin (R : Type) [O : M3Ring R] : LinTerms → (Nat → R) → R
  | [], _ => O.zero
  | (j, a) :: rest, v => O.add (O.mul (O.ofInt a) (v j)) (evalLin R rest v)

def evalQuad (R : Type) [O : M3Ring R] (blk : BlkTerms) (col : List Int) (v : Nat → R) : R :=
  match blk with
  | [] => O.zero
  | (r, c, j, f) :: rest =>
      O.add (O.mul (O.ofInt (getI col r * getI col c * f)) (v j)) (evalQuad R rest col v)

def evalQuadCols (R : Type) [O : M3Ring R] (blk : BlkTerms) : List (List Int) → (Nat → R) → R
  | [], _ => O.zero
  | col :: cols, v => O.add (evalQuad R blk col v) (evalQuadCols R blk cols v)

def subLin (t : BTree) (scale : Int) : LinTerms → BTree
  | [] => t
  | (j, a) :: rest => subLin (BTree.subAt 6 32 t j (scale * a)) scale rest

def subEqs (t : BTree) : List LinTerms → List Int → BTree
  | eq :: eqs, lam :: lams => subEqs (subLin t lam eq) eqs lams
  | _, _ => t

def subBlk (t : BTree) (cols : List (List Int)) : BlkTerms → BTree
  | [] => t
  | (r, c, j, f) :: rest =>
      let z := dotCols cols r c
      let t' := if z == 0 then t else BTree.subAt 6 32 t j (z * f)
      subBlk t' cols rest

def subBlks (t : BTree) : List BlkTerms → List (List (List Int)) → BTree
  | blk :: blks, cols :: colss => subBlks (subBlk t cols blk) blks colss
  | _, _ => t

def SM_INT  : Int := 72000
def QL2_INT : Int := 2500000000
def DEN_INT : Int := 180000000000000

def certBound (obj : LinTerms) (eqs : List LinTerms) (blks : List BlkTerms)
    (lam : List Int) (colss : List (List (List Int))) (u : Nat → Int) : Int :=
  let t0 := subLin (BTree.zero 6) (-QL2_INT) obj
  let t1 := subBlks t0 blks colss
  let t2 := subEqs t1 eqs lam
  BTree.boundAcc 6 32 t2 0 u

def checkDualCert (obj : LinTerms) (eqs : List LinTerms) (blks : List BlkTerms)
    (lam : List Int) (colss : List (List (List Int))) (u : Nat → Int) (boundNum : Int) : Bool :=
  (lam.length == eqs.length) &&
  (colss.length == blks.length) &&
  decide (boundNum ≤ certBound obj eqs blks lam colss u)

private theorem isFull_subLin : ∀ t s terms, BTree.isFull 6 t → BTree.isFull 6 (subLin t s terms)
  | _, _, [], ht => ht
  | t, s, (j, a) :: rest, ht => isFull_subLin _ s rest (BTree.isFull_subAt 6 32 t j (s * a) ht)

private theorem isFull_subEqs : ∀ t eqs lams, BTree.isFull 6 t → BTree.isFull 6 (subEqs t eqs lams)
  | _, [], _, ht => ht
  | _, _ :: _, [], ht => ht
  | t, eq :: eqs, lam :: lams, ht => isFull_subEqs _ eqs lams (isFull_subLin t lam eq ht)

private theorem isFull_subBlk : ∀ t cols blk, BTree.isFull 6 t → BTree.isFull 6 (subBlk t cols blk)
  | _, _, [], ht => ht
  | t, cols, (r, c, j, f) :: rest, ht => by
      simp only [subBlk]; split
      · exact isFull_subBlk t cols rest ht
      · exact isFull_subBlk _ cols rest (BTree.isFull_subAt 6 32 t j _ ht)

private theorem isFull_subBlks : ∀ t blks colss, BTree.isFull 6 t → BTree.isFull 6 (subBlks t blks colss)
  | _, [], _, ht => ht
  | _, _ :: _, [], ht => ht
  | t, blk :: blks, cols :: colss, ht => isFull_subBlks _ blks colss (isFull_subBlk t cols blk ht)

private theorem eval_subLin (R : Type) [O : M3Ring R] (v : Nat → R) :
    ∀ t (s : Int) (terms : LinTerms),
      BTree.isFull 6 t → (∀ p ∈ terms, p.1 < 64) →
      O.add (BTree.eval R 6 32 (subLin t s terms) 0 v)
            (O.mul (O.ofInt s) (evalLin R terms v)) =
      BTree.eval R 6 32 t 0 v
  | t, s, [], _, _ => by simp only [subLin, evalLin]; rw [mul_zero, O.add_zero]
  | t, s, (j, a) :: rest, ht, hidx => by
      have hj : j < 64 := hidx (j, a) (List.Mem.head rest)
      have hrest : ∀ p ∈ rest, p.1 < 64 := fun p hp => hidx p (List.Mem.tail _ hp)
      have ht' := BTree.isFull_subAt 6 32 t j (s * a) ht
      have ih := eval_subLin R v (BTree.subAt 6 32 t j (s * a)) s rest ht' hrest
      have h1 := BTree.eval_subAt R v 6 t 0 j (s * a) ht hj
      simp only [Nat.zero_add] at h1; simp only [subLin, evalLin]
      calc O.add (BTree.eval R 6 32 (subLin (BTree.subAt 6 32 t j (s * a)) s rest) 0 v)
                 (O.mul (O.ofInt s) (O.add (O.mul (O.ofInt a) (v j)) (evalLin R rest v)))
          = O.add (O.add (BTree.eval R 6 32 (subLin (BTree.subAt 6 32 t j (s * a)) s rest) 0 v)
                         (O.mul (O.ofInt s) (evalLin R rest v)))
                  (O.mul (O.ofInt (s * a)) (v j)) := by
              rw [O.left_distrib, O.add_comm (O.mul (O.ofInt s) (O.mul (O.ofInt a) (v j))),
                  ← O.add_assoc, O.ofInt_mul, O.mul_assoc]
        _ = O.add (BTree.eval R 6 32 (BTree.subAt 6 32 t j (s * a)) 0 v)
                  (O.mul (O.ofInt (s * a)) (v j)) := by rw [ih]
        _ = BTree.eval R 6 32 t 0 v := h1

private theorem eval_subEqs (R : Type) [O : M3Ring R] (v : Nat → R) :
    ∀ t eqs lams,
      BTree.isFull 6 t →
      (∀ eq ∈ eqs, ∀ p ∈ eq, p.1 < 64) →
      (∀ eq ∈ eqs, evalLin R eq v = O.zero) →
      BTree.eval R 6 32 (subEqs t eqs lams) 0 v = BTree.eval R 6 32 t 0 v
  | _, [], _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _ => rfl
  | t, eq :: eqs, lam :: lams, ht, hidx, heqs => by
      have heq0 : evalLin R eq v = O.zero := heqs eq (List.Mem.head eqs)
      have h1 := eval_subLin R v t lam eq ht (hidx eq (List.Mem.head eqs))
      rw [heq0, mul_zero, O.add_zero] at h1
      have ih := eval_subEqs R v (subLin t lam eq) eqs lams
        (isFull_subLin t lam eq ht)
        (fun e he => hidx e (List.Mem.tail _ he))
        (fun e he => heqs e (List.Mem.tail _ he))
      rw [subEqs, ih, h1]

private theorem dotCols_foldl_shift (r c : Nat) :
    ∀ (cols : List (List Int)) (init : Int),
      cols.foldl (fun acc col => acc + getI col r * getI col c) init =
      init + cols.foldl (fun acc col => acc + getI col r * getI col c) 0
  | [], init => by simp
  | col :: cols, init => by
      simp only [List.foldl]
      rw [dotCols_foldl_shift r c cols (init + getI col r * getI col c),
          dotCols_foldl_shift r c cols (0 + getI col r * getI col c), Int.zero_add, Int.add_assoc]

private theorem dotCols_cons (col : List Int) (cols : List (List Int)) (r c : Nat) :
    dotCols (col :: cols) r c = getI col r * getI col c + dotCols cols r c := by
  simp only [dotCols, List.foldl]; rw [Int.zero_add, dotCols_foldl_shift r c cols]

private theorem evalBlkDot_eq_evalQuadCols (R : Type) [O : M3Ring R] (v : Nat → R)
    (blk : BlkTerms) :
    ∀ cols t,
      BTree.isFull 6 t → (∀ p ∈ blk, p.2.2.1 < 64) →
      O.add (BTree.eval R 6 32 (subBlk t cols blk) 0 v) (evalQuadCols R blk cols v) =
      BTree.eval R 6 32 t 0 v := by
  suffices hStep : ∀ (blk : BlkTerms) (cols : List (List Int)),
      ∀ (t : BTree), BTree.isFull 6 t → (∀ p ∈ blk, p.2.2.1 < 64) →
      O.add (BTree.eval R 6 32 (subBlk t cols blk) 0 v) (evalQuadCols R blk cols v) =
      BTree.eval R 6 32 t 0 v by
    intro cols t ht hidx; exact hStep blk cols t ht hidx
  intro blk
  induction blk with
  | nil =>
    intro cols t _ _
    have hq0 : ∀ cs, evalQuadCols R [] cs v = O.zero := by
      intro cs; induction cs with
      | nil => rfl
      | cons _ rest ih => simp only [evalQuadCols, evalQuad, ih, O.add_zero]
    simp only [subBlk, hq0, O.add_zero]
  | cons entry rest ih =>
    rcases entry with ⟨r, c, j, f⟩
    intro cols t ht hidx
    have hj : j < 64 := hidx (r, c, j, f) (List.Mem.head rest)
    have hrest : ∀ p ∈ rest, p.2.2.1 < 64 := fun p hp => hidx p (List.Mem.tail _ hp)
    have hSplit : ∀ cs, evalQuadCols R ((r, c, j, f) :: rest) cs v =
        O.add (O.mul (O.ofInt (dotCols cs r c * f)) (v j)) (evalQuadCols R rest cs v) := by
      intro cs
      induction cs with
      | nil => simp only [evalQuadCols, dotCols, List.foldl, Int.zero_mul, O.ofInt_zero, zero_mul, O.add_zero]
      | cons col cs' ihc =>
        simp only [evalQuadCols, evalQuad]
        rw [ihc, dotCols_cons, Int.add_mul, O.ofInt_add, right_distrib]
        rw [O.add_assoc, ← O.add_assoc (evalQuad R rest col v),
            O.add_comm (evalQuad R rest col v), O.add_assoc (O.mul (O.ofInt (dotCols cs' r c * f)) (v j)),
            ← O.add_assoc]
    rw [hSplit cols]; simp only [subBlk]; split
    · rename_i hz
      have hz0 : dotCols cols r c = 0 := beq_iff_eq.mp hz
      rw [hz0, Int.zero_mul, O.ofInt_zero, zero_mul, zero_add]; exact ih cols t ht hrest
    · have ht' := BTree.isFull_subAt 6 32 t j (dotCols cols r c * f) ht
      have h1 := BTree.eval_subAt R v 6 t 0 j (dotCols cols r c * f) ht hj
      simp only [Nat.zero_add] at h1
      have h2 := ih cols (BTree.subAt 6 32 t j (dotCols cols r c * f)) ht' hrest
      calc O.add (BTree.eval R 6 32 (subBlk (BTree.subAt 6 32 t j (dotCols cols r c * f)) cols rest) 0 v)
                 (O.add (O.mul (O.ofInt (dotCols cols r c * f)) (v j)) (evalQuadCols R rest cols v))
          = O.add (O.add (BTree.eval R 6 32 (subBlk (BTree.subAt 6 32 t j (dotCols cols r c * f)) cols rest) 0 v)
                         (evalQuadCols R rest cols v))
                  (O.mul (O.ofInt (dotCols cols r c * f)) (v j)) := by
              rw [O.add_comm (O.mul (O.ofInt (dotCols cols r c * f)) (v j)), ← O.add_assoc]
        _ = O.add (BTree.eval R 6 32 (BTree.subAt 6 32 t j (dotCols cols r c * f)) 0 v)
                  (O.mul (O.ofInt (dotCols cols r c * f)) (v j)) := by rw [h2]
        _ = BTree.eval R 6 32 t 0 v := h1

private theorem evalQuadCols_nonneg (R : Type) [O : M3Ring R] (v : Nat → R)
    (blk : BlkTerms) (hPSD : ∀ col : List Int, O.le O.zero (evalQuad R blk col v)) :
    ∀ cols, O.le O.zero (evalQuadCols R blk cols v)
  | [] => O.le_refl O.zero
  | col :: cols => by
      simp only [evalQuadCols]
      have h3 := add_le_add (hPSD col) (evalQuadCols_nonneg R v blk hPSD cols)
      rw [O.add_zero] at h3; exact h3

private theorem eval_subBlks_le (R : Type) [O : M3Ring R] (v : Nat → R) :
    ∀ t blks colss,
      BTree.isFull 6 t →
      (∀ blk ∈ blks, ∀ p ∈ blk, p.2.2.1 < 64) →
      (∀ blk ∈ blks, ∀ col : List Int, O.le O.zero (evalQuad R blk col v)) →
      O.le (BTree.eval R 6 32 (subBlks t blks colss) 0 v) (BTree.eval R 6 32 t 0 v)
  | _, [], _, _, _, _ => O.le_refl _
  | _, _ :: _, [], _, _, _ => O.le_refl _
  | t, blk :: blks, cols :: colss, ht, hidx, hPSD => by
      have h1 := evalBlkDot_eq_evalQuadCols R v blk cols t ht (hidx blk (List.Mem.head blks))
      have hnn := evalQuadCols_nonneg R v blk (hPSD blk (List.Mem.head blks)) cols
      have hle1 : O.le (BTree.eval R 6 32 (subBlk t cols blk) 0 v) (BTree.eval R 6 32 t 0 v) := by
        rw [← h1]; exact le_add_of_nonneg_right hnn (O.le_refl _)
      have ih := eval_subBlks_le R v (subBlk t cols blk) blks colss
        (isFull_subBlk t cols blk ht)
        (fun b hb => hidx b (List.Mem.tail _ hb))
        (fun b hb => hPSD b (List.Mem.tail _ hb))
      exact O.le_trans _ _ _ ih hle1

/-- **Theorem 01 (Universal 64-Slot Master Dual-SOS Soundness Theorem):**
    Over ANY ordered commutative ring `R` (in particular `ℝ` or `ℚ`) and ANY feasible
    expectation functional `v : Nat → R`, if the integer Cholesky dual SOS certificate passes
    `checkDualCert`, then unconditionally `boundNum ≤ QL2_INT * evalLin R obj v`. -/
theorem thm_01_master_dual_sos_soundness_64
    (R : Type) [O : M3Ring R]
    (v : Nat → R) (u : Nat → Int)
    (obj : LinTerms) (eqs : List LinTerms) (blks : List BlkTerms)
    (lam : List Int) (colss : List (List (List Int))) (boundNum : Int)
    (hObjIdx : ∀ p ∈ obj, p.1 < 64)
    (hEqIdx  : ∀ eq ∈ eqs, ∀ p ∈ eq, p.1 < 64)
    (hBlkIdx : ∀ blk ∈ blks, ∀ t ∈ blk, t.2.2.1 < 64)
    (h0 : v 0 = O.one)
    (hBox : ∀ j, 1 ≤ j → j < 64 →
        O.le (O.neg (O.ofInt (u j))) (v j) ∧ O.le (v j) (O.ofInt (u j)))
    (hEqs : ∀ eq ∈ eqs, evalLin R eq v = O.zero)
    (hPSD : ∀ blk ∈ blks, ∀ col : List Int, O.le O.zero (evalQuad R blk col v))
    (hCert : checkDualCert obj eqs blks lam colss u boundNum = true) :
    O.le (O.ofInt boundNum) (O.mul (O.ofInt QL2_INT) (evalLin R obj v)) := by
  simp only [checkDualCert, Bool.and_eq_true, decide_eq_true_eq] at hCert
  have hBnd : boundNum ≤ certBound obj eqs blks lam colss u := hCert.2
  let t0 := subLin (BTree.zero 6) (-QL2_INT) obj
  let t1 := subBlks t0 blks colss
  let t2 := subEqs t1 eqs lam
  have ht0Full : BTree.isFull 6 t0 := isFull_subLin _ _ _ (BTree.isFull_zero 6)
  have ht1Full : BTree.isFull 6 t1 := isFull_subBlks _ _ _ ht0Full
  have ht2Full : BTree.isFull 6 t2 := isFull_subEqs _ _ _ ht1Full
  have hStep0 : BTree.eval R 6 32 t0 0 v = O.mul (O.ofInt QL2_INT) (evalLin R obj v) := by
    have h := eval_subLin R v (BTree.zero 6) (-QL2_INT) obj (BTree.isFull_zero 6) hObjIdx
    rw [BTree.eval_zero, O.ofInt_neg, neg_mul] at h
    have h2 : O.add (O.add (BTree.eval R 6 32 t0 0 v) (O.neg (O.mul (O.ofInt QL2_INT) (evalLin R obj v))))
                    (O.mul (O.ofInt QL2_INT) (evalLin R obj v)) =
              O.add O.zero (O.mul (O.ofInt QL2_INT) (evalLin R obj v)) :=
      congrArg (fun x => O.add x (O.mul (O.ofInt QL2_INT) (evalLin R obj v))) h
    rw [O.add_assoc, neg_add_cancel, O.add_zero, zero_add] at h2; exact h2
  have hStep1 := eval_subBlks_le R v t0 blks colss ht0Full hBlkIdx hPSD
  have hStep2 := eval_subEqs R v t1 eqs lam ht1Full hEqIdx hEqs
  have hStep3 : O.le (O.ofInt (BTree.boundAcc 6 32 t2 0 u)) (BTree.eval R 6 32 t2 0 v) :=
    BTree.boundAcc_le_eval R v u h0 hBox 6 t2 0 ht2Full (by decide)
  have hStep4 : O.le (O.ofInt boundNum) (O.ofInt (BTree.boundAcc 6 32 t2 0 u)) := ofInt_le_ofInt hBnd
  rw [hStep2] at hStep3
  have h31 := O.le_trans _ _ _ hStep3 hStep1
  rw [hStep0] at h31
  exact O.le_trans _ _ _ hStep4 h31


/-- Canonical Mathlib `ℝ` instance of `M3Ring`. -/
noncomputable instance instM3RingReal : M3Ring ℝ where
  zero := (0 : ℝ)
  one := (1 : ℝ)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := Neg.neg
  le := (· ≤ ·)
  ofInt := fun m => (m : ℝ)
  add_comm := add_comm
  add_assoc := add_assoc
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  mul_one := mul_one
  left_distrib := mul_add
  ofInt_zero := Int.cast_zero
  ofInt_one := Int.cast_one
  ofInt_add := Int.cast_add
  ofInt_sub := Int.cast_sub
  ofInt_mul := Int.cast_mul
  ofInt_neg := Int.cast_neg
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  add_le_add_left := fun _ _ c h => _root_.add_le_add (le_refl c) h
  mul_nonneg := fun _ _ ha hb => mul_nonneg ha hb
  ofInt_nonneg := fun _ h => by exact_mod_cast h

/-! ## Section 2: `SysM3Torus` (Zero-Diagonal-RP, `M_0 + R_ext ⪰ 0`) & `SysM3InfVol` (`R_ext ⪰ 0`) -/

def momIdx (a b2 : Nat) : Nat :=
  match b2 with
  | 0 => match a with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 6 | 5 => 9 | _ => 12
  | 2 => match a with | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 10 | _ => 13
  | 4 => match a with | 0 => 8 | 1 => 11 | _ => 14
  | _ => 15

def rExtVar (r c : Nat) : Nat :=
  let rr := if r ≤ c then r else c
  let cc := if r ≤ c then c else r
  16 + (rr * (11 - rr)) / 2 + cc

def boxBoundM3 (j : Nat) : Int := if j < 16 then 1 else 5

def mkK2 (r c a b2 : Nat) (m : Int) : BlkTerms :=
  symTerm r c (momIdx a b2) ((m * SM_INT) / 2) ++
  symTerm r c (momIdx (a + 1) b2) (m * SM_INT) ++
  symTerm r c (momIdx (a + 2) b2) (-(3 * m * SM_INT) / 2) ++
  symTerm r c (momIdx a (b2 + 2)) ((m * SM_INT) / 2)

def mkEKy (r c a b2 : Nat) (m : Int) : BlkTerms :=
  symTerm r c (momIdx a (b2 + 2)) (m * SM_INT) ++
  symTerm r c (momIdx (a + 1) (b2 + 2)) (2 * m * SM_INT)

def mkE2y2 (r c a b2 : Nat) (m : Int) : BlkTerms :=
  symTerm r c (momIdx a (b2 + 2)) ((m * SM_INT) / 2) ++
  symTerm r c (momIdx (a + 1) (b2 + 2)) (-(m * SM_INT)) ++
  symTerm r c (momIdx (a + 2) (b2 + 2)) ((m * SM_INT) / 2) ++
  symTerm r c (momIdx a (b2 + 4)) (-(3 * m * SM_INT) / 2)

def mkM0_6x6 (m : Int) : BlkTerms :=
  mkK2 0 0 0 0 m ++ mkK2 0 1 1 0 m ++ mkK2 0 3 2 0 m ++ mkK2 0 4 0 2 m ++
  mkK2 1 1 2 0 m ++ mkK2 1 3 3 0 m ++ mkK2 1 4 1 2 m ++ mkK2 3 3 4 0 m ++
  mkK2 3 4 2 2 m ++ mkK2 4 4 0 4 m ++
  mkEKy 0 2 0 0 m ++ mkEKy 0 5 1 0 m ++ mkEKy 1 2 1 0 m ++ mkEKy 1 5 2 0 m ++
  mkEKy 2 3 2 0 m ++ mkEKy 3 5 3 0 m ++ mkEKy 2 4 0 2 m ++ mkEKy 4 5 1 2 m ++
  mkE2y2 2 2 0 0 m ++ mkE2y2 2 5 1 0 m ++ mkE2y2 5 5 2 0 m

def mkD4 (r c a b2 : Nat) : BlkTerms :=
  symTerm r c (momIdx a b2) SM_INT ++
  symTerm r c (momIdx (a + 2) b2) (-6 * SM_INT) ++
  symTerm r c (momIdx a (b2 + 2)) (-6 * SM_INT) ++
  symTerm r c (momIdx (a + 3) b2) (8 * SM_INT) ++
  symTerm r c (momIdx (a + 1) (b2 + 2)) (-24 * SM_INT) ++
  symTerm r c (momIdx (a + 4) b2) (-3 * SM_INT) ++
  symTerm r c (momIdx (a + 2) (b2 + 2)) (-6 * SM_INT) ++
  symTerm r c (momIdx a (b2 + 4)) (-3 * SM_INT)

def mkGramBlk (bas : List (Nat × Nat)) (poly : List (Int × Nat × Nat)) : BlkTerms :=
  let n := bas.length
  (List.range n).flatMap fun i =>
    let (a1, b1) := bas.getD i (0, 0)
    (List.range (i + 1)).flatMap fun j =>
      let (a2, b2) := bas.getD j (0, 0)
      poly.flatMap fun (cf, pa, pb) => symTerm i j (momIdx (a1 + a2 + pa) (b1 + b2 + pb)) cf

def steinerBlksM3 : List BlkTerms :=
  let e6 := [(0,0),(1,0),(2,0),(0,2),(3,0),(1,2)]
  let e4 := [(0,0),(1,0),(2,0),(0,2)]
  let o4 := [(0,1),(1,1),(2,1),(0,3)]
  let o2 := [(0,1),(1,1)]
  let p1 := [(SM_INT, 0, 0)]
  let p2 := [(SM_INT, 0, 0), (-SM_INT, 1, 0)]
  let p3 := [(SM_INT / 2, 0, 0), (SM_INT, 1, 0)]
  let p4 := [(SM_INT, 0, 0), (-2 * SM_INT, 1, 0), (SM_INT, 2, 0), (-3 * SM_INT, 0, 2)]
  let p5 := [(SM_INT, 0, 0), (-SM_INT, 2, 0), (-SM_INT, 0, 2)]
  let b6 := mkD4 0 0 0 0 ++ mkD4 0 1 1 0 ++ mkD4 1 1 2 0
  let b6o := mkD4 0 0 0 2
  [mkGramBlk e6 p1, mkGramBlk e4 p2, mkGramBlk e4 p3, mkGramBlk e4 p4, mkGramBlk e4 p5,
   mkGramBlk o4 p1, mkGramBlk o2 p2, mkGramBlk o2 p3, mkGramBlk o2 p4, mkGramBlk o2 p5,
   b6, b6o]

/-- True Zero-Diagonal-RP periodic-torus `R_ext` blocks: `M_0 + R_ext ⪰ 0` and `5 M_0 - R_ext ⪰ 0`. -/
def rExtBlksM3Torus : List BlkTerms :=
  let br1 := mkM0_6x6 1 ++ (List.range 6).flatMap fun i =>
    (List.range (i + 1)).flatMap fun j => symTerm i j (rExtVar i j) SM_INT
  let bm5 := mkM0_6x6 5 ++ (List.range 6).flatMap fun i =>
    (List.range (i + 1)).flatMap fun j => symTerm i j (rExtVar i j) (-SM_INT)
  [br1, bm5]

/-- Paper `#398` infinite-volume / `[-N, N]^4` `R_ext` blocks: `R_ext ⪰ 0` and `5 M_0 - R_ext ⪰ 0`. -/
def rExtBlksM3InfVol : List BlkTerms :=
  let br1 := (List.range 6).flatMap fun i =>
    (List.range (i + 1)).flatMap fun j => symTerm i j (rExtVar i j) SM_INT
  let bm5 := mkM0_6x6 5 ++ (List.range 6).flatMap fun i =>
    (List.range (i + 1)).flatMap fun j => symTerm i j (rExtVar i j) (-SM_INT)
  [br1, bm5]

def sysM3Eqs (bcent : Nat) : List LinTerms :=
  let bS : Int := (SM_INT * Int.ofNat bcent) / 100
  [[(0, -bS / 2), (1, 8 * SM_INT - bS), (2, (3 * bS) / 2), (3, -bS / 2), (rExtVar 0 0, -bS)],
   [(0, -SM_INT / 2), (1, -SM_INT - bS / 2), (2, (19 * SM_INT) / 2 - bS), (3, -SM_INT / 2),
    (4, (3 * bS) / 2), (5, -bS / 2), (rExtVar 0 1, -bS)],
   [(0, SM_INT / 2), (1, -SM_INT), (2, SM_INT / 2), (3, -(19 * SM_INT) / 2 - bS),
    (5, -2 * bS), (rExtVar 0 2, -bS)],
   [(1, -SM_INT), (2, -2 * SM_INT - bS / 2), (4, 11 * SM_INT - bS), (5, -SM_INT),
    (6, (3 * bS) / 2), (7, -bS / 2), (rExtVar 0 3, -bS)],
   [(3, 2 * SM_INT - bS / 2), (5, 12 * SM_INT - bS), (7, (3 * bS) / 2), (8, -bS / 2),
    (rExtVar 0 4, -bS)],
   [(1, SM_INT / 2), (2, -SM_INT), (3, -SM_INT), (4, SM_INT / 2),
    (5, -(23 * SM_INT) / 2 - bS), (7, -2 * bS), (rExtVar 0 5, -bS)]]

def sysM3ExtraBlks (bcent : Nat) (cCstS cSlpS b1S aS bS : Int) : List BlkTerms :=
  let bS_val : Int := (SM_INT * Int.ofNat bcent) / 100
  let brp : BlkTerms := (if cCstS > 0 then [(0, 0, 0, cCstS)] else []) ++
    [(0, 0, 1, cSlpS), (0, 0, rExtVar 0 0, -SM_INT)]
  let brm : BlkTerms := (if cCstS > 0 then [(0, 0, 0, cCstS)] else []) ++
    [(0, 0, 1, cSlpS), (0, 0, rExtVar 0 0, SM_INT)]
  let mkSchur (rCol momV : Nat) (isE : Bool) : BlkTerms :=
    let c11 := if isE then (1, (40 * bS_val) / 9)
               else if b1S > 0 then (0, (15 * b1S) / 4) else (1, (7 * bS_val) / 2)
    [(0, 0, momV, (15 * SM_INT) / 4)] ++ symTerm 0 1 (rExtVar 0 rCol) SM_INT ++ [(1, 1, c11.1, c11.2)]
  let schurs := [mkSchur 1 2 false, mkSchur 2 3 true, mkSchur 3 6 false, mkSchur 4 8 false, mkSchur 5 7 true]
  let slices := if bS > 0 then [[(0, 0, 0, -aS), (0, 0, 1, SM_INT)], [(0, 0, 0, bS), (0, 0, 1, -SM_INT)]] else []
  [brp, brm] ++ schurs ++ slices

def sysM3TorusBlks (bcent : Nat) (cCstS cSlpS b1S aS bS : Int) : List BlkTerms :=
  steinerBlksM3 ++ rExtBlksM3Torus ++ sysM3ExtraBlks bcent cCstS cSlpS b1S aS bS

def sysM3InfVolBlks (bcent : Nat) (cCstS cSlpS b1S aS bS : Int) : List BlkTerms :=
  steinerBlksM3 ++ rExtBlksM3InfVol ++ sysM3ExtraBlks bcent cCstS cSlpS b1S aS bS

def objP3Lo : LinTerms := [(1, SM_INT)]
def objP3Hi : LinTerms := [(1, -SM_INT)]
def objEk0Hi : LinTerms := [(0, -SM_INT / 2), (1, -SM_INT), (2, (3 * SM_INT) / 2), (3, -SM_INT / 2)]
def objEk02Hi : LinTerms :=
  [(0, -SM_INT / 4), (1, -SM_INT), (2, SM_INT / 2), (3, -SM_INT / 2), (4, 3 * SM_INT),
   (5, -SM_INT), (6, -(9 * SM_INT) / 4), (7, (3 * SM_INT) / 2), (8, -SM_INT / 4)]

def objGapM3 (isR1 : Bool) (kU aS bS b1S cinvS cb1S rad0S rad1S : Int) : LinTerms :=
  let aU := aS / 120
  let bU := bS / 120
  let abLoS := (kU * aU * bU) / 600
  let abSumS := kU * (aU + bU)
  let kS := 600 * kU
  let wVkS := SM_INT + cinvS
  let cK0S := if isR1 then (5 * SM_INT) / 36 else (5 * SM_INT) / 72
  let vCstS := if isR1
    then cK0S / 2 + (5 * rad0S) / 2 + (405 * b1S) / 32 + cb1S
    else cK0S / 2 + (5 * rad0S) / 4 + (855 * b1S) / 64 + cb1S
  let c1 := if isR1 then -abSumS - cK0S - (5 * rad1S) / 2 else -abSumS - cK0S - (5 * rad1S) / 4
  [(0, abLoS - vCstS), (1, c1), (2, kS - wVkS + (3 * cK0S) / 2), (3, -cK0S / 2),
   (4, 3 * wVkS), (5, -wVkS), (6, -(9 * wVkS) / 4), (7, (3 * wVkS) / 2), (8, -wVkS / 4)]

structure FeasibleSysM3Torus (R : Type) [O : M3Ring R]
    (bcent : Nat) (cCstS cSlpS b1S aS bS : Int) (v : Nat → R) : Prop where
  h0 : v 0 = O.one
  hBox : ∀ j, 1 ≤ j → j < 64 →
      O.le (O.neg (O.ofInt (boxBoundM3 j))) (v j) ∧ O.le (v j) (O.ofInt (boxBoundM3 j))
  hEqs : ∀ eq ∈ sysM3Eqs bcent, evalLin R eq v = O.zero
  hPSD : ∀ blk ∈ sysM3TorusBlks bcent cCstS cSlpS b1S aS bS,
      ∀ col : List Int, O.le O.zero (evalQuad R blk col v)

structure FeasibleSysM3InfVol (R : Type) [O : M3Ring R]
    (bcent : Nat) (cCstS cSlpS b1S aS bS : Int) (v : Nat → R) : Prop where
  h0 : v 0 = O.one
  hBox : ∀ j, 1 ≤ j → j < 64 →
      O.le (O.neg (O.ofInt (boxBoundM3 j))) (v j) ∧ O.le (v j) (O.ofInt (boxBoundM3 j))
  hEqs : ∀ eq ∈ sysM3Eqs bcent, evalLin R eq v = O.zero
  hPSD : ∀ blk ∈ sysM3InfVolBlks bcent cCstS cSlpS b1S aS bS,
      ∀ col : List Int, O.le O.zero (evalQuad R blk col v)

theorem sysM3Torus_apply_cert (R : Type) [O : M3Ring R]
    (bcent : Nat) (cCstS cSlpS b1S aS bS : Int) (v : Nat → R)
    (hF : FeasibleSysM3Torus R bcent cCstS cSlpS b1S aS bS v)
    (obj : LinTerms) (lam : List Int) (colss : List (List (List Int))) (bnd : Int)
    (hObjIdx : ∀ p ∈ obj, p.1 < 64)
    (hEqIdx : ∀ eq ∈ sysM3Eqs bcent, ∀ p ∈ eq, p.1 < 64)
    (hBlkIdx : ∀ blk ∈ sysM3TorusBlks bcent cCstS cSlpS b1S aS bS, ∀ t ∈ blk, t.2.2.1 < 64)
    (hCert : checkDualCert obj (sysM3Eqs bcent) (sysM3TorusBlks bcent cCstS cSlpS b1S aS bS) lam colss boxBoundM3 bnd = true) :
    O.le (O.ofInt bnd) (O.mul (O.ofInt QL2_INT) (evalLin R obj v)) :=
  thm_01_master_dual_sos_soundness_64 R v boxBoundM3 obj (sysM3Eqs bcent)
    (sysM3TorusBlks bcent cCstS cSlpS b1S aS bS) lam colss bnd
    hObjIdx hEqIdx hBlkIdx hF.h0 hF.hBox hF.hEqs hF.hPSD hCert

theorem sysM3InfVol_apply_cert (R : Type) [O : M3Ring R]
    (bcent : Nat) (cCstS cSlpS b1S aS bS : Int) (v : Nat → R)
    (hF : FeasibleSysM3InfVol R bcent cCstS cSlpS b1S aS bS v)
    (obj : LinTerms) (lam : List Int) (colss : List (List (List Int))) (bnd : Int)
    (hObjIdx : ∀ p ∈ obj, p.1 < 64)
    (hEqIdx : ∀ eq ∈ sysM3Eqs bcent, ∀ p ∈ eq, p.1 < 64)
    (hBlkIdx : ∀ blk ∈ sysM3InfVolBlks bcent cCstS cSlpS b1S aS bS, ∀ t ∈ blk, t.2.2.1 < 64)
    (hCert : checkDualCert obj (sysM3Eqs bcent) (sysM3InfVolBlks bcent cCstS cSlpS b1S aS bS) lam colss boxBoundM3 bnd = true) :
    O.le (O.ofInt bnd) (O.mul (O.ofInt QL2_INT) (evalLin R obj v)) :=
  thm_01_master_dual_sos_soundness_64 R v boxBoundM3 obj (sysM3Eqs bcent)
    (sysM3InfVolBlks bcent cCstS cSlpS b1S aS bS) lam colss bnd
    hObjIdx hEqIdx hBlkIdx hF.h0 hF.hBox hF.hEqs hF.hPSD hCert

/-! ## Section 3: 70 Exact Integer Cholesky Certificates for `SysM3Torus` (100% Zero-Diagonal-RP) -/

def tCertLo_050_lam : List Int := [321024202,-27095022,-6437764,1792696,-246223,779295]
def tCertLo_050_colss : List (List (List Int)) := [[[134,-77,-3189,223,3386,-3210],[0,33,-17,11,-24,-97],[0,0,213,-136,-233,55],[0,0,0,126,1,252],[0,0,0,0,55,-25],[0,0,0,0,0,190]],[[10,0,-113,-3],[0,32,-35,58],[0,0,132,-71],[0,0,0,66]],[[15,-29,8,-205],[0,44,-51,33],[0,0,42,-25],[0,0,0,178]],[[26,31,-791,372],[0,47,-195,252],[0,0,279,-209],[0,0,0,96]],[[12,-14,-57,-129],[0,34,-55,85],[0,0,109,-75],[0,0,0,113]],[[49,-58,-913,198],[0,188,673,-120],[0,0,781,-317],[0,0,0,121]],[[36,85],[0,90]],[[48,5],[0,231]],[[46,139],[0,111]],[[37,74],[0,136]],[[9,-5],[0,38]],[[56]],[[381,-721,-340,1162,-172,510],[0,32,-78,-27,256,-246],[0,0,81,-39,-312,237],[0,0,0,84,29,20],[0,0,0,0,148,17],[0,0,0,0,0,88]],[[14,208,182,-405,-295,59],[0,691,296,-1092,280,-561],[0,0,87,12,-190,240],[0,0,0,61,-59,2],[0,0,0,0,102,-13],[0,0,0,0,0,94]],[[69]],[[12664]],[[1694,-3834],[0,28]],[[941,-1570],[0,24]],[[25,8],[0,28]],[[39,1],[0,28]],[[69,21],[0,24]]]
def tCertHi_050_lam : List Int := [-335134782,25639378,7601366,-1631332,196687,-730851]
def tCertHi_050_colss : List (List (List Int)) := [[[79,210,-3181,314,3439,-3183],[0,52,-292,133,279,-174],[0,0,292,-126,-362,105],[0,0,0,114,-2,230],[0,0,0,0,72,-29],[0,0,0,0,0,140]],[[8,1,-53,-15],[0,44,-91,74],[0,0,119,-47],[0,0,0,51]],[[17,-33,9,-238],[0,52,-70,37],[0,0,50,-24],[0,0,0,161]],[[12,14,-208,-12],[0,115,-565,450],[0,0,243,-115],[0,0,0,93]],[[13,-19,-20,-168],[0,44,-84,81],[0,0,93,-43],[0,0,0,105]],[[34,19,-189,15],[0,163,36,105],[0,0,757,-275],[0,0,0,84]],[[32,73],[0,82]],[[43,4],[0,232]],[[40,135],[0,135]],[[33,71],[0,156]],[[8,1],[0,44]],[[44]],[[245,701,357,-1171,114,-505],[0,97,-46,-87,421,-329],[0,0,47,8,-59,159],[0,0,0,58,-2,-23],[0,0,0,0,130,-26],[0,0,0,0,0,107]],[[104,-704,-340,1158,-204,559],[0,75,90,-193,-307,102],[0,0,91,-33,-256,255],[0,0,0,56,-31,4],[0,0,0,0,89,21],[0,0,0,0,0,114]],[[12947]],[[67]],[[1757,3508],[0,27]],[[998,1782],[0,24]],[[28,-7],[0,27]],[[31,-2],[0,27]],[[55,-13],[0,24]]]
def tCertEk0_050_lam : List Int := [-315525053,406710992,120568607,-25911760,3408086,-11315216]
def tCertEk0_050_colss : List (List (List Int)) := [[[321,837,-12935,1298,14000,-12785],[0,53,-309,145,300,-170],[0,0,297,-131,-369,102],[0,0,0,115,0,229],[0,0,0,0,72,-27],[0,0,0,0,0,141]],[[8,1,-52,-17],[0,44,-92,75],[0,0,119,-47],[0,0,0,52]],[[18,-37,11,-274],[0,52,-70,39],[0,0,50,-23],[0,0,0,165]],[[24,-331,1428,-1569],[0,225,-1107,940],[0,0,233,-115],[0,0,0,98]],[[15,-27,-13,-226],[0,44,-85,87],[0,0,93,-43],[0,0,0,110]],[[34,16,-291,50],[0,170,255,30],[0,0,970,-350],[0,0,0,84]],[[32,73],[0,83]],[[43,13],[0,245]],[[40,140],[0,139]],[[33,75],[0,160]],[[8,0],[0,42]],[[43]],[[971,2783,1399,-4693,509,-1969],[0,376,-187,-374,1752,-1419],[0,0,47,14,-60,167],[0,0,0,57,-3,-18],[0,0,0,0,132,-32],[0,0,0,0,0,111]],[[411,-2799,-1327,4664,-870,2225],[0,230,468,-641,-1570,923],[0,0,115,-33,-344,343],[0,0,0,56,-30,10],[0,0,0,0,91,18],[0,0,0,0,0,116]],[[12591]],[[67]],[[7000,13974],[0,27]],[[3976,7101],[0,24]],[[28,-7],[0,27]],[[31,-3],[0,27]],[[55,-12],[0,24]]]
def tCertEk02_050_lam : List Int := [-221057856,99646623,102876003,208440736,-201834155,-46613193]
def tCertEk02_050_colss : List (List (List Int)) := [[[3454,-18114,-60086,-11937,75518,-55835],[0,191,389,-485,-587,-769],[0,0,97,-33,-93,32],[0,0,0,133,0,260],[0,0,0,0,41,-14],[0,0,0,0,0,93]],[[14,-71,-311,34],[0,50,139,-20],[0,0,108,-37],[0,0,0,37]],[[37,35,-74,-907],[0,72,-69,-149],[0,0,33,-11],[0,0,0,208]],[[788,-581,-7169,-15148],[0,878,2952,-3268],[0,0,100,-76],[0,0,0,202]],[[37,20,-167,-846],[0,73,187,-231],[0,0,126,-55],[0,0,0,167]],[[127,-851,-3208,332],[0,250,739,-83],[0,0,1085,-361],[0,0,0,54]],[[30,48],[0,63]],[[89,-650],[0,364]],[[40,-61],[0,231]],[[44,-205],[0,253]],[[700,-6192],[0,83]],[[47]],[[2655,-11425,3969,25049,-8696,4281],[0,19094,6603,196,-12830,-8068],[0,0,75,223,320,-23],[0,0,0,223,105,14],[0,0,0,0,185,-41],[0,0,0,0,0,197]],[[2606,-21195,-5525,5519,10504,8831],[0,6774,-5367,-24429,11367,-2330],[0,0,196,546,-903,-7],[0,0,0,211,-105,19],[0,0,0,0,106,-87],[0,0,0,0,0,182]],[[10526]],[[67]],[[13,2],[0,27]],[[659,1191],[0,24]],[[20,7],[0,27]],[[23,-1],[0,27]],[[40,0],[0,24]]]
def tCertR1s0_050_lam : List Int := [25604993569,-1045065963,-567434946,471415329,222112002,624924240]
def tCertR1s0_050_colss : List (List (List Int)) := [[[3181,-17238,-64589,285,78750,-41479],[0,59,125,-93,-185,-111],[0,0,106,-40,-103,51],[0,0,0,114,1,214],[0,0,0,0,41,-16],[0,0,0,0,0,124]],[[23,-119,-610,90],[0,47,143,-26],[0,0,119,-49],[0,0,0,49]],[[13,-21,5,-166],[0,56,-53,-48],[0,0,33,-10],[0,0,0,181]],[[1609,-10034,-56048,21986],[0,72,342,-292],[0,0,168,-234],[0,0,0,154]],[[27,-111,-562,-66],[0,50,162,-105],[0,0,152,-100],[0,0,0,142]],[[4848,-38698,-150735,18929],[0,316,1013,-143],[0,0,540,-184],[0,0,0,73]],[[33,57],[0,76]],[[58,-224],[0,334]],[[41,77],[0,130]],[[35,2],[0,176]],[[12,-54],[0,59]],[[89]],[[10541,-34391,-10773,13027,5763,21222],[0,1959,4249,-29452,-18185,6397],[0,0,129,-811,-448,180],[0,0,0,520,40,97],[0,0,0,0,112,11],[0,0,0,0,0,102]],[[3053,-33162,-9605,6375,1711,22102],[0,9319,6471,-31581,-19004,1677],[0,0,70,-35,-199,195],[0,0,0,211,-74,30],[0,0,0,0,148,-110],[0,0,0,0,0,112]],[[68]],[[112697]],[[18,-59],[0,61]],[[5908,-9753],[0,24]],[[20,8],[0,61]],[[35,-39],[0,61]],[[84,36],[0,24]],[[150]],[[446265]]]
def tCertR1s1_050_lam : List Int := [-265251596,1083156394,-50056535,362905120,2459588,329652241]
def tCertR1s1_050_colss : List (List (List Int)) := [[[3775,-23902,-73744,-3959,95985,-45066],[0,60,105,-52,-170,-78],[0,0,96,-15,-93,80],[0,0,0,93,0,193],[0,0,0,0,43,-16],[0,0,0,0,0,135]],[[11,-43,-195,5],[0,45,109,-10],[0,0,101,-33],[0,0,0,46]],[[11,-28,13,-74],[0,57,-56,-17],[0,0,35,-5],[0,0,0,126]],[[33,-189,-846,56],[0,57,162,-23],[0,0,94,-30],[0,0,0,76]],[[10,-29,-128,-25],[0,41,70,-15],[0,0,112,-26],[0,0,0,83]],[[196,-2491,-9997,1262],[0,1960,11348,-2580],[0,0,1172,-416],[0,0,0,80]],[[33,58],[0,81]],[[51,-146],[0,320]],[[45,69],[0,136]],[[36,4],[0,172]],[[2560,-21297],[0,74]],[[8170]],[[3339,-10915,-6989,29493,7198,15685],[0,27979,1888,1644,-1710,9531],[0,0,1457,-1,-3035,1732],[0,0,0,139,28,36],[0,0,0,0,81,53],[0,0,0,0,0,103]],[[3973,-29098,-2724,1952,2572,-7554],[0,7434,6707,-29474,-6937,-16727],[0,0,1458,-4,-3034,1730],[0,0,0,156,-82,75],[0,0,0,0,86,-45],[0,0,0,0,0,122]],[[11313]],[[67]],[[6398,29951],[0,61]],[[23,-30],[0,24]],[[35,87],[0,61]],[[2436,-5420],[0,61]],[[226,107],[0,24]],[[195]],[[233]]]
def tCertR2s0_050_lam : List Int := [21651594153,-1043732643,-481217098,471517476,226102180,621398473]
def tCertR2s0_050_colss : List (List (List Int)) := [[[3202,-17386,-65045,363,79331,-41483],[0,59,125,-94,-186,-113],[0,0,106,-41,-103,50],[0,0,0,115,1,215],[0,0,0,0,41,-16],[0,0,0,0,0,124]],[[24,-121,-619,92],[0,47,143,-26],[0,0,119,-49],[0,0,0,48]],[[13,-21,5,-169],[0,56,-53,-49],[0,0,33,-10],[0,0,0,182]],[[1561,-9831,-54891,21975],[0,74,357,-314],[0,0,170,-242],[0,0,0,156]],[[27,-113,-572,-71],[0,50,164,-108],[0,0,152,-101],[0,0,0,144]],[[4806,-38154,-149437,18927],[0,315,1010,-143],[0,0,543,-185],[0,0,0,72]],[[33,57],[0,76]],[[58,-225],[0,334]],[[41,77],[0,131]],[[35,1],[0,176]],[[12,-55],[0,59]],[[87]],[[10531,-34397,-10800,13018,5886,21140],[0,1897,4196,-29387,-18133,6362],[0,0,132,-843,-463,184],[0,0,0,522,40,96],[0,0,0,0,113,11],[0,0,0,0,0,102]],[[3056,-33155,-9624,6289,1787,22018],[0,9355,6452,-31535,-18984,1596],[0,0,69,-33,-196,193],[0,0,0,213,-77,32],[0,0,0,0,149,-110],[0,0,0,0,0,112]],[[68]],[[103558]],[[18,-59],[0,61]],[[4669,-7707],[0,24]],[[20,8],[0,61]],[[35,-38],[0,61]],[[81,35],[0,24]],[[150]],[[408857]]]
def tCertR2s1_050_lam : List Int := [-69459244,737254251,-46447383,385193558,12959734,345980503]
def tCertR2s1_050_colss : List (List (List Int)) := [[[3903,-24691,-76244,-4098,99217,-46715],[0,60,105,-52,-171,-79],[0,0,96,-15,-93,80],[0,0,0,93,0,194],[0,0,0,0,43,-16],[0,0,0,0,0,134]],[[11,-44,-196,5],[0,45,109,-10],[0,0,101,-33],[0,0,0,46]],[[11,-28,13,-74],[0,57,-56,-17],[0,0,35,-5],[0,0,0,126]],[[35,-199,-893,63],[0,57,163,-24],[0,0,95,-30],[0,0,0,76]],[[10,-29,-128,-25],[0,42,70,-16],[0,0,112,-26],[0,0,0,83]],[[178,-1098,-2244,-419],[0,556,2763,-566],[0,0,1069,-377],[0,0,0,80]],[[33,58],[0,80]],[[51,-147],[0,319]],[[45,68],[0,136]],[[36,3],[0,171]],[[2648,-22071],[0,74]],[[7909]],[[3427,-11144,-7096,30475,7331,16430],[0,27386,2413,1661,-2865,9846],[0,0,305,-5,-631,351],[0,0,0,139,28,36],[0,0,0,0,81,53],[0,0,0,0,0,103]],[[3890,-28547,-3266,2091,3743,-7755],[0,7699,6746,-30448,-6924,-17514],[0,0,308,-21,-624,339],[0,0,0,155,-80,71],[0,0,0,0,86,-44],[0,0,0,0,0,122]],[[5598]],[[67]],[[4879,22841],[0,61]],[[23,-28],[0,24]],[[36,88],[0,61]],[[1812,-4041],[0,61]],[[216,102],[0,24]],[[195]],[[233]]]
def tCertLo_070_lam : List Int := [313447510,-38796108,-8294960,3747032,280565,2574963]
def tCertLo_070_colss : List (List (List Int)) := [[[43,370,-1989,1247,1580,-1387],[0,115,-570,655,457,147],[0,0,168,-233,-185,-269],[0,0,0,194,-11,463],[0,0,0,0,65,-44],[0,0,0,0,0,231]],[[30,280,-1075,869],[0,89,-279,305],[0,0,102,-64],[0,0,0,76]],[[16,-23,0,-268],[0,47,-74,80],[0,0,47,-65],[0,0,0,216]],[[96,1034,-3863,3294],[0,98,-307,351],[0,0,137,-82],[0,0,0,85]],[[25,228,-876,698],[0,106,-334,397],[0,0,89,-68],[0,0,0,113]],[[209,1535,-6855,5054],[0,364,-1226,1168],[0,0,655,-368],[0,0,0,173]],[[39,92],[0,96]],[[51,-17],[0,185]],[[47,132],[0,110]],[[38,65],[0,129]],[[9,12],[0,43]],[[48]],[[1189,-1571,-1439,1087,22,759],[0,250,58,-831,-371,-211],[0,0,99,-19,-1290,-16],[0,0,0,60,-360,-76],[0,0,0,0,505,138],[0,0,0,0,0,86]],[[65,-308,-358,-284,-1096,33],[0,1561,1387,-1284,-298,-791],[0,0,177,361,-905,19],[0,0,0,133,-235,-128],[0,0,0,0,148,3],[0,0,0,0,0,95]],[[33]],[[14765]],[[2590,-4529],[0,20]],[[1031,-1179],[0,18]],[[30,-13],[0,20]],[[45,0],[0,20]],[[67,13],[0,18]]]
def tCertHi_070_lam : List Int := [-353379604,35844378,10514638,-3139251,-6297766,-6034122]
def tCertHi_070_colss : List (List (List Int)) := [[[44,-631,3455,-1857,-5269,3357],[0,371,-679,596,-1045,257],[0,0,949,-42,-2801,2101],[0,0,0,159,-145,433],[0,0,0,0,224,-117],[0,0,0,0,0,149]],[[25,-606,1647,-1428],[0,202,-580,450],[0,0,105,-46],[0,0,0,51]],[[25,-453,1195,-1132],[0,349,-1016,678],[0,0,92,-73],[0,0,0,157]],[[75,-1873,5033,-4418],[0,222,-613,478],[0,0,144,-58],[0,0,0,66]],[[34,-796,2151,-1906],[0,227,-657,481],[0,0,91,-44],[0,0,0,85]],[[56,-1091,3173,-2666],[0,915,-2765,2150],[0,0,538,-240],[0,0,0,99]],[[31,69],[0,77]],[[43,-21],[0,176]],[[37,94],[0,104]],[[31,48],[0,124]],[[9,17],[0,74]],[[41]],[[1016,2318,2222,-553,-1790,-1297],[0,1112,98,-2316,3313,-135],[0,0,126,796,1623,257],[0,0,0,275,514,-28],[0,0,0,0,187,16],[0,0,0,0,0,81]],[[659,-2442,-2157,839,585,1205],[0,804,-11,-2251,1199,-265],[0,0,556,773,-3909,-477],[0,0,0,96,-210,-117],[0,0,0,0,108,46],[0,0,0,0,0,90]],[[15747]],[[30]],[[2523,3402],[0,18]],[[28,32],[0,16]],[[180,90],[0,18]],[[31,0],[0,18]],[[50,-8],[0,16]]]
def tCertEk0_070_lam : List Int := [-306118342,393315647,115347849,-34484777,-69280110,-66369193]
def tCertEk0_070_colss : List (List (List Int)) := [[[156,-2636,15002,-7158,-23716,16657],[0,443,-457,722,-2331,1174],[0,0,1297,-23,-3871,2986],[0,0,0,161,-150,440],[0,0,0,0,224,-118],[0,0,0,0,0,149]],[[39,-997,2720,-2346],[0,207,-595,462],[0,0,105,-46],[0,0,0,51]],[[31,-673,1809,-1624],[0,382,-1112,745],[0,0,92,-74],[0,0,0,157]],[[245,-6255,16861,-14731],[0,224,-621,483],[0,0,145,-58],[0,0,0,66]],[[50,-1236,3354,-2938],[0,234,-678,496],[0,0,91,-44],[0,0,0,85]],[[97,-2601,7563,-6277],[0,1032,-3082,2418],[0,0,531,-238],[0,0,0,100]],[[31,69],[0,77]],[[43,-21],[0,176]],[[37,94],[0,104]],[[31,48],[0,123]],[[9,18],[0,74]],[[41]],[[3368,7640,7357,-1715,-6013,-4302],[0,4179,338,-9149,11578,-495],[0,0,400,2891,5878,774],[0,0,0,300,563,-31],[0,0,0,0,188,16],[0,0,0,0,0,81]],[[2184,-8133,-7139,2889,1830,4001],[0,3113,-144,-8944,5566,-769],[0,0,1845,2597,-13066,-1654],[0,0,0,97,-212,-119],[0,0,0,0,108,46],[0,0,0,0,0,90]],[[14861]],[[30]],[[8356,11269],[0,18]],[[28,32],[0,16]],[[187,94],[0,18]],[[31,0],[0,18]],[[50,-8],[0,16]]]
def tCertEk02_070_lam : List Int := [-226091757,123958756,106016728,184636477,-188902564,-40555069]
def tCertEk02_070_colss : List (List (List Int)) := [[[3610,-16372,-57094,-12542,72913,-55996],[0,1276,2593,-3991,-4070,-6599],[0,0,98,-41,-97,17],[0,0,0,139,0,272],[0,0,0,0,44,-15],[0,0,0,0,0,94]],[[10,-29,-138,8],[0,38,80,-7],[0,0,101,-35],[0,0,0,38]],[[299,405,-743,-8411],[0,74,-74,-192],[0,0,35,-15],[0,0,0,219]],[[546,703,-1495,-15208],[0,262,870,-1162],[0,0,101,-80],[0,0,0,213]],[[305,413,-763,-8580],[0,48,68,-165],[0,0,106,-56],[0,0,0,178]],[[536,-3083,-14026,1905],[0,219,524,-32],[0,0,1345,-449],[0,0,0,54]],[[30,47],[0,64]],[[105,-723],[0,333]],[[44,-101],[0,240]],[[50,-253],[0,244]],[[1162,-9225],[0,75]],[[47]],[[3010,-8224,4854,23602,-9606,4463],[0,20996,6956,-1925,-12029,-8498],[0,0,572,1911,4344,-41],[0,0,0,164,277,45],[0,0,0,0,196,-25],[0,0,0,0,0,212]],[[3247,-20985,-6927,1980,11454,8509],[0,8254,-4754,-23381,8095,-4432],[0,0,1298,3721,-7694,311],[0,0,0,149,-160,52],[0,0,0,0,119,-113],[0,0,0,0,0,183]],[[12521]],[[31]],[[13,4],[0,19]],[[16,10],[0,17]],[[23,10],[0,19]],[[24,-1],[0,19]],[[40,1],[0,17]]]
def tCertR1s0_070_lam : List Int := [-39065338,1730085067,-71748521,391417981,113437094,489862345]
def tCertR1s0_070_colss : List (List (List Int)) := [[[2444,-13057,-41397,-7628,56421,-33920],[0,50,71,-29,-136,-112],[0,0,105,-18,-108,195],[0,0,0,97,1,223],[0,0,0,0,49,-30],[0,0,0,0,0,278]],[[10,-22,-100,-36],[0,35,55,8],[0,0,94,-38],[0,0,0,70]],[[12,-36,19,-88],[0,54,-56,4],[0,0,38,-7],[0,0,0,132]],[[22,-95,-450,-12],[0,47,122,-7],[0,0,101,-50],[0,0,0,82]],[[9,-18,-59,-48],[0,34,17,11],[0,0,92,-30],[0,0,0,88]],[[5737,-29089,-84326,-23784],[0,455,1542,-197],[0,0,611,-243],[0,0,0,175]],[[35,73],[0,109]],[[49,-30],[0,309]],[[47,109],[0,117]],[[37,54],[0,154]],[[4249,-30833],[0,62]],[[14421]],[[3723,36989,-2455,5993,4003,16971],[0,2880,-570,-955,1808,-1048],[0,0,149,9,-285,319],[0,0,0,79,27,13],[0,0,0,0,76,35],[0,0,0,0,0,87]],[[6419,-37098,2488,-5916,-4115,-16863],[0,400,-406,-1352,1532,-2181],[0,0,145,-3,-288,302],[0,0,0,99,-92,75],[0,0,0,0,95,-41],[0,0,0,0,0,107]],[[45]],[[43]],[[9254,24822],[0,35]],[[31,-28],[0,17]],[[6901,11116],[0,35]],[[1338,-1207],[0,35]],[[343,88],[0,17]],[[86]],[[38447]]]
def tCertR1s1_070_lam : List Int := [-241797364,1840369091,-69432317,391177101,132634728,519210863]
def tCertR1s1_070_colss : List (List (List Int)) := [[[2430,-12847,-41012,-7176,56319,-31607],[0,52,70,-38,-138,-164],[0,0,105,-13,-108,193],[0,0,0,100,0,260],[0,0,0,0,50,-30],[0,0,0,0,0,277]],[[10,-20,-96,-33],[0,35,51,8],[0,0,93,-36],[0,0,0,67]],[[12,-35,19,-86],[0,54,-56,3],[0,0,39,-8],[0,0,0,130]],[[24,-106,-514,9],[0,47,127,-13],[0,0,105,-55],[0,0,0,85]],[[9,-16,-55,-46],[0,34,15,10],[0,0,91,-30],[0,0,0,87]],[[6245,-27906,-83505,-24003],[0,281,721,2],[0,0,511,-158],[0,0,0,154]],[[35,71],[0,109]],[[48,-38],[0,287]],[[46,99],[0,116]],[[36,47],[0,151]],[[4179,-30901],[0,63]],[[14545]],[[3779,38033,-2307,5843,4412,17253],[0,437,-11,-141,130,-6],[0,0,76,6,-126,147],[0,0,0,76,24,14],[0,0,0,0,74,41],[0,0,0,0,0,87]],[[6754,-38036,2307,-5841,-4413,-17252],[0,69,0,-192,69,-182],[0,0,78,-25,-112,115],[0,0,0,85,-69,47],[0,0,0,0,86,-27],[0,0,0,0,0,106]],[[11744]],[[31]],[[9785,24889],[0,33]],[[25,-21],[0,17]],[[7050,10693],[0,33]],[[247,-216],[0,33]],[[243,61],[0,17]],[[141]],[[109]]]
def tCertR2s0_070_lam : List Int := [-32947390,1326503942,-63679775,434468821,104309053,496742234]
def tCertR2s0_070_colss : List (List (List Int)) := [[[2499,-13618,-43143,-7243,58832,-35357],[0,51,76,-32,-142,-100],[0,0,103,-16,-105,166],[0,0,0,97,1,222],[0,0,0,0,49,-27],[0,0,0,0,0,248]],[[10,-21,-99,-30],[0,35,57,6],[0,0,93,-37],[0,0,0,66]],[[12,-35,18,-85],[0,54,-56,2],[0,0,38,-7],[0,0,0,130]],[[22,-94,-447,-2],[0,48,126,-9],[0,0,100,-45],[0,0,0,78]],[[9,-17,-59,-44],[0,34,19,9],[0,0,92,-29],[0,0,0,86]],[[6149,-32748,-87785,-24266],[0,456,1585,-215],[0,0,654,-262],[0,0,0,157]],[[35,71],[0,105]],[[49,-39],[0,307]],[[47,104],[0,116]],[[36,49],[0,154]],[[4344,-32076],[0,63]],[[14482]],[[3871,36663,-2197,6439,3593,17168],[0,1207,-185,-412,648,-324],[0,0,146,8,-281,292],[0,0,0,79,28,13],[0,0,0,0,77,37],[0,0,0,0,0,87]],[[6262,-36682,2201,-6425,-3610,-17152],[0,175,-127,-590,537,-808],[0,0,143,-6,-281,274],[0,0,0,102,-92,73],[0,0,0,0,92,-36],[0,0,0,0,0,106]],[[32]],[[1079]],[[5883,15754],[0,35]],[[27,-24],[0,17]],[[7344,11835],[0,35]],[[85,-73],[0,35]],[[190,49],[0,17]],[[107]],[[145]]]
def tCertR2s1_070_lam : List Int := [-39700196,1411915308,-66190917,437135021,124424860,525883647]
def tCertR2s1_070_colss : List (List (List Int)) := [[[2466,-13253,-42212,-7119,58008,-33465],[0,52,74,-38,-142,-143],[0,0,103,-13,-106,176],[0,0,0,100,0,251],[0,0,0,0,50,-28],[0,0,0,0,0,258]],[[10,-20,-95,-30],[0,35,53,7],[0,0,93,-35],[0,0,0,65]],[[12,-35,19,-84],[0,54,-56,2],[0,0,39,-8],[0,0,0,129]],[[23,-103,-495,11],[0,48,130,-14],[0,0,103,-52],[0,0,0,82]],[[9,-16,-55,-44],[0,34,16,9],[0,0,91,-30],[0,0,0,86]],[[6425,-30521,-86198,-24289],[0,293,770,-10],[0,0,529,-173],[0,0,0,147]],[[34,70],[0,106]],[[48,-40],[0,289]],[[46,98],[0,116]],[[36,46],[0,151]],[[4246,-31739],[0,64]],[[14615]],[[3986,37797,-2187,6173,4110,17373],[0,451,-10,-153,130,-10],[0,0,80,6,-135,149],[0,0,0,75,25,14],[0,0,0,0,75,42],[0,0,0,0,0,87]],[[6609,-37800,2187,-6171,-4112,-17372],[0,73,1,-208,71,-192],[0,0,81,-25,-121,118],[0,0,0,89,-71,51],[0,0,0,0,86,-26],[0,0,0,0,0,106]],[[44]],[[44]],[[6076,15425],[0,33]],[[24,-20],[0,17]],[[7601,11526],[0,33]],[[90,-75],[0,33]],[[190,48],[0,17]],[[4253]],[[86]]]
def tCertLo_080_lam : List Int := [304622834,-43869482,-9113299,4977499,2143780,5404118]
def tCertLo_080_colss : List (List (List Int)) := [[[48,810,-3298,2468,2701,-2320],[0,252,-1170,1198,1209,-233],[0,0,473,-220,-998,633],[0,0,0,232,-61,611],[0,0,0,0,113,-92],[0,0,0,0,0,246]],[[35,569,-1465,1481],[0,142,-333,418],[0,0,73,-44],[0,0,0,79]],[[22,147,-422,196],[0,192,-444,624],[0,0,55,-81],[0,0,0,221]],[[94,1664,-4216,4399],[0,155,-363,468],[0,0,107,-60],[0,0,0,88]],[[32,516,-1324,1345],[0,172,-400,540],[0,0,61,-44],[0,0,0,115]],[[175,2287,-6416,6050],[0,600,-1513,1681],[0,0,490,-278],[0,0,0,185]],[[41,105],[0,102]],[[52,-5],[0,183]],[[48,149],[0,117]],[[40,81],[0,136]],[[9,27],[0,50]],[[46]],[[1784,-2149,-2058,1091,398,1204],[0,539,21,-1292,632,-300],[0,0,136,-38,-2422,-209],[0,0,0,34,-311,-74],[0,0,0,0,767,218],[0,0,0,0,0,92]],[[89,-135,-297,-516,-1648,-145],[0,2212,1987,-1407,-333,-1252],[0,0,468,779,-2057,-146],[0,0,0,102,-185,-158],[0,0,0,0,143,11],[0,0,0,0,0,101]],[[25]],[[15509]],[[2920,-4701],[0,18]],[[29,-25],[0,16]],[[48,-28],[0,18]],[[47,1],[0,18]],[[64,9],[0,16]]]
def tCertHi_080_lam : List Int := [-371964732,41992140,12560083,-4409243,-7877143,-6908406]
def tCertHi_080_colss : List (List (List Int)) := [[[54,-469,3564,-1810,-7159,2944],[0,469,-1456,797,169,-430],[0,0,839,-52,-2524,1550],[0,0,0,146,-113,366],[0,0,0,0,245,-108],[0,0,0,0,0,152]],[[13,-431,1237,-889],[0,354,-1066,698],[0,0,107,-40],[0,0,0,53]],[[23,-192,448,-609],[0,494,-1497,885],[0,0,95,-62],[0,0,0,166]],[[59,-2469,7075,-5174],[0,423,-1251,819],[0,0,141,-46],[0,0,0,81]],[[22,-696,1977,-1520],[0,416,-1258,791],[0,0,93,-37],[0,0,0,98]],[[36,-462,1434,-1022],[0,1129,-3639,2346],[0,0,646,-249],[0,0,0,94]],[[31,70],[0,87]],[[42,-12],[0,206]],[[36,107],[0,141]],[[31,55],[0,155]],[[8,2],[0,51]],[[38]],[[1147,2905,2601,-715,-2326,-1453],[0,1568,209,-3005,4343,-248],[0,0,233,1394,1378,264],[0,0,0,230,208,-74],[0,0,0,0,124,14],[0,0,0,0,0,113]],[[806,-3141,-2530,1173,598,1359],[0,1018,-60,-3053,1898,-337],[0,0,678,915,-4714,-520],[0,0,0,88,-186,-120],[0,0,0,0,110,52],[0,0,0,0,0,117]],[[17270]],[[21]],[[3116,3508],[0,16]],[[17,11],[0,14]],[[69,23],[0,16]],[[32,-3],[0,16]],[[52,-3],[0,14]]]
def tCertEk0_080_lam : List Int := [-321250563,389084089,116366196,-40859495,-72802345,-63776461]
def tCertEk0_080_colss : List (List (List Int)) := [[[160,-1953,13681,-6336,-25675,12039],[0,568,-1745,966,144,-482],[0,0,965,-49,-2919,1819],[0,0,0,146,-116,368],[0,0,0,0,246,-109],[0,0,0,0,0,152]],[[15,-609,1765,-1249],[0,386,-1164,762],[0,0,107,-40],[0,0,0,53]],[[23,-242,599,-702],[0,566,-1718,1016],[0,0,95,-62],[0,0,0,166]],[[172,-7694,22130,-16003],[0,445,-1318,859],[0,0,141,-46],[0,0,0,80]],[[26,-899,2577,-1930],[0,453,-1371,860],[0,0,93,-37],[0,0,0,98]],[[40,-983,3102,-2114],[0,1480,-4754,3076],[0,0,641,-248],[0,0,0,94]],[[31,70],[0,87]],[[42,-11],[0,206]],[[36,107],[0,141]],[[31,55],[0,155]],[[8,2],[0,51]],[[38]],[[3492,8827,7918,-2138,-7100,-4410],[0,5049,612,-10142,13541,-778],[0,0,724,4514,4454,749],[0,0,0,237,214,-76],[0,0,0,0,124,14],[0,0,0,0,0,113]],[[2455,-9574,-7699,3618,1763,4119],[0,3427,-215,-10342,6588,-999],[0,0,2065,2795,-14391,-1626],[0,0,0,89,-187,-121],[0,0,0,0,110,52],[0,0,0,0,0,117]],[[16223]],[[21]],[[9485,10681],[0,16]],[[17,11],[0,14]],[[69,23],[0,16]],[[32,-3],[0,16]],[[52,-3],[0,14]]]
def tCertEk02_080_lam : List Int := [-232567087,138310298,107618856,169309669,-184795095,-41043489]
def tCertEk02_080_colss : List (List (List Int)) := [[[3633,-15263,-54688,-12546,70953,-55165],[0,2044,4065,-6944,-6622,-11696],[0,0,98,-44,-99,11],[0,0,0,141,0,276],[0,0,0,0,47,-16],[0,0,0,0,0,95]],[[9,-22,-109,4],[0,34,59,-2],[0,0,97,-33],[0,0,0,38]],[[378,570,-1032,-11207],[0,76,-77,-218],[0,0,37,-18],[0,0,0,225]],[[517,775,-1431,-15301],[0,177,567,-870],[0,0,100,-75],[0,0,0,223]],[[309,466,-846,-9161],[0,45,41,-163],[0,0,96,-54],[0,0,0,184]],[[325,-1670,-7695,1018],[0,207,231,58],[0,0,1591,-531],[0,0,0,55]],[[31,46],[0,65]],[[131,-900],[0,321]],[[50,-169],[0,258]],[[61,-342],[0,246]],[[1249,-9319],[0,70]],[[48]],[[3097,-7270,4967,22960,-9774,4349],[0,21710,7323,-2143,-11992,-8404],[0,0,575,1921,4794,-23],[0,0,0,170,365,96],[0,0,0,0,191,-16],[0,0,0,0,0,237]],[[3659,-21270,-7560,923,11928,8166],[0,8472,-4478,-22877,7603,-4766],[0,0,1188,3355,-7896,371],[0,0,0,149,-224,106],[0,0,0,0,133,-146],[0,0,0,0,0,191]],[[13500]],[[22]],[[13,4],[0,16]],[[15,5],[0,14]],[[24,10],[0,16]],[[24,-1],[0,16]],[[40,1],[0,14]]]
def tCertR1s0_080_lam : List Int := [-33584512,2276816963,-91071460,399920143,189952411,611335439]
def tCertR1s0_080_colss : List (List (List Int)) := [[[2353,-12181,-38663,-7982,55703,-28972],[0,63,47,-81,-133,-586],[0,0,115,9,-125,388],[0,0,0,114,-3,419],[0,0,0,0,55,-49],[0,0,0,0,0,373]],[[10,-17,-80,-40],[0,33,39,12],[0,0,90,-34],[0,0,0,71]],[[12,-36,20,-87],[0,53,-58,6],[0,0,41,-10],[0,0,0,129]],[[23,-96,-488,28],[0,47,134,-27],[0,0,120,-89],[0,0,0,100]],[[9,-15,-44,-52],[0,33,4,14],[0,0,86,-32],[0,0,0,91]],[[6459,-21240,-81480,-24707],[0,222,461,57],[0,0,436,-72],[0,0,0,151]],[[35,74],[0,116]],[[48,-31],[0,266]],[[45,93],[0,116]],[[36,46],[0,149]],[[4031,-30712],[0,65]],[[15358]],[[5668,41970,-2729,5511,5692,18318],[0,241,7,-103,66,-7],[0,0,55,4,-75,102],[0,0,0,66,21,8],[0,0,0,0,71,46],[0,0,0,0,0,87]],[[7681,-41971,2729,-5511,-5692,-18318],[0,51,4,-121,19,-104],[0,0,59,-31,-59,68],[0,0,0,72,-52,28],[0,0,0,0,77,-12],[0,0,0,0,0,105]],[[27]],[[44]],[[13066,26822],[0,27]],[[20,-11],[0,15]],[[8578,10072],[0,27]],[[67,-38],[0,27]],[[132,25],[0,15]],[[75]],[[37152]]]
def tCertR1s1_080_lam : List Int := [-247913910,2339338026,-84417057,363503319,188871514,595487814]
def tCertR1s1_080_colss : List (List (List Int)) := [[[2377,-11692,-38336,-7555,54678,-26694],[0,664,16,-1786,-814,-13254],[0,0,121,35,-134,552],[0,0,0,135,-6,599],[0,0,0,0,55,-56],[0,0,0,0,0,403]],[[10,-16,-83,-38],[0,32,36,11],[0,0,90,-32],[0,0,0,70]],[[12,-36,20,-86],[0,53,-57,3],[0,0,41,-11],[0,0,0,129]],[[55,-249,-1347,248],[0,48,151,-51],[0,0,132,-111],[0,0,0,108]],[[9,-15,-44,-50],[0,32,2,13],[0,0,86,-33],[0,0,0,92]],[[6769,-18909,-78720,-24383],[0,197,354,64],[0,0,425,-53],[0,0,0,142]],[[34,71],[0,118]],[[48,-42],[0,251]],[[44,84],[0,117]],[[36,38],[0,148]],[[3985,-30227],[0,65]],[[15243]],[[4821,42129,-2615,5281,5851,18445],[0,226,8,-83,56,5],[0,0,51,2,-64,84],[0,0,0,66,19,9],[0,0,0,0,70,52],[0,0,0,0,0,89]],[[8093,-42130,2615,-5281,-5851,-18445],[0,47,3,-102,8,-91],[0,0,55,-31,-50,52],[0,0,0,66,-44,13],[0,0,0,0,75,-5],[0,0,0,0,0,105]],[[12493]],[[22]],[[13767,28452],[0,27]],[[19,-10],[0,14]],[[8090,9544],[0,27]],[[100,-64],[0,27]],[[132,24],[0,14]],[[79]],[[124]]]
def tCertR2s0_080_lam : List Int := [-9945383,1842542617,-82673050,451489844,180326989,621713759]
def tCertR2s0_080_colss : List (List (List Int)) := [[[2394,-12634,-40216,-7572,57979,-31234],[0,59,63,-71,-148,-394],[0,0,109,1,-117,274],[0,0,0,112,-2,373],[0,0,0,0,55,-40],[0,0,0,0,0,315]],[[9,-16,-79,-34],[0,33,40,10],[0,0,90,-32],[0,0,0,67]],[[12,-35,19,-84],[0,54,-58,4],[0,0,41,-10],[0,0,0,127]],[[23,-99,-500,41],[0,48,138,-28],[0,0,115,-76],[0,0,0,94]],[[9,-14,-43,-47],[0,33,5,12],[0,0,86,-31],[0,0,0,88]],[[6886,-25011,-85064,-25074],[0,225,459,56],[0,0,437,-86],[0,0,0,140]],[[34,72],[0,112]],[[48,-36],[0,264]],[[45,89],[0,116]],[[36,42],[0,148]],[[4102,-31861],[0,67]],[[15439]],[[5901,41719,-2460,5929,5366,18499],[0,238,8,-105,61,-12],[0,0,56,4,-76,95],[0,0,0,65,21,9],[0,0,0,0,72,48],[0,0,0,0,0,87]],[[7542,-41720,2460,-5929,-5366,-18499],[0,52,4,-123,16,-108],[0,0,60,-32,-61,61],[0,0,0,73,-52,28],[0,0,0,0,75,-9],[0,0,0,0,0,105]],[[24]],[[3754]],[[9273,18999],[0,27]],[[19,-10],[0,15]],[[9269,10885],[0,27]],[[55,-30],[0,27]],[[116,23],[0,15]],[[88]],[[141]]]
def tCertR2s1_080_lam : List Int := [-37156919,1854345541,-81372509,435768483,179445893,613177288]
def tCertR2s1_080_colss : List (List (List Int)) := [[[2419,-12391,-40099,-7695,57476,-31092],[0,65,57,-96,-146,-577],[0,0,110,7,-119,316],[0,0,0,118,-3,426],[0,0,0,0,55,-43],[0,0,0,0,0,334]],[[9,-16,-80,-34],[0,33,39,10],[0,0,90,-32],[0,0,0,68]],[[12,-35,19,-84],[0,53,-58,3],[0,0,41,-10],[0,0,0,128]],[[27,-122,-629,76],[0,48,143,-36],[0,0,120,-87],[0,0,0,99]],[[9,-14,-44,-48],[0,33,4,12],[0,0,86,-32],[0,0,0,89]],[[6993,-23484,-84442,-24925],[0,213,414,60],[0,0,430,-74],[0,0,0,138]],[[34,71],[0,113]],[[48,-40],[0,258]],[[44,86],[0,116]],[[36,40],[0,147]],[[4098,-31623],[0,66]],[[15381]],[[5482,41802,-2463,5809,5432,18561],[0,231,8,-95,57,-5],[0,0,54,3,-70,88],[0,0,0,66,20,9],[0,0,0,0,71,51],[0,0,0,0,0,87]],[[7732,-41803,2463,-5808,-5432,-18561],[0,50,4,-114,12,-101],[0,0,57,-31,-56,55],[0,0,0,70,-49,22],[0,0,0,0,75,-7],[0,0,0,0,0,105]],[[30]],[[37]],[[9598,19728],[0,27]],[[19,-10],[0,15]],[[9104,10715],[0,27]],[[63,-36],[0,27]],[[120,23],[0,15]],[[204]],[[71]]]
def tCertLo_090_lam : List Int := [289996981,-47878098,-9800040,5894979,2042071,6401123]
def tCertLo_090_colss : List (List (List Int)) := [[[91,980,-4637,2789,4435,-2985],[0,161,-976,882,1272,-150],[0,0,1084,-455,-2299,1265],[0,0,0,210,-39,529],[0,0,0,0,107,-73],[0,0,0,0,0,235]],[[63,702,-1833,1529],[0,100,-224,265],[0,0,70,-36],[0,0,0,76]],[[42,347,-945,597],[0,198,-445,642],[0,0,52,-62],[0,0,0,216]],[[163,1901,-4905,4219],[0,110,-246,312],[0,0,101,-50],[0,0,0,90]],[[59,666,-1733,1465],[0,130,-292,395],[0,0,58,-36],[0,0,0,116]],[[258,2591,-7293,5755],[0,418,-1017,997],[0,0,543,-268],[0,0,0,165]],[[43,121],[0,105]],[[52,26],[0,199]],[[51,179],[0,128]],[[42,110],[0,147]],[[9,16],[0,42]],[[43]],[[2168,-2614,-2071,1156,357,1331],[0,821,51,-1985,666,-408],[0,0,142,-112,-2458,-138],[0,0,0,35,403,120],[0,0,0,0,711,190],[0,0,0,0,0,101]],[[138,-310,-579,-1065,-1049,37],[0,2722,1938,-1830,-262,-1397],[0,0,470,891,-2459,-145],[0,0,0,109,-221,-177],[0,0,0,0,126,24],[0,0,0,0,0,109]],[[19]],[[16010]],[[3233,-4925],[0,16]],[[19,-10],[0,15]],[[39,-20],[0,16]],[[46,3],[0,16]],[[62,5],[0,15]]]
def tCertHi_090_lam : List Int := [-401578406,49228934,15030753,-6379050,-11073063,-9125740]
def tCertHi_090_colss : List (List (List Int)) := [[[119,-275,883,-2675,-1688,-3512],[0,1490,-6237,2446,5018,-2935],[0,0,2412,6,-7520,4130],[0,0,0,152,-112,357],[0,0,0,0,260,-99],[0,0,0,0,0,157]],[[9,-711,2158,-1235],[0,1284,-3997,2177],[0,0,108,-35],[0,0,0,57]],[[197,-512,331,-3891],[0,1394,-4340,2307],[0,0,98,-60],[0,0,0,186]],[[118,-1663,4422,-4583],[0,1915,-5964,3179],[0,0,141,-30],[0,0,0,124]],[[132,-791,1617,-3348],[0,1528,-4760,2534],[0,0,95,-33],[0,0,0,127]],[[34,-1330,4068,-2305],[0,3658,-11337,6218],[0,0,689,-226],[0,0,0,90]],[[31,68],[0,100]],[[42,-17],[0,237]],[[36,169],[0,270]],[[31,51],[0,214]],[[8,-3],[0,46]],[[36]],[[1302,3968,2940,-1231,-2740,-1779],[0,1505,313,-2584,3662,-230],[0,0,321,2113,1179,-184],[0,0,0,260,120,-238],[0,0,0,0,101,64],[0,0,0,0,0,221]],[[1008,-4090,-2915,1260,1406,1777],[0,1131,187,-3201,344,-121],[0,0,556,938,-4491,-284],[0,0,0,109,-238,-242],[0,0,0,0,117,32],[0,0,0,0,0,220]],[[19029]],[[16]],[[3703,3475],[0,13]],[[15,5],[0,12]],[[62,15],[0,13]],[[36,-4],[0,13]],[[59,0],[0,12]]]
def tCertEk0_090_lam : List Int := [-340240563,382256908,116704913,-49522162,-85850590,-70743694]
def tCertEk0_090_colss : List (List (List Int)) := [[[313,-751,2523,-7122,-4809,-9120],[0,4148,-17367,6813,13971,-8144],[0,0,6701,31,-20938,11509],[0,0,0,152,-113,358],[0,0,0,0,261,-99],[0,0,0,0,0,157]],[[15,-3368,10403,-5751],[0,2313,-7201,3917],[0,0,108,-35],[0,0,0,57]],[[536,-1379,854,-10590],[0,3879,-12084,6428],[0,0,98,-60],[0,0,0,186]],[[333,-4674,12426,-12901],[0,5299,-16510,8785],[0,0,141,-30],[0,0,0,124]],[[370,-2231,4575,-9433],[0,4249,-13240,7044],[0,0,95,-33],[0,0,0,127]],[[45,-7750,23963,-13228],[0,7701,-23884,13085],[0,0,689,-226],[0,0,0,90]],[[31,68],[0,101]],[[42,-17],[0,238]],[[36,170],[0,271]],[[31,51],[0,215]],[[8,-3],[0,46]],[[36]],[[3626,11047,8191,-3432,-7647,-4963],[0,4197,890,-7170,10244,-556],[0,0,898,5947,3314,-543],[0,0,0,260,120,-239],[0,0,0,0,102,65],[0,0,0,0,0,222]],[[2808,-11389,-8125,3505,3883,4929],[0,3153,534,-8906,868,-326],[0,0,1546,2647,-12591,-914],[0,0,0,110,-240,-246],[0,0,0,0,117,32],[0,0,0,0,0,221]],[[17649]],[[16]],[[10323,9686],[0,13]],[[15,5],[0,12]],[[62,15],[0,13]],[[36,-4],[0,13]],[[59,0],[0,12]]]
def tCertEk02_090_lam : List Int := [-243469825,156217237,109452186,149177811,-180322947,-42675799]
def tCertEk02_090_colss : List (List (List Int)) := [[[3602,-13798,-51151,-12591,67774,-53872],[0,2576,4974,-9637,-8524,-16552],[0,0,99,-49,-102,3],[0,0,0,145,0,282],[0,0,0,0,50,-17],[0,0,0,0,0,96]],[[9,-18,-92,1],[0,32,42,1],[0,0,93,-32],[0,0,0,39]],[[411,700,-1257,-13022],[0,78,-81,-253],[0,0,38,-22],[0,0,0,231]],[[489,831,-1505,-15481],[0,130,389,-716],[0,0,99,-69],[0,0,0,235]],[[311,530,-952,-9846],[0,43,23,-174],[0,0,89,-53],[0,0,0,191]],[[221,-1015,-4140,407],[0,214,-560,327],[0,0,2017,-674],[0,0,0,56]],[[31,46],[0,66]],[[200,-1340],[0,306]],[[71,-348],[0,282]],[[93,-572],[0,247]],[[1389,-9649],[0,66]],[[49]],[[3034,-6705,4803,21933,-9530,4359],[0,22278,7960,-1559,-12379,-8108],[0,0,603,2008,5285,-14],[0,0,0,213,532,244],[0,0,0,0,188,-8],[0,0,0,0,0,277]],[[4181,-21678,-8293,-138,12490,7756],[0,8447,-4102,-21873,6969,-4939],[0,0,1089,3016,-8220,419],[0,0,0,180,-395,260],[0,0,0,0,157,-201],[0,0,0,0,0,202]],[[14521]],[[16]],[[13,4],[0,14]],[[14,3],[0,12]],[[26,10],[0,14]],[[24,-1],[0,14]],[[41,1],[0,12]]]
def tCertR1s0_090_lam : List Int := [-33728855,2999429143,-112778200,360588824,287595029,731125789]
def tCertR1s0_090_colss : List (List (List Int)) := [[[1919,-10992,-31079,-2621,50167,10218],[0,2089,-248,-5492,-2247,-45293],[0,0,126,40,-153,612],[0,0,0,133,-13,649],[0,0,0,0,65,-83],[0,0,0,0,0,432]],[[9,-13,-68,-38],[0,31,24,13],[0,0,87,-28],[0,0,0,70]],[[12,-36,20,-80],[0,53,-62,6],[0,0,46,-13],[0,0,0,124]],[[24,-97,-531,41],[0,45,126,-23],[0,0,120,-71],[0,0,0,95]],[[9,-12,-38,-45],[0,32,-7,14],[0,0,81,-26],[0,0,0,87]],[[5519,-10138,-39141,-24969],[0,174,179,83],[0,0,402,-51],[0,0,0,155]],[[34,73],[0,124]],[[48,-38],[0,236]],[[45,87],[0,124]],[[36,39],[0,152]],[[3397,-27934],[0,70]],[[16373]],[[7426,47247,-3044,4486,7762,19733],[0,147,6,-72,51,-16],[0,0,59,-5,-79,89],[0,0,0,59,17,0],[0,0,0,0,70,57],[0,0,0,0,0,93]],[[9247,-47247,3044,-4486,-7762,-19733],[0,41,-4,-77,9,-80],[0,0,61,-28,-70,66],[0,0,0,60,-45,3],[0,0,0,0,73,-3],[0,0,0,0,0,111]],[[24]],[[25]],[[18529,30330],[0,22]],[[17,-6],[0,13]],[[9980,8765],[0,22]],[[52,-20],[0,22]],[[102,14],[0,13]],[[57]],[[35892]]]
def tCertR1s1_090_lam : List Int := [-293836281,3247374801,-110055684,301389232,302047047,732014378]
def tCertR1s1_090_colss : List (List (List Int)) := [[[1904,-10307,-30359,-1789,48981,17662],[0,2023,-151,-5658,-2039,-47153],[0,0,123,32,-154,547],[0,0,0,135,-18,700],[0,0,0,0,66,-99],[0,0,0,0,0,451]],[[9,-12,-68,-37],[0,31,17,13],[0,0,88,-25],[0,0,0,70]],[[12,-37,20,-78],[0,52,-62,4],[0,0,46,-14],[0,0,0,124]],[[62,-243,-1411,119],[0,43,120,-21],[0,0,123,-63],[0,0,0,94]],[[9,-12,-38,-43],[0,32,-11,12],[0,0,80,-24],[0,0,0,86]],[[5262,-7971,-27975,-24980],[0,165,77,91],[0,0,385,-47],[0,0,0,158]],[[34,70],[0,130]],[[48,-45],[0,221]],[[45,84],[0,131]],[[36,33],[0,156]],[[3293,-27357],[0,71]],[[16579]],[[6490,48184,-2979,4217,8176,19815],[0,139,3,-59,54,-16],[0,0,65,-11,-89,90],[0,0,0,60,13,-6],[0,0,0,0,71,64],[0,0,0,0,0,100]],[[10134,-48184,2979,-4217,-8176,-19815],[0,38,-7,-66,10,-79],[0,0,66,-28,-82,70],[0,0,0,56,-43,-15],[0,0,0,0,73,-4],[0,0,0,0,0,116]],[[14278]],[[16]],[[20437,32309],[0,21]],[[17,-5],[0,12]],[[8863,7393],[0,21]],[[59,-25],[0,21]],[[102,12],[0,12]],[[63]],[[99]]]
def tCertR2s0_090_lam : List Int := [-4590298,2518989428,-104110246,447495835,284994470,767772180]
def tCertR2s0_090_colss : List (List (List Int)) := [[[1937,-11488,-32870,-2987,53492,-1470],[0,2344,564,-6314,-3755,-42428],[0,0,119,39,-143,506],[0,0,0,139,-11,624],[0,0,0,0,65,-62],[0,0,0,0,0,366]],[[9,-12,-65,-33],[0,32,27,13],[0,0,87,-27],[0,0,0,66]],[[12,-34,18,-78],[0,54,-62,6],[0,0,46,-12],[0,0,0,122]],[[19,-76,-412,45],[0,47,135,-30],[0,0,120,-74],[0,0,0,94]],[[8,-12,-36,-43],[0,32,-5,13],[0,0,80,-27],[0,0,0,85]],[[6374,-15321,-54235,-25742],[0,183,238,80],[0,0,407,-57],[0,0,0,137]],[[34,72],[0,117]],[[48,-36],[0,237]],[[44,81],[0,119]],[[36,38],[0,148]],[[3488,-29682],[0,73]],[[16591]],[[8566,47044,-2694,5082,7373,19864],[0,145,9,-81,42,-21],[0,0,55,-1,-71,75],[0,0,0,58,18,3],[0,0,0,0,71,59],[0,0,0,0,0,90]],[[8827,-47044,2694,-5082,-7373,-19864],[0,44,-1,-84,3,-82],[0,0,58,-29,-61,49],[0,0,0,63,-45,8],[0,0,0,0,70,4],[0,0,0,0,0,107]],[[18]],[[635]],[[13929,22636],[0,22]],[[17,-6],[0,14]],[[11371,9935],[0,22]],[[45,-15],[0,22]],[[95,14],[0,14]],[[83]],[[77]]]
def tCertR2s1_090_lam : List Int := [-56311478,2716912789,-105891783,372927808,298194492,752402792]
def tCertR2s1_090_colss : List (List (List Int)) := [[[1903,-10642,-31043,-1371,50430,14957],[0,2267,214,-6421,-2896,-48452],[0,0,120,32,-149,499],[0,0,0,138,-17,680],[0,0,0,0,66,-84],[0,0,0,0,0,416]],[[9,-12,-67,-35],[0,31,19,13],[0,0,88,-26],[0,0,0,68]],[[12,-36,20,-77],[0,52,-62,4],[0,0,46,-14],[0,0,0,123]],[[36,-145,-831,82],[0,44,124,-23],[0,0,122,-64],[0,0,0,93]],[[8,-12,-38,-41],[0,32,-10,12],[0,0,80,-25],[0,0,0,85]],[[5588,-9668,-31941,-25480],[0,167,99,91],[0,0,389,-51],[0,0,0,150]],[[34,70],[0,126]],[[48,-45],[0,222]],[[45,81],[0,128]],[[36,32],[0,154]],[[3341,-28123],[0,72]],[[16721]],[[6941,48230,-2822,4466,7948,20054],[0,137,5,-62,49,-16],[0,0,63,-8,-85,81],[0,0,0,59,14,-3],[0,0,0,0,71,65],[0,0,0,0,0,98]],[[9943,-48230,2822,-4466,-7948,-20054],[0,39,-6,-68,7,-79],[0,0,64,-27,-78,59],[0,0,0,57,-43,-11],[0,0,0,0,72,0],[0,0,0,0,0,114]],[[41]],[[18]],[[16100,25361],[0,21]],[[17,-5],[0,12]],[[10533,8774],[0,21]],[[53,-21],[0,21]],[[99,13],[0,12]],[[77]],[[73]]]
def tCertLo_100_lam : List Int := [270969291,-49964747,-10228429,5965612,2701212,7847018]
def tCertLo_100_colss : List (List (List Int)) := [[[142,992,-5736,2586,6293,-3186],[0,139,526,186,-1749,1257],[0,0,2144,-974,-4460,1544],[0,0,0,192,-24,454],[0,0,0,0,100,-52],[0,0,0,0,0,204]],[[106,864,-2308,1478],[0,74,-158,169],[0,0,66,-29],[0,0,0,69]],[[83,593,-1624,857],[0,198,-432,648],[0,0,49,-47],[0,0,0,210]],[[251,2116,-5601,3730],[0,91,-194,255],[0,0,95,-42],[0,0,0,94]],[[106,878,-2337,1534],[0,114,-248,348],[0,0,55,-30],[0,0,0,117]],[[330,2569,-7257,4479],[0,295,-652,541],[0,0,604,-245],[0,0,0,130]],[[44,133],[0,104]],[[53,64],[0,214]],[[56,237],[0,142]],[[45,151],[0,158]],[[9,12],[0,38]],[[40]],[[2741,-3130,-1926,933,460,1446],[0,1237,59,-2987,889,-533],[0,0,134,-177,-2460,-28],[0,0,0,61,864,216],[0,0,0,0,461,111],[0,0,0,0,0,114]],[[221,-455,-749,-1927,-411,183],[0,3335,1728,-2247,-158,-1530],[0,0,431,1024,-2777,-94],[0,0,0,138,-306,-222],[0,0,0,0,112,38],[0,0,0,0,0,118]],[[16]],[[16233]],[[3346,-4932],[0,15]],[[16,-4],[0,14]],[[34,-16],[0,15]],[[43,5],[0,15]],[[60,2],[0,14]]]
def tCertHi_100_lam : List Int := [-448435822,58712447,18107281,-12073302,-15507385,-10423623]
def tCertHi_100_colss : List (List (List Int)) := [[[247,1605,-8310,-2853,6686,-15256],[0,2436,-10185,3498,7910,-3730],[0,0,4181,1,-13184,6071],[0,0,0,170,-119,465],[0,0,0,0,272,-97],[0,0,0,0,0,242]],[[9,-386,1156,-604],[0,2381,-7508,3448],[0,0,110,-29],[0,0,0,73]],[[24,-156,323,-530],[0,2394,-7547,3452],[0,0,100,-52],[0,0,0,180]],[[316,773,-4614,-4406],[0,3128,-9864,4506],[0,0,141,-28],[0,0,0,142]],[[17,-199,507,-512],[0,2567,-8094,3703],[0,0,96,-31],[0,0,0,126]],[[35,-838,2514,-1260],[0,6605,-20802,9578],[0,0,774,-199],[0,0,0,123]],[[32,77],[0,142]],[[44,-18],[0,248]],[[36,146],[0,318]],[[32,41],[0,220]],[[8,-10],[0,44]],[[38]],[[1608,6710,2908,-1940,-2494,-1681],[0,1834,1,-5768,2647,-24],[0,0,59,214,158,547],[0,0,0,176,77,79],[0,0,0,0,136,342],[0,0,0,0,0,251]],[[1505,-6710,-2909,1939,2487,1667],[0,1834,-1,-5772,2620,-73],[0,0,35,53,-226,-166],[0,0,0,172,-406,-646],[0,0,0,0,120,85],[0,0,0,0,0,270]],[[21184]],[[12]],[[3314,2556],[0,11]],[[15,1],[0,10]],[[67,13],[0,11]],[[48,-6],[0,11]],[[80,2],[0,10]]]
def tCertEk0_100_lam : List Int := [-347824856,372878051,114984929,-76687501,-98404969,-66149493]
def tCertEk0_100_colss : List (List (List Int)) := [[[626,4113,-21111,-7184,16648,-38574],[0,6136,-25662,8822,19938,-9366],[0,0,10535,8,-33239,15311],[0,0,0,170,-119,465],[0,0,0,0,273,-97],[0,0,0,0,0,242]],[[10,-2228,6961,-3274],[0,5655,-17833,8189],[0,0,110,-29],[0,0,0,73]],[[24,-903,2676,-1611],[0,5975,-18845,8624],[0,0,100,-53],[0,0,0,180]],[[797,1934,-11595,-11168],[0,7867,-24810,11335],[0,0,141,-28],[0,0,0,142]],[[17,-1384,4243,-2228],[0,6333,-19972,9139],[0,0,96,-31],[0,0,0,126]],[[36,-4654,14537,-6795],[0,16166,-50948,23445],[0,0,774,-199],[0,0,0,123]],[[32,77],[0,142]],[[44,-18],[0,248]],[[36,146],[0,318]],[[32,41],[0,220]],[[8,-10],[0,44]],[[38]],[[4052,16906,7330,-4881,-6278,-4219],[0,4620,4,-14520,6680,-13],[0,0,59,215,159,551],[0,0,0,176,77,80],[0,0,0,0,136,343],[0,0,0,0,0,251]],[[3791,-16911,-7330,4897,6268,4214],[0,4600,-5,-14517,6676,-28],[0,0,35,55,-230,-171],[0,0,0,174,-410,-652],[0,0,0,0,120,86],[0,0,0,0,0,270]],[[18705]],[[12]],[[8354,6443],[0,11]],[[15,1],[0,10]],[[67,13],[0,11]],[[48,-6],[0,11]],[[80,2],[0,10]]]
def tCertEk02_100_lam : List Int := [-262967425,186955562,112627780,117429124,-124463680,-1931253]
def tCertEk02_100_colss : List (List (List Int)) := [[[3137,-11532,-43062,-7537,59318,-39811],[0,4140,7713,-17394,-14123,-30459],[0,0,100,-56,-106,-11],[0,0,0,148,-1,289],[0,0,0,0,54,-18],[0,0,0,0,0,98]],[[9,-15,-80,-1],[0,29,26,5],[0,0,88,-31],[0,0,0,40]],[[424,789,-1443,-14446],[0,81,-88,-299],[0,0,40,-28],[0,0,0,240]],[[406,754,-1387,-13814],[0,100,275,-635],[0,0,99,-69],[0,0,0,250]],[[289,537,-984,-9830],[0,42,8,-194],[0,0,82,-57],[0,0,0,201]],[[1339,-7496,6285,-8878],[0,337,-2867,1178],[0,0,2154,-720],[0,0,0,57]],[[31,44],[0,67]],[[476,-2993],[0,285]],[[1027,-6522],[0,300]],[[921,-5846],[0,240]],[[2441,-15518],[0,61]],[[51]],[[2220,-4717,3918,18036,-2496,7108],[0,21959,9136,894,-11933,-4855],[0,0,899,779,2013,-4122],[0,0,0,2504,6626,5177],[0,0,0,0,183,-2],[0,0,0,0,0,321]],[[4966,-20931,-9587,-3759,11415,3373],[0,8145,-2277,-17693,-1393,-8539],[0,0,1588,2027,-6752,-4605],[0,0,0,1292,-4331,3519],[0,0,0,0,195,-269],[0,0,0,0,0,205]],[[15596]],[[12]],[[13,3],[0,12]],[[15,2],[0,10]],[[27,8],[0,12]],[[25,-1],[0,12]],[[42,1],[0,10]]]
def tCertR1s0_100_lam : List Int := [-10322533,4190005421,-155341366,293252602,409686755,891122441]
def tCertR1s0_100_colss : List (List (List Int)) := [[[1667,-9648,-26285,-3478,50629,23436],[0,1565,-927,-4237,-4,-47643],[0,0,140,57,-221,910],[0,0,0,136,-44,887],[0,0,0,0,90,-206],[0,0,0,0,0,559]],[[9,-9,-60,-42],[0,31,7,16],[0,0,86,-22],[0,0,0,72]],[[12,-35,19,-78],[0,54,-73,12],[0,0,55,-17],[0,0,0,121]],[[15,-41,-256,-21],[0,41,91,-1],[0,0,120,-51],[0,0,0,95]],[[8,-11,-35,-45],[0,32,-20,16],[0,0,78,-20],[0,0,0,86]],[[5006,-4089,-21469,-25591],[0,166,-1,89],[0,0,377,-35],[0,0,0,171]],[[34,79],[0,144]],[[47,-32],[0,216]],[[46,100],[0,145]],[[36,44],[0,167]],[[2968,-28150],[0,80]],[[17605]],[[10460,52585,-3629,4546,9571,20819],[0,103,-7,-60,65,-49],[0,0,81,-23,-109,141],[0,0,0,59,11,-23],[0,0,0,0,69,66],[0,0,0,0,0,109]],[[10942,-52585,3629,-4546,-9571,-20819],[0,38,-16,-64,26,-91],[0,0,80,-35,-107,125],[0,0,0,56,-44,-22],[0,0,0,0,72,-10],[0,0,0,0,0,131]],[[19]],[[19]],[[27754,34935],[0,17]],[[17,-4],[0,12]],[[9029,5464],[0,17]],[[48,-12],[0,17]],[[100,10],[0,12]],[[43]],[[36641]]]
def tCertR1s1_100_lam : List Int := [-461252768,4723092773,-152161186,160460735,422548924,857474894]
def tCertR1s1_100_colss : List (List (List Int)) := [[[1732,-7864,-27651,-4566,48305,28292],[0,1033,-604,-3474,1350,-45618],[0,0,137,46,-233,860],[0,0,0,153,-86,1325],[0,0,0,0,96,-388],[0,0,0,0,0,686]],[[9,-9,-65,-45],[0,31,-7,14],[0,0,89,-17],[0,0,0,75]],[[12,-38,21,-77],[0,52,-74,10],[0,0,55,-21],[0,0,0,121]],[[32,-87,-646,-50],[0,38,82,1],[0,0,135,-42],[0,0,0,100]],[[9,-11,-38,-45],[0,33,-30,13],[0,0,79,-18],[0,0,0,88]],[[4669,-2474,-14129,-25045],[0,186,-148,93],[0,0,345,-24],[0,0,0,181]],[[34,74],[0,170]],[[48,-43],[0,197]],[[47,104],[0,180]],[[36,32],[0,184]],[[2774,-27085],[0,82]],[[17694]],[[8257,53668,-3667,3867,10183,20667],[0,179,-301,112,474,-803],[0,0,208,-126,-260,486],[0,0,0,68,-3,-79],[0,0,0,0,70,93],[0,0,0,0,0,135]],[[12489,-53668,3668,-3867,-10184,-20665],[0,52,-277,85,400,-801],[0,0,229,-143,-327,565],[0,0,0,57,-39,-100],[0,0,0,0,75,-31],[0,0,0,0,0,162]],[[19325]],[[12]],[[32073,38916],[0,17]],[[17,-3],[0,10]],[[89,48],[0,17]],[[58,-17],[0,17]],[[109,9],[0,10]],[[45]],[[110]]]
def tCertR2s0_100_lam : List Int := [21459457,3688396980,-145068624,380500842,413828771,934666415]
def tCertR2s0_100_colss : List (List (List Int)) := [[[1584,-10038,-26382,-1922,52585,20445],[0,2058,-189,-5707,-2092,-50019],[0,0,129,52,-197,694],[0,0,0,144,-41,837],[0,0,0,0,90,-140],[0,0,0,0,0,463]],[[9,-9,-57,-37],[0,31,9,15],[0,0,86,-22],[0,0,0,68]],[[12,-34,17,-75],[0,54,-74,12],[0,0,56,-17],[0,0,0,118]],[[13,-35,-218,-11],[0,41,94,-5],[0,0,118,-51],[0,0,0,91]],[[8,-10,-34,-41],[0,33,-19,15],[0,0,78,-21],[0,0,0,83]],[[5506,-7002,-25270,-26505],[0,167,27,96],[0,0,385,-43],[0,0,0,154]],[[34,77],[0,135]],[[47,-31],[0,215]],[[46,92],[0,139]],[[36,41],[0,160]],[[2953,-29154],[0,83]],[[17912]],[[11596,52732,-3264,4940,9310,21026],[0,99,1,-67,51,-37],[0,0,72,-14,-96,101],[0,0,0,57,12,-17],[0,0,0,0,70,70],[0,0,0,0,0,104]],[[10630,-52732,3263,-4940,-9310,-21026],[0,39,-11,-68,15,-81],[0,0,72,-30,-92,83],[0,0,0,57,-45,-17],[0,0,0,0,69,2],[0,0,0,0,0,125]],[[17]],[[25]],[[23182,28996],[0,17]],[[16,-4],[0,12]],[[11566,6956],[0,17]],[[43,-10],[0,17]],[[94,10],[0,12]],[[50]],[[84]]]
def tCertR2s1_100_lam : List Int := [-159939674,4140145878,-148743995,214953899,418461149,870677954]
def tCertR2s1_100_colss : List (List (List Int)) := [[[1695,-8220,-26654,-4246,49687,27288],[0,1146,-643,-3734,1136,-46917],[0,0,136,49,-238,872],[0,0,0,152,-83,1250],[0,0,0,0,99,-350],[0,0,0,0,0,662]],[[9,-9,-62,-44],[0,30,-7,15],[0,0,87,-18],[0,0,0,75]],[[12,-38,21,-77],[0,53,-77,11],[0,0,56,-21],[0,0,0,122]],[[18,-42,-309,-33],[0,38,73,3],[0,0,129,-42],[0,0,0,99]],[[9,-11,-36,-45],[0,33,-30,14],[0,0,77,-18],[0,0,0,88]],[[4802,-2884,-15796,-25385],[0,181,-130,93],[0,0,357,-26],[0,0,0,179]],[[34,72],[0,165]],[[48,-44],[0,199]],[[47,101],[0,174]],[[36,31],[0,180]],[[2894,-27743],[0,81]],[[17753]],[[8291,53783,-3560,4231,10016,20839],[0,111,-46,-29,121,-142],[0,0,126,-59,-165,252],[0,0,0,65,1,-59],[0,0,0,0,70,87],[0,0,0,0,0,132]],[[12599,-53783,3560,-4231,-10016,-20839],[0,37,-47,-42,73,-172],[0,0,124,-65,-175,247],[0,0,0,55,-41,-79],[0,0,0,0,74,-23],[0,0,0,0,0,154]],[[8364]],[[12]],[[27925,33895],[0,17]],[[17,-3],[0,10]],[[5814,3283],[0,17]],[[57,-16],[0,17]],[[105,8],[0,10]],[[45]],[[110]]]
def tCertLo_110_lam : List Int := [252310574,-48471371,-10237198,2480604,6075750,10700413]
def tCertLo_110_colss : List (List (List Int)) := [[[423,2099,-6376,500,696,-5151],[0,394,1348,661,-4508,3188],[0,0,3790,-1913,-7714,1263],[0,0,0,183,-15,406],[0,0,0,0,94,-37],[0,0,0,0,0,164]],[[199,1360,-3662,1855],[0,62,-126,118],[0,0,64,-24],[0,0,0,59]],[[351,1472,-4494,7],[0,603,-1278,2106],[0,0,46,-39],[0,0,0,208]],[[402,2058,-5932,1320],[0,766,-1621,2696],[0,0,92,-41],[0,0,0,113]],[[306,1505,-4384,794],[0,525,-1113,1843],[0,0,53,-28],[0,0,0,128]],[[515,3506,-9496,4806],[0,236,-417,315],[0,0,656,-221],[0,0,0,95]],[[43,133],[0,96]],[[55,113],[0,228]],[[81,459],[0,169]],[[50,219],[0,173]],[[9,10],[0,35]],[[37]],[[4083,-4117,-1442,176,887,1497],[0,1371,48,-3288,852,-253],[0,0,80,-53,-348,416],[0,0,0,96,955,118],[0,0,0,0,284,60],[0,0,0,0,0,140]],[[281,-1709,-908,-2299,1000,804],[0,3989,1116,-2296,-194,-1288],[0,0,135,440,-1043,217],[0,0,0,320,-700,-377],[0,0,0,0,99,58],[0,0,0,0,0,135]],[[13]],[[16154]],[[2665,-3876],[0,15]],[[14,0],[0,13]],[[30,-13],[0,15]],[[39,6],[0,15]],[[56,-1],[0,13]]]
def tCertHi_110_lam : List Int := [-531311504,73788323,22963611,-20523863,-20911495,-11291510]
def tCertHi_110_colss : List (List (List Int)) := [[[27,-1294,4859,-1786,-3229,-441],[0,3444,-13895,3206,10702,-4309],[0,0,6366,18,-19245,6436],[0,0,0,188,-131,680],[0,0,0,0,246,-111],[0,0,0,0,0,400]],[[15,-2763,8233,-2810],[0,2393,-7223,2350],[0,0,102,-21],[0,0,0,90]],[[21,-1992,5861,-2165],[0,3103,-9364,3000],[0,0,92,-46],[0,0,0,178]],[[180,1063,-4371,-2821],[0,5891,-17765,5522],[0,0,132,-28],[0,0,0,174]],[[18,-2806,8341,-2927],[0,2968,-8956,2861],[0,0,89,-28],[0,0,0,131]],[[47,-4463,13166,-4528],[0,6876,-20712,6853],[0,0,740,-117],[0,0,0,159]],[[33,62],[0,200]],[[47,-52],[0,251]],[[37,54],[0,381]],[[34,2],[0,234]],[[8,-17],[0,44]],[[43]],[[1683,9957,3103,-2787,-2967,-1964],[0,2777,17,-8138,2800,285],[0,0,55,940,1552,5680],[0,0,0,847,1562,5553],[0,0,0,0,288,1112],[0,0,0,0,0,308]],[[2395,-9947,-3093,2755,2717,1213],[0,2814,62,-8155,1866,-2381],[0,0,242,1208,-3245,-7743],[0,0,0,187,-412,-1086],[0,0,0,0,115,90],[0,0,0,0,0,314]],[[24115]],[[8]],[[25,13],[0,9]],[[16,-1],[0,8]],[[56,8],[0,9]],[[59,-6],[0,9]],[[103,2],[0,8]]]
def tCertEk0_110_lam : List Int := [-349458825,364173464,113308727,-101267519,-103013155,-55368865]
def tCertEk0_110_colss : List (List (List Int)) := [[[35,-5657,22310,-6031,-16405,4324],[0,5863,-23696,5465,18339,-7351],[0,0,14144,41,-42769,14301],[0,0,0,188,-131,680],[0,0,0,0,246,-111],[0,0,0,0,0,400]],[[27,-7566,22644,-7607],[0,2939,-8870,2886],[0,0,102,-21],[0,0,0,90]],[[31,-6705,20015,-6836],[0,4706,-14204,4552],[0,0,92,-46],[0,0,0,178]],[[396,2355,-9662,-6197],[0,13114,-39551,12294],[0,0,132,-28],[0,0,0,174]],[[31,-8212,24565,-8299],[0,3860,-11647,3721],[0,0,89,-28],[0,0,0,131]],[[68,-14855,44364,-14927],[0,10458,-31519,10428],[0,0,741,-117],[0,0,0,159]],[[33,62],[0,200]],[[47,-52],[0,251]],[[37,54],[0,381]],[[34,2],[0,234]],[[8,-17],[0,44]],[[43]],[[3739,22121,6891,-6189,-6583,-4350],[0,6165,37,-18067,6225,658],[0,0,95,2583,4512,16361],[0,0,0,1082,2024,7210],[0,0,0,0,290,1121],[0,0,0,0,0,309]],[[5321,-22098,-6870,6118,6022,2666],[0,6247,138,-18103,4134,-5324],[0,0,536,2720,-7287,-17424],[0,0,0,189,-415,-1096],[0,0,0,0,115,90],[0,0,0,0,0,314]],[[19237]],[[8]],[[25,13],[0,9]],[[16,-1],[0,8]],[[56,8],[0,9]],[[59,-6],[0,9]],[[103,2],[0,8]]]
def tCertEk02_110_lam : List Int := [-290217896,229939671,114272584,70969362,-87946598,12283151]
def tCertEk02_110_colss : List (List (List Int)) := [[[1860,-8905,-28561,10341,45225,3319],[0,360,628,-1768,-1307,-3166],[0,0,103,-71,-118,-34],[0,0,0,157,-3,306],[0,0,0,0,61,-21],[0,0,0,0,0,103]],[[9,-13,-69,-3],[0,27,6,11],[0,0,83,-29],[0,0,0,42]],[[37,50,-118,-1263],[0,82,-96,-349],[0,0,44,-44],[0,0,0,254]],[[359,1166,240,-18216],[0,95,250,-811],[0,0,102,-112],[0,0,0,284]],[[27,42,-100,-928],[0,41,-9,-210],[0,0,75,-72],[0,0,0,215]],[[407,-1923,216,-1896],[0,226,-607,349],[0,0,911,-304],[0,0,0,60]],[[33,43],[0,70]],[[255,-1362],[0,252]],[[212,-1109],[0,272]],[[2711,-15072],[0,220]],[[3136,-18114],[0,55]],[[54]],[[625,-8734,-2592,8559,16501,12057],[0,20354,10182,6648,-7390,1444],[0,0,318,-617,-1742,-2814],[0,0,0,503,1284,965],[0,0,0,0,175,-4],[0,0,0,0,0,284]],[[6182,-21340,-10429,-5449,9492,126],[0,5930,1236,-9399,-15510,-12351],[0,0,452,209,-901,-1929],[0,0,0,98,-332,111],[0,0,0,0,188,-198],[0,0,0,0,0,188]],[[16775]],[[9]],[[12,2],[0,10]],[[15,1],[0,8]],[[28,7],[0,10]],[[26,-1],[0,10]],[[43,0],[0,8]]]
def tCertR1s0_110_lam : List Int := [686150,6135598584,-217579555,123985608,557069159,1036876714]
def tCertR1s0_110_colss : List (List (List Int)) := [[[1016,-5575,-21015,304,42862,35093],[0,2013,3175,-11207,106,-95754],[0,0,141,-54,-184,-292],[0,0,0,267,-253,2082],[0,0,0,0,131,-263],[0,0,0,0,0,509]],[[9,-5,-62,-34],[0,33,-22,14],[0,0,93,-13],[0,0,0,67]],[[12,-33,16,-67],[0,57,-96,18],[0,0,67,-26],[0,0,0,113]],[[13,-20,-211,-30],[0,38,55,3],[0,0,139,-24],[0,0,0,95]],[[8,-9,-39,-36],[0,35,-42,13],[0,0,82,-16],[0,0,0,81]],[[1840,-4124,106,-9988],[0,275,-417,169],[0,0,367,-30],[0,0,0,147]],[[34,76],[0,176]],[[47,-40],[0,182]],[[47,91],[0,230]],[[36,21],[0,183]],[[1666,-23225],[0,116]],[[15424]],[[13052,58995,-4521,2573,11673,22080],[0,2116,-6879,4199,7765,-20726],[0,0,1710,-247,-2837,-606],[0,0,0,179,-164,-727],[0,0,0,0,93,230],[0,0,0,0,0,164]],[[13023,-59025,4658,-2657,-11827,-21660],[0,932,-6772,4143,7504,-21168],[0,0,1767,-284,-2905,-417],[0,0,0,190,-146,-787],[0,0,0,0,66,-4],[0,0,0,0,0,226]],[[16]],[[13]],[[43569,42137],[0,14]],[[16,-2],[0,10]],[[70,25],[0,14]],[[42,-8],[0,14]],[[100,7],[0,10]],[[33]],[[41800]]]
def tCertR1s1_110_lam : List Int := [-1393064000,7852808277,-189890876,-168093326,402246792,755315972]
def tCertR1s1_110_colss : List (List (List Int)) := [[[1069,7671,-62247,7607,53590,65221],[0,91,-420,65,330,47],[0,0,228,-101,-234,-953],[0,0,0,106,-11,600],[0,0,0,0,70,-87],[0,0,0,0,0,689]],[[16,106,-566,6],[0,90,-314,55],[0,0,129,-16],[0,0,0,77]],[[12,-35,17,-71],[0,50,-73,3],[0,0,52,-16],[0,0,0,123]],[[224,2050,-10791,573],[0,95,-346,62],[0,0,169,-21],[0,0,0,108]],[[14,82,-460,2],[0,91,-319,57],[0,0,115,-21],[0,0,0,90]],[[409,-720,-728,-2194],[0,613,-1751,336],[0,0,637,-42],[0,0,0,176]],[[34,52],[0,220]],[[49,-62],[0,225]],[[48,75],[0,305]],[[38,-2],[0,212]],[[9,-19],[0,46]],[[15963]],[[10551,64090,-3919,-4170,8444,16547],[0,472,4116,-17329,-4245,14778],[0,0,6988,2892,-12807,-9743],[0,0,0,2446,-395,-2805],[0,0,0,0,78,213],[0,0,0,0,0,248]],[[15478,-63955,4076,3131,-8538,-15560],[0,4189,2725,-17950,-1644,17272],[0,0,7556,181,-13338,-7379],[0,0,0,108,-61,-390],[0,0,0,0,72,4],[0,0,0,0,0,250]],[[37472]],[[8]],[[54389,48777],[0,13]],[[18,-2],[0,8]],[[33,5],[0,13]],[[50,-9],[0,13]],[[107,3],[0,8]],[[33]],[[114]]]
def tCertR2s0_110_lam : List Int := [5250204,5604906072,-206948101,183323553,556875627,1062190815]
def tCertR2s0_110_colss : List (List (List Int)) := [[[1056,-6538,-20000,-1099,47807,34792],[0,1563,1681,-8949,2454,-85145],[0,0,130,-10,-218,72],[0,0,0,310,-350,2699],[0,0,0,0,148,-323],[0,0,0,0,0,560]],[[9,-5,-60,-36],[0,32,-20,14],[0,0,91,-13],[0,0,0,69]],[[12,-33,15,-68],[0,59,-105,22],[0,0,70,-26],[0,0,0,114]],[[11,-15,-150,-33],[0,37,46,7],[0,0,126,-23],[0,0,0,95]],[[8,-9,-39,-38],[0,35,-43,14],[0,0,81,-16],[0,0,0,82]],[[2757,-3613,-4960,-14161],[0,252,-373,149],[0,0,386,-30],[0,0,0,155]],[[34,80],[0,178]],[[47,-38],[0,188]],[[48,107],[0,221]],[[36,28],[0,183]],[[1999,-26364],[0,109]],[[16268]],[[13281,58764,-4271,3805,11564,22305],[0,1649,-6228,2901,7996,-15762],[0,0,322,-196,-381,651],[0,0,0,94,-42,-237],[0,0,0,0,82,175],[0,0,0,0,0,159]],[[13061,-58783,4371,-3851,-11691,-22048],[0,703,-6157,2838,7804,-16114],[0,0,353,-222,-454,755],[0,0,0,86,-66,-272],[0,0,0,0,67,-12],[0,0,0,0,0,214]],[[16]],[[13]],[[39851,38506],[0,14]],[[17,-2],[0,10]],[[100,38],[0,14]],[[43,-8],[0,14]],[[101,7],[0,10]],[[33]],[[194]]]
def tCertR2s1_110_lam : List Int := [-971531090,7144700420,-188096080,-90366843,387325236,759832602]
def tCertR2s1_110_colss : List (List (List Int)) := [[[793,3985,-42281,6980,37755,83605],[0,77,-353,54,278,61],[0,0,260,-127,-263,-1336],[0,0,0,109,-17,708],[0,0,0,0,74,-144],[0,0,0,0,0,751]],[[12,43,-277,-22],[0,73,-237,41],[0,0,124,-15],[0,0,0,78]],[[12,-36,17,-71],[0,51,-76,4],[0,0,54,-17],[0,0,0,122]],[[269,2083,-12039,453],[0,84,-310,55],[0,0,175,-22],[0,0,0,109]],[[11,25,-197,-26],[0,71,-228,40],[0,0,109,-19],[0,0,0,90]],[[458,-876,-426,-2547],[0,471,-1112,227],[0,0,548,-31],[0,0,0,178]],[[34,52],[0,226]],[[49,-61],[0,220]],[[48,75],[0,308]],[[38,-2],[0,215]],[[9,-20],[0,47]],[[16013]],[[10427,63227,-3932,-2284,8207,16829],[0,500,-762,12593,-1806,-25033],[0,0,8099,-2877,-13551,-2159],[0,0,0,1559,-415,-2990],[0,0,0,0,79,223],[0,0,0,0,0,250]],[[15463,-63180,4039,1674,-8243,-15679],[0,2470,2519,-13099,-1127,24681],[0,0,7680,301,-13609,-8257],[0,0,0,140,-77,-591],[0,0,0,0,72,-2],[0,0,0,0,0,253]],[[30632]],[[8]],[[50558,45362],[0,13]],[[18,-2],[0,8]],[[34,6],[0,13]],[[51,-9],[0,13]],[[108,4],[0,8]],[[33]],[[114]]]
def tCertLo_115_lam : List Int := [247906233,-45396098,-9969735,-2808212,7776774,12136117]
def tCertLo_115_colss : List (List (List Int)) := [[[419,2255,-4695,469,-3344,-2872],[0,980,2833,1858,-10075,7462],[0,0,1151,-622,-2324,4],[0,0,0,189,-14,468],[0,0,0,0,92,-33],[0,0,0,0,0,168]],[[114,699,-1914,820],[0,57,-114,100],[0,0,63,-21],[0,0,0,55]],[[374,2249,-6196,2505],[0,164,-343,457],[0,0,45,-29],[0,0,0,171]],[[703,3395,-9892,1825],[0,246,-514,836],[0,0,91,-40],[0,0,0,109]],[[236,1405,-3878,1537],[0,112,-232,326],[0,0,52,-24],[0,0,0,109]],[[203,1244,-3323,1444],[0,220,-319,248],[0,0,660,-191],[0,0,0,90]],[[45,150],[0,96]],[[56,128],[0,214]],[[84,474],[0,163]],[[51,214],[0,159]],[[9,9],[0,35]],[[37]],[[5400,-4977,-1138,-588,932,1199],[0,1985,-224,-4690,1272,-2012],[0,0,566,-29,1274,3897],[0,0,0,31,79,8],[0,0,0,0,152,98],[0,0,0,0,0,138]],[[411,-1886,-1007,-3806,1362,-1228],[0,5015,662,-2704,91,-2448],[0,0,462,-732,1487,3627],[0,0,0,130,-240,-138],[0,0,0,0,91,96],[0,0,0,0,0,130]],[[12]],[[16003]],[[47,-67],[0,15]],[[14,2],[0,13]],[[29,-11],[0,15]],[[36,6],[0,15]],[[56,-2],[0,13]]]
def tCertHi_115_lam : List Int := [-603588706,85213265,26449908,-23683816,-23946997,-11180230]
def tCertHi_115_colss : List (List (List Int)) := [[[102,-4673,17175,-4227,-12920,4177],[0,910,-4962,405,6983,-3554],[0,0,7130,78,-20661,6703],[0,0,0,182,-111,671],[0,0,0,0,217,-134],[0,0,0,0,0,476]],[[100,-4588,12482,-4198],[0,454,-1303,342],[0,0,94,-19],[0,0,0,99]],[[100,-4481,12177,-4127],[0,772,-2214,502],[0,0,83,-46],[0,0,0,187]],[[208,-4762,12327,-6772],[0,5606,-15996,2331],[0,0,123,-26],[0,0,0,193]],[[111,-5056,13755,-4636],[0,588,-1683,368],[0,0,82,-27],[0,0,0,140]],[[231,-10289,27955,-9414],[0,1869,-5314,1627],[0,0,692,-98],[0,0,0,179]],[[34,31],[0,223]],[[49,-84],[0,251]],[[39,-37],[0,416]],[[36,-35],[0,243]],[[9,-23],[0,44]],[[45]],[[1357,11157,3535,-2697,-3522,-2062],[0,4000,179,-9298,3088,561],[0,0,178,-1214,-2418,-9170],[0,0,0,422,537,2068],[0,0,0,0,202,845],[0,0,0,0,0,366]],[[2965,-11417,-3511,3358,3032,1224],[0,3183,21,-9093,2410,-2134],[0,0,479,1187,-3612,-9337],[0,0,0,108,-228,-664],[0,0,0,0,119,44],[0,0,0,0,0,319]],[[26214]],[[7]],[[18,7],[0,8]],[[17,-1],[0,7]],[[48,6],[0,8]],[[65,-5],[0,8]],[[109,2],[0,7]]]
def tCertEk0_115_lam : List Int := [-363994866,358299925,111188767,-99566855,-100544402,-46736334]
def tCertEk0_115_colss : List (List (List Int)) := [[[207,-9702,35713,-8694,-26924,8959],[0,965,-9247,386,18954,-7510],[0,0,13859,152,-40166,13032],[0,0,0,182,-110,670],[0,0,0,0,217,-134],[0,0,0,0,0,476]],[[205,-9441,25697,-8629],[0,456,-1307,343],[0,0,94,-19],[0,0,0,99]],[[203,-9290,25281,-8505],[0,781,-2239,508],[0,0,83,-46],[0,0,0,187]],[[425,-9871,25592,-13895],[0,11421,-32588,4738],[0,0,123,-26],[0,0,0,194]],[[226,-10421,28365,-9530],[0,591,-1691,370],[0,0,82,-27],[0,0,0,140]],[[466,-21334,58049,-19499],[0,1894,-5386,1649],[0,0,692,-98],[0,0,0,179]],[[34,31],[0,223]],[[49,-84],[0,251]],[[39,-37],[0,417]],[[36,-35],[0,243]],[[9,-23],[0,44]],[[45]],[[2782,22878,7247,-5528,-7213,-4217],[0,8201,367,-19062,6336,1165],[0,0,357,-2580,-5072,-19289],[0,0,0,429,550,2121],[0,0,0,0,203,850],[0,0,0,0,0,367]],[[6081,-23411,-7198,6885,6207,2489],[0,6525,45,-18638,4941,-4391],[0,0,982,2448,-7432,-19249],[0,0,0,109,-228,-666],[0,0,0,0,119,44],[0,0,0,0,0,319]],[[19732]],[[7]],[[18,7],[0,8]],[[17,-1],[0,7]],[[48,6],[0,8]],[[65,-5],[0,8]],[[109,2],[0,7]]]
def tCertEk02_115_lam : List Int := [-305418544,256284075,115419135,41255510,-116056666,-23473309]
def tCertEk02_115_colss : List (List (List Int)) := [[[1179,-5959,-17938,10139,32364,8543],[0,466,765,-2542,-1850,-4579],[0,0,106,-85,-133,-54],[0,0,0,168,-7,329],[0,0,0,0,71,-25],[0,0,0,0,0,109]],[[9,-11,-60,-5],[0,27,-8,15],[0,0,78,-28],[0,0,0,44]],[[46,68,-168,-1720],[0,86,-109,-411],[0,0,47,-65],[0,0,0,274]],[[400,976,-730,-19227],[0,65,146,-625],[0,0,103,-136],[0,0,0,311]],[[33,53,-131,-1265],[0,41,-21,-234],[0,0,70,-86],[0,0,0,235]],[[342,-1637,910,-1850],[0,235,-572,344],[0,0,706,-236],[0,0,0,63]],[[34,43],[0,73]],[[174,-820],[0,233]],[[275,-1377],[0,270]],[[468,-2413],[0,213]],[[2650,-14631],[0,52]],[[56]],[[636,-22772,-9857,-1608,13941,3371],[0,5311,3789,4106,1322,-2345],[0,0,681,-4558,-11845,-10769],[0,0,0,2292,5756,3671],[0,0,0,0,179,-25],[0,0,0,0,0,280]],[[7024,-23042,-10341,-3523,10763,2227],[0,3980,1585,-5719,-15691,-9525],[0,0,1590,588,-2703,-7115],[0,0,0,90,-391,88],[0,0,0,0,218,-203],[0,0,0,0,0,187]],[[17387]],[[7]],[[12,2],[0,8]],[[16,0],[0,8]],[[30,6],[0,8]],[[28,-1],[0,8]],[[44,0],[0,8]]]
def tCertR2s0_115_lam : List Int := [3434359,7272980332,-242245973,132887,459396582,900634214]
def tCertR2s0_115_colss : List (List (List Int)) := [[[231,-2263,-7589,6433,12732,80463],[0,355,-2815,9484,-14695,91565],[0,0,908,-2621,3202,-25657],[0,0,0,447,-883,4360],[0,0,0,0,231,-397],[0,0,0,0,0,631]],[[9,-2,-62,-37],[0,38,-57,17],[0,0,96,-12],[0,0,0,71]],[[12,-28,-2,-64],[0,78,-190,42],[0,0,87,-31],[0,0,0,116]],[[9,-3,-86,-37],[0,39,-11,12],[0,0,123,-14],[0,0,0,100]],[[8,-6,-47,-37],[0,42,-83,20],[0,0,87,-17],[0,0,0,85]],[[4030,-489,-20338,-17842],[0,16194,-41589,9501],[0,0,491,-32],[0,0,0,162]],[[34,72],[0,202]],[[48,-45],[0,194]],[[48,120],[0,293]],[[37,16],[0,192]],[[10,-56],[0,77]],[[18103]],[[14617,63849,-4754,-65,9081,18205],[0,1944,-3251,6561,-219,-39404],[0,0,5930,-11,-10435,-5007],[0,0,0,430,-313,-1783],[0,0,0,0,97,303],[0,0,0,0,0,215]],[[14481,-63876,4820,-71,-9075,-17386],[0,624,-3142,6533,-406,-39649],[0,0,5936,-37,-10424,-4870],[0,0,0,744,-573,-3795],[0,0,0,0,68,-9],[0,0,0,0,0,275]],[[15]],[[11]],[[52916,43913],[0,12]],[[17,-2],[0,9]],[[98,27],[0,12]],[[43,-6],[0,12]],[[102,5],[0,9]],[[28]],[[20791]]]
def tCertR2s1_115_lam : List Int := [-576067778,9693923695,-99626597,-1768738456,185885199,288267528]
def tCertR2s1_115_colss : List (List (List Int)) := [[[301,28063,-65330,9576,-53043,5079],[0,974,24778,258,-79840,9128],[0,0,45407,-206,-131348,15131],[0,0,0,114,-129,731],[0,0,0,0,245,-393],[0,0,0,0,0,787]],[[211,19484,-58135,6750],[0,828,-2403,330],[0,0,96,-11],[0,0,0,85]],[[329,30346,-90552,10487],[0,1184,-3435,470],[0,0,85,-27],[0,0,0,130]],[[834,76684,-228819,26288],[0,839,-2433,345],[0,0,126,-16],[0,0,0,134]],[[310,28591,-85314,9874],[0,836,-2426,335],[0,0,84,-16],[0,0,0,100]],[[1101,124611,-370458,44421],[0,9606,-28010,3759],[0,0,632,-33],[0,0,0,180]],[[36,20],[0,249]],[[52,-85],[0,233]],[[50,20],[0,378]],[[39,-31],[0,230]],[[9,-23],[0,46]],[[20500]],[[16476,119034,-1247,-23232,2511,3586],[0,26895,1481,-85959,7391,-4109],[0,0,11375,4245,-20508,-27570],[0,0,0,192,11,-177],[0,0,0,0,76,231],[0,0,0,0,0,333]],[[30560,-118221,1202,20755,-2144,-3491],[0,30270,1105,-86675,8066,-3183],[0,0,11422,1825,-20294,-27704],[0,0,0,65,-45,-335],[0,0,0,0,75,-13],[0,0,0,0,0,289]],[[60]],[[7]],[[35,25],[0,11]],[[19,-2],[0,7]],[[68,15],[0,11]],[[53,-7],[0,11]],[[112,2],[0,7]],[[29]],[[88]]]
def tCertLo_118_lam : List Int := [240004492,-44842203,-9848158,-2956022,7783101,12050748]
def tCertLo_118_colss : List (List (List Int)) := [[[420,2242,-4670,440,-3322,-2909],[0,991,2830,1894,-10101,7533],[0,0,1159,-633,-2339,-9],[0,0,0,189,-14,468],[0,0,0,0,92,-33],[0,0,0,0,0,168]],[[115,703,-1925,826],[0,57,-113,100],[0,0,63,-21],[0,0,0,55]],[[378,2262,-6232,2524],[0,164,-342,459],[0,0,45,-29],[0,0,0,171]],[[703,3370,-9830,1781],[0,256,-534,872],[0,0,91,-40],[0,0,0,108]],[[240,1427,-3937,1565],[0,112,-232,328],[0,0,52,-24],[0,0,0,109]],[[203,1238,-3307,1437],[0,218,-313,246],[0,0,660,-191],[0,0,0,90]],[[45,150],[0,95]],[[56,129],[0,214]],[[85,476],[0,163]],[[51,215],[0,159]],[[9,9],[0,35]],[[37]],[[5495,-4966,-1135,-603,940,1206],[0,1974,-227,-4674,1265,-2017],[0,0,560,-25,1252,3834],[0,0,0,32,81,8],[0,0,0,0,151,96],[0,0,0,0,0,137]],[[419,-1989,-1018,-3751,1369,-1155],[0,4959,638,-2761,111,-2473],[0,0,459,-711,1460,3571],[0,0,0,128,-239,-136],[0,0,0,0,91,95],[0,0,0,0,0,129]],[[12]],[[15912]],[[31,-43],[0,14]],[[14,2],[0,13]],[[28,-11],[0,14]],[[36,6],[0,14]],[[56,-2],[0,13]]]
def tCertHi_118_lam : List Int := [-662142054,93865068,28979846,-25703734,-26270105,-11047513]
def tCertHi_118_colss : List (List (List Int)) := [[[196,-5681,19627,-4673,-14692,4911],[0,595,-6714,66,14297,-5715],[0,0,6638,44,-18501,5649],[0,0,0,177,-94,655],[0,0,0,0,196,-162],[0,0,0,0,0,550]],[[194,-5416,13661,-4613],[0,283,-779,159],[0,0,88,-18],[0,0,0,108]],[[190,-5273,13292,-4504],[0,463,-1273,184],[0,0,76,-47],[0,0,0,195]],[[329,-7780,19332,-7885],[0,3440,-9381,-82],[0,0,115,-28],[0,0,0,211]],[[212,-5935,14968,-5058],[0,356,-977,127],[0,0,76,-27],[0,0,0,148]],[[446,-12378,31193,-10540],[0,1200,-3262,927],[0,0,657,-85],[0,0,0,198]],[[35,-1],[0,239]],[[52,-110],[0,249]],[[43,-122],[0,432]],[[38,-67],[0,248]],[[10,-27],[0,43]],[[48]],[[1029,11721,3822,-2027,-4113,-2201],[0,5633,494,-10258,3093,713],[0,0,387,-1275,-2620,-10396],[0,0,0,302,258,1018],[0,0,0,0,148,594],[0,0,0,0,0,411]],[[3459,-12525,-3807,3782,3258,1230],[0,3496,-30,-9771,2866,-1826],[0,0,712,1120,-3817,-10478],[0,0,0,80,-162,-502],[0,0,0,0,126,13],[0,0,0,0,0,314]],[[27756]],[[6]],[[16,5],[0,8]],[[18,-1],[0,7]],[[42,5],[0,8]],[[71,-5],[0,8]],[[112,2],[0,7]]]
def tCertLo_120_lam : List Int := [234621537,-44401372,-9752748,-3057308,7782973,11976706]
def tCertLo_120_colss : List (List (List Int)) := [[[420,2228,-4652,417,-3289,-2942],[0,998,2827,1917,-10118,7578],[0,0,1168,-643,-2355,-17],[0,0,0,189,-14,467],[0,0,0,0,92,-32],[0,0,0,0,0,167]],[[116,707,-1937,831],[0,56,-112,100],[0,0,63,-21],[0,0,0,55]],[[381,2269,-6252,2535],[0,164,-342,461],[0,0,45,-29],[0,0,0,171]],[[702,3346,-9770,1745],[0,264,-550,901],[0,0,91,-40],[0,0,0,108]],[[244,1442,-3981,1586],[0,112,-232,329],[0,0,52,-24],[0,0,0,109]],[[204,1237,-3305,1436],[0,218,-309,245],[0,0,661,-192],[0,0,0,90]],[[45,150],[0,95]],[[56,130],[0,214]],[[85,477],[0,162]],[[51,215],[0,159]],[[9,9],[0,35]],[[37]],[[5555,-4952,-1131,-613,945,1209],[0,1963,-229,-4657,1259,-2018],[0,0,554,-23,1233,3778],[0,0,0,32,82,9],[0,0,0,0,150,96],[0,0,0,0,0,137]],[[424,-2054,-1023,-3710,1373,-1102],[0,4915,621,-2793,124,-2485],[0,0,454,-694,1437,3521],[0,0,0,126,-238,-134],[0,0,0,0,91,95],[0,0,0,0,0,129]],[[12]],[[15839]],[[27,-36],[0,14]],[[14,2],[0,13]],[[27,-10],[0,14]],[[36,6],[0,14]],[[56,-2],[0,13]]]
def tCertHi_120_lam : List Int := [-709691792,100540496,30863537,-26999824,-28094019,-10982508]
def tCertHi_120_colss : List (List (List Int)) := [[[289,-6490,21287,-4982,-15722,5305],[0,605,-9151,-10,20490,-7535],[0,0,5109,-14,-13762,3877],[0,0,0,174,-81,633],[0,0,0,0,179,-194],[0,0,0,0,0,620]],[[285,-6100,14472,-4911],[0,221,-588,88],[0,0,83,-18],[0,0,0,117]],[[278,-5932,14068,-4786],[0,349,-926,66],[0,0,71,-48],[0,0,0,202]],[[470,-9271,21795,-8422],[0,2104,-5530,-845],[0,0,110,-30],[0,0,0,228]],[[311,-6653,15784,-5360],[0,271,-719,36],[0,0,71,-28],[0,0,0,156]],[[665,-14167,33591,-11403],[0,956,-2510,663],[0,0,631,-76],[0,0,0,215]],[[37,-31],[0,251]],[[55,-131],[0,247]],[[48,-196],[0,435]],[[41,-94],[0,249]],[[10,-31],[0,42]],[[50]],[[733,11347,3937,-427,-4838,-2424],[0,8038,1101,-11027,2645,646],[0,0,582,-1322,-2707,-11169],[0,0,0,282,182,738],[0,0,0,0,122,425],[0,0,0,0,0,438]],[[3886,-13385,-4023,4089,3426,1239],[0,3767,-87,-10285,3243,-1522],[0,0,927,1044,-3935,-11307],[0,0,0,65,-129,-416],[0,0,0,0,133,-7],[0,0,0,0,0,306]],[[28932]],[[6]],[[14,4],[0,7]],[[19,-1],[0,6]],[[38,4],[0,7]],[[77,-5],[0,7]],[[113,1],[0,6]]]
def tCertLo_150_lam : List Int := [176076243,-39208280,-8619990,-4128462,7662696,11034810]
def tCertLo_150_colss : List (List (List Int)) := [[[438,2191,-4649,202,-3117,-3361],[0,1048,2811,2061,-10165,7837],[0,0,1217,-724,-2431,-127],[0,0,0,188,-13,464],[0,0,0,0,90,-32],[0,0,0,0,0,164]],[[126,735,-2013,864],[0,54,-106,97],[0,0,62,-21],[0,0,0,54]],[[398,2270,-6255,2551],[0,163,-337,472],[0,0,45,-29],[0,0,0,171]],[[691,3072,-9052,1344],[0,338,-701,1187],[0,0,90,-42],[0,0,0,106]],[[270,1532,-4225,1706],[0,112,-230,340],[0,0,51,-25],[0,0,0,108]],[[213,1233,-3300,1431],[0,207,-264,226],[0,0,663,-195],[0,0,0,89]],[[46,152],[0,93]],[[57,137],[0,212]],[[89,491],[0,156]],[[53,223],[0,155]],[[9,10],[0,35]],[[37]],[[6404,-4792,-1089,-734,1005,1253],[0,1844,-240,-4455,1209,-1943],[0,0,480,3,1012,3141],[0,0,0,34,93,11],[0,0,0,0,142,87],[0,0,0,0,0,131]],[[486,-2643,-1051,-3293,1420,-522],[0,4403,454,-3043,264,-2490],[0,0,404,-521,1174,2954],[0,0,0,110,-228,-117],[0,0,0,0,91,88],[0,0,0,0,0,124]],[[9]],[[14944]],[[14,-13],[0,14]],[[14,2],[0,12]],[[24,-5],[0,14]],[[35,5],[0,14]],[[55,-2],[0,12]]]
def tCertHi_150_lam : List Int := [-303688587,271277037,56264602,-101840907,-30107769,-50678136]
def tCertHi_150_colss : List (List (List Int)) := [[[4059,-20484,30999,-5500,-14462,6028],[0,8088,-33088,179,30129,-10720],[0,0,166,-264,-228,56],[0,0,0,2289,3,-6595],[0,0,0,0,20,-168],[0,0,0,0,0,1491]],[[4036,-16508,15032,-5102],[0,79,-115,-330],[0,0,27,-88],[0,0,0,619]],[[4378,-17909,16308,-5517],[0,66,-91,-288],[0,0,13,-60],[0,0,0,556]],[[6268,-25645,23353,-7861],[0,106,-166,-494],[0,0,51,-179],[0,0,0,964]],[[4564,-18669,17000,-5749],[0,67,-97,-294],[0,0,21,-74],[0,0,0,557]],[[9169,-37362,33954,-12211],[0,964,-1524,-2427],[0,0,588,-1150],[0,0,0,2085]],[[580,-1596],[0,344]],[[324,-762],[0,259]],[[1617,-4675],[0,515]],[[465,-1248],[0,297]],[[48,-103],[0,32]],[[3411]],[[5840,-16866,-2266,9906,-860,2272],[0,4376,-1085,-7379,3908,627],[0,0,4182,8,-3605,-7919],[0,0,0,14,458,-809],[0,0,0,0,1737,-1933],[0,0,0,0,0,392]],[[22128,-13646,-2505,6066,793,2317],[0,10835,-66,-10761,3916,-364],[0,0,4186,20,-3613,-7922],[0,0,0,20,1041,-1067],[0,0,0,0,1459,-1786],[0,0,0,0,0,455]],[[7]],[[3]],[[7,-3],[0,3]],[[51,0],[0,3]],[[9,-2],[0,3]],[[279,-1],[0,3]],[[132,0],[0,3]]]
def tCertLo_200_lam : List Int := [135659867,-36507676,-8000237,-5178251,7687947,10631708]
def tCertLo_200_colss : List (List (List Int)) := [[[503,2439,-4813,155,-3754,-3540],[0,1115,2908,2203,-10220,8147],[0,0,1134,-729,-2206,-222],[0,0,0,187,-10,456],[0,0,0,0,83,-30],[0,0,0,0,0,160]],[[128,706,-1894,822],[0,51,-97,93],[0,0,60,-21],[0,0,0,53]],[[435,2351,-6349,2598],[0,163,-327,487],[0,0,42,-28],[0,0,0,171]],[[734,3077,-8914,1164],[0,370,-744,1321],[0,0,89,-43],[0,0,0,104]],[[295,1588,-4291,1740],[0,112,-224,351],[0,0,49,-25],[0,0,0,107]],[[210,1152,-3007,1319],[0,197,-208,205],[0,0,661,-198],[0,0,0,88]],[[47,155],[0,91]],[[59,150],[0,211]],[[97,525],[0,149]],[[56,239],[0,152]],[[9,11],[0,35]],[[37]],[[7899,-4850,-1094,-889,1084,1335],[0,1843,-256,-4445,1233,-1906],[0,0,468,24,914,2907],[0,0,0,36,106,13],[0,0,0,0,136,76],[0,0,0,0,0,125]],[[586,-3076,-1093,-3140,1496,-142],[0,4178,352,-3241,387,-2495],[0,0,403,-423,1056,2759],[0,0,0,96,-222,-100],[0,0,0,0,93,81],[0,0,0,0,0,119]],[[8]],[[14466]],[[11,-7],[0,12]],[[14,1],[0,11]],[[22,-2],[0,12]],[[34,4],[0,12]],[[53,-1],[0,11]]]
def tCertHi_200_lam : List Int := [-235983799,206063464,55631162,-71737198,-50607626,-56161590]
def tCertHi_200_colss : List (List (List Int)) := [[[5472,-23044,30518,-6629,-12804,8515],[0,11108,-36716,1143,28691,-11611],[0,0,129,-730,-166,292],[0,0,0,8603,2,-18026],[0,0,0,0,15,-292],[0,0,0,0,0,2297]],[[5406,-17869,13963,-4525],[0,94,-129,-818],[0,0,25,-317],[0,0,0,1498]],[[6027,-19923,15568,-4995],[0,64,-84,-611],[0,0,11,-161],[0,0,0,1106]],[[8943,-29541,23075,-8250],[0,149,-218,-1389],[0,0,50,-757],[0,0,0,2566]],[[6257,-20681,16160,-5234],[0,77,-104,-698],[0,0,19,-251],[0,0,0,1267]],[[11905,-39487,30899,-8115],[0,1486,-2418,-4487],[0,0,651,-4242],[0,0,0,5863]],[[1759,-3604],[0,420]],[[784,-1506],[0,283]],[[5030,-10510],[0,662]],[[1355,-2756],[0,347]],[[95,-171],[0,34]],[[3223]],[[7378,-18311,-3322,9895,945,3647],[0,4294,-1155,-6475,3971,768],[0,0,6772,4,-3962,-11449],[0,0,0,11,691,-823],[0,0,0,0,4293,-2839],[0,0,0,0,0,515]],[[22943,-14870,-3493,6309,2510,3621],[0,11516,341,-10001,3219,-837],[0,0,6775,12,-3969,-11453],[0,0,0,20,1813,-986],[0,0,0,0,3946,-2774],[0,0,0,0,0,570]],[[4]],[[2]],[[5,-2],[0,3]],[[75,0],[0,2]],[[7,-1],[0,3]],[[582,-1],[0,3]],[[149,0],[0,2]]]
def tCertLo_280_lam : List Int := [96882233,-30338684,-6675236,-6023625,7251868,9264136]
def tCertLo_280_colss : List (List (List Int)) := [[[581,2720,-5017,55,-4636,-3789],[0,997,2615,1898,-8929,7083],[0,0,1109,-776,-2120,-336],[0,0,0,186,-9,449],[0,0,0,0,80,-29],[0,0,0,0,0,156]],[[133,697,-1858,809],[0,49,-90,90],[0,0,59,-21],[0,0,0,53]],[[423,2155,-5784,2355],[0,164,-322,506],[0,0,41,-27],[0,0,0,171]],[[702,2701,-7865,688],[0,416,-823,1521],[0,0,88,-44],[0,0,0,101]],[[295,1499,-4025,1631],[0,113,-222,366],[0,0,49,-25],[0,0,0,106]],[[219,1139,-2952,1300],[0,187,-151,183],[0,0,662,-202],[0,0,0,86]],[[48,158],[0,88]],[[61,162],[0,209]],[[105,552],[0,142]],[[59,254],[0,147]],[[9,12],[0,34]],[[37]],[[9741,-4583,-1028,-1049,1144,1362],[0,1623,-204,-3973,1198,-1427],[0,0,338,32,608,1991],[0,0,0,40,119,12],[0,0,0,0,129,66],[0,0,0,0,0,119]],[[651,-3336,-1024,-2741,1527,458],[0,3537,272,-3050,508,-1988],[0,0,299,-258,706,1920],[0,0,0,86,-220,-87],[0,0,0,0,94,73],[0,0,0,0,0,113]],[[8]],[[13297]],[[10,-4],[0,11]],[[13,1],[0,10]],[[21,0],[0,11]],[[33,3],[0,11]],[[51,-1],[0,10]]]
def tCertHi_280_lam : List Int := [-169397832,142067622,60908265,-45767747,-78129363,-66737894]
def tCertHi_280_colss : List (List (List Int)) := [[[8671,-34650,45602,-31705,-19812,49921],[0,13833,-38849,11178,26605,-25983],[0,0,122,-1351,-147,-451],[0,0,0,23467,1,-38406],[0,0,0,0,12,-766],[0,0,0,0,0,4657]],[[6240,-17517,11993,-3995],[0,132,-169,-2412],[0,0,24,-1239],[0,0,0,4489]],[[7543,-21183,14506,-4168],[0,72,-88,-1538],[0,0,9,-509],[0,0,0,2694]],[[9801,-27460,18773,-11468],[0,262,-350,-6470],[0,0,55,-4480],[0,0,0,9810]],[[7654,-21492,14717,-4456],[0,103,-131,-2023],[0,0,18,-974],[0,0,0,3638]],[[13543,-37794,25696,-8843],[0,3186,-4864,-4743],[0,0,664,-9193],[0,0,0,17333]],[[5656,-9183],[0,622]],[[2169,-3431],[0,352]],[[14543,-23808],[0,1086]],[[4460,-7227],[0,491]],[[220,-333],[0,43]],[[3647]],[[8931,-19864,-6173,10138,3879,7637],[0,4357,-972,-5878,6019,37],[0,0,14014,2,-4126,-21305],[0,0,0,9,95,-619],[0,0,0,0,9248,-3591],[0,0,0,0,0,857]],[[23539,-15986,-5965,6569,6119,6867],[0,12570,1832,-9705,3738,-3323],[0,0,14018,9,-4135,-21308],[0,0,0,25,2492,-518],[0,0,0,0,8894,-3590],[0,0,0,0,0,920]],[[2]],[[2]],[[4,-1],[0,2]],[[121,0],[0,2]],[[5,-1],[0,2]],[[1482,0],[0,2]],[[194,0],[0,2]]]
def tCertLo_400_lam : List Int := [68979155,-22985729,-5097156,-5980693,6252818,7370425]
def tCertLo_400_colss : List (List (List Int)) := [[[644,2975,-5050,45,-5803,-3626],[0,581,1619,995,-5329,4015],[0,0,1023,-730,-1945,-249],[0,0,0,179,-7,420],[0,0,0,0,79,-29],[0,0,0,0,0,153]],[[122,620,-1651,747],[0,48,-87,91],[0,0,59,-22],[0,0,0,52]],[[344,1645,-4454,1716],[0,194,-381,646],[0,0,41,-29],[0,0,0,176]],[[610,2157,-6400,227],[0,420,-823,1547],[0,0,88,-46],[0,0,0,97]],[[264,1266,-3423,1332],[0,137,-267,469],[0,0,48,-26],[0,0,0,107]],[[204,1034,-2668,1223],[0,180,-119,173],[0,0,670,-215],[0,0,0,86]],[[48,156],[0,85]],[[62,174],[0,210]],[[112,576],[0,135]],[[62,272],[0,145]],[[9,13],[0,34]],[[36]],[[11817,-4076,-911,-1130,1138,1304],[0,1222,-67,-3059,1102,-498],[0,0,144,17,219,785],[0,0,0,51,172,11],[0,0,0,0,130,52],[0,0,0,0,0,113]],[[649,-3378,-878,-2140,1444,1026],[0,2588,257,-2458,613,-950],[0,0,133,-88,241,776],[0,0,0,93,-272,-86],[0,0,0,0,98,62],[0,0,0,0,0,108]],[[7]],[[11692]],[[10,-2],[0,11]],[[13,1],[0,10]],[[21,1],[0,11]],[[33,2],[0,11]],[[50,-1],[0,10]]]
def tCertHi_400_lam : List Int := [-117356292,94363309,81748658,-28451184,-126690092,-93305719]
def tCertHi_400_colss : List (List (List Int)) := [[[11398,-43447,54996,-53034,-23113,73811],[0,15761,-39600,18361,24602,-31079],[0,0,136,-1859,-156,-4236],[0,0,0,24627,0,-32992],[0,0,0,0,10,-2337],[0,0,0,0,0,11309]],[[6531,-16375,10156,-9075],[0,201,-240,-6429],[0,0,24,-4128],[0,0,0,13844]],[[8585,-21571,13401,-3076],[0,90,-104,-4364],[0,0,7,-1696],[0,0,0,7386]],[[9920,-24789,15333,-31324],[0,470,-585,-16229],[0,0,62,-15201],[0,0,0,32869]],[[8244,-20706,12861,-4422],[0,155,-185,-6345],[0,0,18,-3742],[0,0,0,11675]],[[20043,-48325,28747,-60582],[0,8174,-11128,2446],[0,0,767,-11041],[0,0,0,42905]],[[11875,-16423],[0,1053]],[[6143,-8403],[0,491]],[[21632,-30008],[0,2102]],[[13622,-18842],[0,804]],[[539,-716],[0,59]],[[5588]],[[10186,-21013,-11489,10245,10858,13919],[0,4381,-3230,-5409,12185,2844],[0,0,19885,1,-10074,-25315],[0,0,0,9,-2410,-573],[0,0,0,0,20100,-4586],[0,0,0,0,0,1673]],[[23941,-16823,-11717,6736,15203,13717],[0,13332,2261,-9426,6074,-3696],[0,0,19886,1,-10059,-25315],[0,0,0,35,4842,-152],[0,0,0,0,19621,-4585],[0,0,0,0,0,1763]],[[2]],[[2]],[[4,0],[0,2]],[[205,0],[0,2]],[[4,0],[0,2]],[[4144,0],[0,2]],[[282,0],[0,2]]]
def tCertLo_570_lam : List Int := [52481347,-16658701,-3715700,-5214863,5049490,5603105]
def tCertLo_570_colss : List (List (List Int)) := [[[553,2509,-3985,-115,-5478,-2945],[0,482,1483,696,-4680,3273],[0,0,1006,-719,-1913,-162],[0,0,0,173,-7,396],[0,0,0,0,80,-31],[0,0,0,0,0,150]],[[112,561,-1499,704],[0,47,-86,93],[0,0,60,-23],[0,0,0,52]],[[344,1429,-4024,1061],[0,267,-523,944],[0,0,41,-30],[0,0,0,181]],[[495,1666,-5025,66],[0,382,-747,1412],[0,0,89,-47],[0,0,0,95]],[[266,1123,-3147,884],[0,194,-381,699],[0,0,49,-27],[0,0,0,108]],[[198,988,-2560,1218],[0,176,-104,169],[0,0,680,-228],[0,0,0,87]],[[48,153],[0,84]],[[63,182],[0,212]],[[116,589],[0,131]],[[65,288],[0,144]],[[10,13],[0,34]],[[36]],[[14095,-3499,-785,-1139,1077,1177],[0,989,-43,-2573,792,-311],[0,0,111,5,102,571],[0,0,0,82,315,9],[0,0,0,0,135,40],[0,0,0,0,0,109]],[[621,-2970,-755,-1931,1263,999],[0,2099,219,-2045,365,-696],[0,0,107,-29,52,561],[0,0,0,127,-416,-107],[0,0,0,0,103,53],[0,0,0,0,0,104]],[[7]],[[10043]],[[10,-1],[0,11]],[[13,1],[0,9]],[[21,2],[0,11]],[[32,2],[0,11]],[[49,-1],[0,9]]]
def tCertHi_570_lam : List Int := [-81195937,62965192,116730702,-18010918,-190825810,-132024479]
def tCertHi_570_colss : List (List (List Int)) := [[[10373,-36761,43344,-46510,-17001,60178],[0,17544,-40989,20210,23822,-33420],[0,0,167,-4989,-184,-12562],[0,0,0,24291,-1,-20206],[0,0,0,0,9,-6669],[0,0,0,0,0,28431]],[[8389,-19536,11321,-31366],[0,303,-348,-5236],[0,0,24,-4372],[0,0,0,25403]],[[9161,-21403,12438,-4976],[0,117,-130,-12359],[0,0,7,-5364],[0,0,0,20595]],[[12721,-29573,17115,-77820],[0,846,-1003,-6390],[0,0,69,-9929],[0,0,0,52450]],[[8550,-19947,11579,-16652],[0,237,-269,-14205],[0,0,18,-10035],[0,0,0,33118]],[[32427,-69416,36302,-123088],[0,19777,-24498,20695],[0,0,1036,-2811],[0,0,0,46829]],[[13159,-16362],[0,1898]],[[15235,-18895],[0,730]],[[21213,-26268],[0,4386]],[[23951,-29885],[0,1417]],[[1312,-1600],[0,87]],[[11182]],[[10620,-20486,-19982,9403,26404,22769],[0,4194,-10762,-4864,23857,11971],[0,0,23032,1,-32499,-24370],[0,0,0,9,-6128,-1509],[0,0,0,0,36655,-4940],[0,0,0,0,0,3509]],[[23992,-16548,-22712,6302,34356,25762],[0,12784,-908,-8506,9986,788],[0,0,22998,-5,-32328,-24318],[0,0,0,52,7965,977],[0,0,0,0,36263,-4962],[0,0,0,0,0,3657]],[[1]],[[1]],[[4,0],[0,1]],[[347,0],[0,1]],[[4,0],[0,1]],[[10134,0],[0,1]],[[431,0],[0,1]]]
def tCertLo_600_lam : List Int := [50782267,-15862980,-3540660,-5077760,4875836,5369976]
def tCertLo_600_colss : List (List (List Int)) := [[[537,2431,-3827,-137,-5394,-2849],[0,477,1480,676,-4659,3232],[0,0,993,-712,-1888,-161],[0,0,0,173,-7,395],[0,0,0,0,80,-31],[0,0,0,0,0,150]],[[110,550,-1470,690],[0,47,-86,93],[0,0,60,-23],[0,0,0,52]],[[343,1404,-3978,990],[0,269,-527,952],[0,0,41,-30],[0,0,0,181]],[[478,1602,-4843,51],[0,375,-733,1387],[0,0,89,-47],[0,0,0,94]],[[264,1099,-3098,827],[0,196,-384,707],[0,0,49,-28],[0,0,0,108]],[[196,973,-2522,1200],[0,176,-100,167],[0,0,680,-228],[0,0,0,87]],[[48,153],[0,84]],[[63,183],[0,211]],[[116,590],[0,130]],[[65,288],[0,144]],[[10,13],[0,34]],[[36]],[[14450,-3417,-766,-1135,1065,1157],[0,961,-43,-2516,750,-305],[0,0,110,4,94,566],[0,0,0,85,324,9],[0,0,0,0,135,40],[0,0,0,0,0,109]],[[614,-2903,-738,-1906,1237,983],[0,2042,213,-1993,329,-681],[0,0,107,-25,40,556],[0,0,0,128,-423,-108],[0,0,0,0,103,53],[0,0,0,0,0,104]],[[7]],[[9812]],[[10,-1],[0,11]],[[13,1],[0,9]],[[21,2],[0,11]],[[32,2],[0,11]],[[49,-1],[0,9]]]
def tCertHi_600_lam : List Int := [-77014647,59487878,118382024,-16918549,-193163110,-133174200]
def tCertHi_600_colss : List (List (List Int)) := [[[10245,-35987,42065,-45654,-16361,59127],[0,17759,-41144,19853,23725,-35164],[0,0,173,-5829,-190,-14736],[0,0,0,24539,-1,-16705],[0,0,0,0,9,-7596],[0,0,0,0,0,32283]],[[8658,-19999,11502,-34120],[0,324,-369,-4451],[0,0,25,-3866],[0,0,0,26022]],[[9229,-21380,12328,-6467],[0,122,-135,-14250],[0,0,7,-6276],[0,0,0,23842]],[[12959,-29897,17177,-81200],[0,931,-1096,-4676],[0,0,71,-8251],[0,0,0,52693]],[[8681,-20082,11565,-20683],[0,251,-284,-14487],[0,0,18,-10551],[0,0,0,36946]],[[32921,-68680,34787,-123948],[0,21943,-26876,23333],[0,0,1093,-2254],[0,0,0,46363]],[[13075,-16052],[0,2075]],[[16916,-20743],[0,777]],[[20928,-25529],[0,4898]],[[24466,-30173],[0,1545]],[[1494,-1803],[0,93]],[[12450]],[[10659,-20392,-21144,9286,28338,23864],[0,4168,-11754,-4798,25320,13106],[0,0,23480,1,-36604,-24379],[0,0,0,9,-6424,-1804],[0,0,0,0,38388,-4756],[0,0,0,0,0,3920]],[[23994,-16497,-24195,6241,36741,27253],[0,12691,-1336,-8385,10539,1384],[0,0,23439,-6,-36404,-24311],[0,0,0,55,8102,1284],[0,0,0,0,38041,-4779],[0,0,0,0,0,4083]],[[1]],[[1]],[[4,0],[0,1]],[[375,0],[0,1]],[[4,0],[0,1]],[[11131,0],[0,1]],[[460,0],[0,1]]]

/-! ### `SysM3Torus` Two-Sided Plaquette Brackets Across All 15 Canyon Couplings (`β ∈ [0.50, 6.00]`) -/

theorem torus_bracket_b050 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 50 3 10029 0 0 0 v) :
    O.le (O.ofInt (5015137377082)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-5399686109536)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 50 3 10029 0 0 0 v hF objP3Lo tCertLo_050_lam tCertLo_050_colss (5015137377082) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 50 3 10029 0 0 0 v hF objP3Hi tCertHi_050_lam tCertHi_050_colss (-5399686109536) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b070 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 70 9 32810 0 0 0 v) :
    O.le (O.ofInt (6724903484834)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-8137948965091)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 70 9 32810 0 0 0 v hF objP3Lo tCertLo_070_lam tCertLo_070_colss (6724903484834) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 70 9 32810 0 0 0 v hF objP3Hi tCertHi_070_lam tCertHi_070_colss (-8137948965091) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b080 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 80 16 52924 0 0 0 v) :
    O.le (O.ofInt (7375408525160)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-9877082900772)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 80 16 52924 0 0 0 v hF objP3Lo tCertLo_080_lam tCertLo_080_colss (7375408525160) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 80 16 52924 0 0 0 v hF objP3Hi tCertHi_080_lam tCertHi_080_colss (-9877082900772) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b090 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 90 26 80970 0 0 0 v) :
    O.le (O.ofInt (7812125424044)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-12082326187412)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 90 26 80970 0 0 0 v hF objP3Lo tCertLo_090_lam tCertLo_090_colss (7812125424044) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 90 26 80970 0 0 0 v hF objP3Hi tCertHi_090_lam tCertHi_090_colss (-12082326187412) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 100 42 118763 0 0 0 v) :
    O.le (O.ofInt (7985527167275)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-15272173522000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 100 42 118763 0 0 0 v hF objP3Lo tCertLo_100_lam tCertLo_100_colss (7985527167275) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 100 42 118763 0 0 0 v hF objP3Hi tCertHi_100_lam tCertHi_100_colss (-15272173522000) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 110 68 168295 0 0 0 v) :
    O.le (O.ofInt (7900957672545)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-20470280520997)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 110 68 168295 0 0 0 v hF objP3Lo tCertLo_110_lam tCertLo_110_colss (7900957672545) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 110 68 168295 0 0 0 v hF objP3Hi tCertHi_110_lam tCertHi_110_colss (-20470280520997) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 115 87 198132 0 0 0 v) :
    O.le (O.ofInt (7770850184885)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-24701473913255)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 115 87 198132 0 0 0 v hF objP3Lo tCertLo_115_lam tCertLo_115_colss (7770850184885) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 115 87 198132 0 0 0 v hF objP3Hi tCertHi_115_lam tCertHi_115_colss (-24701473913255) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b118 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 118 102 217818 0 0 0 v) :
    O.le (O.ofInt (7683530182000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-28197872519488)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 118 102 217818 0 0 0 v hF objP3Lo tCertLo_118_lam tCertLo_118_colss (7683530182000) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 118 102 217818 0 0 0 v hF objP3Hi tCertHi_118_lam tCertHi_118_colss (-28197872519488) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b120 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 120 114 231725 0 0 0 v) :
    O.le (O.ofInt (7600667142865)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-31133740774740)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 120 114 231725 0 0 0 v hF objP3Lo tCertLo_120_lam tCertLo_120_colss (7600667142865) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 120 114 231725 0 0 0 v hF objP3Hi tCertHi_120_lam tCertHi_120_colss (-31133740774740) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b150 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 150 0 405000 0 0 0 v) :
    O.le (O.ofInt (6771267393000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-105558818040000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 150 0 405000 0 0 0 v hF objP3Lo tCertLo_150_lam tCertLo_150_colss (6771267393000) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 150 0 405000 0 0 0 v hF objP3Hi tCertHi_150_lam tCertHi_150_colss (-105558818040000) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b200 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 200 0 540000 0 0 0 v) :
    O.le (O.ofInt (6315955336000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-122610572560000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 200 0 540000 0 0 0 v hF objP3Lo tCertLo_200_lam tCertLo_200_colss (6315955336000) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 200 0 540000 0 0 0 v hF objP3Hi tCertHi_200_lam tCertHi_200_colss (-122610572560000) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b280 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 280 0 756000 0 0 0 v) :
    O.le (O.ofInt (5305033614400)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-138400833496000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 280 0 756000 0 0 0 v hF objP3Lo tCertLo_280_lam tCertLo_280_colss (5305033614400) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 280 0 756000 0 0 0 v hF objP3Hi tCertHi_280_lam tCertHi_280_colss (-138400833496000) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b400 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 400 0 1080000 0 0 0 v) :
    O.le (O.ofInt (4079199934000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-150707687578000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 400 0 1080000 0 0 0 v hF objP3Lo tCertLo_400_lam tCertLo_400_colss (4079199934000) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 400 0 1080000 0 0 0 v hF objP3Hi tCertHi_400_lam tCertHi_400_colss (-150707687578000) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b570 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 570 0 1539000 0 0 0 v) :
    O.le (O.ofInt (2969132235600)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-159459376220400)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 570 0 1539000 0 0 0 v hF objP3Lo tCertLo_570_lam tCertLo_570_colss (2969132235600) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 570 0 1539000 0 0 0 v hF objP3Hi tCertHi_570_lam tCertHi_570_colss (-159459376220400) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_bracket_b600 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3Torus R 600 0 1620000 0 0 0 v) :
    O.le (O.ofInt (2841106830000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-160591411608000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3Torus_apply_cert R 600 0 1620000 0 0 0 v hF objP3Lo tCertLo_600_lam tCertLo_600_colss (2841106830000) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 600 0 1620000 0 0 0 v hF objP3Hi tCertHi_600_lam tCertHi_600_colss (-160591411608000) (by decide) (by decide) (by decide) (by decide)⟩


/-! ### `SysM3Torus` Unconditional `(2M)^4` Zero-Diagonal-RP Transfer Contraction (`β = 0.50..1.10`, `t=2` at `1.15`) -/

theorem torus_ek0_b050 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 50 3 10029 0 0 0 v) :
    O.le (O.ofInt (-85496083741980)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-51710201651280)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3Torus_apply_cert R 50 3 10029 0 0 0 v hF0 objEk0Hi tCertEk0_050_lam tCertEk0_050_colss (-85496083741980) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 50 3 10029 0 0 0 v hF0 objEk02Hi tCertEk02_050_lam tCertEk02_050_colss (-51710201651280) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s0_b050 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3Torus R 50 3 10029 192 1920 2040 v) :
    O.le (O.ofInt (135022908264)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 682 1920 2040 192 77944 2496 1000 36280) v)) ∧
    O.le (O.ofInt (119089980288)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 555 1920 2040 192 77944 2496 1000 36280) v)) :=
  ⟨sysM3Torus_apply_cert R 50 3 10029 192 1920 2040 v hS0 (objGapM3 true 682 1920 2040 192 77944 2496 1000 36280) tCertR1s0_050_lam tCertR1s0_050_colss (135022908264) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 50 3 10029 192 1920 2040 v hS0 (objGapM3 false 555 1920 2040 192 77944 2496 1000 36280) tCertR2s0_050_lam tCertR2s0_050_colss (119089980288) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s1_b050 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3Torus R 50 3 10029 192 2040 2160 v) :
    O.le (O.ofInt (402892344)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 726 2040 2160 192 77944 2496 1028 35228) v)) ∧
    O.le (O.ofInt (239044202104)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 590 2040 2160 192 77944 2496 1028 35228) v)) :=
  ⟨sysM3Torus_apply_cert R 50 3 10029 192 2040 2160 v hS1 (objGapM3 true 726 2040 2160 192 77944 2496 1028 35228) tCertR1s1_050_lam tCertR1s1_050_colss (402892344) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 50 3 10029 192 2040 2160 v hS1 (objGapM3 false 590 2040 2160 192 77944 2496 1028 35228) tCertR2s1_050_lam tCertR2s1_050_colss (239044202104) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_b050 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 50 3 10029 0 0 0 v)
    (hSlice : FeasibleSysM3Torus R 50 3 10029 192 1920 2040 v ∨
              FeasibleSysM3Torus R 50 3 10029 192 2040 2160 v) :
    O.le (O.ofInt (-85496083741980)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-51710201651280)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (135022908264)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 682 1920 2040 192 77944 2496 1000 36280) v)) ∧
      O.le (O.ofInt (119089980288)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 555 1920 2040 192 77944 2496 1000 36280) v))) ∨
     (O.le (O.ofInt (402892344)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 726 2040 2160 192 77944 2496 1028 35228) v)) ∧
      O.le (O.ofInt (239044202104)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 590 2040 2160 192 77944 2496 1028 35228) v)))) ∧
    (135022908264 > 0 ∧ 119089980288 > 0 ∧ 402892344 > 0 ∧ 239044202104 > 0 ∧
     726 * 50 * 50 < 76800000 ∧ 590 * 50 * 50 < 76800000) := by
  have he := torus_ek0_b050 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (torus_gap_s0_b050 R v hS0)
  | inr hS1 => exact Or.inr (torus_gap_s1_b050 R v hS1)

theorem torus_ek0_b070 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 70 9 32810 0 0 0 v) :
    O.le (O.ofInt (-89080840006979)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-53595724486038)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3Torus_apply_cert R 70 9 32810 0 0 0 v hF0 objEk0Hi tCertEk0_070_lam tCertEk0_070_colss (-89080840006979) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 70 9 32810 0 0 0 v hF0 objEk02Hi tCertEk02_070_lam tCertEk02_070_colss (-53595724486038) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s0_b070 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3Torus R 70 9 32810 576 2640 3000 v) :
    O.le (O.ofInt (53516858994)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1107 2640 3000 576 135000 4320 1436 36620) v)) ∧
    O.le (O.ofInt (21791952425)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 939 2640 3000 576 135000 4320 1436 36620) v)) :=
  ⟨sysM3Torus_apply_cert R 70 9 32810 576 2640 3000 v hS0 (objGapM3 true 1107 2640 3000 576 135000 4320 1436 36620) tCertR1s0_070_lam tCertR1s0_070_colss (53516858994) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 70 9 32810 576 2640 3000 v hS0 (objGapM3 false 939 2640 3000 576 135000 4320 1436 36620) tCertR2s0_070_lam tCertR2s0_070_colss (21791952425) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s1_b070 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3Torus R 70 9 32810 640 3000 3360 v) :
    O.le (O.ofInt (32959448997)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1156 3000 3360 640 142304 4556 1524 34484) v)) ∧
    O.le (O.ofInt (82480289912)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 986 3000 3360 640 142304 4556 1524 34484) v)) :=
  ⟨sysM3Torus_apply_cert R 70 9 32810 640 3000 3360 v hS1 (objGapM3 true 1156 3000 3360 640 142304 4556 1524 34484) tCertR1s1_070_lam tCertR1s1_070_colss (32959448997) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 70 9 32810 640 3000 3360 v hS1 (objGapM3 false 986 3000 3360 640 142304 4556 1524 34484) tCertR2s1_070_lam tCertR2s1_070_colss (82480289912) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_b070 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 70 9 32810 0 0 0 v)
    (hSlice : FeasibleSysM3Torus R 70 9 32810 576 2640 3000 v ∨
              FeasibleSysM3Torus R 70 9 32810 640 3000 3360 v) :
    O.le (O.ofInt (-89080840006979)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-53595724486038)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (53516858994)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1107 2640 3000 576 135000 4320 1436 36620) v)) ∧
      O.le (O.ofInt (21791952425)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 939 2640 3000 576 135000 4320 1436 36620) v))) ∨
     (O.le (O.ofInt (32959448997)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1156 3000 3360 640 142304 4556 1524 34484) v)) ∧
      O.le (O.ofInt (82480289912)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 986 3000 3360 640 142304 4556 1524 34484) v)))) ∧
    (53516858994 > 0 ∧ 21791952425 > 0 ∧ 32959448997 > 0 ∧ 82480289912 > 0 ∧
     1156 * 70 * 70 < 76800000 ∧ 986 * 70 * 70 < 76800000) := by
  have he := torus_ek0_b070 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (torus_gap_s0_b070 R v hS0)
  | inr hS1 => exact Or.inr (torus_gap_s1_b070 R v hS1)

theorem torus_ek0_b080 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 80 16 52924 0 0 0 v) :
    O.le (O.ofInt (-91065294113000)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-54602603553360)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3Torus_apply_cert R 80 16 52924 0 0 0 v hF0 objEk0Hi tCertEk0_080_lam tCertEk0_080_colss (-91065294113000) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 80 16 52924 0 0 0 v hF0 objEk02Hi tCertEk02_080_lam tCertEk02_080_colss (-54602603553360) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s0_b080 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3Torus R 80 16 52924 960 2880 3360 v) :
    O.le (O.ofInt (69369326260)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1416 2880 3360 960 174288 5580 1628 37564) v)) ∧
    O.le (O.ofInt (68209979296)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1232 2880 3360 960 174288 5580 1628 37564) v)) :=
  ⟨sysM3Torus_apply_cert R 80 16 52924 960 2880 3360 v hS0 (objGapM3 true 1416 2880 3360 960 174288 5580 1628 37564) tCertR1s0_080_lam tCertR1s0_080_colss (69369326260) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 80 16 52924 960 2880 3360 v hS0 (objGapM3 false 1232 2880 3360 960 174288 5580 1628 37564) tCertR2s0_080_lam tCertR2s0_080_colss (68209979296) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s1_b080 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3Torus R 80 16 52924 960 3360 3960 v) :
    O.le (O.ofInt (19655382764)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1424 3360 3960 960 174288 5580 1764 34684) v)) ∧
    O.le (O.ofInt (22589680452)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1232 3360 3960 960 174288 5580 1764 34684) v)) :=
  ⟨sysM3Torus_apply_cert R 80 16 52924 960 3360 3960 v hS1 (objGapM3 true 1424 3360 3960 960 174288 5580 1764 34684) tCertR1s1_080_lam tCertR1s1_080_colss (19655382764) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 80 16 52924 960 3360 3960 v hS1 (objGapM3 false 1232 3360 3960 960 174288 5580 1764 34684) tCertR2s1_080_lam tCertR2s1_080_colss (22589680452) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_b080 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 80 16 52924 0 0 0 v)
    (hSlice : FeasibleSysM3Torus R 80 16 52924 960 2880 3360 v ∨
              FeasibleSysM3Torus R 80 16 52924 960 3360 3960 v) :
    O.le (O.ofInt (-91065294113000)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-54602603553360)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (69369326260)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1416 2880 3360 960 174288 5580 1628 37564) v)) ∧
      O.le (O.ofInt (68209979296)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1232 2880 3360 960 174288 5580 1628 37564) v))) ∨
     (O.le (O.ofInt (19655382764)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1424 3360 3960 960 174288 5580 1764 34684) v)) ∧
      O.le (O.ofInt (22589680452)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1232 3360 3960 960 174288 5580 1764 34684) v)))) ∧
    (69369326260 > 0 ∧ 68209979296 > 0 ∧ 19655382764 > 0 ∧ 22589680452 > 0 ∧
     1424 * 80 * 80 < 76800000 ∧ 1232 * 80 * 80 < 76800000) := by
  have he := torus_ek0_b080 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (torus_gap_s0_b080 R v hS0)
  | inr hS1 => exact Or.inr (torus_gap_s1_b080 R v hS1)

theorem torus_ek0_b090 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 90 26 80970 0 0 0 v) :
    O.le (O.ofInt (-93535413628772)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-56015643913012)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3Torus_apply_cert R 90 26 80970 0 0 0 v hF0 objEk0Hi tCertEk0_090_lam tCertEk0_090_colss (-93535413628772) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 90 26 80970 0 0 0 v hF0 objEk02Hi tCertEk02_090_lam tCertEk02_090_colss (-56015643913012) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s0_b090 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3Torus R 90 26 80970 1472 3120 3960 v) :
    O.le (O.ofInt (125854336204)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1809 3120 3960 1472 215816 6908 1864 37888) v)) ∧
    O.le (O.ofInt (42779980136)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1605 3120 3960 1472 215816 6908 1864 37888) v)) :=
  ⟨sysM3Torus_apply_cert R 90 26 80970 1472 3120 3960 v hS0 (objGapM3 true 1809 3120 3960 1472 215816 6908 1864 37888) tCertR1s0_090_lam tCertR1s0_090_colss (125854336204) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 90 26 80970 1472 3120 3960 v hS0 (objGapM3 false 1605 3120 3960 1472 215816 6908 1864 37888) tCertR2s0_090_lam tCertR2s0_090_colss (42779980136) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s1_b090 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3Torus R 90 26 80970 1600 3960 4920 v) :
    O.le (O.ofInt (29589478480)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1907 3960 4920 1600 225000 7200 2088 33828) v)) ∧
    O.le (O.ofInt (14836355280)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1688 3960 4920 1600 225000 7200 2088 33828) v)) :=
  ⟨sysM3Torus_apply_cert R 90 26 80970 1600 3960 4920 v hS1 (objGapM3 true 1907 3960 4920 1600 225000 7200 2088 33828) tCertR1s1_090_lam tCertR1s1_090_colss (29589478480) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 90 26 80970 1600 3960 4920 v hS1 (objGapM3 false 1688 3960 4920 1600 225000 7200 2088 33828) tCertR2s1_090_lam tCertR2s1_090_colss (14836355280) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_b090 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 90 26 80970 0 0 0 v)
    (hSlice : FeasibleSysM3Torus R 90 26 80970 1472 3120 3960 v ∨
              FeasibleSysM3Torus R 90 26 80970 1600 3960 4920 v) :
    O.le (O.ofInt (-93535413628772)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-56015643913012)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (125854336204)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1809 3120 3960 1472 215816 6908 1864 37888) v)) ∧
      O.le (O.ofInt (42779980136)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1605 3120 3960 1472 215816 6908 1864 37888) v))) ∨
     (O.le (O.ofInt (29589478480)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 1907 3960 4920 1600 225000 7200 2088 33828) v)) ∧
      O.le (O.ofInt (14836355280)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1688 3960 4920 1600 225000 7200 2088 33828) v)))) ∧
    (125854336204 > 0 ∧ 42779980136 > 0 ∧ 29589478480 > 0 ∧ 14836355280 > 0 ∧
     1907 * 90 * 90 < 76800000 ∧ 1688 * 90 * 90 < 76800000) := by
  have he := torus_ek0_b090 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (torus_gap_s0_b090 R v hS0)
  | inr hS1 => exact Or.inr (torus_gap_s1_b090 R v hS1)

theorem torus_ek0_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 100 42 118763 0 0 0 v) :
    O.le (O.ofInt (-96678897227045)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-57789324104800)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3Torus_apply_cert R 100 42 118763 0 0 0 v hF0 objEk0Hi tCertEk0_100_lam tCertEk0_100_colss (-96678897227045) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 100 42 118763 0 0 0 v hF0 objEk02Hi tCertEk02_100_lam tCertEk02_100_colss (-57789324104800) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s0_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3Torus R 100 42 118763 2368 3120 4560 v) :
    O.le (O.ofInt (131724470150)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2467 3120 4560 2368 273728 8760 2080 38948) v)) ∧
    O.le (O.ofInt (23016998150)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2242 3120 4560 2368 273728 8760 2080 38948) v)) :=
  ⟨sysM3Torus_apply_cert R 100 42 118763 2368 3120 4560 v hS0 (objGapM3 true 2467 3120 4560 2368 273728 8760 2080 38948) tCertR1s0_100_lam tCertR1s0_100_colss (131724470150) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 100 42 118763 2368 3120 4560 v hS0 (objGapM3 false 2242 3120 4560 2368 273728 8760 2080 38948) tCertR2s0_100_lam tCertR2s0_100_colss (23016998150) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s1_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3Torus R 100 42 118763 2624 4560 6120 v) :
    O.le (O.ofInt (201675016515)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2686 4560 6120 2624 288144 9224 2452 33028) v)) ∧
    O.le (O.ofInt (115291207360)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2429 4560 6120 2624 288144 9224 2452 33028) v)) :=
  ⟨sysM3Torus_apply_cert R 100 42 118763 2624 4560 6120 v hS1 (objGapM3 true 2686 4560 6120 2624 288144 9224 2452 33028) tCertR1s1_100_lam tCertR1s1_100_colss (201675016515) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 100 42 118763 2624 4560 6120 v hS1 (objGapM3 false 2429 4560 6120 2624 288144 9224 2452 33028) tCertR2s1_100_lam tCertR2s1_100_colss (115291207360) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 100 42 118763 0 0 0 v)
    (hSlice : FeasibleSysM3Torus R 100 42 118763 2368 3120 4560 v ∨
              FeasibleSysM3Torus R 100 42 118763 2624 4560 6120 v) :
    O.le (O.ofInt (-96678897227045)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-57789324104800)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (131724470150)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2467 3120 4560 2368 273728 8760 2080 38948) v)) ∧
      O.le (O.ofInt (23016998150)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2242 3120 4560 2368 273728 8760 2080 38948) v))) ∨
     (O.le (O.ofInt (201675016515)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2686 4560 6120 2624 288144 9224 2452 33028) v)) ∧
      O.le (O.ofInt (115291207360)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2429 4560 6120 2624 288144 9224 2452 33028) v)))) ∧
    (131724470150 > 0 ∧ 23016998150 > 0 ∧ 201675016515 > 0 ∧ 115291207360 > 0 ∧
     2686 * 100 * 100 < 76800000 ∧ 2429 * 100 * 100 < 76800000) := by
  have he := torus_ek0_b100 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (torus_gap_s0_b100 R v hS0)
  | inr hS1 => exact Or.inr (torus_gap_s1_b100 R v hS1)

theorem torus_ek0_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 110 68 168295 0 0 0 v) :
    O.le (O.ofInt (-100625925241909)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-60368678910538)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3Torus_apply_cert R 110 68 168295 0 0 0 v hF0 objEk0Hi tCertEk0_110_lam tCertEk0_110_colss (-100625925241909) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 110 68 168295 0 0 0 v hF0 objEk02Hi tCertEk02_110_lam tCertEk02_110_colss (-60368678910538) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s0_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3Torus R 110 68 168295 3776 3120 5640 v) :
    O.le (O.ofInt (122162189645)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 3568 3120 5640 3776 345652 11064 2380 39092) v)) ∧
    O.le (O.ofInt (50808742445)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3304 3120 5640 3776 345652 11064 2380 39092) v)) :=
  ⟨sysM3Torus_apply_cert R 110 68 168295 3776 3120 5640 v hS0 (objGapM3 true 3568 3120 5640 3776 345652 11064 2380 39092) tCertR1s0_110_lam tCertR1s0_110_colss (122162189645) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 110 68 168295 3776 3120 5640 v hS0 (objGapM3 false 3304 3120 5640 3776 345652 11064 2380 39092) tCertR2s0_110_lam tCertR2s0_110_colss (50808742445) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_s1_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3Torus R 110 68 168295 4544 5640 8280 v) :
    O.le (O.ofInt (155411101096)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 4388 5640 8280 4544 379180 12136 3000 31012) v)) ∧
    O.le (O.ofInt (23143425736)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 4052 5640 8280 4544 379180 12136 3000 31012) v)) :=
  ⟨sysM3Torus_apply_cert R 110 68 168295 4544 5640 8280 v hS1 (objGapM3 true 4388 5640 8280 4544 379180 12136 3000 31012) tCertR1s1_110_lam tCertR1s1_110_colss (155411101096) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 110 68 168295 4544 5640 8280 v hS1 (objGapM3 false 4052 5640 8280 4544 379180 12136 3000 31012) tCertR2s1_110_lam tCertR2s1_110_colss (23143425736) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 110 68 168295 0 0 0 v)
    (hSlice : FeasibleSysM3Torus R 110 68 168295 3776 3120 5640 v ∨
              FeasibleSysM3Torus R 110 68 168295 4544 5640 8280 v) :
    O.le (O.ofInt (-100625925241909)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-60368678910538)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (122162189645)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 3568 3120 5640 3776 345652 11064 2380 39092) v)) ∧
      O.le (O.ofInt (50808742445)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3304 3120 5640 3776 345652 11064 2380 39092) v))) ∨
     (O.le (O.ofInt (155411101096)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 4388 5640 8280 4544 379180 12136 3000 31012) v)) ∧
      O.le (O.ofInt (23143425736)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 4052 5640 8280 4544 379180 12136 3000 31012) v)))) ∧
    (122162189645 > 0 ∧ 50808742445 > 0 ∧ 155411101096 > 0 ∧ 23143425736 > 0 ∧
     4388 * 110 * 110 < 76800000 ∧ 4052 * 110 * 110 < 76800000) := by
  have he := torus_ek0_b110 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (torus_gap_s0_b110 R v hS0)
  | inr hS1 => exact Or.inr (torus_gap_s1_b110 R v hS1)

theorem torus_ek0_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 115 87 198132 0 0 0 v) :
    O.le (O.ofInt (-103329521250115)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-62251537560590)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3Torus_apply_cert R 115 87 198132 0 0 0 v hF0 objEk0Hi tCertEk0_115_lam tCertEk0_115_colss (-103329521250115) (by decide) (by decide) (by decide) (by decide),
   sysM3Torus_apply_cert R 115 87 198132 0 0 0 v hF0 objEk02Hi tCertEk02_115_lam tCertEk02_115_colss (-62251537560590) (by decide) (by decide) (by decide) (by decide)⟩

theorem torus_gap_t2_s0_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3Torus R 115 87 198132 4928 3000 6480 v) :
    O.le (O.ofInt (74959365410)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 4278 3000 6480 4928 394876 12636 2572 39016) v)) :=
  sysM3Torus_apply_cert R 115 87 198132 4928 3000 6480 v hS0 (objGapM3 false 4278 3000 6480 4928 394876 12636 2572 39016) tCertR2s0_115_lam tCertR2s0_115_colss (74959365410) (by decide) (by decide) (by decide) (by decide)

theorem torus_gap_t2_s1_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3Torus R 115 87 198132 6080 6480 9960 v) :
    O.le (O.ofInt (144086779909)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 5618 6480 9960 6080 438608 14036 3384 29628) v)) :=
  sysM3Torus_apply_cert R 115 87 198132 6080 6480 9960 v hS1 (objGapM3 false 5618 6480 9960 6080 438608 14036 3384 29628) tCertR2s1_115_lam tCertR2s1_115_colss (144086779909) (by decide) (by decide) (by decide) (by decide)

theorem torus_gap_t2_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3Torus R 115 87 198132 0 0 0 v)
    (hSlice : FeasibleSysM3Torus R 115 87 198132 4928 3000 6480 v ∨
              FeasibleSysM3Torus R 115 87 198132 6080 6480 9960 v) :
    O.le (O.ofInt (-103329521250115)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-62251537560590)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    (O.le (O.ofInt (74959365410)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 4278 3000 6480 4928 394876 12636 2572 39016) v)) ∨
     O.le (O.ofInt (144086779909)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 5618 6480 9960 6080 438608 14036 3384 29628) v))) ∧
    (74959365410 > 0 ∧ 144086779909 > 0 ∧ 5618 * 115 * 115 < 76800000) := by
  have he := torus_ek0_b115 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (torus_gap_t2_s0_b115 R v hS0)
  | inr hS1 => exact Or.inr (torus_gap_t2_s1_b115 R v hS1)


/-! ## Section 4: 34 Exact Paper `#398` Certificates for `SysM3InfVol` (`R_ext ⪰ 0`, `L = ∞` / `[-N, N]^4`) -/

def i_certLo_100_lam : List Int := [343762643,-57573010,-14089669,7360527,-669710,3634763]
def i_certLo_100_colss : List (List (List Int)) := [[[53,331,-1672,112,1387,-1391],[0,108,-38,225,-603,522],[0,0,593,-120,-1440,396],[0,0,0,174,-50,522],[0,0,0,0,153,-54],[0,0,0,0,0,222]],[[31,266,-851,290],[0,82,-204,125],[0,0,82,-21],[0,0,0,61]],[[36,252,-841,198],[0,143,-361,259],[0,0,66,-33],[0,0,0,149]],[[59,477,-1550,418],[0,102,-254,219],[0,0,110,-31],[0,0,0,107]],[[39,313,-1016,288],[0,99,-249,186],[0,0,69,-23],[0,0,0,99]],[[72,575,-1775,636],[0,363,-876,453],[0,0,656,-154],[0,0,0,108]],[[40,134],[0,120]],[[49,54],[0,211]],[[52,276],[0,204]],[[39,121],[0,172]],[[8,3],[0,39]],[[42]],[[18542,-1570,-384,199,-18,99],[0,273,-28,-851,216,-279],[0,0,60,-16,87,434],[0,0,0,61,41,-35],[0,0,0,0,144,217],[0,0,0,0,0,173]],[[214,-1509,-385,67,9,44],[0,512,29,-869,196,-322],[0,0,56,-50,68,399],[0,0,0,84,-155,-169],[0,0,0,0,99,154],[0,0,0,0,0,193]],[[19]],[[19]],[[12,-1],[0,13]],[[15,0],[0,12]],[[31,-1],[0,13]],[[36,0],[0,13]],[[66,0],[0,12]]]
def i_certHi_100_lam : List Int := [-448442366,67394519,17646902,-14312163,-20076977,-20641064]
def i_certHi_100_colss : List (List (List Int)) := [[[111,1401,-4444,1034,-450,-465],[0,322,2367,290,-8935,2988],[0,0,2067,-261,-5558,1045],[0,0,0,195,-97,731],[0,0,0,0,195,-67],[0,0,0,0,0,304]],[[93,1213,-3990,1047],[0,121,-335,146],[0,0,91,-18],[0,0,0,69]],[[150,1941,-6396,1644],[0,212,-588,293],[0,0,78,-33],[0,0,0,146]],[[303,3587,-11974,2489],[0,199,-556,396],[0,0,121,-30],[0,0,0,142]],[[130,1684,-5551,1411],[0,146,-405,213],[0,0,79,-22],[0,0,0,105]],[[208,2790,-9088,2441],[0,556,-1534,545],[0,0,694,-107],[0,0,0,119]],[[37,127],[0,157]],[[47,22],[0,224]],[[45,236],[0,286]],[[36,85],[0,197]],[[8,-4],[0,42]],[[45]],[[4703,5915,1531,-1403,-1736,-1914],[0,1481,-130,-5274,842,-2284],[0,0,214,-164,1461,5547],[0,0,0,105,-68,-367],[0,0,0,0,308,897],[0,0,0,0,0,223]],[[1052,-5587,-1540,529,1779,1252],[0,2442,106,-5387,374,-3157],[0,0,156,-700,1562,5237],[0,0,0,182,-450,-1224],[0,0,0,0,113,289],[0,0,0,0,0,308]],[[21667]],[[12]],[[15,6],[0,11]],[[15,-1],[0,10]],[[38,4],[0,11]],[[41,-3],[0,11]],[[82,2],[0,10]]]
def i_certEk0_100_lam : List Int := [-347803844,428040685,112066025,-90900293,-126807424,-130275836]
def i_certEk0_100_colss : List (List (List Int)) := [[[239,3350,-6556,2492,-11746,2507],[0,578,6012,280,-20767,6167],[0,0,2459,-321,-6609,1193],[0,0,0,197,-98,738],[0,0,0,0,195,-67],[0,0,0,0,0,304]],[[155,2046,-6723,1772],[0,122,-336,147],[0,0,91,-18],[0,0,0,69]],[[334,4378,-14403,3750],[0,213,-593,296],[0,0,78,-33],[0,0,0,146]],[[817,9864,-32837,7123],[0,206,-576,413],[0,0,121,-30],[0,0,0,142]],[[215,2796,-9205,2368],[0,147,-408,216],[0,0,79,-23],[0,0,0,105]],[[640,8771,-28591,7701],[0,558,-1544,547],[0,0,696,-107],[0,0,0,120]],[[37,127],[0,157]],[[47,22],[0,224]],[[45,236],[0,286]],[[36,85],[0,197]],[[8,-4],[0,42]],[[45]],[[11852,14920,3859,-3584,-4339,-4799],[0,3977,-322,-14184,2459,-5402],[0,0,544,-416,3815,14385],[0,0,0,105,-68,-365],[0,0,0,0,311,905],[0,0,0,0,0,223]],[[2655,-14001,-3878,1117,4509,3110],[0,6511,306,-14475,1254,-7608],[0,0,393,-1850,4172,13815],[0,0,0,185,-461,-1251],[0,0,0,0,113,290],[0,0,0,0,0,308]],[[21937]],[[12]],[[15,6],[0,11]],[[15,-1],[0,10]],[[38,4],[0,11]],[[41,-3],[0,11]],[[82,2],[0,10]]]
def i_certEk02_100_lam : List Int := [-269468937,186558028,113502122,127378120,-52888991,66072005]
def i_certEk02_100_colss : List (List (List Int)) := [[[3016,-13359,-47720,4001,58504,-17459],[0,2098,4181,-8952,-6335,-15804],[0,0,99,-56,-97,-14],[0,0,0,148,0,289],[0,0,0,0,37,-12],[0,0,0,0,0,96]],[[21,-70,-375,49],[0,34,76,-9],[0,0,109,-38],[0,0,0,39]],[[253,501,-760,-8728],[0,81,-79,-302],[0,0,30,-21],[0,0,0,239]],[[275,-522,-4044,-2584],[0,2015,6045,-13066],[0,0,99,-69],[0,0,0,250]],[[178,349,-554,-6129],[0,87,205,-524],[0,0,128,-89],[0,0,0,200]],[[4762,-23196,-25248,-13397],[0,998,-13490,5161],[0,0,2800,-936],[0,0,0,56]],[[32,45],[0,66]],[[3348,-21244],[0,288]],[[984,-6232],[0,300]],[[1557,-9876],[0,241]],[[3250,-20631],[0,61]],[[51]],[[2719,3103,6640,16808,1997,10286],[0,21691,7283,-3675,-10258,-4251],[0,0,921,-456,-1773,-6893],[0,0,0,1503,5678,3402],[0,0,0,0,844,479],[0,0,0,0,0,299]],[[4097,-20706,-9444,-4389,7780,-1236],[0,7168,-2367,-16522,-7705,-11981],[0,0,1788,2165,-4390,-5054],[0,0,0,1237,-2463,3495],[0,0,0,0,303,-618],[0,0,0,0,0,246]],[[16127]],[[12]],[[12,-1],[0,12]],[[14,2],[0,10]],[[18,0],[0,12]],[[24,0],[0,12]],[[41,1],[0,10]]]
def i_certR1s0_100_lam : List Int := [418385902,3626684495,-173401829,253185502,649589218,1156053829]
def i_certR1s0_100_colss : List (List (List Int)) := [[[2621,-11523,-37533,-5948,49445,-12362],[0,44,40,-35,-94,-230],[0,0,110,-25,-113,195],[0,0,0,101,0,253],[0,0,0,0,43,-28],[0,0,0,0,0,298]],[[12,-25,-114,-43],[0,32,37,14],[0,0,97,-44],[0,0,0,72]],[[13,-42,26,-98],[0,50,-52,5],[0,0,33,-9],[0,0,0,134]],[[44,-152,-795,-28],[0,40,92,1],[0,0,111,-64],[0,0,0,85]],[[10,-21,-64,-55],[0,32,4,16],[0,0,93,-38],[0,0,0,90]],[[6319,-18819,-70372,-24908],[0,227,621,-19],[0,0,550,-194],[0,0,0,177]],[[35,74],[0,107]],[[49,-33],[0,254]],[[48,113],[0,111]],[[37,51],[0,141]],[[4432,-27786],[0,55]],[[17194]],[[22599,56288,-2686,3943,10064,17971],[0,2090,-683,-1300,2301,-2305],[0,0,105,2,-174,220],[0,0,0,78,20,-2],[0,0,0,0,89,36],[0,0,0,0,0,85]],[[9610,-56326,2706,-3900,-10132,-17888],[0,302,-597,-1420,1967,-2864],[0,0,106,33,-247,279],[0,0,0,142,-136,148],[0,0,0,0,94,-40],[0,0,0,0,0,124]],[[29]],[[14]],[[12,2],[0,17]],[[16,-3],[0,11]],[[20,2],[0,17]],[[41,-4],[0,17]],[[64,3],[0,11]],[[57]],[[66270]]]
def i_certR2s0_100_lam : List Int := [303003707,3186156251,-164307442,315568814,503603867,1043836647]
def i_certR2s0_100_colss : List (List (List Int)) := [[[3127,-12809,-46069,-8928,58899,-41393],[0,42,43,-29,-94,-145],[0,0,111,-27,-113,192],[0,0,0,101,1,222],[0,0,0,0,42,-26],[0,0,0,0,0,264]],[[11,-25,-115,-38],[0,32,40,12],[0,0,97,-47],[0,0,0,71]],[[13,-42,26,-100],[0,50,-52,1],[0,0,33,-8],[0,0,0,138]],[[28,-92,-486,-8],[0,39,89,0],[0,0,107,-59],[0,0,0,81]],[[10,-21,-69,-53],[0,32,6,14],[0,0,94,-37],[0,0,0,90]],[[6780,-29800,-92668,-24826],[0,408,1588,-325],[0,0,677,-320],[0,0,0,182]],[[35,71],[0,103]],[[50,-48],[0,283]],[[47,108],[0,109]],[[37,48],[0,144]],[[5318,-32074],[0,53]],[[17511]],[[19774,54487,-2756,5591,8387,18166],[0,7315,-1796,-4451,7131,-5979],[0,0,185,5,-386,393],[0,0,0,82,33,0],[0,0,0,0,97,31],[0,0,0,0,0,85]],[[9381,-54968,2947,-5034,-9163,-17344],[0,904,-1462,-5071,6098,-8056],[0,0,183,17,-418,411],[0,0,0,171,-170,172],[0,0,0,0,101,-40],[0,0,0,0,0,117]],[[29]],[[14]],[[12,2],[0,17]],[[16,-3],[0,11]],[[20,2],[0,17]],[[41,-4],[0,17]],[[63,3],[0,11]],[[57]],[[43996]]]
def i_certR1s1_100_lam : List Int := [-474187033,4106512834,-140309073,137742311,823990634,1280350503]
def i_certR1s1_100_colss : List (List (List Int)) := [[[1250,-7182,-21083,8605,28724,55739],[0,56,70,-118,-135,-628],[0,0,108,-44,-110,-43],[0,0,0,112,-5,395],[0,0,0,0,46,-27],[0,0,0,0,0,287]],[[10,-15,-102,-26],[0,30,17,14],[0,0,98,-27],[0,0,0,61]],[[12,-37,22,-73],[0,48,-52,6],[0,0,36,-15],[0,0,0,118]],[[1125,-3640,-22842,131],[0,40,94,-3],[0,0,117,-40],[0,0,0,82]],[[9,-14,-63,-30],[0,31,-11,13],[0,0,94,-31],[0,0,0,80]],[[5065,-7389,-18329,-21423],[0,166,-139,150],[0,0,459,-96],[0,0,0,131]],[[35,76],[0,115]],[[48,-38],[0,181]],[[49,109],[0,140]],[[37,33],[0,140]],[[2416,-20944],[0,76]],[[17108]],[[23662,59119,-1981,1989,11806,18549],[0,3231,-3316,-390,5313,-8680],[0,0,112,-53,-122,169],[0,0,0,83,-17,-48],[0,0,0,0,86,87],[0,0,0,0,0,102]],[[11053,-59199,2105,-1973,-11999,-18208],[0,993,-3238,-465,4860,-9373],[0,0,125,-52,-192,246],[0,0,0,82,-61,-21],[0,0,0,0,75,-14],[0,0,0,0,0,175]],[[30198]],[[12]],[[13,5],[0,17]],[[16,-2],[0,10]],[[21,2],[0,17]],[[36,-6],[0,17]],[[65,3],[0,10]],[[65]],[[116]]]
def i_certR2s1_100_lam : List Int := [-136680617,3551942307,-146801246,205385586,670637757,1154296450]
def i_certR2s1_100_colss : List (List (List Int)) := [[[2051,-9874,-29092,-320,41742,18931],[0,62,24,-121,-102,-816],[0,0,112,-4,-122,274],[0,0,0,123,-4,455],[0,0,0,0,47,-43],[0,0,0,0,0,348]],[[10,-16,-80,-38],[0,30,19,17],[0,0,89,-34],[0,0,0,69]],[[13,-41,26,-89],[0,49,-54,4],[0,0,36,-12],[0,0,0,130]],[[855,-2881,-17126,1612],[0,39,98,-11],[0,0,125,-81],[0,0,0,92]],[[9,-16,-42,-48],[0,31,-10,18],[0,0,81,-33],[0,0,0,89]],[[6250,-11881,-50205,-24606],[0,167,214,76],[0,0,413,-79],[0,0,0,152]],[[35,73],[0,112]],[[49,-42],[0,223]],[[46,95],[0,114]],[[37,40],[0,140]],[[3809,-25502],[0,58]],[[17304]],[[19613,58076,-2400,3358,10965,18873],[0,148,1,-93,72,-62],[0,0,65,-4,-82,110],[0,0,0,61,16,-8],[0,0,0,0,84,52],[0,0,0,0,0,91]],[[10967,-58076,2400,-3358,-10965,-18873],[0,41,-13,-84,18,-103],[0,0,64,-30,-75,79],[0,0,0,75,-61,33],[0,0,0,0,80,-5],[0,0,0,0,0,119]],[[20027]],[[12]],[[12,4],[0,17]],[[16,-2],[0,10]],[[21,4],[0,17]],[[41,-6],[0,17]],[[66,3],[0,10]],[[66]],[[107]]]
def i_certLo_110_lam : List Int := [346849386,-64401974,-15525834,9039165,-954103,4311317]
def i_certLo_110_colss : List (List (List Int)) := [[[62,409,-2011,146,1660,-1596],[0,116,17,232,-766,610],[0,0,653,-126,-1567,407],[0,0,0,178,-48,552],[0,0,0,0,145,-51],[0,0,0,0,0,230]],[[35,312,-972,323],[0,84,-206,123],[0,0,79,-20],[0,0,0,62]],[[40,303,-973,243],[0,147,-366,256],[0,0,64,-31],[0,0,0,148]],[[73,597,-1891,484],[0,104,-255,218],[0,0,107,-29],[0,0,0,110]],[[45,373,-1177,333],[0,101,-249,182],[0,0,67,-22],[0,0,0,99]],[[81,706,-2123,749],[0,384,-921,462],[0,0,650,-145],[0,0,0,109]],[[40,138],[0,124]],[[49,54],[0,212]],[[53,286],[0,213]],[[39,123],[0,175]],[[8,2],[0,39]],[[42]],[[19535,-1836,-443,256,-27,122],[0,330,-34,-1000,237,-360],[0,0,65,-17,114,526],[0,0,0,58,36,-44],[0,0,0,0,153,255],[0,0,0,0,0,180]],[[255,-1765,-444,102,3,54],[0,605,31,-1024,219,-410],[0,0,59,-60,98,485],[0,0,0,83,-162,-202],[0,0,0,0,103,180],[0,0,0,0,0,203]],[[16]],[[15]],[[12,-1],[0,12]],[[15,0],[0,11]],[[30,-1],[0,12]],[[36,0],[0,12]],[[68,0],[0,11]]]
def i_certHi_110_lam : List Int := [-539148325,86550122,23119632,-21936132,-22126975,-20918591]
def i_certHi_110_colss : List (List (List Int)) := [[[88,2219,-7359,1709,2131,-1168],[0,421,1765,491,-7873,2950],[0,0,4715,-212,-12621,3356],[0,0,0,188,-88,729],[0,0,0,0,182,-81],[0,0,0,0,0,373]],[[79,2125,-6274,1761],[0,253,-687,262],[0,0,87,-16],[0,0,0,79]],[[111,2931,-8664,2395],[0,426,-1156,483],[0,0,73,-33],[0,0,0,159]],[[239,5529,-16514,3829],[0,456,-1244,670],[0,0,115,-23],[0,0,0,161]],[[101,2667,-7884,2167],[0,302,-823,356],[0,0,74,-21],[0,0,0,117]],[[204,5620,-16510,4706],[0,1157,-3165,1045],[0,0,674,-95],[0,0,0,140]],[[35,107],[0,187]],[[47,-9],[0,238]],[[41,185],[0,355]],[[36,54],[0,221]],[[8,-10],[0,42]],[[46]],[[4012,8368,2215,-2302,-2111,-2175],[0,2297,-81,-7280,1500,-2262],[0,0,103,-20,1841,7003],[0,0,0,108,-139,-694],[0,0,0,0,825,2894],[0,0,0,0,0,281]],[[1727,-8119,-2216,1637,2141,1609],[0,3064,118,-7408,1033,-3372],[0,0,40,-147,313,1229],[0,0,0,855,-2243,-7222],[0,0,0,0,112,246],[0,0,0,0,0,376]],[[24621]],[[9]],[[14,5],[0,9]],[[16,-1],[0,8]],[[36,3],[0,9]],[[47,-3],[0,9]],[[94,1],[0,8]]]
def i_certEk0_110_lam : List Int := [-388066647,427168559,114081347,-108254344,-108779707,-102698399]
def i_certEk0_110_colss : List (List (List Int)) := [[[160,4304,-9675,3344,-8065,1736],[0,568,6728,462,-22260,7042],[0,0,6978,-321,-18677,4922],[0,0,0,188,-88,731],[0,0,0,0,182,-81],[0,0,0,0,0,373]],[[125,3399,-10026,2823],[0,254,-691,263],[0,0,87,-16],[0,0,0,80]],[[230,6185,-18256,5098],[0,430,-1169,489],[0,0,74,-33],[0,0,0,159]],[[566,13477,-40155,9674],[0,476,-1298,703],[0,0,115,-23],[0,0,0,161]],[[164,4384,-12947,3589],[0,305,-830,360],[0,0,74,-21],[0,0,0,117]],[[528,14895,-43742,12488],[0,1164,-3187,1050],[0,0,675,-95],[0,0,0,140]],[[35,107],[0,187]],[[47,-9],[0,237]],[[41,185],[0,356]],[[36,54],[0,221]],[[8,-10],[0,42]],[[46]],[[8914,18603,4920,-5150,-4661,-4811],[0,5351,-183,-16955,3621,-4807],[0,0,217,-58,4437,16761],[0,0,0,108,-161,-774],[0,0,0,0,872,3060],[0,0,0,0,0,281]],[[3839,-18006,-4920,3551,4761,3544],[0,7106,275,-17252,2588,-7232],[0,0,43,-750,1894,6339],[0,0,0,1798,-4727,-15231],[0,0,0,0,112,246],[0,0,0,0,0,376]],[[22172]],[[9]],[[14,5],[0,9]],[[16,-1],[0,8]],[[36,3],[0,9]],[[47,-3],[0,9]],[[94,1],[0,8]]]
def i_certEk02_110_lam : List Int := [-297179708,227086595,113695948,84071935,-43646212,54679228]
def i_certEk02_110_colss : List (List (List Int)) := [[[2161,-10368,-35384,16257,45516,13336],[0,114,214,-548,-346,-991],[0,0,102,-71,-102,-40],[0,0,0,150,-1,292],[0,0,0,0,39,-13],[0,0,0,0,0,99]],[[12,-24,-146,13],[0,28,30,3],[0,0,97,-34],[0,0,0,40]],[[22,10,-35,-616],[0,77,-77,-319],[0,0,31,-30],[0,0,0,246]],[[635,-2984,-14665,12206],[0,131,386,-1065],[0,0,102,-101],[0,0,0,276]],[[17,15,-83,-479],[0,46,38,-270],[0,0,100,-95],[0,0,0,211]],[[3033,-13666,-1052,-12804],[0,289,-1585,718],[0,0,1325,-444],[0,0,0,58]],[[33,45],[0,68]],[[565,-3025],[0,252]],[[386,-2042],[0,277]],[[4802,-25927],[0,217]],[[3111,-17633],[0,55]],[[58]],[[1879,672,4072,13437,6185,10477],[0,23654,9380,56,-8715,-1116],[0,0,408,-39,-290,-2218],[0,0,0,143,392,153],[0,0,0,0,328,95],[0,0,0,0,0,319]],[[5407,-22865,-10150,-3883,6589,-1921],[0,6097,-1226,-12863,-8421,-10381],[0,0,446,96,-290,-2106],[0,0,0,139,-294,210],[0,0,0,0,205,-291],[0,0,0,0,0,210]],[[17355]],[[9]],[[11,0],[0,10]],[[15,1],[0,9]],[[18,1],[0,10]],[[25,0],[0,10]],[[41,0],[0,9]]]
def i_certR1s0_110_lam : List Int := [785138375,5310887189,-238643257,-1961150,1126764338,1593572847]
def i_certR1s0_110_colss : List (List (List Int)) := [[[787,-6086,-14727,15175,20261,96812],[0,79,90,-270,-164,-1566],[0,0,113,-58,-114,-144],[0,0,0,137,-13,595],[0,0,0,0,48,-49],[0,0,0,0,0,331]],[[10,-11,-94,-27],[0,30,1,16],[0,0,98,-24],[0,0,0,62]],[[12,-37,22,-72],[0,47,-53,9],[0,0,37,-17],[0,0,0,117]],[[877,-2378,-18261,506],[0,37,84,-2],[0,0,132,-47],[0,0,0,88]],[[9,-12,-63,-31],[0,31,-25,17],[0,0,94,-29],[0,0,0,81]],[[119,-114,-383,-455],[0,170,-150,132],[0,0,355,-53],[0,0,0,128]],[[35,80],[0,124]],[[48,-36],[0,171]],[[49,103],[0,148]],[[37,34],[0,145]],[[1222,-12033],[0,85]],[[14799]],[[31955,65606,-2847,-101,13827,19989],[0,3899,-8578,6422,8475,-24220],[0,0,170,-165,-134,354],[0,0,0,98,-39,-115],[0,0,0,0,88,104],[0,0,0,0,0,108]],[[12548,-65712,3209,-172,-14175,-18943],[0,1111,-8447,6417,7877,-25039],[0,0,268,-261,-264,713],[0,0,0,88,-65,-126],[0,0,0,0,71,4],[0,0,0,0,0,189]],[[22]],[[11]],[[13,4],[0,14]],[[16,-1],[0,9]],[[22,2],[0,14]],[[36,-4],[0,14]],[[66,3],[0,9]],[[41]],[[85329]]]
def i_certR2s0_110_lam : List Int := [595450557,4838218769,-223645739,76314821,1007284682,1495640969]
def i_certR2s0_110_colss : List (List (List Int)) := [[[1042,-6660,-16441,10966,22674,85117],[0,65,59,-169,-124,-1091],[0,0,107,-43,-109,-56],[0,0,0,124,-9,524],[0,0,0,0,46,-47],[0,0,0,0,0,355]],[[11,-14,-104,-31],[0,29,9,16],[0,0,99,-27],[0,0,0,65]],[[12,-38,23,-76],[0,47,-52,7],[0,0,36,-16],[0,0,0,120]],[[1175,-3340,-23300,166],[0,37,83,0],[0,0,124,-46],[0,0,0,86]],[[10,-14,-70,-33],[0,31,-19,16],[0,0,97,-31],[0,0,0,82]],[[2658,-2725,-9872,-11532],[0,162,-110,129],[0,0,382,-63],[0,0,0,144]],[[35,79],[0,124]],[[49,-37],[0,179]],[[49,109],[0,142]],[[37,36],[0,145]],[[2068,-17880],[0,75]],[[16097]],[[28452,65052,-2911,976,13427,20393],[0,4152,-6783,3475,8801,-18059],[0,0,146,-127,-138,286],[0,0,0,94,-23,-72],[0,0,0,0,85,86],[0,0,0,0,0,104]],[[12430,-65177,3234,-1142,-13835,-19500],[0,1017,-6633,3422,8141,-19012],[0,0,231,-187,-290,591],[0,0,0,84,-58,-64],[0,0,0,0,75,-18],[0,0,0,0,0,178]],[[22]],[[11]],[[13,3],[0,14]],[[16,-1],[0,9]],[[21,1],[0,14]],[[38,-4],[0,14]],[[68,3],[0,9]],[[41]],[[65380]]]
def i_certR1s1_110_lam : List Int := [-1294446703,6708984415,-168424746,-346083472,919199092,1278970992]
def i_certR1s1_110_colss : List (List (List Int)) := [[[1022,14999,-70562,12625,55386,40051],[0,332,4526,1496,-15993,14653],[0,0,2627,543,-7667,6471],[0,0,0,222,-249,1750],[0,0,0,0,190,-218],[0,0,0,0,0,561]],[[25,365,-1155,153],[0,138,-371,94],[0,0,87,-10],[0,0,0,68]],[[21,243,-793,94],[0,197,-530,139],[0,0,74,-23],[0,0,0,115]],[[48,761,-2418,340],[0,138,-374,95],[0,0,118,-14],[0,0,0,96]],[[22,309,-983,131],[0,141,-379,97],[0,0,75,-13],[0,0,0,82]],[[821,-95,-4184,-3376],[0,1550,-3935,1028],[0,0,540,-39],[0,0,0,151]],[[36,112],[0,198]],[[48,-20],[0,206]],[[52,174],[0,285]],[[38,47],[0,197]],[[8,-10],[0,47]],[[15876]],[[36883,70296,-1724,-3847,9608,13497],[0,5430,3751,-20899,-1486,9926],[0,0,8015,104,-14251,-7407],[0,0,0,133,-36,-351],[0,0,0,0,104,294],[0,0,0,0,0,224]],[[15662,-70055,1855,3093,-9652,-13129],[0,7954,3668,-21025,-1107,10423],[0,0,8024,56,-14256,-7387],[0,0,0,72,-90,-368],[0,0,0,0,73,111],[0,0,0,0,0,304]],[[50388]],[[9]],[[16,10],[0,13]],[[17,-1],[0,8]],[[39,6],[0,13]],[[40,-5],[0,13]],[[93,2],[0,8]],[[41]],[[206]]]
def i_certR2s1_110_lam : List Int := [-839675224,5996774720,-174840973,-222950566,894996858,1288532641]
def i_certR2s1_110_colss : List (List (List Int)) := [[[1086,7001,-51275,11727,43281,57956],[0,77,-313,65,235,-38],[0,0,204,-158,-211,-1035],[0,0,0,134,-19,786],[0,0,0,0,70,-63],[0,0,0,0,0,486]],[[17,113,-515,36],[0,78,-237,62],[0,0,105,-15],[0,0,0,67]],[[12,-28,6,-64],[0,49,-77,17],[0,0,50,-17],[0,0,0,115]],[[208,1704,-7786,823],[0,80,-249,66],[0,0,141,-20],[0,0,0,96]],[[15,88,-414,27],[0,79,-243,64],[0,0,92,-19],[0,0,0,82]],[[436,-673,-823,-2099],[0,601,-1544,445],[0,0,542,-48],[0,0,0,145]],[[36,96],[0,179]],[[48,-28],[0,198]],[[51,138],[0,253]],[[38,36],[0,183]],[[8,-11],[0,45]],[[15755]],[[32865,68830,-1953,-2751,10238,14979],[0,1929,4681,-15808,-3089,15615],[0,0,7463,523,-13508,-7842],[0,0,0,325,-109,-652],[0,0,0,0,102,255],[0,0,0,0,0,199]],[[15081,-68704,2121,2136,-10329,-14351],[0,4592,4429,-15913,-2379,16367],[0,0,7570,163,-13583,-7494],[0,0,0,99,-104,-417],[0,0,0,0,73,84],[0,0,0,0,0,268]],[[42146]],[[9]],[[15,8],[0,13]],[[17,-1],[0,8]],[[29,3],[0,13]],[[39,-5],[0,13]],[[86,2],[0,8]],[[41]],[[161]]]
def i_certLo_115_lam : List Int := [348387066,-67895049,-16245548,9953750,-1116070,4670509]
def i_certLo_115_colss : List (List (List Int)) := [[[67,452,-2197,165,1808,-1706],[0,119,49,232,-851,650],[0,0,681,-129,-1622,409],[0,0,0,180,-47,569],[0,0,0,0,142,-49],[0,0,0,0,0,236]],[[37,336,-1031,337],[0,85,-206,122],[0,0,78,-19],[0,0,0,62]],[[42,329,-1039,264],[0,149,-366,253],[0,0,62,-30],[0,0,0,147]],[[80,663,-2072,519],[0,105,-253,214],[0,0,106,-27],[0,0,0,110]],[[47,405,-1258,354],[0,101,-248,179],[0,0,66,-21],[0,0,0,99]],[[86,777,-2309,805],[0,396,-944,467],[0,0,648,-140],[0,0,0,110]],[[40,141],[0,126]],[[49,55],[0,213]],[[53,290],[0,217]],[[40,124],[0,176]],[[8,2],[0,39]],[[42]],[[20018,-1977,-473,288,-32,135],[0,360,-36,-1078,246,-403],[0,0,67,-17,127,572],[0,0,0,57,33,-49],[0,0,0,0,157,274],[0,0,0,0,0,183]],[[277,-1899,-474,123,-1,60],[0,654,32,-1106,230,-456],[0,0,61,-64,112,528],[0,0,0,82,-164,-219],[0,0,0,0,104,193],[0,0,0,0,0,207]],[[14]],[[14]],[[12,-1],[0,12]],[[15,0],[0,10]],[[30,-1],[0,12]],[[36,0],[0,12]],[[69,0],[0,10]]]
def i_certHi_115_lam : List Int := [-613887312,100466090,27060682,-27170376,-24174118,-21128649]
def i_certHi_115_colss : List (List (List Int)) := [[[42,2923,-9709,2115,4642,-1979],[0,1003,-2078,968,-1547,1074],[0,0,6729,-56,-17684,5147],[0,0,0,182,-80,739],[0,0,0,0,168,-102],[0,0,0,0,0,447]],[[36,2900,-7869,2236],[0,785,-2069,667],[0,0,82,-14],[0,0,0,88]],[[48,3612,-9818,2739],[0,1231,-3248,1085],[0,0,69,-33],[0,0,0,168]],[[115,7006,-19159,4688],[0,1223,-3231,1207],[0,0,109,-20],[0,0,0,176]],[[46,3526,-9576,2673],[0,900,-2376,804],[0,0,70,-20],[0,0,0,125]],[[95,7253,-19654,5645],[0,3661,-9678,2950],[0,0,646,-81],[0,0,0,158]],[[35,82],[0,214]],[[49,-38],[0,243]],[[40,109],[0,410]],[[36,21],[0,237]],[[8,-15],[0,42]],[[48]],[[3422,10106,2711,-2852,-2431,-2297],[0,3074,-8,-8608,1916,-2186],[0,0,106,-33,-2151,-8121],[0,0,0,115,342,1133],[0,0,0,0,852,3434],[0,0,0,0,0,336]],[[2324,-9975,-2703,2523,2402,1845],[0,3475,118,-8666,1521,-3319],[0,0,201,864,-2591,-8453],[0,0,0,196,-491,-1771],[0,0,0,0,111,173],[0,0,0,0,0,407]],[[26689]],[[7]],[[14,4],[0,8]],[[17,-1],[0,7]],[[34,3],[0,8]],[[53,-3],[0,8]],[[103,1],[0,7]]]
def i_certEk0_115_lam : List Int := [-407219727,422434354,113755413,-114235684,-101360488,-88461660]
def i_certEk0_115_colss : List (List (List Int)) := [[[68,5260,-13461,3920,-2109,-1],[0,1100,589,1040,-9237,3377],[0,0,12366,-109,-32498,9411],[0,0,0,182,-80,740],[0,0,0,0,168,-102],[0,0,0,0,0,447]],[[57,4699,-12735,3639],[0,801,-2114,681],[0,0,82,-14],[0,0,0,88]],[[92,7491,-20315,5762],[0,1286,-3394,1135],[0,0,69,-33],[0,0,0,168]],[[244,15869,-43304,10973],[0,1305,-3449,1294],[0,0,109,-20],[0,0,0,177]],[[73,5910,-16031,4524],[0,926,-2443,828],[0,0,70,-20],[0,0,0,125]],[[209,18749,-50655,14654],[0,3914,-10354,3151],[0,0,646,-81],[0,0,0,158]],[[35,82],[0,214]],[[49,-38],[0,243]],[[40,109],[0,410]],[[36,21],[0,237]],[[8,-15],[0,42]],[[48]],[[7017,20729,5558,-5862,-4966,-4694],[0,6537,-19,-18302,4159,-4336],[0,0,204,-86,-4712,-17913],[0,0,0,116,383,1295],[0,0,0,0,909,3667],[0,0,0,0,0,337]],[[4766,-20447,-5542,5152,4917,3761],[0,7370,241,-18424,3362,-6613],[0,0,407,1818,-5422,-17765],[0,0,0,199,-501,-1808],[0,0,0,0,111,174],[0,0,0,0,0,407]],[[22245]],[[7]],[[14,4],[0,8]],[[17,-1],[0,7]],[[34,3],[0,8]],[[53,-3],[0,8]],[[103,1],[0,7]]]
def i_certEk02_115_lam : List Int := [-311104279,254773868,113806706,51339079,-73413213,14652006]
def i_certEk02_115_colss : List (List (List Int)) := [[[1684,-7882,-26892,18197,35771,21542],[0,101,181,-556,-310,-1023],[0,0,104,-88,-108,-70],[0,0,0,157,-2,306],[0,0,0,0,41,-14],[0,0,0,0,0,102]],[[11,-17,-108,7],[0,26,9,9],[0,0,89,-32],[0,0,0,41]],[[20,-1,-23,-534],[0,76,-79,-361],[0,0,32,-41],[0,0,0,260]],[[383,-1855,-9008,12121],[0,114,333,-1144],[0,0,106,-141],[0,0,0,303]],[[15,11,-64,-420],[0,42,9,-260],[0,0,87,-108],[0,0,0,226]],[[1328,-5556,425,-5617],[0,258,-972,493],[0,0,906,-303],[0,0,0,59]],[[34,45],[0,69]],[[377,-1784],[0,230]],[[275,-1267],[0,263]],[[5592,-27011],[0,203]],[[2958,-15605],[0,51]],[[62]],[[1090,-6335,-889,8313,10274,8962],[0,23857,10466,3863,-7709,449],[0,0,316,-44,-355,-1505],[0,0,0,132,418,160],[0,0,0,0,294,45],[0,0,0,0,0,309]],[[6323,-24261,-10503,-3236,8447,213],[0,4549,114,-8577,-9686,-8990],[0,0,340,74,-295,-1392],[0,0,0,98,-239,79],[0,0,0,0,202,-235],[0,0,0,0,0,197]],[[17860]],[[7]],[[11,0],[0,9]],[[15,0],[0,8]],[[19,2],[0,9]],[[26,0],[0,9]],[[42,0],[0,8]]]
def i_certR1s0_115_lam : List Int := [1265924517,6735349126,-309974749,-228727970,1299306827,1737574295]
def i_certR1s0_115_colss : List (List (List Int)) := [[[1335,1901,-45879,14676,42734,73528],[0,49,-120,-29,71,-447],[0,0,239,-180,-240,-882],[0,0,0,132,-10,642],[0,0,0,0,55,-33],[0,0,0,0,0,379]],[[16,43,-348,12],[0,48,-143,45],[0,0,124,-21],[0,0,0,63]],[[12,-29,11,-64],[0,45,-58,11],[0,0,42,-16],[0,0,0,114]],[[182,636,-5280,485],[0,47,-136,46],[0,0,170,-31],[0,0,0,91]],[[14,32,-280,8],[0,50,-157,47],[0,0,112,-26],[0,0,0,80]],[[1151,-1927,-2491,-5216],[0,371,-934,326],[0,0,543,-65],[0,0,0,131]],[[36,90],[0,151]],[[48,-29],[0,187]],[[51,119],[0,211]],[[38,33],[0,164]],[[9,-12],[0,44]],[[15147]],[[40703,70592,-3143,-2584,13509,18410],[0,66,6864,-12154,-7063,12847],[0,0,5485,-9613,-5677,10396],[0,0,0,644,-263,-958],[0,0,0,0,101,210],[0,0,0,0,0,163]],[[14175,-70513,3549,1859,-13915,-17619],[0,3340,8622,-15612,-8403,17388],[0,0,384,-45,-638,-142],[0,0,0,138,-128,-441],[0,0,0,0,71,78],[0,0,0,0,0,232]],[[19]],[[9]],[[14,5],[0,12]],[[16,-1],[0,9]],[[25,1],[0,12]],[[36,-3],[0,12]],[[76,2],[0,9]],[[34]],[[106115]]]
def i_certR2s0_115_lam : List Int := [1013894641,6237097493,-286968985,-154788430,1243989432,1705970117]
def i_certR2s0_115_colss : List (List (List Int)) := [[[1142,-1509,-34441,16079,34950,87299],[0,47,5,-125,-49,-844],[0,0,236,-178,-235,-781],[0,0,0,133,-10,613],[0,0,0,0,51,-34],[0,0,0,0,0,351]],[[13,12,-209,-7],[0,38,-89,33],[0,0,126,-23],[0,0,0,62]],[[12,-31,14,-64],[0,44,-54,9],[0,0,39,-16],[0,0,0,114]],[[360,501,-9397,670],[0,38,-67,30],[0,0,183,-38],[0,0,0,90]],[[11,6,-159,-11],[0,40,-104,33],[0,0,114,-29],[0,0,0,80]],[[396,-814,-412,-1873],[0,295,-627,257],[0,0,480,-63],[0,0,0,127]],[[35,83],[0,143]],[[48,-35],[0,180]],[[50,103],[0,199]],[[38,27],[0,159]],[[9,-16],[0,47]],[[15114]],[[36952,70215,-3123,-1898,13908,19471],[0,1423,-9051,13066,8320,-21997],[0,0,1929,-432,-3241,-986],[0,0,0,387,-226,-681],[0,0,0,0,103,203],[0,0,0,0,0,152]],[[14125,-70211,3511,1335,-14256,-18509],[0,1596,8986,-13143,-7854,22738],[0,0,1522,171,-2870,-1948],[0,0,0,301,-269,-1001],[0,0,0,0,71,67],[0,0,0,0,0,224]],[[19]],[[9]],[[13,5],[0,12]],[[16,-1],[0,9]],[[23,1],[0,12]],[[35,-3],[0,12]],[[73,2],[0,9]],[[34]],[[88383]]]
def i_certR1s1_115_lam : List Int := [-1730807266,8914520778,-174459229,-1150935821,870139038,1118706942]
def i_certR1s1_115_colss : List (List (List Int)) := [[[1652,53183,-168338,25315,43663,14722],[0,488,9573,261,-28631,5984],[0,0,8139,-12,-21456,4476],[0,0,0,152,-145,1225],[0,0,0,0,179,-287],[0,0,0,0,0,689]],[[122,3958,-11215,1717],[0,288,-760,164],[0,0,82,-10],[0,0,0,76]],[[104,3385,-9591,1485],[0,426,-1124,242],[0,0,69,-23],[0,0,0,122]],[[605,19735,-55956,8624],[0,286,-753,163],[0,0,111,-12],[0,0,0,107]],[[118,3842,-10886,1677],[0,293,-773,167],[0,0,71,-13],[0,0,0,90]],[[1965,30294,-90968,8512],[0,4885,-12889,2752],[0,0,556,-34],[0,0,0,171]],[[36,79],[0,222]],[[50,-45],[0,215]],[[51,128],[0,321]],[[39,19],[0,210]],[[8,-16],[0,46]],[[17319]],[[33849,91735,-1785,-12053,8966,11507],[0,8433,1361,-26100,1772,146],[0,0,10310,256,-18298,-10419],[0,0,0,117,-1,-229],[0,0,0,0,96,276],[0,0,0,0,0,267]],[[22075,-91537,1808,11498,-8917,-11496],[0,10371,1276,-26350,2044,437],[0,0,10317,143,-18293,-10423],[0,0,0,61,-69,-314],[0,0,0,0,76,53],[0,0,0,0,0,312]],[[51467]],[[7]],[[15,7],[0,11]],[[18,-1],[0,7]],[[36,5],[0,11]],[[44,-5],[0,11]],[[99,1],[0,7]],[[34]],[[182]]]
def i_certR2s1_115_lam : List Int := [-1319426553,8232887367,-184734072,-957577651,866799468,1142284023]
def i_certR2s1_115_colss : List (List (List Int)) := [[[1554,49422,-161589,23953,53073,18265],[0,554,12553,390,-37058,8707],[0,0,8613,43,-22767,5301],[0,0,0,153,-147,1240],[0,0,0,0,180,-293],[0,0,0,0,0,696]],[[91,2936,-8324,1261],[0,286,-754,162],[0,0,82,-10],[0,0,0,76]],[[76,2437,-6912,1061],[0,422,-1114,239],[0,0,69,-22],[0,0,0,122]],[[271,8754,-24850,3781],[0,283,-746,160],[0,0,111,-12],[0,0,0,106]],[[84,2699,-7653,1166],[0,291,-766,164],[0,0,71,-13],[0,0,0,90]],[[1005,9750,-31253,1046],[0,5670,-14914,3186],[0,0,556,-34],[0,0,0,172]],[[36,80],[0,223]],[[50,-45],[0,215]],[[51,130],[0,322]],[[39,20],[0,211]],[[8,-16],[0,46]],[[16930]],[[32581,87945,-1932,-10420,9214,12173],[0,7848,5010,-24367,-4895,-2585],[0,0,8925,95,-15758,-8208],[0,0,0,117,-1,-232],[0,0,0,0,96,274],[0,0,0,0,0,267]],[[21291,-87765,2033,9916,-9310,-12222],[0,9656,4954,-24576,-4676,-2319],[0,0,8934,53,-15768,-8215],[0,0,0,61,-69,-315],[0,0,0,0,76,52],[0,0,0,0,0,314]],[[46103]],[[7]],[[15,7],[0,11]],[[18,-1],[0,7]],[[36,5],[0,11]],[[44,-5],[0,11]],[[100,1],[0,7]],[[34]],[[182]]]
def i_certLo_118_lam : List Int := [349307719,-70016315,-16677880,10527238,-1219668,4892809]
def i_certLo_118_colss : List (List (List Int)) := [[[70,480,-2314,176,1902,-1775],[0,121,69,232,-903,673],[0,0,697,-129,-1652,410],[0,0,0,182,-46,580],[0,0,0,0,139,-49],[0,0,0,0,0,239]],[[38,350,-1067,345],[0,86,-207,122],[0,0,77,-18],[0,0,0,62]],[[43,344,-1077,275],[0,150,-366,250],[0,0,61,-29],[0,0,0,146]],[[84,704,-2183,540],[0,105,-252,211],[0,0,105,-27],[0,0,0,111]],[[49,424,-1306,365],[0,101,-247,176],[0,0,65,-20],[0,0,0,99]],[[90,823,-2425,839],[0,403,-957,470],[0,0,646,-137],[0,0,0,110]],[[41,142],[0,128]],[[49,55],[0,214]],[[53,292],[0,219]],[[40,124],[0,177]],[[8,2],[0,39]],[[43]],[[20304,-2063,-492,308,-35,143],[0,379,-38,-1126,252,-429],[0,0,68,-18,134,599],[0,0,0,56,31,-52],[0,0,0,0,159,285],[0,0,0,0,0,184]],[[291,-1983,-493,136,-3,64],[0,685,33,-1156,236,-484],[0,0,62,-66,120,554],[0,0,0,81,-166,-229],[0,0,0,0,105,201],[0,0,0,0,0,209]],[[13]],[[13]],[[12,-1],[0,11]],[[15,0],[0,10]],[[30,-1],[0,11]],[[36,0],[0,11]],[[69,0],[0,10]]]
def i_certHi_118_lam : List Int := [-674461853,110903305,29980009,-30732575,-25933886,-21261822]
def i_certHi_118_colss : List (List (List Int)) := [[[26,-3392,10505,-2511,-5027,1404],[0,1962,-6987,1191,5093,-2347],[0,0,7684,45,-19751,5814],[0,0,0,177,-72,744],[0,0,0,0,156,-128],[0,0,0,0,0,522]],[[27,-3559,8973,-2629],[0,1374,-3525,944],[0,0,78,-13],[0,0,0,96]],[[33,-4028,10140,-3001],[0,2116,-5427,1407],[0,0,65,-33],[0,0,0,175]],[[36,-6976,17678,-4807],[0,4591,-11762,2683],[0,0,104,-19],[0,0,0,191]],[[30,-4199,10594,-3087],[0,1684,-4317,1104],[0,0,67,-19],[0,0,0,132]],[[88,-8683,21754,-6461],[0,5053,-12909,3641],[0,0,622,-70],[0,0,0,175]],[[35,54],[0,235]],[[51,-63],[0,246]],[[41,26],[0,446]],[[37,-10],[0,247]],[[9,-20],[0,42]],[[51]],[[2907,11360,3081,-3112,-2718,-2354],[0,3868,87,-9581,2198,-2086],[0,0,301,-97,-2522,-9668],[0,0,0,119,172,484],[0,0,0,0,318,1375],[0,0,0,0,0,389]],[[2847,-11386,-3068,3192,2600,2003],[0,3790,105,-9517,1908,-3166],[0,0,407,853,-2869,-9511],[0,0,0,108,-254,-973],[0,0,0,0,113,107],[0,0,0,0,0,410]],[[28217]],[[6]],[[13,3],[0,8]],[[18,-1],[0,7]],[[32,2],[0,8]],[[58,-3],[0,8]],[[109,1],[0,7]]]
def i_certEk0_118_lam : List Int := [-413479450,416375743,112529282,-115376197,-97152065,-79535558]
def i_certEk0_118_colss : List (List (List Int)) := [[[41,-6169,16101,-4490,-1352,563],[0,2081,-7643,1266,5998,-2637],[0,0,14185,80,-36464,10693],[0,0,0,177,-72,744],[0,0,0,0,156,-128],[0,0,0,0,0,523]],[[41,-5923,14952,-4350],[0,1433,-3674,984],[0,0,78,-13],[0,0,0,96]],[[58,-8389,21180,-6151],[0,2298,-5893,1530],[0,0,65,-33],[0,0,0,175]],[[73,-16915,42939,-11412],[0,4763,-12201,2791],[0,0,104,-19],[0,0,0,191]],[[48,-7263,18346,-5299],[0,1748,-4480,1147],[0,0,67,-19],[0,0,0,132]],[[169,-21275,53552,-15708],[0,5786,-14788,4166],[0,0,623,-70],[0,0,0,175]],[[35,54],[0,236]],[[51,-63],[0,246]],[[41,26],[0,446]],[[37,-10],[0,247]],[[9,-20],[0,42]],[[51]],[[5632,22008,5968,-6020,-5258,-4547],[0,7706,167,-19083,4435,-3944],[0,0,580,-195,-4933,-18959],[0,0,0,119,174,493],[0,0,0,0,320,1388],[0,0,0,0,0,389]],[[5516,-22066,-5943,6194,5024,3865],[0,7536,197,-18955,3890,-5994],[0,0,787,1669,-5597,-18601],[0,0,0,108,-256,-978],[0,0,0,0,113,107],[0,0,0,0,0,410]],[[22118]],[[6]],[[13,3],[0,8]],[[18,-1],[0,7]],[[32,2],[0,8]],[[58,-3],[0,8]],[[109,1],[0,7]]]
def i_certEk02_118_lam : List Int := [-317307504,276021197,114658263,25683725,-103406900,-20705555]
def i_certEk02_118_colss : List (List (List Int)) := [[[951,-5621,-17272,21599,24460,33567],[0,141,258,-921,-451,-1709],[0,0,107,-109,-114,-109],[0,0,0,169,-3,329],[0,0,0,0,43,-15],[0,0,0,0,0,105]],[[11,-14,-92,4],[0,26,-3,13],[0,0,84,-31],[0,0,0,43]],[[22,11,-40,-753],[0,82,-87,-459],[0,0,33,-57],[0,0,0,282]],[[129,-1034,-4257,10798],[0,200,598,-2544],[0,0,110,-190],[0,0,0,339]],[[17,20,-62,-600],[0,43,-1,-308],[0,0,81,-131],[0,0,0,249]],[[482,-2021,802,-2258],[0,262,-849,456],[0,0,726,-243],[0,0,0,61]],[[35,45],[0,71]],[[270,-1165],[0,215]],[[318,-1381],[0,257]],[[6261,-28166],[0,196]],[[2568,-12924],[0,49]],[[64]],[[744,-23720,-9685,-508,11913,3941],[0,9563,4272,3893,1760,3094],[0,0,372,-56,-485,-1723],[0,0,0,194,764,278],[0,0,0,0,306,35],[0,0,0,0,0,306]],[[7080,-25495,-10573,-2194,9869,2140],[0,2035,517,-3261,-6952,-4597],[0,0,385,71,-288,-1561],[0,0,0,89,-281,60],[0,0,0,0,224,-229],[0,0,0,0,0,192]],[[18024]],[[7]],[[11,0],[0,8]],[[16,0],[0,7]],[[19,2],[0,8]],[[27,0],[0,8]],[[42,0],[0,7]]]
def i_certR1s0_118_lam : List Int := [1491507235,8085169450,-357539305,-530003582,1308737631,1680233469]
def i_certR1s0_118_colss : List (List (List Int)) := [[[1216,19164,-92076,13520,81771,23076],[0,631,10024,1630,-32745,18202],[0,0,2980,267,-8286,4302],[0,0,0,193,-204,1468],[0,0,0,0,186,-208],[0,0,0,0,0,556]],[[34,550,-1701,246],[0,150,-401,102],[0,0,86,-10],[0,0,0,69]],[[29,434,-1356,197],[0,223,-599,156],[0,0,73,-23],[0,0,0,115]],[[46,771,-2396,350],[0,147,-394,100],[0,0,116,-13],[0,0,0,97]],[[29,468,-1450,212],[0,153,-410,105],[0,0,74,-13],[0,0,0,83]],[[5110,4521,-39836,-17514],[0,9648,-25144,6508],[0,0,546,-41],[0,0,0,152]],[[36,108],[0,198]],[[48,-22],[0,206]],[[52,171],[0,286]],[[38,45],[0,196]],[[8,-10],[0,47]],[[17596]],[[45177,77152,-3346,-5460,12452,16129],[0,8876,4745,-31848,-1415,9229],[0,0,4903,0,-8661,-4148],[0,0,0,119,-29,-316],[0,0,0,0,103,286],[0,0,0,0,0,224]],[[16762,-76644,3567,3941,-12505,-15672],[0,12530,4581,-32072,-822,9985],[0,0,4903,0,-8661,-4149],[0,0,0,70,-87,-343],[0,0,0,0,73,109],[0,0,0,0,0,306]],[[18]],[[8]],[[15,6],[0,11]],[[17,-1],[0,8]],[[37,4],[0,11]],[[39,-3],[0,11]],[[92,2],[0,8]],[[30]],[[114865]]]
def i_certR2s0_118_lam : List Int := [1349311924,7551986545,-341266032,-407260184,1265982095,1658717750]
def i_certR2s0_118_colss : List (List (List Int)) := [[[1135,14798,-73577,14176,57740,52521],[0,125,-485,110,356,98],[0,0,184,-129,-240,-968],[0,0,0,155,-70,1075],[0,0,0,0,120,-138],[0,0,0,0,0,552]],[[21,268,-895,108],[0,125,-345,88],[0,0,89,-11],[0,0,0,68]],[[12,-14,-31,-57],[0,74,-167,42],[0,0,65,-21],[0,0,0,115]],[[87,1258,-4213,580],[0,128,-358,92],[0,0,121,-15],[0,0,0,97]],[[18,221,-745,89],[0,127,-351,90],[0,0,77,-14],[0,0,0,83]],[[587,-472,-1998,-2656],[0,1023,-2579,687],[0,0,532,-40],[0,0,0,151]],[[36,106],[0,195]],[[48,-24],[0,204]],[[52,162],[0,279]],[[38,43],[0,194]],[[8,-10],[0,46]],[[15325]],[[43115,75010,-3306,-4239,12475,16550],[0,4960,8635,-20709,-9691,8978],[0,0,3056,61,-5450,-2915],[0,0,0,145,-43,-385],[0,0,0,0,103,279],[0,0,0,0,0,218]],[[16333,-74794,3601,3522,-12801,-16230],[0,7543,8512,-20843,-9247,9548],[0,0,3069,31,-5466,-2907],[0,0,0,77,-93,-375],[0,0,0,0,73,103],[0,0,0,0,0,299]],[[18]],[[8]],[[15,6],[0,11]],[[17,-1],[0,8]],[[34,3],[0,11]],[[39,-3],[0,11]],[[91,2],[0,8]],[[30]],[[102940]]]
def i_certR1s1_118_lam : List Int := [-2096846683,10815323583,-167203836,-1850150788,867922476,986355392]
def i_certR1s1_118_colss : List (List (List Int)) := [[[318,32319,-65289,13539,-50834,12852],[0,978,8920,433,-29344,5012],[0,0,28632,-39,-73487,12474],[0,0,0,133,-115,1092],[0,0,0,0,171,-402],[0,0,0,0,0,823]],[[109,10932,-28739,4475],[0,903,-2319,412],[0,0,78,-9],[0,0,0,83]],[[121,12171,-31991,5004],[0,1300,-3339,594],[0,0,65,-23],[0,0,0,129]],[[668,67874,-178432,27964],[0,911,-2339,420],[0,0,106,-12],[0,0,0,118]],[[132,13365,-35130,5489],[0,913,-2346,418],[0,0,67,-13],[0,0,0,96]],[[1998,111102,-296246,41125],[0,9383,-24115,4242],[0,0,542,-28],[0,0,0,187]],[[36,49],[0,242]],[[52,-66],[0,218]],[[51,83],[0,356]],[[40,-6],[0,221]],[[9,-20],[0,45]],[[18765]],[[30310,109481,-1712,-19306,8904,10005],[0,25613,-1768,-69904,14130,3580],[0,0,11385,726,-20264,-14774],[0,0,0,117,10,-221],[0,0,0,0,91,263],[0,0,0,0,0,313]],[[28100,-108994,1665,18023,-8619,-9919],[0,27612,-1856,-70249,14392,3836],[0,0,11378,397,-20203,-14768],[0,0,0,57,-60,-334],[0,0,0,0,80,11],[0,0,0,0,0,324]],[[51024]],[[6]],[[14,5],[0,10]],[[19,-1],[0,7]],[[34,4],[0,10]],[[48,-5],[0,10]],[[104,1],[0,7]],[[31]],[[142]]]
def i_certR2s1_118_lam : List Int := [-1662327552,10109121136,-179807948,-1645572061,863727602,1012012148]
def i_certR2s1_118_colss : List (List (List Int)) := [[[351,35057,-77040,14762,-39472,13452],[0,946,5653,436,-20764,3732],[0,0,24061,4,-61799,10921],[0,0,0,134,-117,1122],[0,0,0,0,171,-415],[0,0,0,0,0,837]],[[88,8664,-22785,3524],[0,890,-2287,405],[0,0,78,-9],[0,0,0,83]],[[87,8656,-22762,3539],[0,1282,-3293,584],[0,0,65,-23],[0,0,0,129]],[[624,62560,-164531,25617],[0,898,-2306,412],[0,0,106,-11],[0,0,0,117]],[[98,9739,-25609,3976],[0,901,-2313,411],[0,0,67,-13],[0,0,0,96]],[[2221,102054,-273941,35688],[0,9316,-23919,4200],[0,0,543,-28],[0,0,0,189]],[[36,49],[0,243]],[[52,-66],[0,219]],[[51,85],[0,356]],[[40,-6],[0,222]],[[9,-20],[0,45]],[[18423]],[[29343,105639,-1905,-17691,9145,10605],[0,23076,-3031,-63112,15265,5191],[0,0,10828,494,-19188,-12709],[0,0,0,117,11,-218],[0,0,0,0,91,260],[0,0,0,0,0,313]],[[27225,-105223,1843,16594,-8862,-10502],[0,24904,-3104,-63411,15494,5422],[0,0,10818,269,-19138,-12698],[0,0,0,56,-59,-329],[0,0,0,0,81,10],[0,0,0,0,0,324]],[[45622]],[[6]],[[14,5],[0,10]],[[19,-1],[0,7]],[[34,4],[0,10]],[[48,-5],[0,10]],[[104,1],[0,7]],[[31]],[[142]]]
def i_certLo_600_lam : List Int := [466398280,-540654769,-86058966,274378569,-37892505,96336607]
def i_certLo_600_colss : List (List (List Int)) := [[[9241,23349,-102614,4122,70024,-57676],[0,86,-232,1168,144,3252],[0,0,79,-263,-96,-755],[0,0,0,537,-3,1711],[0,0,0,0,19,-8],[0,0,0,0,0,218]],[[1032,3728,-7991,2006],[0,45,-65,62],[0,0,31,-9],[0,0,0,59]],[[18,-18,-8,-108],[0,46,-61,74],[0,0,13,-7],[0,0,0,155]],[[2647,9530,-20445,5009],[0,52,-70,130],[0,0,54,-25],[0,0,0,110]],[[2376,8572,-18380,4573],[0,55,-82,105],[0,0,24,-10],[0,0,0,100]],[[1689,6131,-13108,3324],[0,222,-153,188],[0,0,493,-108],[0,0,0,102]],[[92,319],[0,111]],[[77,122],[0,210]],[[144,597],[0,162]],[[83,277],[0,160]],[[12,3],[0,35]],[[66]],[[53553,-35211,-5737,17236,-2356,5970],[0,10154,-1080,-19167,3400,-7339],[0,0,4127,-35,4116,21931],[0,0,0,23,52,-14],[0,0,0,0,128,167],[0,0,0,0,0,141]],[[8339,-31617,-5881,11978,-1501,3680],[0,18527,275,-22822,3781,-9088],[0,0,4055,-398,4184,21780],[0,0,0,18,-77,-39],[0,0,0,0,123,159],[0,0,0,0,0,148]],[[2]],[[2]],[[6,0],[0,2]],[[18,0],[0,2]],[[8,0],[0,2]],[[35,0],[0,2]],[[62,0],[0,2]]]
def i_certHi_600_lam : List Int := [-77585785,60734740,154451071,-17598550,-260489195,-176247535]
def i_certHi_600_colss : List (List (List Int)) := [[[10019,-34780,40179,-45390,-15447,58164],[0,18326,-42480,22420,24506,-33969],[0,0,171,-5687,-188,-14057],[0,0,0,24891,-1,-17734],[0,0,0,0,9,-7326],[0,0,0,0,0,31702]],[[8432,-19482,11206,-33601],[0,322,-368,-4612],[0,0,25,-4012],[0,0,0,26403]],[[9349,-21670,12500,-4298],[0,121,-134,-13843],[0,0,7,-6078],[0,0,0,23444]],[[13064,-30140,17318,-85197],[0,926,-1090,-4551],[0,0,71,-8248],[0,0,0,52517]],[[8513,-19701,11348,-19531],[0,250,-283,-14630],[0,0,18,-10673],[0,0,0,37007]],[[31528,-64951,32305,-118933],[0,22997,-28198,25132],[0,0,1092,-2447],[0,0,0,47456]],[[13181,-16187],[0,2067]],[[17782,-21824],[0,776]],[[20434,-24918],[0,4883]],[[24693,-30460],[0,1539]],[[1476,-1782],[0,93]],[[13816]],[[11325,-22136,-25720,10403,37544,29343],[0,4373,-17675,-5036,35043,20136],[0,0,24304,1,-40255,-24694],[0,0,0,10,-6782,-1984],[0,0,0,0,45487,-5869],[0,0,0,0,0,4293]],[[24368,-17766,-30969,7002,49519,35336],[0,13911,-4180,-9195,14515,4765],[0,0,24249,-6,-39965,-24598],[0,0,0,60,8753,1401],[0,0,0,0,45127,-5906],[0,0,0,0,0,4446]],[[1]],[[1]],[[4,0],[0,1]],[[374,0],[0,1]],[[4,0],[0,1]],[[11101,0],[0,1]],[[459,0],[0,1]]]
theorem infvol_bracket_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3InfVol R 100 41 118774 0 0 0 v) :
    O.le (O.ofInt (10774161297226)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-14637953827895)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 100 41 118774 0 0 0 v hF objP3Lo i_certLo_100_lam i_certLo_100_colss (10774161297226) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 100 41 118774 0 0 0 v hF objP3Hi i_certHi_100_lam i_certHi_100_colss (-14637953827895) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_bracket_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3InfVol R 110 67 168306 0 0 0 v) :
    O.le (O.ofInt (11937213836187)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-19726966285906)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 110 67 168306 0 0 0 v hF objP3Lo i_certLo_110_lam i_certLo_110_colss (11937213836187) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 110 67 168306 0 0 0 v hF objP3Hi i_certHi_110_lam i_certHi_110_colss (-19726966285906) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_bracket_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3InfVol R 115 86 198142 0 0 0 v) :
    O.le (O.ofInt (12518502617624)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-23888299654760)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 115 86 198142 0 0 0 v hF objP3Lo i_certLo_115_lam i_certLo_115_colss (12518502617624) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 115 86 198142 0 0 0 v hF objP3Hi i_certHi_115_lam i_certHi_115_colss (-23888299654760) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_bracket_b118 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3InfVol R 118 101 217828 0 0 0 v) :
    O.le (O.ofInt (12870543876926)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-27402803218565)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 118 101 217828 0 0 0 v hF objP3Lo i_certLo_118_lam i_certLo_118_colss (12870543876926) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 118 101 217828 0 0 0 v hF objP3Hi i_certHi_118_lam i_certHi_118_colss (-27402803218565) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_bracket_b600 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF : FeasibleSysM3InfVol R 600 0 1620000 0 0 0 v) :
    O.le (O.ofInt (64401562542000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Lo v)) ∧
    O.le (O.ofInt (-160733636124000)) (O.mul (O.ofInt QL2_INT) (evalLin R objP3Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 600 0 1620000 0 0 0 v hF objP3Lo i_certLo_600_lam i_certLo_600_colss (64401562542000) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 600 0 1620000 0 0 0 v hF objP3Hi i_certHi_600_lam i_certHi_600_colss (-160733636124000) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_ek0_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 100 41 118774 0 0 0 v) :
    O.le (O.ofInt (-92628148104095)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-56699664566495)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 100 41 118774 0 0 0 v hF0 objEk0Hi i_certEk0_100_lam i_certEk0_100_colss (-92628148104095) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 100 41 118774 0 0 0 v hF0 objEk02Hi i_certEk02_100_lam i_certEk02_100_colss (-56699664566495) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s0_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3InfVol R 100 41 118774 2368 4200 5040 v) :
    O.le (O.ofInt (77845465841)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2078 4200 5040 2368 273728 8760 2260 35172) v)) ∧
    O.le (O.ofInt (141223585925)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1901 4200 5040 2368 273728 8760 2260 35172) v)) :=
  ⟨sysM3InfVol_apply_cert R 100 41 118774 2368 4200 5040 v hS0 (objGapM3 true 2078 4200 5040 2368 273728 8760 2260 35172) i_certR1s0_100_lam i_certR1s0_100_colss (77845465841) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 100 41 118774 2368 4200 5040 v hS0 (objGapM3 false 1901 4200 5040 2368 273728 8760 2260 35172) i_certR2s0_100_lam i_certR2s0_100_colss (141223585925) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s1_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3InfVol R 100 41 118774 2560 5040 5880 v) :
    O.le (O.ofInt (28384166900)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2205 5040 5880 2560 284608 9108 2456 32352) v)) ∧
    O.le (O.ofInt (25897352029)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2010 5040 5880 2560 284608 9108 2456 32352) v)) :=
  ⟨sysM3InfVol_apply_cert R 100 41 118774 2560 5040 5880 v hS1 (objGapM3 true 2205 5040 5880 2560 284608 9108 2456 32352) i_certR1s1_100_lam i_certR1s1_100_colss (28384166900) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 100 41 118774 2560 5040 5880 v hS1 (objGapM3 false 2010 5040 5880 2560 284608 9108 2456 32352) i_certR2s1_100_lam i_certR2s1_100_colss (25897352029) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_b100 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 100 41 118774 0 0 0 v)
    (hSlice : FeasibleSysM3InfVol R 100 41 118774 2368 4200 5040 v ∨
              FeasibleSysM3InfVol R 100 41 118774 2560 5040 5880 v) :
    O.le (O.ofInt (-92628148104095)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-56699664566495)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (77845465841)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2078 4200 5040 2368 273728 8760 2260 35172) v)) ∧
      O.le (O.ofInt (141223585925)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 1901 4200 5040 2368 273728 8760 2260 35172) v))) ∨
     (O.le (O.ofInt (28384166900)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2205 5040 5880 2560 284608 9108 2456 32352) v)) ∧
      O.le (O.ofInt (25897352029)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2010 5040 5880 2560 284608 9108 2456 32352) v)))) ∧
    (77845465841 > 0 ∧ 141223585925 > 0 ∧ 28384166900 > 0 ∧ 25897352029 > 0 ∧
     2205 * 100 * 100 < 76800000 ∧ 2010 * 100 * 100 < 76800000) := by
  have he := infvol_ek0_b100 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (infvol_gap_s0_b100 R v hS0)
  | inr hS1 => exact Or.inr (infvol_gap_s1_b100 R v hS1)

theorem infvol_ek0_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 110 67 168306 0 0 0 v) :
    O.le (O.ofInt (-96932513433845)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-59217757790338)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 110 67 168306 0 0 0 v hF0 objEk0Hi i_certEk0_110_lam i_certEk0_110_colss (-96932513433845) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 110 67 168306 0 0 0 v hF0 objEk02Hi i_certEk02_110_lam i_certEk02_110_colss (-59217757790338) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s0_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3InfVol R 110 67 168306 3904 4680 6240 v) :
    O.le (O.ofInt (223339831415)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2874 4680 6240 3904 351464 11248 2632 34676) v)) ∧
    O.le (O.ofInt (211861836855)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2680 4680 6240 3904 351464 11248 2632 34676) v)) :=
  ⟨sysM3InfVol_apply_cert R 110 67 168306 3904 4680 6240 v hS0 (objGapM3 true 2874 4680 6240 3904 351464 11248 2632 34676) i_certR1s0_110_lam i_certR1s0_110_colss (223339831415) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 110 67 168306 3904 4680 6240 v hS0 (objGapM3 false 2680 4680 6240 3904 351464 11248 2632 34676) i_certR2s0_110_lam i_certR2s0_110_colss (211861836855) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s1_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3InfVol R 110 67 168306 4352 6240 7920 v) :
    O.le (O.ofInt (8460350235)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 3290 6240 7920 4352 371080 11876 2996 30452) v)) ∧
    O.le (O.ofInt (180690079639)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3033 6240 7920 4352 371080 11876 2996 30452) v)) :=
  ⟨sysM3InfVol_apply_cert R 110 67 168306 4352 6240 7920 v hS1 (objGapM3 true 3290 6240 7920 4352 371080 11876 2996 30452) i_certR1s1_110_lam i_certR1s1_110_colss (8460350235) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 110 67 168306 4352 6240 7920 v hS1 (objGapM3 false 3033 6240 7920 4352 371080 11876 2996 30452) i_certR2s1_110_lam i_certR2s1_110_colss (180690079639) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_b110 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 110 67 168306 0 0 0 v)
    (hSlice : FeasibleSysM3InfVol R 110 67 168306 3904 4680 6240 v ∨
              FeasibleSysM3InfVol R 110 67 168306 4352 6240 7920 v) :
    O.le (O.ofInt (-96932513433845)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-59217757790338)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (223339831415)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 2874 4680 6240 3904 351464 11248 2632 34676) v)) ∧
      O.le (O.ofInt (211861836855)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 2680 4680 6240 3904 351464 11248 2632 34676) v))) ∨
     (O.le (O.ofInt (8460350235)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 3290 6240 7920 4352 371080 11876 2996 30452) v)) ∧
      O.le (O.ofInt (180690079639)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3033 6240 7920 4352 371080 11876 2996 30452) v)))) ∧
    (223339831415 > 0 ∧ 211861836855 > 0 ∧ 8460350235 > 0 ∧ 180690079639 > 0 ∧
     3290 * 110 * 110 < 76800000 ∧ 3033 * 110 * 110 < 76800000) := by
  have he := infvol_ek0_b110 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (infvol_gap_s0_b110 R v hS0)
  | inr hS1 => exact Or.inr (infvol_gap_s1_b110 R v hS1)

theorem infvol_ek0_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 115 86 198142 0 0 0 v) :
    O.le (O.ofInt (-100117443909872)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-61055741476456)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 115 86 198142 0 0 0 v hF0 objEk0Hi i_certEk0_115_lam i_certEk0_115_colss (-100117443909872) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 115 86 198142 0 0 0 v hF0 objEk02Hi i_certEk02_115_lam i_certEk02_115_colss (-61055741476456) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s0_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3InfVol R 115 86 198142 5120 4920 7200 v) :
    O.le (O.ofInt (30599496744)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 3554 4920 7200 5120 402496 12880 2880 34172) v)) ∧
    O.le (O.ofInt (63239897072)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3337 4920 7200 5120 402496 12880 2880 34172) v)) :=
  ⟨sysM3InfVol_apply_cert R 115 86 198142 5120 4920 7200 v hS0 (objGapM3 true 3554 4920 7200 5120 402496 12880 2880 34172) i_certR1s0_115_lam i_certR1s0_115_colss (30599496744) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 115 86 198142 5120 4920 7200 v hS0 (objGapM3 false 3337 4920 7200 5120 402496 12880 2880 34172) i_certR2s0_115_lam i_certR2s0_115_colss (63239897072) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s1_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3InfVol R 115 86 198142 5888 7200 9600 v) :
    O.le (O.ofInt (207800240168)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 4386 7200 9600 5888 431628 13812 3388 29028) v)) ∧
    O.le (O.ofInt (81602722088)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 4099 7200 9600 5888 431628 13812 3388 29028) v)) :=
  ⟨sysM3InfVol_apply_cert R 115 86 198142 5888 7200 9600 v hS1 (objGapM3 true 4386 7200 9600 5888 431628 13812 3388 29028) i_certR1s1_115_lam i_certR1s1_115_colss (207800240168) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 115 86 198142 5888 7200 9600 v hS1 (objGapM3 false 4099 7200 9600 5888 431628 13812 3388 29028) i_certR2s1_115_lam i_certR2s1_115_colss (81602722088) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_b115 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 115 86 198142 0 0 0 v)
    (hSlice : FeasibleSysM3InfVol R 115 86 198142 5120 4920 7200 v ∨
              FeasibleSysM3InfVol R 115 86 198142 5888 7200 9600 v) :
    O.le (O.ofInt (-100117443909872)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-61055741476456)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (30599496744)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 3554 4920 7200 5120 402496 12880 2880 34172) v)) ∧
      O.le (O.ofInt (63239897072)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3337 4920 7200 5120 402496 12880 2880 34172) v))) ∨
     (O.le (O.ofInt (207800240168)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 4386 7200 9600 5888 431628 13812 3388 29028) v)) ∧
      O.le (O.ofInt (81602722088)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 4099 7200 9600 5888 431628 13812 3388 29028) v)))) ∧
    (30599496744 > 0 ∧ 63239897072 > 0 ∧ 207800240168 > 0 ∧ 81602722088 > 0 ∧
     4386 * 115 * 115 < 76800000 ∧ 4099 * 115 * 115 < 76800000) := by
  have he := infvol_ek0_b115 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (infvol_gap_s0_b115 R v hS0)
  | inr hS1 => exact Or.inr (infvol_gap_s1_b115 R v hS1)

theorem infvol_ek0_b118 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 118 101 217828 0 0 0 v) :
    O.le (O.ofInt (-102392750569400)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-62552696102145)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) :=
  ⟨sysM3InfVol_apply_cert R 118 101 217828 0 0 0 v hF0 objEk0Hi i_certEk0_118_lam i_certEk0_118_colss (-102392750569400) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 118 101 217828 0 0 0 v hF0 objEk02Hi i_certEk02_118_lam i_certEk02_118_colss (-62552696102145) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s0_b118 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS0 : FeasibleSysM3InfVol R 118 101 217828 6080 5040 8040 v) :
    O.le (O.ofInt (76552904948)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 4187 5040 8040 6080 438608 14036 3064 33728) v)) ∧
    O.le (O.ofInt (38851259276)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3944 5040 8040 6080 438608 14036 3064 33728) v)) :=
  ⟨sysM3InfVol_apply_cert R 118 101 217828 6080 5040 8040 v hS0 (objGapM3 true 4187 5040 8040 6080 438608 14036 3064 33728) i_certR1s0_118_lam i_certR1s0_118_colss (76552904948) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 118 101 217828 6080 5040 8040 v hS0 (objGapM3 false 3944 5040 8040 6080 438608 14036 3064 33728) i_certR2s0_118_lam i_certR2s0_118_colss (38851259276) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_s1_b118 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hS1 : FeasibleSysM3InfVol R 118 101 217828 7168 8040 11040 v) :
    O.le (O.ofInt (169965854484)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 5359 8040 11040 7168 476236 15240 3700 27928) v)) ∧
    O.le (O.ofInt (189151157280)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 5055 8040 11040 7168 476236 15240 3700 27928) v)) :=
  ⟨sysM3InfVol_apply_cert R 118 101 217828 7168 8040 11040 v hS1 (objGapM3 true 5359 8040 11040 7168 476236 15240 3700 27928) i_certR1s1_118_lam i_certR1s1_118_colss (169965854484) (by decide) (by decide) (by decide) (by decide),
   sysM3InfVol_apply_cert R 118 101 217828 7168 8040 11040 v hS1 (objGapM3 false 5055 8040 11040 7168 476236 15240 3700 27928) i_certR2s1_118_lam i_certR2s1_118_colss (189151157280) (by decide) (by decide) (by decide) (by decide)⟩

theorem infvol_gap_b118 (R : Type) [O : M3Ring R] (v : Nat → R)
    (hF0 : FeasibleSysM3InfVol R 118 101 217828 0 0 0 v)
    (hSlice : FeasibleSysM3InfVol R 118 101 217828 6080 5040 8040 v ∨
              FeasibleSysM3InfVol R 118 101 217828 7168 8040 11040 v) :
    O.le (O.ofInt (-102392750569400)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk0Hi v)) ∧
    O.le (O.ofInt (-62552696102145)) (O.mul (O.ofInt QL2_INT) (evalLin R objEk02Hi v)) ∧
    ((O.le (O.ofInt (76552904948)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 4187 5040 8040 6080 438608 14036 3064 33728) v)) ∧
      O.le (O.ofInt (38851259276)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 3944 5040 8040 6080 438608 14036 3064 33728) v))) ∨
     (O.le (O.ofInt (169965854484)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 true 5359 8040 11040 7168 476236 15240 3700 27928) v)) ∧
      O.le (O.ofInt (189151157280)) (O.mul (O.ofInt QL2_INT) (evalLin R (objGapM3 false 5055 8040 11040 7168 476236 15240 3700 27928) v)))) ∧
    (76552904948 > 0 ∧ 38851259276 > 0 ∧ 169965854484 > 0 ∧ 189151157280 > 0 ∧
     5359 * 118 * 118 < 76800000 ∧ 5055 * 118 * 118 < 76800000) := by
  have he := infvol_ek0_b118 R v hF0
  refine ⟨he.1, he.2, ?_, by decide⟩
  cases hSlice with
  | inl hS0 => exact Or.inl (infvol_gap_s0_b118 R v hS0)
  | inr hS1 => exact Or.inr (infvol_gap_s1_b118 R v hS1)

end YangMills.SU3MakeenkoMigdal.M3Dual

#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.thm_01_master_dual_sos_soundness_64
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b050
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b070
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b080
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b090
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b100
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b110
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b115
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b118
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b120
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b150
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b200
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b280
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b400
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b570
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_bracket_b600
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_gap_b050
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_gap_b070
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_gap_b080
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_gap_b090
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_gap_b100
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_gap_b110
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.torus_gap_t2_b115
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_bracket_b100
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_bracket_b110
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_bracket_b115
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_bracket_b118
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_bracket_b600
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_gap_b100
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_gap_b110
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_gap_b115
#print axioms YangMills.SU3MakeenkoMigdal.M3Dual.infvol_gap_b118
