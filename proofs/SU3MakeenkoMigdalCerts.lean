-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Exact Integer Cholesky Dual-SOS Engine & 16 Middle-Canyon Certificates (`β ∈ [0.5, 6.0]`) for 4D `SU(3)` Makeenko–Migdal Bootstrap

Standalone Mathlib-compatible dual-SOS verifier (`MMDual.MMOrderedRing ℝ`, `64`-slot `BTree`,
`728` exact integer Cholesky PSD blocks, `D = 4 × 10¹¹`, `0 sorry`, `0 native_decide`,
strictly standard core axioms) powering `SU3MakeenkoMigdalMathlib.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace YangMills.SU3MakeenkoMigdal

namespace MMDual


class MMOrderedRing (R : Type) where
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

instance instMMOrderedRingInt : MMOrderedRing Int where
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
variable {R : Type} [O : MMOrderedRing R]

local notation "Z0" => MMOrderedRing.zero (R := R)
local notation "Z1" => MMOrderedRing.one (R := R)
local infixl:65 " ⊕ₘ " => MMOrderedRing.add
local infixl:65 " ⊖ₘ " => MMOrderedRing.sub
local infixl:70 " ⊗ₘ " => MMOrderedRing.mul
local prefix:75 "∼ₘ" => MMOrderedRing.neg
local infix:50 " ≼ " => MMOrderedRing.le
local notation "ι" => MMOrderedRing.ofInt (R := R)

private theorem mm_zero_add (a : R) : Z0 ⊕ₘ a = a := by
  rw [O.add_comm, O.add_zero]

private theorem mm_neg_add_cancel (a : R) : (∼ₘa) ⊕ₘ a = Z0 := by
  rw [O.add_comm, O.add_neg_cancel]

private theorem one_mul (a : R) : Z1 ⊗ₘ a = a := by
  rw [O.mul_comm, O.mul_one]

private theorem mm_right_distrib (a b c : R) : (a ⊕ₘ b) ⊗ₘ c = (a ⊗ₘ c) ⊕ₘ (b ⊗ₘ c) := by
  rw [O.mul_comm, O.left_distrib, O.mul_comm c a, O.mul_comm c b]

private theorem add_left_cancel {a b c : R} (h : c ⊕ₘ a = c ⊕ₘ b) : a = b := by
  have h1 : (∼ₘc) ⊕ₘ (c ⊕ₘ a) = (∼ₘc) ⊕ₘ (c ⊕ₘ b) := congrArg (fun x => (∼ₘc) ⊕ₘ x) h
  rw [← O.add_assoc, ← O.add_assoc, mm_neg_add_cancel, mm_zero_add, mm_zero_add] at h1
  exact h1

private theorem mm_mul_zero (a : R) : a ⊗ₘ Z0 = Z0 := by
  have h : (a ⊗ₘ Z0) ⊕ₘ (a ⊗ₘ Z0) = (a ⊗ₘ Z0) ⊕ₘ Z0 := by
    rw [← O.left_distrib, O.add_zero, O.add_zero]
  exact add_left_cancel h

private theorem mm_zero_mul (a : R) : Z0 ⊗ₘ a = Z0 := by
  rw [O.mul_comm, mm_mul_zero]

private theorem neg_unique {a b : R} (h : a ⊕ₘ b = Z0) : b = ∼ₘa := by
  have h1 : a ⊕ₘ b = a ⊕ₘ (∼ₘa) := by rw [h, O.add_neg_cancel]
  exact add_left_cancel h1

private theorem mm_neg_neg (a : R) : ∼ₘ(∼ₘa) = a := by
  symm; exact neg_unique (mm_neg_add_cancel a)

private theorem mul_neg (a b : R) : a ⊗ₘ (∼ₘb) = ∼ₘ(a ⊗ₘ b) := by
  apply neg_unique
  rw [← O.left_distrib, O.add_neg_cancel, mm_mul_zero]

private theorem mm_neg_mul (a b : R) : (∼ₘa) ⊗ₘ b = ∼ₘ(a ⊗ₘ b) := by
  rw [O.mul_comm, mul_neg, O.mul_comm]

private theorem neg_add (a b : R) : ∼ₘ(a ⊕ₘ b) = (∼ₘa) ⊕ₘ (∼ₘb) := by
  symm; apply neg_unique
  calc (a ⊕ₘ b) ⊕ₘ ((∼ₘa) ⊕ₘ (∼ₘb))
      = a ⊕ₘ (b ⊕ₘ ((∼ₘb) ⊕ₘ (∼ₘa))) := by rw [O.add_assoc, O.add_comm (∼ₘa) (∼ₘb)]
    _ = a ⊕ₘ ((b ⊕ₘ (∼ₘb)) ⊕ₘ (∼ₘa)) := by rw [O.add_assoc]
    _ = a ⊕ₘ (Z0 ⊕ₘ (∼ₘa)) := by rw [O.add_neg_cancel]
    _ = a ⊕ₘ (∼ₘa) := by rw [mm_zero_add]
    _ = Z0 := O.add_neg_cancel a

private theorem sub_add_cancel (a b : R) : (a ⊖ₘ b) ⊕ₘ b = a := by
  rw [O.sub_eq_add_neg, O.add_assoc, mm_neg_add_cancel, O.add_zero]

private theorem add_sub_cancel (a b : R) : (a ⊕ₘ b) ⊖ₘ b = a := by
  rw [O.sub_eq_add_neg, O.add_assoc, O.add_neg_cancel, O.add_zero]

private theorem mm_add_le_add_right {a b : R} (c : R) (h : a ≼ b) : (a ⊕ₘ c) ≼ (b ⊕ₘ c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact O.add_le_add_left a b c h

private theorem mm_add_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊕ₘ c) ≼ (b ⊕ₘ d) :=
  O.le_trans _ (b ⊕ₘ c) _ (mm_add_le_add_right c h1) (O.add_le_add_left c d b h2)

private theorem sub_nonneg_of_le {a b : R} (h : a ≼ b) : Z0 ≼ (b ⊖ₘ a) := by
  have h1 := mm_add_le_add_right (∼ₘa) h
  rw [O.add_neg_cancel, ← O.sub_eq_add_neg] at h1
  exact h1

private theorem le_of_sub_nonneg {a b : R} (h : Z0 ≼ (b ⊖ₘ a)) : a ≼ b := by
  have h1 := mm_add_le_add_right a h
  rw [mm_zero_add, sub_add_cancel] at h1
  exact h1

private theorem mm_neg_le_neg {a b : R} (h : a ≼ b) : (∼ₘb) ≼ (∼ₘa) := by
  apply le_of_sub_nonneg
  have h1 := sub_nonneg_of_le h
  have eq1 : (∼ₘa) ⊖ₘ (∼ₘb) = b ⊖ₘ a := by
    rw [O.sub_eq_add_neg, mm_neg_neg, O.add_comm, ← O.sub_eq_add_neg]
  rw [eq1]; exact h1

private theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : Z0 ≼ c) (hab : a ≼ b) :
    (c ⊗ₘ a) ≼ (c ⊗ₘ b) := by
  apply le_of_sub_nonneg
  have h1 : (c ⊗ₘ b) ⊖ₘ (c ⊗ₘ a) = c ⊗ₘ (b ⊖ₘ a) := by
    rw [O.sub_eq_add_neg, ← mul_neg, ← O.left_distrib, ← O.sub_eq_add_neg]
  rw [h1]
  exact O.mul_nonneg c (b ⊖ₘ a) hc (sub_nonneg_of_le hab)

private theorem ofInt_le_ofInt {m n : Int} (h : m ≤ n) : ι m ≼ ι n := by
  apply le_of_sub_nonneg
  rw [← O.ofInt_sub]
  exact O.ofInt_nonneg (n - m) (Int.sub_nonneg.mpr h)

private theorem le_add_of_nonneg_left {a b c : R} (hc : Z0 ≼ c) (hab : a ≼ b) :
    a ≼ (c ⊕ₘ b) := by
  have h := mm_add_le_add hc hab
  rw [mm_zero_add] at h
  exact h

private theorem le_add_of_nonneg_right {a b c : R} (hc : Z0 ≼ c) (hab : a ≼ b) :
    a ≼ (b ⊕ₘ c) := by
  rw [O.add_comm b c]
  exact le_add_of_nonneg_left hc hab

private theorem abs_box_lower_bound (c u : Int) (x : R)
    (hLo : (∼ₘ(ι u)) ≼ x) (hHi : x ≼ ι u) :
    ι (-(Int.ofNat c.natAbs * u)) ≼ (ι c ⊗ₘ x) := by
  cases c with
  | ofNat n =>
    have hnn : Z0 ≼ ι (Int.ofNat n) := O.ofInt_nonneg (Int.ofNat n) (Int.natCast_nonneg n)
    have hm := mul_le_mul_of_nonneg_left hnn hLo
    have eqL : ι (-(Int.ofNat (Int.ofNat n).natAbs * u)) = ι (Int.ofNat n) ⊗ₘ (∼ₘ(ι u)) := by
      have hn : (Int.ofNat n).natAbs = n := rfl
      rw [hn, O.ofInt_neg, O.ofInt_mul, mul_neg]
    rw [eqL]
    exact hm
  | negSucc n =>
    have hnn : Z0 ≼ ι (Int.ofNat (n + 1)) := O.ofInt_nonneg (Int.ofNat (n + 1)) (Int.natCast_nonneg (n + 1))
    have hm := mul_le_mul_of_nonneg_left hnn hHi
    have hneg := mm_neg_le_neg hm
    have eqL : ι (-(Int.ofNat (Int.negSucc n).natAbs * u)) = ∼ₘ(ι (Int.ofNat (n + 1)) ⊗ₘ ι u) := by
      have hn : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [hn, O.ofInt_neg, O.ofInt_mul]
    have eqR : ∼ₘ(ι (Int.ofNat (n + 1)) ⊗ₘ x) = ι (Int.negSucc n) ⊗ₘ x := by
      have hns : Int.negSucc n = -Int.ofNat (n + 1) := rfl
      rw [hns, O.ofInt_neg, mm_neg_mul]
    rw [eqL, ← eqR]
    exact hneg

end RingLemmas

/-! ### Balanced 64-Slot Binary Tree (`BTree`) Dual Residual Accumulator -/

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

def BTree.eval (R : Type) [MMOrderedRing R] : Nat → Nat → BTree → Nat → (Nat → R) → R
  | 0, _, .leaf c, base, v => MMOrderedRing.mul (MMOrderedRing.ofInt c) (v base)
  | d + 1, half, .node l r, base, v =>
      MMOrderedRing.add (BTree.eval R d (half / 2) l base v)
        (BTree.eval R d (half / 2) r (base + half) v)
  | _, _, _, _, _ => MMOrderedRing.zero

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
      simp only [BTree.subAt]
      split
      · exact ⟨BTree.isFull_subAt d (half / 2) l j delta hl, hr⟩
      · exact ⟨hl, BTree.isFull_subAt d (half / 2) r (j - half) delta hr⟩
  | 0, _, .node _ _, _, _, h => False.elim h
  | _ + 1, _, .leaf _, _, _, h => False.elim h

private theorem BTree.eval_zero (R : Type) [O : MMOrderedRing R] :
    ∀ d half base (v : Nat → R), BTree.eval R d half (BTree.zero d) base v = O.zero
  | 0, _, base, v => by
      simp only [BTree.zero, BTree.eval]
      rw [O.ofInt_zero, mm_zero_mul]
  | d + 1, half, base, v => by
      simp only [BTree.zero, BTree.eval]
      rw [BTree.eval_zero R d (half / 2) base v, BTree.eval_zero R d (half / 2) (base + half) v, O.add_zero]

private theorem pow2_div2 (d : Nat) : (2 ^ (d + 1)) / 2 = 2 ^ d := by
  have h : 2 ^ (d + 1) = 2 ^ d * 2 := rfl
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem BTree.eval_subAt (R : Type) [O : MMOrderedRing R] (v : Nat → R) :
    ∀ d t base j delta,
      BTree.isFull d t → j < 2 ^ d →
      O.add (BTree.eval R d (2 ^ (d - 1)) (BTree.subAt d (2 ^ (d - 1)) t j delta) base v)
            (O.mul (O.ofInt delta) (v (base + j))) =
      BTree.eval R d (2 ^ (d - 1)) t base v
  | 0, .leaf c, base, j, delta, _, hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      simp only [BTree.subAt, BTree.eval, Nat.add_zero]
      rw [O.ofInt_sub, O.sub_eq_add_neg, mm_right_distrib, mm_neg_mul, O.add_assoc, mm_neg_add_cancel, O.add_zero]
  | d + 1, .node l r, base, j, delta, ⟨hl, hr⟩, hj => by
      have hhalf : 2 ^ (d + 1 - 1) = 2 ^ d := rfl
      rw [hhalf]
      simp only [BTree.subAt]
      cases d with
      | zero =>
        simp only [Nat.pow_zero] at hj ⊢
        split
        · rename_i hlt
          simp only [BTree.eval]
          have ih := BTree.eval_subAt R v 0 l base j delta hl hlt
          have hdiv : (1 : Nat) / 2 = 0 := rfl
          rw [hdiv]
          have heqL : BTree.eval R 0 0 (BTree.subAt 0 0 l j delta) base v =
              BTree.eval R 0 1 (BTree.subAt 0 1 l j delta) base v := by cases l <;> rfl
          have heqL2 : BTree.eval R 0 0 l base v = BTree.eval R 0 1 l base v := by cases l <;> rfl
          have h01 : 2 ^ (0 - 1) = 1 := rfl
          rw [h01] at ih
          rw [heqL, heqL2, O.add_assoc, O.add_comm (BTree.eval R 0 0 r (base + 1) v),
              ← O.add_assoc, ih]
        · rename_i hge
          have hj1 : j = 1 := by
            cases j with
            | zero => exact False.elim (hge (by decide))
            | succ k =>
              cases k with
              | zero => rfl
              | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hj)
          subst hj1
          simp only [BTree.eval]
          have ih := BTree.eval_subAt R v 0 r (base + 1) 0 delta hr (by decide)
          have hdiv : (1 : Nat) / 2 = 0 := rfl
          rw [hdiv]
          have heqR : BTree.eval R 0 0 (BTree.subAt 0 0 r 0 delta) (base + 1) v =
              BTree.eval R 0 1 (BTree.subAt 0 1 r 0 delta) (base + 1) v := by cases r <;> rfl
          have heqR2 : BTree.eval R 0 0 r (base + 1) v = BTree.eval R 0 1 r (base + 1) v := by cases r <;> rfl
          have h01 : 2 ^ (0 - 1) = 1 := rfl
          rw [h01, Nat.add_zero] at ih
          rw [heqR, heqR2, O.add_assoc, ih]
      | succ d' =>
        have hdiv : 2 ^ (d' + 1) / 2 = 2 ^ d' := pow2_div2 d'
        split
        · rename_i hlt
          simp only [BTree.eval]
          rw [hdiv]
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
        · rename_i hge
          simp only [BTree.eval]
          rw [hdiv]
          have hle : 2 ^ (d' + 1) ≤ j := Nat.le_of_not_lt hge
          have hlt2 : j - 2 ^ (d' + 1) < 2 ^ (d' + 1) := by
            have hp : 2 ^ (d' + 1 + 1) = 2 ^ (d' + 1) + 2 ^ (d' + 1) := by
              rw [Nat.pow_succ, Nat.mul_two]
            rw [hp] at hj
            exact Nat.sub_lt_left_of_lt_add hle hj
          have ih := BTree.eval_subAt R v (d' + 1) r (base + 2 ^ (d' + 1)) (j - 2 ^ (d' + 1)) delta hr hlt2
          simp only [Nat.add_sub_cancel] at ih
          have heq : base + 2 ^ (d' + 1) + (j - 2 ^ (d' + 1)) = base + j := by
            rw [Nat.add_assoc, Nat.add_sub_of_le hle]
          rw [heq] at ih
          rw [O.add_assoc, ih]
  | 0, .node _ _, _, _, _, h, _ => False.elim h
  | _ + 1, .leaf _, _, _, _, h, _ => False.elim h

private theorem BTree.boundAcc_le_eval (R : Type) [O : MMOrderedRing R] (v : Nat → R) (u : Nat → Int)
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
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [h0, O.mul_one]
        exact O.le_refl _
      | succ k =>
        have hne : ((k + 1) == 0) = false := rfl
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : k + 1 < 64 := hle
        have ⟨hLo, hHi⟩ := hBox (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hlt
        exact abs_box_lower_bound c (u (k + 1)) (v (k + 1)) hLo hHi
  | d + 1, .node l r, base, ⟨hl, hr⟩, hle => by
      have hhalf : 2 ^ (d + 1 - 1) = 2 ^ d := rfl
      rw [hhalf]
      simp only [BTree.boundAcc, BTree.eval]
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      have hleL : base + 2 ^ d ≤ 64 := Nat.le_trans (Nat.add_le_add_left (by rw [hp]; exact Nat.le_add_right _ _) base) hle
      have hleR : (base + 2 ^ d) + 2 ^ d ≤ 64 := by rw [Nat.add_assoc, ← hp]; exact hle
      cases d with
      | zero =>
        simp only [Nat.pow_zero]
        have hdiv : (1 : Nat) / 2 = 0 := rfl
        rw [hdiv, O.ofInt_add]
        have hbL : BTree.boundAcc 0 0 l base u = BTree.boundAcc 0 1 l base u := by cases l <;> rfl
        have heL : BTree.eval R 0 0 l base v = BTree.eval R 0 1 l base v := by cases l <;> rfl
        have hbR : BTree.boundAcc 0 0 r (base + 1) u = BTree.boundAcc 0 1 r (base + 1) u := by cases r <;> rfl
        have heR : BTree.eval R 0 0 r (base + 1) v = BTree.eval R 0 1 r (base + 1) v := by cases r <;> rfl
        rw [hbL, heL, hbR, heR]
        exact mm_add_le_add
          (BTree.boundAcc_le_eval R v u h0 hBox 0 l base hl hleL)
          (BTree.boundAcc_le_eval R v u h0 hBox 0 r (base + 1) hr hleR)
      | succ d' =>
        have hdiv : 2 ^ (d' + 1) / 2 = 2 ^ d' := pow2_div2 d'
        rw [hdiv, O.ofInt_add]
        have ihL := BTree.boundAcc_le_eval R v u h0 hBox (d' + 1) l base hl hleL
        have ihR := BTree.boundAcc_le_eval R v u h0 hBox (d' + 1) r (base + 2 ^ (d' + 1)) hr hleR
        simp only [Nat.add_sub_cancel] at ihL ihR
        exact mm_add_le_add ihL ihR
  | 0, .node _ _, _, h, _ => False.elim h
  | _ + 1, .leaf _, _, h, _ => False.elim h

/-! ### Exact Dual-SOS Certificate Definitions & Universal Master Soundness Theorem -/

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

def evalLin (R : Type) [O : MMOrderedRing R] : LinTerms → (Nat → R) → R
  | [], _ => O.zero
  | (j, a) :: rest, v => O.add (O.mul (O.ofInt a) (v j)) (evalLin R rest v)

def evalQuad (R : Type) [O : MMOrderedRing R] (blk : BlkTerms) (col : List Int) (v : Nat → R) : R :=
  match blk with
  | [] => O.zero
  | (r, c, j, f) :: rest =>
      O.add (O.mul (O.ofInt (getI col r * getI col c * f)) (v j)) (evalQuad R rest col v)

def evalQuadCols (R : Type) [O : MMOrderedRing R] (blk : BlkTerms) : List (List Int) → (Nat → R) → R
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

def QL2_INT : Int := 10000000000
def DEN_INT : Int := 400000000000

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
  | t, s, (j, a) :: rest, ht =>
      isFull_subLin _ s rest (BTree.isFull_subAt 6 32 t j (s * a) ht)

private theorem isFull_subEqs : ∀ t eqs lams, BTree.isFull 6 t → BTree.isFull 6 (subEqs t eqs lams)
  | _, [], _, ht => ht
  | _, _ :: _, [], ht => ht
  | t, eq :: eqs, lam :: lams, ht =>
      isFull_subEqs _ eqs lams (isFull_subLin t lam eq ht)

private theorem isFull_subBlk : ∀ t cols blk, BTree.isFull 6 t → BTree.isFull 6 (subBlk t cols blk)
  | _, _, [], ht => ht
  | t, cols, (r, c, j, f) :: rest, ht => by
      simp only [subBlk]
      split
      · exact isFull_subBlk t cols rest ht
      · exact isFull_subBlk _ cols rest (BTree.isFull_subAt 6 32 t j _ ht)

private theorem isFull_subBlks : ∀ t blks colss, BTree.isFull 6 t → BTree.isFull 6 (subBlks t blks colss)
  | _, [], _, ht => ht
  | _, _ :: _, [], ht => ht
  | t, blk :: blks, cols :: colss, ht =>
      isFull_subBlks _ blks colss (isFull_subBlk t cols blk ht)

private theorem eval_subLin (R : Type) [O : MMOrderedRing R] (v : Nat → R) :
    ∀ t (s : Int) (terms : LinTerms),
      BTree.isFull 6 t → (∀ p ∈ terms, p.1 < 64) →
      O.add (BTree.eval R 6 32 (subLin t s terms) 0 v)
            (O.mul (O.ofInt s) (evalLin R terms v)) =
      BTree.eval R 6 32 t 0 v
  | t, s, [], _, _ => by
      simp only [subLin, evalLin]
      rw [mm_mul_zero, O.add_zero]
  | t, s, (j, a) :: rest, ht, hidx => by
      have hj : j < 64 := hidx (j, a) (List.Mem.head rest)
      have hrest : ∀ p ∈ rest, p.1 < 64 := fun p hp => hidx p (List.Mem.tail _ hp)
      have ht' := BTree.isFull_subAt 6 32 t j (s * a) ht
      have ih := eval_subLin R v (BTree.subAt 6 32 t j (s * a)) s rest ht' hrest
      have h1 := BTree.eval_subAt R v 6 t 0 j (s * a) ht hj
      simp only [Nat.zero_add] at h1
      simp only [subLin, evalLin]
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

private theorem eval_subEqs (R : Type) [O : MMOrderedRing R] (v : Nat → R) :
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
      rw [heq0, mm_mul_zero, O.add_zero] at h1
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
          dotCols_foldl_shift r c cols (0 + getI col r * getI col c)]
      rw [Int.zero_add, Int.add_assoc]

private theorem dotCols_cons (col : List Int) (cols : List (List Int)) (r c : Nat) :
    dotCols (col :: cols) r c = getI col r * getI col c + dotCols cols r c := by
  simp only [dotCols, List.foldl]
  rw [Int.zero_add, dotCols_foldl_shift r c cols]

private theorem evalBlkDot_eq_evalQuadCols (R : Type) [O : MMOrderedRing R] (v : Nat → R)
    (blk : BlkTerms) :
    ∀ cols t,
      BTree.isFull 6 t → (∀ p ∈ blk, p.2.2.1 < 64) →
      O.add (BTree.eval R 6 32 (subBlk t cols blk) 0 v) (evalQuadCols R blk cols v) =
      BTree.eval R 6 32 t 0 v := by
  -- Prove by induction on blk, using a helper relating dotCols to evalQuadCols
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
      | nil =>
        simp only [evalQuadCols, dotCols, List.foldl, Int.zero_mul, O.ofInt_zero, mm_zero_mul, O.add_zero]
      | cons col cs' ihc =>
        simp only [evalQuadCols, evalQuad]
        rw [ihc, dotCols_cons, Int.add_mul, O.ofInt_add, mm_right_distrib]
        rw [O.add_assoc, ← O.add_assoc (evalQuad R rest col v),
            O.add_comm (evalQuad R rest col v), O.add_assoc (O.mul (O.ofInt (dotCols cs' r c * f)) (v j)),
            ← O.add_assoc]
    rw [hSplit cols]
    simp only [subBlk]
    split
    · rename_i hz
      have hz0 : dotCols cols r c = 0 := beq_iff_eq.mp hz
      rw [hz0, Int.zero_mul, O.ofInt_zero, mm_zero_mul, mm_zero_add]
      exact ih cols t ht hrest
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

private theorem evalQuadCols_nonneg (R : Type) [O : MMOrderedRing R] (v : Nat → R)
    (blk : BlkTerms) (hPSD : ∀ col : List Int, O.le O.zero (evalQuad R blk col v)) :
    ∀ cols, O.le O.zero (evalQuadCols R blk cols v)
  | [] => O.le_refl O.zero
  | col :: cols => by
      simp only [evalQuadCols]
      have h1 := hPSD col
      have h2 := evalQuadCols_nonneg R v blk hPSD cols
      have h3 := mm_add_le_add h1 h2
      rw [O.add_zero] at h3
      exact h3

private theorem eval_subBlks_le (R : Type) [O : MMOrderedRing R] (v : Nat → R) :
    ∀ t blks colss,
      BTree.isFull 6 t →
      (∀ blk ∈ blks, ∀ p ∈ blk, p.2.2.1 < 64) →
      (∀ blk ∈ blks, ∀ col : List Int, O.le O.zero (evalQuad R blk col v)) →
      O.le (BTree.eval R 6 32 (subBlks t blks colss) 0 v) (BTree.eval R 6 32 t 0 v)
  | t, [], _, _, _, _ => O.le_refl _
  | t, _ :: _, [], _, _, _ => O.le_refl _
  | t, blk :: blks, cols :: colss, ht, hidx, hPSD => by
      have h1 := evalBlkDot_eq_evalQuadCols R v blk cols t ht (hidx blk (List.Mem.head blks))
      have hnn := evalQuadCols_nonneg R v blk (hPSD blk (List.Mem.head blks)) cols
      have hle1 : O.le (BTree.eval R 6 32 (subBlk t cols blk) 0 v) (BTree.eval R 6 32 t 0 v) := by
        rw [← h1]
        exact le_add_of_nonneg_right hnn (O.le_refl _)
      have ih := eval_subBlks_le R v (subBlk t cols blk) blks colss
        (isFull_subBlk t cols blk ht)
        (fun b hb => hidx b (List.Mem.tail _ hb))
        (fun b hb => hPSD b (List.Mem.tail _ hb))
      exact O.le_trans _ _ _ ih hle1

/-- **Theorem 01 (Universal Master Dual-SOS Soundness Theorem):**
    Over ANY ordered commutative ring `R` (in particular `ℝ` or `ℚ`) and ANY feasible
    expectation functional `v : Nat → R` satisfying `v 0 = 1`, box bounds `|v j| ≤ u j`,
    exact linear Schwinger–Dyson equations `eqs`, and PSD quadratic-form blocks `blks`,
    if the pure-integer Cholesky dual certificate passes `checkDualCert`, then unconditionally
    `boundNum ≤ QL2_INT * evalLin R obj v`. Zero floating-point trust! -/
theorem thm_01_master_dual_sos_soundness
    (R : Type) [O : MMOrderedRing R]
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
    rw [BTree.eval_zero, O.ofInt_neg, mm_neg_mul] at h
    have h2 : O.add (O.add (BTree.eval R 6 32 t0 0 v) (O.neg (O.mul (O.ofInt QL2_INT) (evalLin R obj v))))
                    (O.mul (O.ofInt QL2_INT) (evalLin R obj v)) =
              O.add O.zero (O.mul (O.ofInt QL2_INT) (evalLin R obj v)) :=
      congrArg (fun x => O.add x (O.mul (O.ofInt QL2_INT) (evalLin R obj v))) h
    rw [O.add_assoc, mm_neg_add_cancel, O.add_zero, mm_zero_add] at h2
    exact h2
  have hStep1 : O.le (BTree.eval R 6 32 t1 0 v) (BTree.eval R 6 32 t0 0 v) :=
    eval_subBlks_le R v t0 blks colss ht0Full hBlkIdx hPSD
  have hStep2 : BTree.eval R 6 32 t2 0 v = BTree.eval R 6 32 t1 0 v :=
    eval_subEqs R v t1 eqs lam ht1Full hEqIdx hEqs
  have hStep3 : O.le (O.ofInt (BTree.boundAcc 6 32 t2 0 u)) (BTree.eval R 6 32 t2 0 v) :=
    BTree.boundAcc_le_eval R v u h0 hBox 6 t2 0 ht2Full (by decide)
  have hStep4 : O.le (O.ofInt boundNum) (O.ofInt (BTree.boundAcc 6 32 t2 0 u)) :=
    ofInt_le_ofInt (R := R) hBnd
  rw [← hStep0]
  exact O.le_trans _ _ _ hStep4 (O.le_trans _ _ _ hStep3 (by rw [hStep2]; exact hStep1))


-- Gaussian integers Z[i] for exact verification of the 8 Gell-Mann generators T^a = λ^a / 2.
-- We scale T^a by 2√3: for a=1..7, (2√3 T^a) = √3 * M^a (M^a ∈ Z[i]^{3×3}), so products carry factor 3;

def momIdx (a b2 : Nat) : Nat :=
  match b2, a with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 4 | 0, 4 => 6 | 0, 5 => 9 | 0, _ => 12
  | 2, 0 => 3 | 2, 1 => 5 | 2, 2 => 7 | 2, 3 => 10 | 2, _ => 13
  | 4, 0 => 8 | 4, 1 => 11 | 4, _ => 14
  | _, _ => 15

def k2Term (r c a b2 : Nat) (s : Int) : BlkTerms :=
  symTerm r c (momIdx a b2) (s * 20) ++
  symTerm r c (momIdx (a + 1) b2) (s * 40) ++
  symTerm r c (momIdx (a + 2) b2) (s * (-60)) ++
  symTerm r c (momIdx a (b2 + 2)) (s * 20)

def ekyTerm (r c a b2 : Nat) (s : Int) : BlkTerms :=
  symTerm r c (momIdx a (b2 + 2)) (s * 40) ++
  symTerm r c (momIdx (a + 1) (b2 + 2)) (s * 80)

def e2y2Term (r c a b2 : Nat) (s : Int) : BlkTerms :=
  symTerm r c (momIdx a (b2 + 2)) (s * 20) ++
  symTerm r c (momIdx (a + 1) (b2 + 2)) (s * (-40)) ++
  symTerm r c (momIdx (a + 2) (b2 + 2)) (s * 20) ++
  symTerm r c (momIdx a (b2 + 4)) (s * (-60))

def d4Term (r c a b2 : Nat) : BlkTerms :=
  symTerm r c (momIdx a b2) 40 ++
  symTerm r c (momIdx (a + 2) b2) (-240) ++
  symTerm r c (momIdx a (b2 + 2)) (-240) ++
  symTerm r c (momIdx (a + 3) b2) 320 ++
  symTerm r c (momIdx (a + 1) (b2 + 2)) (-960) ++
  symTerm r c (momIdx (a + 4) b2) (-120) ++
  symTerm r c (momIdx (a + 2) (b2 + 2)) (-240) ++
  symTerm r c (momIdx a (b2 + 4)) (-120)

def rExtVar (r c : Nat) : Nat :=
  let rr := if r ≤ c then r else c
  let cc := if r ≤ c then c else r
  16 + (rr * (11 - rr)) / 2 + cc

def lowerPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => (List.range (i + 1)).map (fun j => (i, j)))

def evenMons : List (Nat × Nat) := [(0,0), (1,0), (2,0), (0,2), (3,0), (1,2)]
def oddMons  : List (Nat × Nat) := [(0,1), (1,1), (2,1), (0,3)]

def getMon (ms : List (Nat × Nat)) (i : Nat) : Nat × Nat :=
  match ms.drop i with
  | p :: _ => p
  | [] => (0, 0)

def locBlock (ms : List (Nat × Nat)) (n : Nat) (kind : Nat) : BlkTerms :=
  (lowerPairs n).flatMap fun (i, j) =>
    let (a1, b1) := getMon ms i
    let (a2, b2) := getMon ms j
    let aa := a1 + a2
    let bb := b1 + b2
    match kind with
    | 0 => symTerm i j (momIdx aa bb) 40
    | 1 => symTerm i j (momIdx aa bb) 40 ++ symTerm i j (momIdx (aa + 1) bb) (-40)
    | 2 => symTerm i j (momIdx aa bb) 20 ++ symTerm i j (momIdx (aa + 1) bb) 40
    | 3 => symTerm i j (momIdx aa bb) 40 ++ symTerm i j (momIdx (aa + 1) bb) (-80) ++
           symTerm i j (momIdx (aa + 2) bb) 40 ++ symTerm i j (momIdx aa (bb + 2)) (-120)
    | _ => symTerm i j (momIdx aa bb) 40 ++ symTerm i j (momIdx (aa + 2) bb) (-40) ++
           symTerm i j (momIdx aa (bb + 2)) (-40)

def m0_6x6 (s : Int) : BlkTerms :=
  k2Term 0 0 0 0 s ++ k2Term 0 1 1 0 s ++ k2Term 0 3 2 0 s ++ k2Term 0 4 0 2 s ++
  k2Term 1 1 2 0 s ++ k2Term 1 3 3 0 s ++ k2Term 1 4 1 2 s ++
  k2Term 3 3 4 0 s ++ k2Term 3 4 2 2 s ++ k2Term 4 4 0 4 s ++
  ekyTerm 0 2 0 0 s ++ ekyTerm 0 5 1 0 s ++ ekyTerm 1 2 1 0 s ++ ekyTerm 1 5 2 0 s ++
  ekyTerm 2 3 2 0 s ++ ekyTerm 3 5 3 0 s ++ ekyTerm 2 4 0 2 s ++ ekyTerm 4 5 1 2 s ++
  e2y2Term 2 2 0 0 s ++ e2y2Term 2 5 1 0 s ++ e2y2Term 5 5 2 0 s

def sysABlks : List BlkTerms := [
  locBlock evenMons 6 0,
  locBlock evenMons 4 1,
  locBlock evenMons 4 2,
  locBlock evenMons 4 3,
  locBlock evenMons 4 4,
  locBlock oddMons 4 0,
  locBlock oddMons 2 1,
  locBlock oddMons 2 2,
  locBlock oddMons 2 3,
  locBlock oddMons 2 4,
  d4Term 0 0 0 0 ++ d4Term 0 1 1 0 ++ d4Term 1 1 2 0,
  d4Term 0 0 0 2,
  (lowerPairs 6).flatMap (fun (i, j) => symTerm i j (rExtVar i j) 40),
  m0_6x6 5 ++ (lowerPairs 6).flatMap (fun (i, j) => symTerm i j (rExtVar i j) (-40))
]

def sysAEqs (bTen : Int) : List LinTerms := [
  [(0, -2*bTen), (1, 320 - 4*bTen), (2, 6*bTen), (3, -2*bTen), (rExtVar 0 0, -4*bTen)],
  [(0, -20), (1, -40 - 2*bTen), (2, 380 - 4*bTen), (3, -20), (4, 6*bTen), (5, -2*bTen), (rExtVar 0 1, -4*bTen)],
  [(0, 20), (1, -40), (2, 20), (3, -380 - 4*bTen), (5, -8*bTen), (rExtVar 0 2, -4*bTen)],
  [(1, -40), (2, -80 - 2*bTen), (4, 440 - 4*bTen), (5, -40), (6, 6*bTen), (7, -2*bTen), (rExtVar 0 3, -4*bTen)],
  [(3, 80 - 2*bTen), (5, 480 - 4*bTen), (7, 6*bTen), (8, -2*bTen), (rExtVar 0 4, -4*bTen)],
  [(1, 20), (2, -40), (3, -40), (4, 20), (5, -460 - 4*bTen), (7, -8*bTen), (rExtVar 0 5, -4*bTen)]
]

def sysABox (j : Nat) : Int := if j < 16 then 1 else 5

def addM0ToBlk (roff coff off : Nat) (s4 : Int) : BlkTerms :=
  symTerm (roff+0) (coff+0) 0 (5*s4) ++
  symTerm (roff+0) (coff+0) (off+0) (10*s4) ++
  symTerm (roff+0) (coff+0) (off+1) (-15*s4) ++
  symTerm (roff+0) (coff+0) (off+2) (5*s4) ++
  symTerm (roff+0) (coff+1) (off+0) (5*s4) ++
  symTerm (roff+0) (coff+1) (off+1) (10*s4) ++
  symTerm (roff+0) (coff+1) (off+3) (-15*s4) ++
  symTerm (roff+0) (coff+1) (off+4) (5*s4) ++
  symTerm (roff+0) (coff+2) (off+2) (10*s4) ++
  symTerm (roff+0) (coff+2) (off+4) (20*s4) ++
  symTerm (roff+1) (coff+1) (off+1) (5*s4) ++
  symTerm (roff+1) (coff+1) (off+3) (10*s4) ++
  symTerm (roff+1) (coff+1) (off+5) (-15*s4) ++
  symTerm (roff+1) (coff+1) (off+6) (5*s4) ++
  symTerm (roff+1) (coff+2) (off+4) (10*s4) ++
  symTerm (roff+1) (coff+2) (off+6) (20*s4) ++
  symTerm (roff+2) (coff+2) (off+2) (5*s4) ++
  symTerm (roff+2) (coff+2) (off+4) (-10*s4) ++
  symTerm (roff+2) (coff+2) (off+6) (5*s4) ++
  symTerm (roff+2) (coff+2) (off+7) (-15*s4)

def addSym3Sub (roff coff base : Nat) (s40 : Int) : BlkTerms :=
  symTerm (roff+0) (coff+0) (base+0) s40 ++
  symTerm (roff+0) (coff+1) (base+1) s40 ++
  symTerm (roff+0) (coff+2) (base+2) s40 ++
  symTerm (roff+1) (coff+1) (base+3) s40 ++
  symTerm (roff+1) (coff+2) (base+4) s40 ++
  symTerm (roff+2) (coff+2) (base+5) s40 ++
  (if roff != coff then
    symTerm (roff+1) (coff+0) (base+1) s40 ++
    symTerm (roff+2) (coff+0) (base+2) s40 ++
    symTerm (roff+2) (coff+1) (base+4) s40
   else [])

def deltoidDeg4 (off : Nat) : List BlkTerms := [
  symTerm 0 0 0 40 ++ symTerm 0 1 (off+0) 40 ++ symTerm 0 2 (off+1) 40 ++ symTerm 0 3 (off+2) 40 ++
  symTerm 1 1 (off+1) 40 ++ symTerm 1 2 (off+3) 40 ++ symTerm 1 3 (off+4) 40 ++
  symTerm 2 2 (off+5) 40 ++ symTerm 2 3 (off+6) 40 ++ symTerm 3 3 (off+7) 40,
  symTerm 0 0 (off+2) 40 ++ symTerm 0 1 (off+4) 40 ++ symTerm 1 1 (off+6) 40,
  symTerm 0 0 0 40 ++ symTerm 0 0 (off+0) (-40) ++ symTerm 0 1 (off+0) 40 ++ symTerm 0 1 (off+1) (-40) ++
  symTerm 1 1 (off+1) 40 ++ symTerm 1 1 (off+3) (-40),
  symTerm 0 0 0 20 ++ symTerm 0 0 (off+0) 40 ++ symTerm 0 1 (off+0) 20 ++ symTerm 0 1 (off+1) 40 ++
  symTerm 1 1 (off+1) 20 ++ symTerm 1 1 (off+3) 40,
  symTerm 0 0 0 40 ++ symTerm 0 0 (off+0) (-80) ++ symTerm 0 0 (off+1) 40 ++ symTerm 0 0 (off+2) (-120) ++
  symTerm 0 1 (off+0) 40 ++ symTerm 0 1 (off+1) (-80) ++ symTerm 0 1 (off+3) 40 ++ symTerm 0 1 (off+4) (-120) ++
  symTerm 1 1 (off+1) 40 ++ symTerm 1 1 (off+3) (-80) ++ symTerm 1 1 (off+5) 40 ++ symTerm 1 1 (off+6) (-120),
  symTerm 0 0 0 40 ++ symTerm 0 0 (off+1) (-40) ++ symTerm 0 0 (off+2) (-40) ++
  symTerm 0 1 (off+0) 40 ++ symTerm 0 1 (off+3) (-40) ++ symTerm 0 1 (off+4) (-40) ++
  symTerm 1 1 (off+1) 40 ++ symTerm 1 1 (off+5) (-40) ++ symTerm 1 1 (off+6) (-40),
  [(0,0,off+2,40), (0,0,off+4,-40)],
  [(0,0,off+2,20), (0,0,off+4,40)],
  [(0,0,off+2,40), (0,0,off+4,-80), (0,0,off+6,40), (0,0,off+7,-120)],
  [(0,0,off+2,40), (0,0,off+6,-40), (0,0,off+7,-40)],
  [(0,0,0,40), (0,0,off+1,-240), (0,0,off+2,-240), (0,0,off+3,320), (0,0,off+4,-960),
   (0,0,off+5,-120), (0,0,off+6,-240), (0,0,off+7,-120)]
]

def loopDeg4EOM (off : Nat) (bTen : Int) : List BlkTerms :=
  deltoidDeg4 off ++ [
    symTerm 0 0 1 (192*bTen) ++
    symTerm 0 1 (off+0) 320 ++
    symTerm 0 2 0 (-20) ++ symTerm 0 2 (off+0) (-40) ++ symTerm 0 2 (off+1) 380 ++ symTerm 0 2 (off+2) (-20) ++
    symTerm 0 3 0 20 ++ symTerm 0 3 (off+0) (-40) ++ symTerm 0 3 (off+1) 20 ++ symTerm 0 3 (off+2) (-380) ++
    addM0ToBlk 1 1 off 4
  ]

def loopDeg2EOM (cOff : Nat) (bTen : Int) : List BlkTerms := [
  symTerm 0 0 0 40 ++ symTerm 0 1 (cOff+0) 40 ++ symTerm 1 1 (cOff+1) 40,
  [(0,0,cOff+2,40)],
  [(0,0,0,20), (0,0,cOff+0,20), (0,0,cOff+1,-40)],
  [(0,0,0,40), (0,0,cOff+0,-80), (0,0,cOff+1,40), (0,0,cOff+2,-120)],
  [(0,0,0,40), (0,0,cOff+1,-40), (0,0,cOff+2,-40)],
  symTerm 0 0 1 (192*bTen) ++ symTerm 0 1 (cOff+0) 320 ++
  symTerm 1 1 0 20 ++ symTerm 1 1 (cOff+0) 40 ++ symTerm 1 1 (cOff+1) (-60) ++ symTerm 1 1 (cOff+2) 20
]

def fig8EOM (fOff cVar vVar : Nat) (bTen : Int) : List BlkTerms := [
  symTerm 0 0 0 40 ++ symTerm 0 1 (fOff+0) 40 ++ symTerm 1 1 (fOff+1) 40,
  [(0,0,fOff+2,40)],
  [(0,0,0,20), (0,0,fOff+0,20), (0,0,fOff+1,-40)],
  [(0,0,0,40), (0,0,fOff+0,-80), (0,0,fOff+1,40), (0,0,fOff+2,-120)],
  symTerm 0 0 1 (192*bTen) ++ symTerm 0 1 (fOff+0) 280 ++ symTerm 0 1 cVar 360 ++ symTerm 0 1 vVar (-360) ++
  symTerm 1 1 0 20 ++ symTerm 1 1 (fOff+0) 40 ++ symTerm 1 1 (fOff+1) (-60) ++ symTerm 1 1 (fOff+2) 20
]

def sysB4ChBlks : List BlkTerms := [
  [(0,0,21,40)],
  [(0,0,22,40), (0,0,21,-40)],
  [(0,0,0,20), (0,0,1,-40), (0,0,2,20), (0,0,3,-60), (0,0,21,-40)],
  [(0,0,0,20), (0,0,1,-40), (0,0,2,20), (0,0,3,-60), (0,0,21,40), (0,0,22,-80)],
  symTerm 0 0 0 5 ++ symTerm 0 0 1 (-10) ++ symTerm 0 0 2 5 ++ symTerm 0 0 3 (-15) ++
  symTerm 0 0 21 10 ++ symTerm 0 0 22 20 ++ symTerm 0 1 22 40 ++ symTerm 1 1 21 40,
  symTerm 0 0 0 40 ++ symTerm 0 1 1 40 ++ symTerm 0 2 1 40 ++
  symTerm 1 1 2 10 ++ symTerm 1 1 23 10 ++ symTerm 1 1 24 20 ++ symTerm 1 2 24 40 ++ symTerm 2 2 23 40,
  [(0,0,24,40), (0,0,23,-40)],
  [(0,0,2,40), (0,0,23,-40)],
  [(0,0,2,40), (0,0,23,40), (0,0,24,-80)]
]

def sysBTimeLoopsBlks : List BlkTerms := [
  symTerm 0 0 3 10 ++ symTerm 0 0 25 10 ++ symTerm 0 0 26 20 ++ symTerm 0 1 26 40 ++ symTerm 1 1 25 40,
  [(0,0,26,40), (0,0,25,-40)],
  [(0,0,3,40), (0,0,25,-40)],
  [(0,0,3,40), (0,0,25,40), (0,0,26,-80)],
  [(0,0,1,40), (0,0,27,-40)],
  symTerm 0 0 0 40 ++ symTerm 0 1 1 40 ++ symTerm 0 2 1 40 ++
  symTerm 1 1 0 10 ++ symTerm 1 1 27 10 ++ symTerm 1 1 35 20 ++ symTerm 1 2 35 40 ++ symTerm 2 2 27 40,
  symTerm 0 0 1 40 ++ symTerm 0 1 35 40 ++ symTerm 1 1 38 40,
  symTerm 0 0 0 40 ++ symTerm 0 0 1 (-40) ++ symTerm 0 1 1 40 ++ symTerm 0 1 35 (-40) ++
  symTerm 1 1 0 40 ++ symTerm 1 1 38 (-40),
  [(0,0,0,40), (0,0,1,40), (0,0,35,-40), (0,0,47,-40)],
  [(0,0,0,40), (0,0,1,-40), (0,0,35,-40), (0,0,47,40)],
  [(0,0,0,40), (0,0,1,-40), (0,0,35,40), (0,0,47,-40)]
]

def sysBTimeBlks (bTen : Int) : List BlkTerms := [
  symTerm 0 0 0 40 ++ symTerm 0 1 27 40 ++ symTerm 1 1 48 40,
  [(0,0,27,40), (0,0,48,-40)],
  symTerm 0 0 0 40 ++ symTerm 0 1 1 40 ++ symTerm 0 2 1 40 ++
  symTerm 1 1 2 40 ++ symTerm 1 2 49 40 ++ symTerm 2 2 50 40,
  symTerm 0 0 0 40 ++ symTerm 0 1 1 40 ++ symTerm 1 1 49 40,
  symTerm 0 0 0 40 ++ symTerm 0 1 1 40 ++ symTerm 0 2 1 40 ++
  symTerm 1 1 2 40 ++ symTerm 1 2 49 40 ++ symTerm 2 2 2 40,
  symTerm 0 0 1 (192*bTen) ++ symTerm 0 1 1 320 ++ symTerm 0 2 49 320 ++
  symTerm 1 1 0 20 ++ symTerm 1 1 1 40 ++ symTerm 1 1 2 (-60) ++ symTerm 1 1 3 20 ++
  symTerm 1 2 51 40 ++ symTerm 2 2 52 40,
  symTerm 0 0 0 10 ++ symTerm 0 0 1 (-40) ++ symTerm 0 0 2 60 ++ symTerm 0 0 3 (-20) ++
  symTerm 0 1 1 30 ++ symTerm 0 1 51 (-40) ++ symTerm 1 1 2 30 ++ symTerm 1 1 52 (-40)
]

def sysBBlks (bTen : Int) : List BlkTerms :=
  deltoidDeg4 1 ++
  [ addSym3Sub 0 0 9 40,
    addSym3Sub 0 0 15 40 ++ addSym3Sub 0 0 9 (-40),
    addM0ToBlk 0 0 1 4 ++ addSym3Sub 0 0 9 (-40),
    addM0ToBlk 0 0 1 4 ++ addSym3Sub 0 0 9 40 ++ addSym3Sub 0 0 15 (-80),
    addM0ToBlk 0 0 1 1 ++ addSym3Sub 0 0 9 10 ++ addSym3Sub 0 0 15 20 ++
    addSym3Sub 0 3 15 40 ++ addSym3Sub 3 3 9 40 ] ++
  sysB4ChBlks ++
  sysBTimeLoopsBlks ++
  loopDeg4EOM 27 bTen ++
  loopDeg2EOM 35 bTen ++
  loopDeg2EOM 38 bTen ++
  fig8EOM 41 23 25 bTen ++
  fig8EOM 44 24 26 bTen ++
  sysBTimeBlks bTen

def sysBEqs (bTen : Int) : List LinTerms := [
  [(0, -2*bTen), (1, 320 - 4*bTen), (2, 6*bTen), (3, -2*bTen), (9, -4*bTen), (15, -16*bTen)],
  [(0, -20), (1, -40 - 2*bTen), (2, 380 - 4*bTen), (3, -20), (4, 6*bTen), (5, -2*bTen), (10, -4*bTen), (16, -16*bTen)],
  [(0, 20), (1, -40), (2, 20), (3, -380 - 4*bTen), (5, -8*bTen), (11, -4*bTen), (17, -16*bTen)],
  [(27, 40), (9, -40), (21, -40), (23, -40), (25, -40)],
  [(35, 40), (15, -40), (22, -40), (24, -40), (26, -40)],
  [(41, 40), (21, -40), (9, 40), (23, -40), (25, 40)],
  [(44, 40), (22, -40), (15, 40), (24, -40), (26, 40)]
]

def sysBBox (_ : Nat) : Int := 1

/-- An infinite-volume (L = ∞) 4D SU(3) expectation functional satisfying System A at coupling `bTen / 10`. -/
structure FeasibleSysA (R : Type) [O : MMOrderedRing R] (bTen : Int) where
  v : Nat → R
  h0 : v 0 = O.one
  hBox : ∀ j, 1 ≤ j → j < 64 →
    O.le (O.neg (O.ofInt (sysABox j))) (v j) ∧ O.le (v j) (O.ofInt (sysABox j))
  hEqs : ∀ eq ∈ sysAEqs bTen, evalLin R eq v = O.zero
  hPSD : ∀ blk ∈ sysABlks, ∀ col : List Int, O.le O.zero (evalQuad R blk col v)

/-- An infinite-volume (L = ∞) 4D SU(3) expectation functional satisfying System B at coupling `bTen / 10`. -/
structure FeasibleSysB (R : Type) [O : MMOrderedRing R] (bTen : Int) where
  v : Nat → R
  h0 : v 0 = O.one
  hBox : ∀ j, 1 ≤ j → j < 64 →
    O.le (O.neg (O.ofInt (sysBBox j))) (v j) ∧ O.le (v j) (O.ofInt (sysBBox j))
  hEqs : ∀ eq ∈ sysBEqs bTen, evalLin R eq v = O.zero
  hPSD : ∀ blk ∈ sysBBlks bTen, ∀ col : List Int, O.le O.zero (evalQuad R blk col v)

structure DualCertData where
  bTen : Int
  boundNum : Int
  lam : List Int
  blks : List (List (List Int))

private def allIdxLt64Lin (l : LinTerms) : Bool := l.all (fun p => p.1 < 64)
private def allIdxLt64Eqs (eqs : List LinTerms) : Bool := eqs.all allIdxLt64Lin
private def allIdxLt64Blks (blks : List BlkTerms) : Bool :=
  blks.all (fun blk => blk.all (fun t => t.2.2.1 < 64))

private theorem of_allIdxLt64Lin {l : LinTerms} (h : allIdxLt64Lin l = true) :
    ∀ p ∈ l, p.1 < 64 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  exact decide_eq_true_eq.mp h1

private theorem of_allIdxLt64Eqs {eqs : List LinTerms} (h : allIdxLt64Eqs eqs = true) :
    ∀ eq ∈ eqs, ∀ p ∈ eq, p.1 < 64 := by
  intro eq heq
  exact of_allIdxLt64Lin (List.all_eq_true.mp h eq heq)

private theorem of_allIdxLt64Blks {blks : List BlkTerms} (h : allIdxLt64Blks blks = true) :
    ∀ blk ∈ blks, ∀ t ∈ blk, t.2.2.1 < 64 := by
  intro blk hblk t ht
  have hb := List.all_eq_true.mp h blk hblk
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hb t ht)

private theorem sysA_lower_from_cert (R : Type) [O : MMOrderedRing R] (bTen : Int)
    (cert : DualCertData) (state : FeasibleSysA R bTen)
    (hEqIdx : allIdxLt64Eqs (sysAEqs bTen) = true)
    (hBlkIdx : allIdxLt64Blks sysABlks = true)
    (hCert : checkDualCert [(1, 40)] (sysAEqs bTen) sysABlks cert.lam cert.blks sysABox cert.boundNum = true) :
    O.le (O.ofInt cert.boundNum) (O.mul (O.ofInt DEN_INT) (state.v 1)) := by
  have hM := thm_01_master_dual_sos_soundness R state.v sysABox [(1, 40)] (sysAEqs bTen) sysABlks
    cert.lam cert.blks cert.boundNum
    (by intro p hp; cases hp with | head => decide | tail _ h => cases h)
    (of_allIdxLt64Eqs hEqIdx)
    (of_allIdxLt64Blks hBlkIdx)
    state.h0 state.hBox state.hEqs state.hPSD hCert
  simp only [evalLin, O.add_zero] at hM
  have hDen : O.mul (O.ofInt QL2_INT) (O.mul (O.ofInt 40) (state.v 1)) =
      O.mul (O.ofInt DEN_INT) (state.v 1) := by
    rw [← O.mul_assoc, ← O.ofInt_mul]
    rfl
  rw [hDen] at hM
  exact hM

private theorem sysB_upper_from_cert (R : Type) [O : MMOrderedRing R] (bTen : Int)
    (cert : DualCertData) (state : FeasibleSysB R bTen)
    (hEqIdx : allIdxLt64Eqs (sysBEqs bTen) = true)
    (hBlkIdx : allIdxLt64Blks (sysBBlks bTen) = true)
    (hCert : checkDualCert [(1, -40)] (sysBEqs bTen) (sysBBlks bTen) cert.lam cert.blks sysBBox cert.boundNum = true) :
    O.le (O.mul (O.ofInt DEN_INT) (state.v 1)) (O.ofInt (-cert.boundNum)) := by
  have hM := thm_01_master_dual_sos_soundness R state.v sysBBox [(1, -40)] (sysBEqs bTen) (sysBBlks bTen)
    cert.lam cert.blks cert.boundNum
    (by intro p hp; cases hp with | head => decide | tail _ h => cases h)
    (of_allIdxLt64Eqs hEqIdx)
    (of_allIdxLt64Blks hBlkIdx)
    state.h0 state.hBox state.hEqs state.hPSD hCert
  simp only [evalLin, O.add_zero] at hM
  have hDen : O.mul (O.ofInt QL2_INT) (O.mul (O.ofInt (-40)) (state.v 1)) =
      O.neg (O.mul (O.ofInt DEN_INT) (state.v 1)) := by
    rw [← O.mul_assoc, ← O.ofInt_mul]
    have hq : QL2_INT * (-40) = -DEN_INT := rfl
    rw [hq, O.ofInt_neg, mm_neg_mul]
  rw [hDen] at hM
  have hNeg := mm_neg_le_neg hM
  rw [mm_neg_neg, ← O.ofInt_neg] at hNeg
  exact hNeg

/-! ### Extracted Exact Integer Cholesky Dual SOS Certificates (8 Couplings × 2 Sides = 728 PSD Blocks) -/
def certA_lo_500 : DualCertData := {
  bTen := 5, boundNum := 11544850780,
  lam := [1312004258, -104447750, -26794637, 6108747, 14926355, 18571770],
  blks := [
    [[95, 28, -1142, -998, 1311, -3922], [0, 344, -416, 98, -239, -1531], [0, 0, 1121, -84, -1677, 1987], [0, 0, 0, 1016, -111, 2999], [0, 0, 0, 0, 763, -464], [0, 0, 0, 0, 0, 1890]],
    [[70, 3, -361, -277], [0, 299, -394, 471], [0, 0, 699, -259], [0, 0, 0, 492]],
    [[105, -171, -63, -972], [0, 461, -787, 506], [0, 0, 457, -167], [0, 0, 0, 1083]],
    [[77, 2, -438, -409], [0, 352, -415, 750], [0, 0, 1028, -512], [0, 0, 0, 654]],
    [[76, -34, -309, -536], [0, 335, -582, 564], [0, 0, 605, -226], [0, 0, 0, 693]],
    [[334, 184, -845, -756], [0, 1416, 1071, 880], [0, 0, 3363, -981], [0, 0, 0, 1021]],
    [[296, 868], [0, 808]],
    [[381, 493], [0, 1790]],
    [[353, 1094], [0, 927]],
    [[304, 840], [0, 1133]],
    [[66, -28], [0, 369]],
    [[410]],
    [[25613, -1024, -263, 59, 145, 182], [0, 339, -47, -717, 383, -327], [0, 0, 377, -85, -335, 1013], [0, 0, 0, 441, 322, 20], [0, 0, 0, 0, 798, 322], [0, 0, 0, 0, 0, 829]],
    [[135, -933, -254, -46, -128, 70], [0, 542, 30, -640, -255, -427], [0, 0, 385, -17, -538, 988], [0, 0, 0, 554, -494, -155], [0, 0, 0, 0, 637, 286], [0, 0, 0, 0, 0, 829]]
  ]
}

def certB_hi_500 : DualCertData := {
  bTen := 5, boundNum := -21383910610,
  lam := [-1965768189, 145024473, 41039671, 1257798422, 3743162165, -34082, -78103],
  blks := [
    [[166, 5816, -8777, 567], [0, 8202, -12156, 4862], [0, 0, 308, -209], [0, 0, 0, 953]],
    [[226, -138], [0, 1156]],
    [[50, 7], [0, 367]],
    [[73, -91], [0, 190]],
    [[240, 7869], [0, 1832]],
    [[52, -27], [0, 294]],
    [[227]],
    [[311]],
    [[248]],
    [[236]],
    [[65]],
    [[405, 537, 45], [0, 346, -69], [0, 0, 698]],
    [[3208, -20890, -6017], [0, 2483, -542], [0, 0, 1591]],
    [[942, -6144, -1763], [0, 624, -157], [0, 0, 405]],
    [[1036, -6756, -1937], [0, 668, -172], [0, 0, 434]],
    [[6853, -17085, -4858, -16045, 4333, 1253], [0, 12028, 3334, -3928, -17483, -4869], [0, 0, 1400, -335, -446, -1707], [0, 0, 0, 405, 537, 45], [0, 0, 0, 0, 346, -69], [0, 0, 0, 0, 0, 698]],
    [[50004]],
    [[61181]],
    [[77]],
    [[77]],
    [[154, -256], [0, 50004]],
    [[3772, 3, -70714], [0, 425, -425], [0, 0, 915]],
    [[61187]],
    [[212]],
    [[212]],
    [[450, -1050], [0, 70718]],
    [[61190]],
    [[225]],
    [[225]],
    [[35467]],
    [[50, 7, -61], [0, 114, -172], [0, 0, 211]],
    [[53054, -35276], [0, 141]],
    [[50, 2], [0, 52]],
    [[44]],
    [[62]],
    [[43]],
    [[64, -68, -84, -306], [0, 259, -347, 393], [0, 0, 378, -194], [0, 0, 0, 447]],
    [[248, 403], [0, 624]],
    [[50, 18], [0, 206]],
    [[81, -149], [0, 210]],
    [[56, 65], [0, 242]],
    [[54, -52], [0, 223]],
    [[192]],
    [[370]],
    [[230]],
    [[255]],
    [[71]],
    [[67, -48, -188, 204], [0, 96, -233, -126], [0, 0, 296, -30], [0, 0, 0, 326]],
    [[50, -37], [0, 147]],
    [[117]],
    [[74]],
    [[75]],
    [[58]],
    [[72, -92], [0, 69]],
    [[1436, -11892], [0, 405]],
    [[96]],
    [[66]],
    [[4207]],
    [[57]],
    [[7770, -10305], [0, 57]],
    [[49, 15], [0, 125]],
    [[98]],
    [[86]],
    [[68]],
    [[49, 43], [0, 83]],
    [[50, 31], [0, 141]],
    [[95]],
    [[83]],
    [[71]],
    [[61, 80], [0, 79]],
    [[52, -98], [0, 291]],
    [[307]],
    [[50, -48, 0], [0, 207, 0], [0, 0, 1]],
    [[55, -212], [0, 416]],
    [[51, -39, -39], [0, 214, -53], [0, 0, 207]],
    [[61, -36, -205], [0, 74, -112], [0, 0, 305]],
    [[96, -8], [0, 384]]
  ]
}

def certA_lo_1000 : DualCertData := {
  bTen := 10, boundNum := 23965599520,
  lam := [1374761305, -229679792, -55937009, 29085714, 4158833, 20657535],
  blks := [
    [[143, 577, -3345, -690, 3017, -5969], [0, 512, -1362, 640, 436, -933], [0, 0, 1610, -244, -3320, 1574], [0, 0, 0, 1157, -260, 3731], [0, 0, 0, 0, 1039, -462], [0, 0, 0, 0, 0, 2027]],
    [[92, 387, -1447, 241], [0, 513, -1201, 808], [0, 0, 651, -180], [0, 0, 0, 504]],
    [[124, 142, -965, -587], [0, 680, -1565, 982], [0, 0, 499, -211], [0, 0, 0, 1102]],
    [[115, 647, -2267, 530], [0, 625, -1493, 1224], [0, 0, 896, -269], [0, 0, 0, 711]],
    [[104, 412, -1589, 50], [0, 569, -1367, 954], [0, 0, 553, -172], [0, 0, 0, 718]],
    [[353, 536, -1913, -250], [0, 1828, -2197, 1954], [0, 0, 4560, -1127], [0, 0, 0, 1007]],
    [[317, 1065], [0, 960]],
    [[389, 436], [0, 1696]],
    [[401, 1657], [0, 1298]],
    [[316, 943], [0, 1287]],
    [[65, 14], [0, 316]],
    [[372]],
    [[37080, -3132, -763, 393, 56, 280], [0, 586, -101, -1704, 466, -754], [0, 0, 402, -108, -147, 1506], [0, 0, 0, 463, 343, -127], [0, 0, 0, 0, 868, 806], [0, 0, 0, 0, 0, 1133]],
    [[430, -2989, -767, 108, 20, 123], [0, 1103, 33, -1728, 142, -862], [0, 0, 405, -74, -342, 1459], [0, 0, 0, 531, -717, -414], [0, 0, 0, 0, 679, 620], [0, 0, 0, 0, 0, 1192]]
  ]
}

def certB_hi_1000 : DualCertData := {
  bTen := 10, boundNum := -79145891120,
  lam := [-2263443501, 414355608, 109119781, 10513242975, 3212854, -14908, -30536],
  blks := [
    [[4460, -36989, 33181, -11586], [0, 466, -487, -117], [0, 0, 176, -6], [0, 0, 0, 643]],
    [[433, -3822], [0, 3581]],
    [[149, -1011], [0, 398]],
    [[77, -117], [0, 136]],
    [[2112, -15873], [0, 467]],
    [[126, -791], [0, 360]],
    [[305]],
    [[395]],
    [[591]],
    [[335]],
    [[62]],
    [[504, -2236, -3448], [0, 697, 245], [0, 0, 1123]],
    [[6949, -45610, -13623], [0, 3119, -6720], [0, 0, 3726]],
    [[2033, -13370, -3892], [0, 887, -1565], [0, 0, 1253]],
    [[2234, -14692, -4260], [0, 981, -1621], [0, 0, 1425]],
    [[66805, -26428, -7040, -84727, -3290, -776], [0, 36375, 10181, -1555, -39052, -10964], [0, 0, 5905, 31, -656, -6838], [0, 0, 0, 504, -2236, -3448], [0, 0, 0, 0, 697, 245], [0, 0, 0, 0, 0, 1123]],
    [[65878]],
    [[4609]],
    [[88]],
    [[88]],
    [[210, -43065], [0, 65878]],
    [[20275, 283, -102832], [0, 412, -412], [0, 0, 247]],
    [[7847]],
    [[206]],
    [[206]],
    [[721, -58963], [0, 84408]],
    [[9393]],
    [[296]],
    [[296]],
    [[102534]],
    [[56, 30, -94], [0, 153, -196], [0, 0, 110]],
    [[1410, -1095], [0, 86]],
    [[55, 4], [0, 59]],
    [[49]],
    [[68]],
    [[47]],
    [[83, -132, -37, -440], [0, 270, -435, 470], [0, 0, 244, -126], [0, 0, 0, 430]],
    [[274, 484], [0, 598]],
    [[56, -31], [0, 164]],
    [[100, -186], [0, 134]],
    [[63, 4], [0, 210]],
    [[65, -101], [0, 157]],
    [[193]],
    [[406]],
    [[233]],
    [[269]],
    [[83]],
    [[39, -75, -217, 329], [0, 130, -279, -151], [0, 0, 184, -13], [0, 0, 0, 329]],
    [[63, -101], [0, 122]],
    [[140]],
    [[71]],
    [[91]],
    [[58]],
    [[32, -112], [0, 64]],
    [[199, -573], [0, 145]],
    [[132]],
    [[66]],
    [[219]],
    [[56]],
    [[141, -506], [0, 57]],
    [[51, 40], [0, 125]],
    [[92]],
    [[91]],
    [[66]],
    [[17, 27], [0, 90]],
    [[55, 70], [0, 132]],
    [[86]],
    [[93]],
    [[67]],
    [[19, 59], [0, 93]],
    [[60, -100], [0, 142]],
    [[173]],
    [[64, -131, 0], [0, 158, 0], [0, 0, 1]],
    [[80, -255], [0, 196]],
    [[69, -86, -86], [0, 208, -135], [0, 0, 158]],
    [[24, -32, -160], [0, 96, -237], [0, 0, 218]],
    [[124, -140], [0, 331]]
  ]
}

def certA_lo_1500 : DualCertData := {
  bTen := 15, boundNum := 37124296470,
  lam := [1435919421, -375041962, -85013514, 71248825, -5961999, 34220019],
  blks := [
    [[249, 1690, -7838, -192, 6464, -8954], [0, 673, -1721, 912, 449, -8], [0, 0, 2270, -276, -4871, 1556], [0, 0, 0, 1266, -233, 4711], [0, 0, 0, 0, 895, -379], [0, 0, 0, 0, 0, 2404]],
    [[145, 1139, -3334, 807], [0, 678, -1535, 866], [0, 0, 556, -116], [0, 0, 0, 527]],
    [[151, 631, -2154, -105], [0, 924, -2077, 1187], [0, 0, 422, -157], [0, 0, 0, 1083]],
    [[240, 2098, -6047, 1467], [0, 755, -1701, 1166], [0, 0, 770, -161], [0, 0, 0, 783]],
    [[167, 1262, -3731, 693], [0, 736, -1679, 1014], [0, 0, 466, -116], [0, 0, 0, 731]],
    [[412, 1557, -4627, 609], [0, 2863, -5634, 3014], [0, 0, 4946, -928], [0, 0, 0, 1041]],
    [[338, 1305], [0, 1155]],
    [[400, 478], [0, 1774]],
    [[449, 2305], [0, 1712]],
    [[331, 1076], [0, 1466]],
    [[66, -6], [0, 305]],
    [[392]],
    [[46419, -6178, -1402, 1165, -97, 559], [0, 1188, -166, -3225, 641, -1607], [0, 0, 443, -95, 16, 2270], [0, 0, 0, 389, 264, -353], [0, 0, 0, 0, 968, 1588], [0, 0, 0, 0, 0, 1460]],
    [[924, -5956, -1413, 714, -56, 297], [0, 2026, 22, -3343, 507, -1773], [0, 0, 437, -126, -123, 2170], [0, 0, 0, 463, -777, -834], [0, 0, 0, 0, 740, 1258], [0, 0, 0, 0, 0, 1613]]
  ]
}

def certB_hi_1500 : DualCertData := {
  bTen := 15, boundNum := -148735372505,
  lam := [-1699370037, 369097371, 92491983, 10986545852, 658471, -4160, -9222],
  blks := [
    [[11519, -52974, 46119, -12570], [0, 432, -501, -3414], [0, 0, 174, -1012], [0, 0, 0, 2869]],
    [[998, -2514], [0, 1190]],
    [[190, -561], [0, 192]],
    [[104, -185], [0, 108]],
    [[6493, -22788], [0, 272]],
    [[149, -413], [0, 162]],
    [[519]],
    [[470]],
    [[664]],
    [[463]],
    [[79]],
    [[159, -364, -192], [0, 369, -983], [0, 0, 1621]],
    [[24035, -63700, -15968], [0, 809, -3662], [0, 0, 3813]],
    [[7060, -18711, -4690], [0, 259, -748], [0, 0, 1151]],
    [[7762, -20570, -5156], [0, 296, -747], [0, 0, 1273]],
    [[81620, -44946, -11264, -85663, 4274, 1072], [0, 44085, 11016, -1039, -54549, -13634], [0, 0, 3763, -7, -49, -4259], [0, 0, 0, 159, -364, -192], [0, 0, 0, 0, 369, -983], [0, 0, 0, 0, 0, 1621]],
    [[66498]],
    [[5051]],
    [[109]],
    [[109]],
    [[267, -46563], [0, 66498]],
    [[38962, 332, -105153], [0, 474, -475], [0, 0, 131]],
    [[8424]],
    [[237]],
    [[237]],
    [[1047, -61142], [0, 85886]],
    [[11334]],
    [[427]],
    [[428]],
    [[104816]],
    [[64, 46, -116], [0, 182, -208], [0, 0, 80]],
    [[550, -472], [0, 70]],
    [[62, 6], [0, 69]],
    [[56]],
    [[77]],
    [[53]],
    [[114, -194, 19, -584], [0, 320, -485, 536], [0, 0, 153, -78], [0, 0, 0, 433]],
    [[314, 560], [0, 607]],
    [[67, -58], [0, 141]],
    [[129, -208], [0, 92]],
    [[79, -26], [0, 205]],
    [[84, -126], [0, 123]],
    [[206]],
    [[470]],
    [[257]],
    [[306]],
    [[110]],
    [[29, -101, -203, 401], [0, 178, -310, -189], [0, 0, 136, -11], [0, 0, 0, 364]],
    [[84, -130], [0, 94]],
    [[176]],
    [[74]],
    [[111]],
    [[61]],
    [[20, -122], [0, 66]],
    [[154, -280], [0, 94]],
    [[199]],
    [[71]],
    [[153]],
    [[60]],
    [[40, -253], [0, 62]],
    [[50, 30], [0, 123]],
    [[95]],
    [[90]],
    [[66]],
    [[10, -18], [0, 89]],
    [[53, 50], [0, 124]],
    [[90]],
    [[94]],
    [[65]],
    [[9, -8], [0, 94]],
    [[72, -105], [0, 97]],
    [[143]],
    [[101, -207, 0], [0, 115, 0], [0, 0, 1]],
    [[132, -306], [0, 122]],
    [[112, -122, -122], [0, 248, -219], [0, 0, 115]],
    [[15, -24, -127], [0, 158, -348], [0, 0, 150]],
    [[183, -283], [0, 282]]
  ]
}

def certA_lo_2000 : DualCertData := {
  bTen := 20, boundNum := 50843157100,
  lam := [1494980392, -543179410, -114371363, 137995318, -21330283, 54603941],
  blks := [
    [[404, 3579, -14294, 258, 10689, -12841], [0, 776, -2143, 860, 1077, -53], [0, 0, 2001, -278, -3968, 359], [0, 0, 0, 1372, -166, 6565], [0, 0, 0, 0, 690, -348], [0, 0, 0, 0, 0, 3167]],
    [[214, 2110, -5404, 1091], [0, 790, -1660, 795], [0, 0, 478, -72], [0, 0, 0, 554]],
    [[143, 624, -1898, -181], [0, 969, -2007, 974], [0, 0, 344, -100], [0, 0, 0, 1041]],
    [[435, 4510, -11476, 2226], [0, 825, -1720, 968], [0, 0, 677, -99], [0, 0, 0, 808]],
    [[229, 2192, -5641, 983], [0, 836, -1763, 890], [0, 0, 395, -73], [0, 0, 0, 721]],
    [[540, 3374, -9068, 1290], [0, 4334, -9017, 3839], [0, 0, 5176, -674], [0, 0, 0, 1143]],
    [[365, 1687], [0, 1431]],
    [[414, 573], [0, 1930]],
    [[507, 3029], [0, 2118]],
    [[350, 1282], [0, 1680]],
    [[67, -27], [0, 297]],
    [[455]],
    [[54705, -10229, -2156, 2583, -400, 1017], [0, 2012, -264, -4906, 694, -3108], [0, 0, 499, -83, -40, 2864], [0, 0, 0, 322, 174, -678], [0, 0, 0, 0, 1043, 2432], [0, 0, 0, 0, 0, 1791]],
    [[1648, -9938, -2173, 2017, -342, 641], [0, 3148, -24, -5160, 663, -3270], [0, 0, 494, -108, -139, 2775], [0, 0, 0, 382, -733, -1161], [0, 0, 0, 0, 804, 2064], [0, 0, 0, 0, 0, 2017]]
  ]
}

def certB_hi_2000 : DualCertData := {
  bTen := 20, boundNum := -201769449145,
  lam := [-1194512377, 269577835, 66448232, 9827888036, 679931, 3790, 729],
  blks := [
    [[16758, -60820, 49227, -13300], [0, 386, -379, -9365], [0, 0, 243, -9162], [0, 0, 0, 6243]],
    [[1742, -2832], [0, 1017]],
    [[284, -601], [0, 152]],
    [[145, -241], [0, 86]],
    [[9775, -23785], [0, 235]],
    [[220, -454], [0, 124]],
    [[873]],
    [[576]],
    [[1259]],
    [[727]],
    [[106]],
    [[482, -1421, 7075], [0, 316, -2668], [0, 0, 2794]],
    [[35410, -67731, -15910], [0, 1580, -22105], [0, 0, 6405]],
    [[10401, -19889, -4722], [0, 427, -5511], [0, 0, 2309]],
    [[11434, -21864, -5200], [0, 465, -5836], [0, 0, 2684]],
    [[87370, -52083, -12685, -82206, 10199, 2341], [0, 41976, 9521, 1891, -57276, -13186], [0, 0, 16198, -58, -46, -18294], [0, 0, 0, 482, -1421, 7075], [0, 0, 0, 0, 316, -2668], [0, 0, 0, 0, 0, 2794]],
    [[62886]],
    [[5489]],
    [[137]],
    [[137]],
    [[334, -44143], [0, 62886]],
    [[49993, 395, -99535], [0, 564, -564], [0, 0, 97]],
    [[8935]],
    [[281]],
    [[281]],
    [[1445, -58169], [0, 81315]],
    [[12977]],
    [[589]],
    [[590]],
    [[99135]],
    [[73, 68, -147], [0, 219, -239], [0, 0, 69]],
    [[525, -472], [0, 62]],
    [[70, 8], [0, 78]],
    [[64]],
    [[87]],
    [[59]],
    [[145, -254, 66, -715], [0, 383, -534, 596], [0, 0, 114, -56], [0, 0, 0, 455]],
    [[362, 653], [0, 652]],
    [[79, -74], [0, 135]],
    [[159, -228], [0, 73]],
    [[97, -43], [0, 220]],
    [[105, -145], [0, 112]],
    [[227]],
    [[543]],
    [[294]],
    [[352]],
    [[145]],
    [[25, -121, -207, 440], [0, 221, -336, -232], [0, 0, 120, -10], [0, 0, 0, 415]],
    [[106, -151], [0, 79]],
    [[216]],
    [[78]],
    [[135]],
    [[65]],
    [[16, -141], [0, 69]],
    [[190, -289], [0, 77]],
    [[260]],
    [[77]],
    [[183]],
    [[65]],
    [[29, -266], [0, 67]],
    [[49, -1], [0, 123]],
    [[103]],
    [[83]],
    [[71]],
    [[8, -51], [0, 79]],
    [[49, 14], [0, 125]],
    [[99]],
    [[85]],
    [[69]],
    [[8, -45], [0, 82]],
    [[85, -113], [0, 79]],
    [[138]],
    [[150, -266, 0], [0, 92, 0], [0, 0, 1]],
    [[197, -366], [0, 94]],
    [[168, -153, -153], [0, 301, -286], [0, 0, 92]],
    [[11, -27, -98], [0, 242, -439], [0, 0, 121]],
    [[252, -411], [0, 219]]
  ]
}

def certA_lo_2800 : DualCertData := {
  bTen := 28, boundNum := 73355971936,
  lam := [1584965026, -859889813, -162201254, 295355985, -49721759, 106245042],
  blks := [
    [[1012, 7964, -31916, 1272, 22957, -20125], [0, 726, -2224, 836, 1481, -19], [0, 0, 748, -455, -993, -2153], [0, 0, 0, 1444, -58, 7495], [0, 0, 0, 0, 369, -260], [0, 0, 0, 0, 0, 3829]],
    [[398, 3506, -9093, 1478], [0, 751, -1567, 756], [0, 0, 431, -65], [0, 0, 0, 613]],
    [[110, -186, -16, -832], [0, 410, -669, 349], [0, 0, 238, -81], [0, 0, 0, 1117]],
    [[1052, 9374, -24241, 3664], [0, 763, -1573, 894], [0, 0, 609, -90], [0, 0, 0, 857]],
    [[381, 3273, -8526, 1220], [0, 798, -1671, 850], [0, 0, 355, -71], [0, 0, 0, 775]],
    [[1002, 8762, -23713, 4170], [0, 4999, -11016, 4384], [0, 0, 4999, -595], [0, 0, 0, 1321]],
    [[372, 1686], [0, 1573]],
    [[428, 377], [0, 1919]],
    [[534, 3121], [0, 2227]],
    [[356, 1143], [0, 1730]],
    [[71, -54], [0, 271]],
    [[493]],
    [[66712, -19027, -3598, 6480, -1094, 2316], [0, 3995, -575, -9860, 1264, -5776], [0, 0, 544, -89, -220, 2772], [0, 0, 0, 322, 267, -663], [0, 0, 0, 0, 992, 2103], [0, 0, 0, 0, 0, 1864]],
    [[3550, -18438, -3640, 5298, -952, 1632], [0, 6165, -155, -10543, 1349, -6010], [0, 0, 545, -83, -304, 2756], [0, 0, 0, 311, -677, -912], [0, 0, 0, 0, 789, 1704], [0, 0, 0, 0, 0, 2150]]
  ]
}

def certB_hi_2800 : DualCertData := {
  bTen := 28, boundNum := -254389012648,
  lam := [-776139176, 176054298, 44879226, 8563773111, 910778, 13913, 11193],
  blks := [
    [[24781, -76106, 56067, -30498], [0, 382, -492, -5850], [0, 0, 222, -27697], [0, 0, 0, 15057]],
    [[4502, -6348], [0, 1347]],
    [[453, -749], [0, 136]],
    [[219, -321], [0, 69]],
    [[1190, -2132], [0, 233]],
    [[347, -566], [0, 107]],
    [[1649]],
    [[861]],
    [[2788]],
    [[1303]],
    [[149]],
    [[1083, -2290, 22194], [0, 241, -5407], [0, 0, 6118]],
    [[45250, -69577, -13499], [0, 1834, -65422], [0, 0, 13971]],
    [[13286, -20421, -4233], [0, 488, -16589], [0, 0, 5158]],
    [[14605, -22447, -4700], [0, 529, -17672], [0, 0, 6048]],
    [[92224, -56572, -13423, -78968, 15010, 2699], [0, 38840, 6215, 6065, -57830, -10581], [0, 0, 46620, -59, -60, -52636], [0, 0, 0, 1083, -2290, 22194], [0, 0, 0, 0, 241, -5407], [0, 0, 0, 0, 0, 6118]],
    [[58732]],
    [[6141]],
    [[183]],
    [[183]],
    [[446, -41261], [0, 58732]],
    [[58841, 506, -93054], [0, 725, -725], [0, 0, 77]],
    [[9801]],
    [[361]],
    [[361]],
    [[2298, -54978], [0, 76109]],
    [[15897]],
    [[935]],
    [[938]],
    [[92540]],
    [[87, 112, -206], [0, 281, -298], [0, 0, 61]],
    [[579, -539], [0, 57]],
    [[82, 12], [0, 93]],
    [[75]],
    [[102]],
    [[69]],
    [[189, -335, 117, -880], [0, 487, -621, 693], [0, 0, 88, -40], [0, 0, 0, 505]],
    [[442, 825], [0, 750]],
    [[98, -92], [0, 137]],
    [[199, -257], [0, 61]],
    [[124, -58], [0, 257]],
    [[134, -170], [0, 109]],
    [[261]],
    [[654]],
    [[355]],
    [[422]],
    [[203]],
    [[20, -132, -241, 460], [0, 275, -370, -301], [0, 0, 114, -7], [0, 0, 0, 502]],
    [[137, -178], [0, 68]],
    [[278]],
    [[87]],
    [[173]],
    [[73]],
    [[13, -172], [0, 76]],
    [[248, -330], [0, 66]],
    [[357]],
    [[87]],
    [[241]],
    [[74]],
    [[23, -316], [0, 76]],
    [[53, -52], [0, 116]],
    [[122]],
    [[76]],
    [[83]],
    [[8, -80], [0, 70]],
    [[52, -41], [0, 119]],
    [[117]],
    [[77]],
    [[80]],
    [[8, -75], [0, 71]],
    [[103, -127], [0, 68]],
    [[143]],
    [[235, -353, 0], [0, 75, 0], [0, 0, 1]],
    [[308, -472], [0, 76]],
    [[264, -200, -200], [0, 391, -383], [0, 0, 75]],
    [[8, -41, -68], [0, 384, -579], [0, 0, 106]],
    [[383, -572], [0, 152]]
  ]
}

def certA_lo_4000 : DualCertData := {
  bTen := 40, boundNum := 105305438040,
  lam := [1715718444, -1431289830, -238051464, 635749671, -104014160, 218158315],
  blks := [
    [[3557, 18042, -74931, 4001, 53339, -38623], [0, 592, -1734, 1501, 1127, 2896], [0, 0, 618, -712, -763, -2629], [0, 0, 0, 1950, -38, 8078], [0, 0, 0, 0, 239, -159], [0, 0, 0, 0, 0, 2982]],
    [[939, 5841, -14479, 2854], [0, 585, -1099, 716], [0, 0, 343, -72], [0, 0, 0, 614]],
    [[124, -231, 54, -1027], [0, 342, -495, 379], [0, 0, 164, -86], [0, 0, 0, 1261]],
    [[3566, 21508, -53649, 8179], [0, 655, -1214, 1230], [0, 0, 509, -133], [0, 0, 0, 1011]],
    [[887, 5401, -13448, 2365], [0, 668, -1267, 983], [0, 0, 278, -84], [0, 0, 0, 869]],
    [[3450, 23083, -57622, 12872], [0, 3014, -5486, 2689], [0, 0, 4164, -624], [0, 0, 0, 1155]],
    [[430, 1715], [0, 1344]],
    [[470, 313], [0, 1741]],
    [[629, 3366], [0, 1979]],
    [[399, 1179], [0, 1578]],
    [[79, -49], [0, 255]],
    [[488]],
    [[83250, -37947, -6358, 16558, -2722, 5623], [0, 9305, -1154, -21564, 2789, -10804], [0, 0, 651, -69, 317, 4072], [0, 0, 0, 275, 338, -512], [0, 0, 0, 0, 1138, 2145], [0, 0, 0, 0, 0, 1650]],
    [[8231, -36031, -6461, 12991, -2261, 3861], [0, 15111, -150, -23883, 3164, -11567], [0, 0, 642, -132, 258, 4018], [0, 0, 0, 230, -808, -985], [0, 0, 0, 0, 929, 1732], [0, 0, 0, 0, 0, 1921]]
  ]
}

def certB_hi_4000 : DualCertData := {
  bTen := 40, boundNum := -296649751340,
  lam := [-501735128, 112790945, 29228808, 7653022639, 1383997, 27983, 24209],
  blks := [
    [[28646, -80987, 56175, -37933], [0, 556, -715, 49], [0, 0, 109, -25919], [0, 0, 0, 31927]],
    [[12737, -16377], [0, 2069]],
    [[684, -954], [0, 135]],
    [[340, -446], [0, 58]],
    [[1423, -2103], [0, 267]],
    [[525, -725], [0, 103]],
    [[3297]],
    [[1419]],
    [[6698]],
    [[2518]],
    [[222]],
    [[810, -1325, 21099], [0, 229, -14836], [0, 0, 15255]],
    [[52655, -69658, -15489], [0, 897, -76524], [0, 0, 34733]],
    [[15465, -20456, -4713], [0, 255, -18164], [0, 0, 12085]],
    [[17001, -22487, -5209], [0, 283, -18905], [0, 0, 13881]],
    [[96132, -58737, -14547, -77194, 18102, 3930], [0, 35770, 7055, 9910, -57027, -12279], [0, 0, 58375, 14, -75, -65907], [0, 0, 0, 810, -1325, 21099], [0, 0, 0, 0, 229, -14836], [0, 0, 0, 0, 0, 15255]],
    [[55571]],
    [[7057]],
    [[254]],
    [[254]],
    [[620, -39071], [0, 55571]],
    [[64874, 687, -88182], [0, 989, -989], [0, 0, 66]],
    [[11153]],
    [[491]],
    [[492]],
    [[3938, -53235], [0, 72340]],
    [[20446]],
    [[1597]],
    [[1607]],
    [[87481]],
    [[108, 188, -304], [0, 369, -384], [0, 0, 57]],
    [[687, -655], [0, 54]],
    [[97, 16], [0, 112]],
    [[90]],
    [[122]],
    [[82]],
    [[240, -427, 168, -1069], [0, 640, -759, 845], [0, 0, 73, -31], [0, 0, 0, 583]],
    [[556, 1081], [0, 898]],
    [[122, -114], [0, 146]],
    [[249, -297], [0, 53]],
    [[160, -68], [0, 321]],
    [[169, -200], [0, 113]],
    [[311]],
    [[802]],
    [[439]],
    [[516]],
    [[284]],
    [[17, -128, -311, 446], [0, 337, -413, -393], [0, 0, 116, -3], [0, 0, 0, 621]],
    [[176, -210], [0, 61]],
    [[362]],
    [[100]],
    [[224]],
    [[84]],
    [[11, -215], [0, 87]],
    [[325, -393], [0, 60]],
    [[496]],
    [[101]],
    [[327]],
    [[86]],
    [[19, -396], [0, 88]],
    [[70, -101], [0, 98]],
    [[153]],
    [[74]],
    [[103]],
    [[8, -110], [0, 67]],
    [[66, -91], [0, 100]],
    [[146]],
    [[75]],
    [[98]],
    [[7, -102], [0, 67]],
    [[127, -146], [0, 61]],
    [[158]],
    [[368, -487, 0], [0, 65, 0], [0, 0, 1]],
    [[483, -645], [0, 66]],
    [[413, -275, -275], [0, 534, -530], [0, 0, 65]],
    [[7, -63, -47], [0, 602, -796], [0, 0, 103]],
    [[599, -796], [0, 111]]
  ]
}

def certA_lo_5700 : DualCertData := {
  bTen := 57, boundNum := 139150109094,
  lam := [1851726842, -2091561364, -331720394, 1054087451, -150486578, 367714325],
  blks := [
    [[14888, 40441, -176448, 5923, 121122, -103049], [0, 462, -1157, 3552, 666, 9127], [0, 0, 597, -1240, -735, -3425], [0, 0, 0, 3273, -23, 10658], [0, 0, 0, 0, 160, -69], [0, 0, 0, 0, 0, 1849]],
    [[3214, 12259, -26781, 6576], [0, 377, -561, 521], [0, 0, 258, -71], [0, 0, 0, 491]],
    [[138, -161, -40, -892], [0, 364, -483, 560], [0, 0, 111, -61], [0, 0, 0, 1246]],
    [[7441, 27952, -61332, 13216], [0, 428, -602, 1042], [0, 0, 437, -185], [0, 0, 0, 891]],
    [[4486, 17004, -37214, 8734], [0, 459, -702, 850], [0, 0, 202, -77], [0, 0, 0, 810]],
    [[8518, 33434, -72248, 18721], [0, 1873, -1706, 1658], [0, 0, 3926, -834], [0, 0, 0, 852]],
    [[683, 2417], [0, 936]],
    [[589, 864], [0, 1678]],
    [[1131, 4917], [0, 1370]],
    [[614, 2063], [0, 1316]],
    [[96, 11], [0, 275]],
    [[522]],
    [[103906, -66438, -10755, 32457, -4614, 11121], [0, 18019, -2298, -34922, 5823, -15415], [0, 0, 6751, -135, 6706, 37661], [0, 0, 0, 190, 409, -145], [0, 0, 0, 0, 1044, 1444], [0, 0, 0, 0, 0, 1189]],
    [[15545, -60618, -11070, 23694, -3251, 6917], [0, 32621, 64, -41366, 6573, -18310], [0, 0, 6631, -726, 6802, 37370], [0, 0, 0, 153, -644, -371], [0, 0, 0, 0, 987, 1351], [0, 0, 0, 0, 0, 1264]]
  ]
}

def certB_hi_5700 : DualCertData := {
  bTen := 57, boundNum := -326980384440,
  lam := [-332698841, 73734395, 19988466, 7071748904, 2205964, 48928, 42500],
  blks := [
    [[31134, -84330, 56165, -51226], [0, 852, -1020, -7706], [0, 0, 75, -13928], [0, 0, 0, 48295]],
    [[21462, -26728], [0, 3533]],
    [[1008, -1261], [0, 144]],
    [[518, -627], [0, 52]],
    [[1941, -2544], [0, 333]],
    [[777, -967], [0, 107]],
    [[6126]],
    [[2477]],
    [[13236]],
    [[4669]],
    [[334]],
    [[857, -1089, -3276], [0, 204, -22406], [0, 0, 30326]],
    [[57830, -69665, -19228], [0, 505, -67757], [0, 0, 80781]],
    [[16985, -20460, -5625], [0, 170, -13528], [0, 0, 23791]],
    [[18672, -22492, -6180], [0, 198, -13449], [0, 0, 26169]],
    [[99135, -59936, -16344, -76382, 20037, 5540], [0, 33741, 8828, 12917, -56387, -14926], [0, 0, 73138, 103, -142, -82590], [0, 0, 0, 857, -1089, -3276], [0, 0, 0, 0, 204, -22406], [0, 0, 0, 0, 0, 30326]],
    [[53484]],
    [[8223]],
    [[356]],
    [[357]],
    [[870, -37657], [0, 53484]],
    [[68749, 952, -85070], [0, 1377, -1378], [0, 0, 60]],
    [[12947]],
    [[683]],
    [[685]],
    [[6980, -53501], [0, 70269]],
    [[27218]],
    [[2815]],
    [[2846]],
    [[84093]],
    [[136, 309, -454], [0, 484, -498], [0, 0, 54]],
    [[837, -811], [0, 52]],
    [[116, 20], [0, 134]],
    [[108]],
    [[145]],
    [[97]],
    [[296, -525, 215, -1277], [0, 836, -942, 1053], [0, 0, 65, -26], [0, 0, 0, 688]],
    [[696, 1395], [0, 1084]],
    [[150, -138], [0, 162]],
    [[308, -348], [0, 49]],
    [[201, -69], [0, 413]],
    [[210, -235], [0, 122]],
    [[373]],
    [[984]],
    [[543]],
    [[631]],
    [[380]],
    [[15, -111, -411, 401], [0, 408, -471, -498], [0, 0, 125, 0], [0, 0, 0, 768]],
    [[219, -248], [0, 57]],
    [[464]],
    [[116]],
    [[287]],
    [[99]],
    [[9, -269], [0, 102]],
    [[416, -473], [0, 56]],
    [[677]],
    [[118]],
    [[440]],
    [[102]],
    [[16, -503], [0, 103]],
    [[97, -141], [0, 81]],
    [[198]],
    [[77]],
    [[131]],
    [[8, -143], [0, 68]],
    [[91, -129], [0, 83]],
    [[188]],
    [[77]],
    [[125]],
    [[7, -132], [0, 68]],
    [[154, -169], [0, 57]],
    [[179]],
    [[560, -680, 0], [0, 60, 0], [0, 0, 1]],
    [[737, -897], [0, 60]],
    [[631, -383, -383], [0, 743, -740], [0, 0, 60]],
    [[5, -86, -33], [0, 918, -1110], [0, 0, 107]],
    [[913, -1112], [0, 90]]
  ]
}

def certA_lo_6000 : DualCertData := {
  bTen := 60, boundNum := 143595785620,
  lam := [1865521528, -2162360120, -344003586, 1097371952, -149440099, 386126804],
  blks := [
    [[17333, 43672, -192106, 5306, 131102, -115385], [0, 479, -1190, 4678, 681, 12357], [0, 0, 611, -1532, -750, -4221], [0, 0, 0, 3713, -21, 11828], [0, 0, 0, 0, 152, -63], [0, 0, 0, 0, 0, 1754]],
    [[3973, 14341, -30743, 7695], [0, 358, -516, 500], [0, 0, 250, -71], [0, 0, 0, 476]],
    [[141, -146, -61, -859], [0, 371, -487, 587], [0, 0, 106, -58], [0, 0, 0, 1241]],
    [[7587, 27139, -58332, 13523], [0, 402, -538, 975], [0, 0, 434, -191], [0, 0, 0, 858]],
    [[5341, 19203, -41215, 10020], [0, 438, -651, 824], [0, 0, 195, -76], [0, 0, 0, 797]],
    [[9138, 33579, -71437, 18519], [0, 1799, -1318, 1560], [0, 0, 3962, -877], [0, 0, 0, 825]],
    [[739, 2559], [0, 893]],
    [[617, 981], [0, 1681]],
    [[1196, 4988], [0, 1293]],
    [[666, 2234], [0, 1278]],
    [[100, 24], [0, 281]],
    [[530]],
    [[107093, -70496, -11473, 34636, -4683, 11947], [0, 19247, -2485, -36322, 6177, -15965], [0, 0, 8400, -93, 7907, 44064], [0, 0, 0, 181, 420, -107], [0, 0, 0, 0, 1019, 1320], [0, 0, 0, 0, 0, 1130]],
    [[16606, -63987, -11843, 25121, -3204, 7288], [0, 35297, 90, -43443, 6914, -19354], [0, 0, 8252, -784, 8026, 43721], [0, 0, 0, 146, -619, -306], [0, 0, 0, 0, 980, 1253], [0, 0, 0, 0, 0, 1185]]
  ]
}

def certB_hi_6000 : DualCertData := {
  bTen := 60, boundNum := -330609080955,
  lam := [-313954220, 69427680, 19024913, 7006596020, 2366122, 52800, 45810],
  blks := [
    [[31411, -84720, 56163, -53736], [0, 909, -1079, -9401], [0, 0, 72, -12467], [0, 0, 0, 50611]],
    [[22170, -27644], [0, 3856]],
    [[1065, -1316], [0, 146]],
    [[550, -659], [0, 51]],
    [[2036, -2634], [0, 345]],
    [[821, -1010], [0, 108]],
    [[6631]],
    [[2700]],
    [[14193]],
    [[5066]],
    [[354]],
    [[920, -1143, -7731], [0, 199, -21599], [0, 0, 32155]],
    [[58443, -69671, -19999], [0, 480, -63889], [0, 0, 89472]],
    [[17164, -20461, -5815], [0, 166, -12425], [0, 0, 25691]],
    [[18869, -22493, -6382], [0, 194, -12284], [0, 0, 28114]],
    [[99505, -60065, -16715, -76311, 20255, 5839], [0, 33514, 9190, 13287, -56314, -15439], [0, 0, 76256, 120, -158, -86113], [0, 0, 0, 920, -1143, -7731], [0, 0, 0, 0, 199, -21599], [0, 0, 0, 0, 0, 32155]],
    [[53249]],
    [[8415]],
    [[374]],
    [[375]],
    [[914, -37502], [0, 53249]],
    [[69188, 999, -84730], [0, 1447, -1447], [0, 0, 59]],
    [[13246]],
    [[717]],
    [[719]],
    [[7609, -53743], [0, 70099]],
    [[28468]],
    [[3065]],
    [[3102]],
    [[83705]],
    [[140, 332, -481], [0, 503, -517], [0, 0, 54]],
    [[862, -836], [0, 52]],
    [[119, 21], [0, 138]],
    [[111]],
    [[149]],
    [[100]],
    [[305, -540, 222, -1310], [0, 868, -972, 1088], [0, 0, 64, -25], [0, 0, 0, 705]],
    [[719, 1445], [0, 1115]],
    [[154, -141], [0, 165]],
    [[317, -357], [0, 48]],
    [[208, -68], [0, 429]],
    [[216, -240], [0, 124]],
    [[383]],
    [[1013]],
    [[560]],
    [[650]],
    [[395]],
    [[14, -108, -428, 393], [0, 420, -481, -515], [0, 0, 127, 1], [0, 0, 0, 791]],
    [[226, -254], [0, 56]],
    [[480]],
    [[119]],
    [[297]],
    [[101]],
    [[9, -277], [0, 104]],
    [[431, -486], [0, 55]],
    [[708]],
    [[121]],
    [[459]],
    [[104]],
    [[16, -521], [0, 105]],
    [[102, -146], [0, 80]],
    [[205]],
    [[78]],
    [[136]],
    [[8, -149], [0, 69]],
    [[95, -135], [0, 81]],
    [[196]],
    [[78]],
    [[129]],
    [[7, -137], [0, 69]],
    [[158, -173], [0, 56]],
    [[182]],
    [[595, -715, 0], [0, 59, 0], [0, 0, 1]],
    [[782, -942], [0, 59]],
    [[669, -403, -403], [0, 780, -778], [0, 0, 59]],
    [[5, -89, -32], [0, 974, -1166], [0, 0, 108]],
    [[970, -1168], [0, 87]]
  ]
}

/-! ### Certified Infinite-Volume (L = ∞) 4D SU(3) Two-Sided Plaquette Brackets (Theorems 08–19) -/

private theorem sysABlks_idx_ok : allIdxLt64Blks sysABlks = true := by decide

/-- **Theorem 08 (L = ∞ 4D SU(3) Plaquette Bracket at β = 0.5):**
    `0.02886212695 ≤ P_3(β = 0.5) ≤ 0.053459776525`. -/


theorem sysA_lower_beta_05 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 5) :
    O.le (O.ofInt 11544850780) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 5 certA_lo_500 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysA_lower_beta_10 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 10) :
    O.le (O.ofInt 23965599520) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 10 certA_lo_1000 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysA_lower_beta_15 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 15) :
    O.le (O.ofInt 37124296470) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 15 certA_lo_1500 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysA_lower_beta_20 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 20) :
    O.le (O.ofInt 50843157100) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 20 certA_lo_2000 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysA_lower_beta_28 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 28) :
    O.le (O.ofInt 73355971936) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 28 certA_lo_2800 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysA_lower_beta_40 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 40) :
    O.le (O.ofInt 105305438040) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 40 certA_lo_4000 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysA_lower_beta_57 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 57) :
    O.le (O.ofInt 139150109094) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 57 certA_lo_5700 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysA_lower_beta_60 (R : Type) [O : MMOrderedRing R] (sA : FeasibleSysA R 60) :
    O.le (O.ofInt 143595785620) (O.mul (O.ofInt DEN_INT) (sA.v 1)) :=
  sysA_lower_from_cert R 60 certA_lo_6000 sA (by decide) sysABlks_idx_ok (by decide)

theorem sysB_upper_beta_05 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 5) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 21383910610) :=
  sysB_upper_from_cert R 5 certB_hi_500 sB (by decide) (by decide) (by decide)

theorem sysB_upper_beta_10 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 10) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 79145891120) :=
  sysB_upper_from_cert R 10 certB_hi_1000 sB (by decide) (by decide) (by decide)

theorem sysB_upper_beta_15 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 15) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 148735372505) :=
  sysB_upper_from_cert R 15 certB_hi_1500 sB (by decide) (by decide) (by decide)

theorem sysB_upper_beta_20 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 20) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 201769449145) :=
  sysB_upper_from_cert R 20 certB_hi_2000 sB (by decide) (by decide) (by decide)

theorem sysB_upper_beta_28 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 28) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 254389012648) :=
  sysB_upper_from_cert R 28 certB_hi_2800 sB (by decide) (by decide) (by decide)

theorem sysB_upper_beta_40 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 40) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 296649751340) :=
  sysB_upper_from_cert R 40 certB_hi_4000 sB (by decide) (by decide) (by decide)

theorem sysB_upper_beta_57 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 57) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 326980384440) :=
  sysB_upper_from_cert R 57 certB_hi_5700 sB (by decide) (by decide) (by decide)

theorem sysB_upper_beta_60 (R : Type) [O : MMOrderedRing R] (sB : FeasibleSysB R 60) :
    O.le (O.mul (O.ofInt DEN_INT) (sB.v 1)) (O.ofInt 330609080955) :=
  sysB_upper_from_cert R 60 certB_hi_6000 sB (by decide) (by decide) (by decide)

end MMDual

noncomputable instance instMMOrderedRingReal : MMDual.MMOrderedRing ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (-·)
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
  add_le_add_left := fun _ _ c h => by linarith
  mul_nonneg := fun _ _ => mul_nonneg
  ofInt_nonneg := fun _ h => by exact_mod_cast h

lemma mm_zero_real : MMDual.MMOrderedRing.zero (R := ℝ) = 0 := rfl
lemma mm_one_real : MMDual.MMOrderedRing.one (R := ℝ) = 1 := rfl
lemma mm_add_real (a b : ℝ) : MMDual.MMOrderedRing.add a b = a + b := rfl
lemma mm_sub_real (a b : ℝ) : MMDual.MMOrderedRing.sub a b = a - b := rfl
lemma mm_mul_real (a b : ℝ) : MMDual.MMOrderedRing.mul a b = a * b := rfl
lemma mm_neg_real (a : ℝ) : MMDual.MMOrderedRing.neg a = -a := rfl
lemma mm_ofInt_real (m : Int) : MMDual.MMOrderedRing.ofInt (R := ℝ) m = (m : ℝ) := rfl


end YangMills.SU3MakeenkoMigdal

#print axioms YangMills.SU3MakeenkoMigdal.MMDual.thm_01_master_dual_sos_soundness
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_05
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_10
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_15
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_20
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_28
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_40
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_57
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysA_lower_beta_60
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_05
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_10
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_15
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_20
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_28
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_40
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_57
#print axioms YangMills.SU3MakeenkoMigdal.MMDual.sysB_upper_beta_60
