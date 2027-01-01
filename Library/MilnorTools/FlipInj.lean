/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

set_option linter.style.longLine false

namespace COLRULE

universe w

/-- **the flip rule** for two colour tables `q`, `q'` on the same labels; `a` is the label that is changed -/
structure Flip {B : Type w} (N : ℤ) (q q' : B → B → ℤ) (a : B) : Prop where
  /-- (i) -/
  one : ∀ i, i ≠ a → q' i a = if q i a = 0 then 0 else if q i a = 1 then N - 1 else q i a - 1
  /-- (ii) -/
  two : ∀ i l, i ≠ a → l ≠ a → i ≠ l → (q i a = 1 ↔ q l a = 1) → q' i l = q i l
  /-- (iii) -/
  thr : ∀ i l, i ≠ a → l ≠ a → i ≠ l → q i a = 1 → q l a ≠ 1 → q' i l = if q a l = 0 then q i l else if q i l = 0 then q a l else 0
  /-- (iv) -/
  fou : ∀ i l, i ≠ a → l ≠ a → i ≠ l → q i a ≠ 1 → q l a = 1 → q' i l = if q' l i = 0 then 0 else N - q' l i

/-- a colour table: the values are in `0, …, N - 1`, and the two colours of a pair are both 0, or both are not 0 and their sum is `N` -/
def Tab {B : Type w} (N : ℤ) (q : B → B → ℤ) : Prop := ∀ i j, i ≠ j → 0 ≤ q i j ∧ q i j ≤ N - 1 ∧ ((q i j = 0 ∧ q j i = 0) ∨ (q i j ≠ 0 ∧ q j i ≠ 0 ∧ q i j + q j i = N))

/-- the last clause of 5.4 (b): if `q(i,a) = 1`, `q(l,a) ≠ 1` and both `q(a,l)`, `q(i,l)` are not 0, then `q(i,l) = q(a,l) + 1` -/
def Shf {B : Type w} (q : B → B → ℤ) (a : B) : Prop := ∀ i l, i ≠ a → l ≠ a → i ≠ l → q i a = 1 → q l a ≠ 1 → q a l ≠ 0 → q i l ≠ 0 → q i l = q a l + 1

end COLRULE
