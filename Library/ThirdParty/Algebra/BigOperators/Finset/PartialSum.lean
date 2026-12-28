/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/BigOperators/Finset/PartialSum.lean). -/

public section

namespace TauCeti

open Finset

section PrefixSum

variable {M : Type*} [AddCommMonoid M] {n : ℕ}

/-- The prefix sum `∑_{i < k} x i` of the first `k` coordinates of `x`. For `n ≤ k` it is the
sum of all coordinates. -/
def prefixSum (k : ℕ) (x : Fin n → M) : M :=
  ∑ i : Fin n with i.val < k, x i

/-- The defining formula of `prefixSum` as a filtered sum. -/
theorem prefixSum_def (k : ℕ) (x : Fin n → M) :
    prefixSum k x = ∑ i : Fin n with i.val < k, x i := by
  rw [prefixSum]

@[simp]
theorem prefixSum_zero (x : Fin n → M) : prefixSum 0 x = 0 := by
  simp [prefixSum]

@[simp]
theorem prefixSum_zero_right (k : ℕ) : prefixSum k (0 : Fin n → M) = 0 := by
  simp [prefixSum]

/-- A prefix sum of length at least `n` is the total sum. -/
theorem prefixSum_of_le {k : ℕ} (hk : n ≤ k) (x : Fin n → M) : prefixSum k x = ∑ i, x i := by
  rw [prefixSum, filter_true_of_mem fun i _ ↦ i.isLt.trans_le hk]

/-- Capping the length of a prefix sum at `n` does not change it. -/
@[simp]
theorem prefixSum_min (k : ℕ) (x : Fin n → M) : prefixSum (min k n) x = prefixSum k x := by
  rcases le_total k n with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk, prefixSum_of_le le_rfl, prefixSum_of_le hk]

/-- Prefix sums are additive in the tuple. -/
@[simp]
theorem prefixSum_add (k : ℕ) (x y : Fin n → M) :
    prefixSum k (x + y) = prefixSum k x + prefixSum k y := by
  simp [prefixSum, sum_add_distrib]

/-- Additive monoid homomorphisms commute with prefix sums. -/
theorem map_prefixSum {N F : Type*} [AddCommMonoid N] [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (k : ℕ) (x : Fin n → M) : f (prefixSum k x) = prefixSum k fun i ↦ f (x i) :=
  map_sum f x _

/-- Prefix sums commute with scalar multiplication of the tuple. -/
@[simp]
theorem prefixSum_smul {R : Type*} [DistribSMul R M] (k : ℕ) (c : R) (x : Fin n → M) :
    prefixSum k (c • x) = c • prefixSum k x :=
  (map_prefixSum (DistribSMul.toAddMonoidHom M c) k x).symm

/-- Padding with zeros does not change prefix sums. -/
@[simp]
theorem prefixSum_append_zero {m : ℕ} (k : ℕ) (x : Fin n → M) :
    prefixSum k (Fin.append x (0 : Fin m → M)) = prefixSum k x := by
  simp [prefixSum, sum_filter, Fin.sum_univ_add]

end PrefixSum

end TauCeti
