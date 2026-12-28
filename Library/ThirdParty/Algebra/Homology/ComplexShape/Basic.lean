/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/ComplexShape/Basic.lean). -/

public section

/-- The degree below `n` in a chain complex indexed by `ℕ` is `n - 1`, also for `n = 0`. -/
theorem ChainComplex.next_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k
