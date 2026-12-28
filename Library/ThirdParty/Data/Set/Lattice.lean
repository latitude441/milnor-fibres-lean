/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Lattice.Bounded

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Data/Set/Lattice.lean). -/

public section

open Function Set

/-- The union of the binary family `![U, V]` is `U ∪ V`. -/
@[simp]
theorem Set.iUnion_vecCons_pair {X : Type*} (U V : Set X) : ⋃ i, ![U, V] i = U ∪ V := by
  simp only [Matrix.vecCons, Set.iUnion_cons, Set.iUnion_of_empty, Set.union_empty]
