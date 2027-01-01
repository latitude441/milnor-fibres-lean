/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step9.Main
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

namespace P2BJVP

/-- A standard Coxeter word: a list of the indices in which every index occurs exactly once (its word product is a
standard Coxeter element). -/
def IsStdWord {B : Type} (l : List B) : Prop :=
  l.Nodup ∧ ∀ i : B, i ∈ l

end P2BJVP
