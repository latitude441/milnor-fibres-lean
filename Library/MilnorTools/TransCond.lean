/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic
public import Library.MilnorTools.PolyCompat

@[expose] public section

namespace DNM5

open DNM1 DNM4A

/-- A vertex of `K^c(F, w)`: an atom, as one vertex. -/
structure AtomC (n : ℕ) where
  val : Finset (Vec n × Vec n)

end DNM5
