/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.ParkingComplex.Step1.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic
import Library.MilnorTools.PolyCompat

namespace DNM5

open DNM1 DNM4A

/-- A vertex of `K^c(F, w)`: an atom, as one vertex. -/
structure AtomC (n : ℕ) where
  val : Finset (Vec n × Vec n)

end DNM5
