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
public import Library.MilnorTools.DiameterData

@[expose] public section

namespace DNM4A

open DNM1

/-- A signed permutation of `ℤ^n`: a permutation `π` of the coordinates and the signs `s`. -/
abbrev SPerm (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

end DNM4A
