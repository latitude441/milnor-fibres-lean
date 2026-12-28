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
import Library.MilnorTools.DiameterData

namespace DNM4A

open DNM1

/-- A signed permutation of `ℤ^n`: a permutation `π` of the coordinates and the signs `s`. -/
abbrev SPerm (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

end DNM4A
