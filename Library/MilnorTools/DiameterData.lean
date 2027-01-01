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
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step10.PureConn
public import Library.MilnorTools.CmOfVertexLinks

@[expose] public section

namespace DNM1

/-- Vectors of `ℤ^n`. -/
abbrev Vec (n : ℕ) := Fin n → ℤ

end DNM1

namespace DNM1Aux

open DNM1

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.deprecated false

abbrev m (n : ℕ) : ℤ := (n : ℤ) - 1

end DNM1Aux
