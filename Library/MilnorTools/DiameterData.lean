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
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step11.Main
import Library.ParkingComplex.Step10.Glueing
import Library.ParkingComplex.Step10.PureConn
import Library.MilnorTools.CmOfVertexLinks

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
