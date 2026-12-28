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
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step11.Main
import Library.ParkingComplex.Step10.Glueing
import Library.ParkingComplex.Step10.PureConn
import Library.MilnorTools.CmOfVertexLinks

namespace VVQAux

open L40ADM

open scoped BigOperators

variable {p n e : List ℕ} {a b c : ℕ}

namespace Inner

/-- Half-scale positions of caps with fixed items. Supports retain the original PE indices. -/
@[ext] structure Cap (c M : ℕ) where
  start : Fin (M+1)
  supp : Finset (Fin c)
  deriving Fintype, Inhabited

variable {M : ℕ}

noncomputable instance : LinearOrder (Cap c M) := CMADMAux.enumOrder _

attribute [local instance 5] Classical.propDecidable

set_option maxHeartbeats 900000

end Inner

end VVQAux
