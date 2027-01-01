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
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step10.PureConn
public import Library.MilnorTools.CapIncSize
public import Library.MilnorTools.CmOfVertexLinks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VVQ00Aux

open VVQAux

namespace Fixed

open VVQAux.Inner

open scoped BigOperators

variable {c M : ℕ}

private abbrev Sub (c : ℕ) := Finset (Fin c)

abbrev X (c M : ℕ) := Sum (Sub c) (Cap c M)

private noncomputable instance : LinearOrder (X c M) := CMADMAux.enumOrder _

private noncomputable instance (priority := 2100) : DecidableEq (X c M) := (inferInstance : LinearOrder (X c M)).toDecidableEq

attribute [local instance 5] Classical.propDecidable

set_option maxHeartbeats 1600000

end Fixed

namespace Labels

open scoped BigOperators

set_option maxHeartbeats 1200000

variable {e : List ℕ} {c : ℕ}

open VVQAux.Inner

def m (e : List ℕ) (i : Fin e.length) := e.get i / 2

end Labels

end VVQ00Aux
