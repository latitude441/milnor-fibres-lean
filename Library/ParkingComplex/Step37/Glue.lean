/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step37.Basic
public import Library.ParkingComplex.Step29.Glue
public import Library.ParkingComplex.Step29.Basic
public import Library.ParkingComplex.Step25.Main
public import Library.ParkingComplex.Step27.Glue
public import Library.ParkingComplex.Step27.Basic
public import Library.ParkingComplex.Step27.Irred
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.Main

@[expose] public section

/-!
# Two properties of the form: the statements that this folder uses

HAND PROOF. The form `B` of a finite Coxeter group is positive definite, and `B(α_i, α_j) < 0` for
two nodes that are joined in the Coxeter graph. Both statements are taken from earlier files.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F37.Glue

open Real

section F29Glue

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F29.Glue.geometricForm_pos (M := M) (cs := cs) (v := v) (hv := hv)

theorem geometricForm_simpleRoot_neg_of_adj {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) < 0 :=
  F29.Glue.geometricForm_simpleRoot_neg_of_adj (M := M) (i := i) (j := j) (h := h)

end F29Glue

end F37.Glue
