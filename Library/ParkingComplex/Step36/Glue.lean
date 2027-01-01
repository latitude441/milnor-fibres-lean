/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step36.Basic
public import Library.ParkingComplex.Step25.Glue
public import Library.ParkingComplex.Step27.Glue
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step19.Glue
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

/-!
# Edges of the Coxeter graph

HAND PROOF. Two nodes are joined in the Coxeter graph exactly when they are different and the label
`m_kl` is not `2`. The statement is taken from an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F36

namespace Glue

open Real

section Layer

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The adjacency criterion of the Coxeter graph. -/
theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F25.Glue.coxeterGraph_adj_iff

end Layer

end Glue

end F36
