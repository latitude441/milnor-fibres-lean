/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step27.Basic
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.Bridge
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step19.Glue
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

/-!
# The reflection formula and signs of the form: the statements that this folder uses

HAND PROOF. The file repeats four statements for the definitions of this folder: `s_i v = v - 2
B(α_i, v) α_i`; the form `B` is positive definite for a finite Coxeter group; two nodes are joined
in the Coxeter graph exactly when they are different and the label is not `2`; and `B(α_i, α_j) ≤
-1/2` on an edge. The proofs only identify the copies of the definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F27

namespace Glue

open Real

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_apply cs i v

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F9.Glue.geometricForm_pos cs v hv

end F8Lemmas

section F13Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Adjacency in the Coxeter graph: `i ≠ j` and `M i j ≠ 2`. -/
theorem coxeterGraph_adj_iff (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 :=
  F13.Glue.coxeterGraph_adj_iff M i j

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2`. -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -(1 / 2) :=
  F13.Glue.geometricForm_simpleRoot_le_neg_half (M := M) hij h2

end F13Lemmas

end Glue

end F27
