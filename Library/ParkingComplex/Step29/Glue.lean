/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step29.Basic
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step19.Main

@[expose] public section

/-!
# Signs of the form on the simple roots: the statements that this folder uses

HAND PROOF. The Gram matrix is `B(α_i, α_j) = -cos(π/m_ij)`, and `B` is positive definite for a
finite Coxeter group. On an edge of the Coxeter graph the label is at least `3` or infinite, so
`cos(π/m_ij) ≥ 1/2`; thus `B(α_i, α_j) ≤ -1/2 < 0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F29.Glue

open Real

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F8.geometricForm_pos cs v hv

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F8.PD.coxeterGraph_adj_iff

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F8.PD.gram_le_neg_half hkl h2

end F8Lemmas

section Shared

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- SIGNS: on an edge of the Coxeter graph, `B(α_i, α_j) ≤ -1/2` (no finiteness needed). -/
theorem geometricForm_simpleRoot_le_neg_half_of_adj {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_le_neg_half (coxeterGraph_adj_iff.mp h).1 (coxeterGraph_adj_iff.mp h).2

/-- SIGNS: on an edge of the Coxeter graph, `B(α_i, α_j) < 0`. -/
theorem geometricForm_simpleRoot_neg_of_adj {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) < 0 := by
  have := geometricForm_simpleRoot_le_neg_half_of_adj (M := M) h
  linarith

end Shared

end F29.Glue
