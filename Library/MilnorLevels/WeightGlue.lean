/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorLevels.ImageFaces
public import Library.MilnorLevels.WeightForm
public import Library.ParkingComplex.Step24.Glue

@[expose] public section

/-!
# Basic facts on the form, the graph and the simple roots

HAND PROOF. Most statements unfold a definition or repeat one of the library in the names of this folder: the form is symmetric, `B(α_i, α_j) = -cos(π/m_ij)`, the form of a finite Coxeter group is positive definite, and the entries `m_ij` are not `0`. For distinct nodes with no edge,
`m_ij = 2` and the cosine is `0`. For an edge, `m_ij ≥ 3`, so the angle is less than `π/2` and `B(α_i, α_j) < 0`.

FIDELITY. This is a support file; it states no printed result.
-/

namespace F24

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The definition of `simpleRoot` (`Finsupp.single i 1`). -/
theorem simpleRoot_def (i : B) : simpleRoot i = Finsupp.single i (1 : ℝ) := rfl

/-- The definition of `IsIrreducible`. -/
theorem isIrreducible_iff (M : CoxeterMatrix B) :
    IsIrreducible M ↔ Nonempty B ∧ (coxeterGraph M).Connected := Iff.rfl

/-- The Coxeter graph's adjacency, unfolded: `i ~ j` iff `i ≠ j` and `M i j ≠ 2` (`M` is symmetric). -/
theorem coxeterGraph_adj_iff (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  rw [coxeterGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, h⟩
    · exact ⟨hij, by rwa [M.symmetric]⟩
  · rintro ⟨hij, h⟩
    exact ⟨hij, Or.inl h⟩

end Bridges

section BridgesCx

theorem imageFace_eq_F16 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (e : verts X ≃ verts Y) (s : Finset V) :
    imageFace X Y e s = F16.imageFace X Y e s := rfl

end BridgesCx

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F16.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F16.Glue.finite_index cs

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F16.Glue.geometricForm_pos cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F16.Glue.coxeterMatrix_ne_zero cs i j

/-- Distinct non-adjacent nodes have orthogonal simple roots (`M i j = 2`, `-cos (π / 2) = 0`). -/
theorem geometricForm_simpleRoot_eq_zero_of_not_adj {i j : B} (hij : i ≠ j)
    (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  have h2 : M i j = 2 := by
    by_contra hne
    exact h ((coxeterGraph_adj_iff M i j).2 ⟨hij, hne⟩)
  rw [geometricForm_simpleRoot_simpleRoot, h2]
  norm_num

theorem geometricForm_simpleRoot_neg_of_adj [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) < 0 := by
  obtain ⟨hij, hm2⟩ := (coxeterGraph_adj_iff M i j).1 h
  have hm0 : M i j ≠ 0 := coxeterMatrix_ne_zero cs i j
  have hm1 : M i j ≠ 1 := M.off_diagonal i j hij
  have hm3 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i j)
  rw [geometricForm_simpleRoot_simpleRoot]
  have hpos : 0 < π / (M i j : ℝ) := div_pos Real.pi_pos (by linarith)
  have hlt : π / (M i j : ℝ) < π / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  linarith

end F8Lemmas

open F1

end Glue

end F24
