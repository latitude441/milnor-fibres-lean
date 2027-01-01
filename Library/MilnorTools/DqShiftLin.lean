/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ClsOfEq
public import Library.MilnorTools.VertData
public import Library.MilnorTools.ChiDSimple
public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# Chains of tilts in two notations, and the matrix of the simple collection

HAND PROOF. (1) `fch_chn`, `chn_fch`: a chain of tilts that carries the linear map of its steps gives a chain without the map, and each chain without the map
can be given one. Both are inductions on the chain; a step of one kind is a step of the other. (2) `vM_simple`: the dimension of `Hom(S_i, S_j[1])` is the
number of the arrows from `j` to `i`. So the exchange matrix that the simple objects define is the exchange matrix of the quiver.

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace INTERVAL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

open VIII10C.DG (DQ IsSimpleAt)

section Skel

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem chn_fch {P : (B → DQ B) → Prop} {Y Z : B → DQ B} {φ : (B → ℝ) → (B → ℝ)} (h : SKEL.Chn P Y Z φ) : FCh P Y Z := by
  induction h with
  | refl h => exact .base h
  | step _ hk h ih => exact .step _ ih hk h

theorem fch_chn {P : (B → DQ B) → Prop} {Y Z : B → DQ B} (h : FCh P Y Z) : ∃ φ, SKEL.Chn P Y Z φ := by
  induction h with
  | base h => exact ⟨_, .refl h⟩
  | step k _ hk h ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨_, .step hφ hk h⟩

theorem vM_simple (h : SKEL.K3b B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) (i j : B) : vM S i j = VIII10C.quivM B i j := by
  have h1 : ∀ i j, Module.finrank ℂ (S i ⟶ (S j)⟦(1:ℤ)⟧) = Fintype.card (j ⟶ i) := fun i j => by simpa using h.2.2 S hS i j 1
  rw [vM, h1, h1, VIII10C.quivM]

end Skel

end INTERVAL
