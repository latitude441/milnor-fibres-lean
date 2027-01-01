/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.MemFacFalse
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.ZpwImageZero

@[expose] public section

/-!
# The dihedral matrix of the bond `m` is irreducible and its Coxeter element has the order `m`

HAND PROOF. Let `m ≥ 3`. The system with two nodes and the bond `m` has a dihedral frame (`P6DIHBR.exists_frame`): coordinates in which the labels are on a cycle and the Coxeter element is a rotation of this cycle. The two nodes are joined, so the matrix is irreducible (`P6DIHBR.irr`), and the frame gives the order `m` of the Coxeter element (`P6DIHBR.order_eq'`). `irrm` puts the two facts
together for the matrix `I₂(m)` of Mathlib, whose parameter is `m - 2`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANEXB

open F1 F16 F74 FANCHAR

open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section Two

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem irrm {m : ℕ} (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) : IsIrreducible (CoxeterMatrix.I (m - 2)) ∧ χ.order = m := by
  obtain ⟨F⟩ := P6DIHBR.exists_frame hm cs χ
  exact ⟨P6DIHBR.irr F, P6DIHBR.order_eq' F⟩

variable (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true)

include h0 h1

end Two

end FANEXB
