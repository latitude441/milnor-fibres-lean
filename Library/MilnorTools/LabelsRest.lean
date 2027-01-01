/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LabelsOfLoc
public import Library.MilnorTools.ShWinInj
public import Library.MilnorTools.NearRoot
public import Library.MilnorTools.CellSmul
public import Library.MilnorTools.HypDense
public import Library.MilnorTools.ExpDivPow

@[expose] public section

/-!
# Even levels: the labels, and the end of the argument from three hypotheses

HAND PROOF. Both theorems put earlier results together. `labels_rest`: if the equivariant flat map exists (`UNIT_QMAP`) and its cells have the properties of `UNIT_CELLS` (open convex cones with a section, no line in a cell, the chamber, one neighbour at each wall), then
each vertex has a bijection from the facets that contain it to the cells that have its ray in the closure. This is `labels_closes`, applied with the three proved facts on the links of the vertices, on the normal form at a vertex and on the vertex of each cell.
`even_rest`: suppose that the flat map exists, that its cells are open convex cones with a section and with one neighbour at each wall, and that the statement in rank two holds. The other two properties of the cells follow (`EV6.cells_join`), so the labels exist by
`labels_rest`, and `plan_closes` gives the period theorem at each even level: the labels do not change under a flip and along a belt, so they agree on each facet, a cell belongs to each facet, and the cells glue.

FIDELITY. A support file. It states no printed result. Both theorems are conditional: the existence of the flat map, the properties of the cells and the case of rank two are hypotheses here, and other files prove them.
-/

set_option linter.style.longLine false

namespace EVEN

open F1 F16

theorem labels_rest (h0 : UNIT_QMAP) (h1 : UNIT_CELLS) : UNIT_LABELS := labels_closes h0 h1 LINKM.unit_linkm NFORM.unitProof_NFV EV6.unitProof_HASV

theorem even_rest (h0 : UNIT_QMAP)
    (h14 : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
      ∀ Q, IsQ cs χ m Q → CELLS cs Q ∧ ONEWALL cs Q)
    (h9 : UNIT_RANK2) : UNIT_EVEN :=
  have h1 : UNIT_CELLS := EV6.cells_join h14
  plan_closes h0 h1 (labels_rest h0 h1) unitProof_FLIPKEEP BLT.unitProof_BELT h9 unitProof_FACECELL unitProof_GLUE

end EVEN
