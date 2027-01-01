/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LabelsRest
public import Library.MilnorTools.PlanQmap
public import Library.MilnorTools.CellsLin
public import Library.MilnorTools.OneMirror

@[expose] public section

/-!
# The even levels: assembly of the steps

HAND PROOF. All the mathematics is in the theorems that the file quotes; the file has three deductions.

(1) `unitProof_CELLS`: for `m ≥ 1` even and an equivariant flat map `Q`, the cells of `Q` are open convex cones with sections (`CELLS`), contain no line
(`NOLINE`), one of them is the chamber (`CHAMBER`), and a half turn over a wall leads to one cell (`ONEWALL`). It follows from the theorem on the cells through
`OW.cells_of_E1`.

(2) `unitProof_LABELS`: in rank at least 2, if the period theorem holds in smaller rank, there is a labelling of the facets at each vertex by cells. It is
`labels_rest`, applied to the existence of `Q` and to (1).

(3) `even_of_rank2`: the period theorem at each even level follows from its rank two case, by `even_rest` with the existence of `Q`, the theorem on the cells
and `OW.onewall`.

FIDELITY. Support file: it states no printed result of a paper.
-/

set_option linter.style.longLine false

namespace EVEN

open F1 F16

theorem unitProof_CELLS : UNIT_CELLS := OW.cells_of_E1 CEL.unitProof_CELLS

theorem unitProof_LABELS : UNIT_LABELS := labels_rest EV6Q.unitProof_QMAP unitProof_CELLS

theorem even_of_rank2 (h9 : UNIT_RANK2) : UNIT_EVEN :=
  even_rest EV6Q.unitProof_QMAP (fun B W _ _ M _ _ cs hM χ m hm he Q hQ =>
    have hC := CEL.unitProof_CELLS B W M cs hM χ m hm he Q hQ
    ⟨hC, OW.onewall hM hm he hQ hC⟩) h9

end EVEN
