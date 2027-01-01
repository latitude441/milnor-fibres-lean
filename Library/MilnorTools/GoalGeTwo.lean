/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlaceVa
public import Library.MilnorTools.AtOfLnk
public import Library.MilnorTools.VrayVa
public import Library.MilnorTools.InAApply
public import Library.MilnorTools.StarsCover
public import Library.MilnorTools.PerRegOfHolFormm

@[expose] public section

/-!
# The period theorem at every level `m ≥ 2`, from two statements

HAND PROOF. `GOAL E` is the period theorem for every finite irreducible Coxeter group, every two-colouring and every level `m` in `E`.
1. `unit_asm`: the construction of the chart at a vertex is proved, by `VTX.unitProof_ASM` from the two analytic lemmas `TAUG.unitProof_TAUK` and `SEQU.unitProof_SEQ`.
2. `goal_odd`: for odd `m ≥ 3` the theorem `VTX.goal_odd_of_units` needs four inputs: the regular section at a vertex (`UNIT_REGK`), the extension of its correction term over the mirrors (`UNIT_EXT`), step 1, and the transport of a chart to the other vertices (`MOVEU.unitProof_MOVE`). The first two stay hypotheses here.
3. `goal_even`: for even `m` the theorem is `EVEN.unitProof_EVEN`, with no hypothesis.
4. `goal_ge_two`: each `m ≥ 2` is odd or even, so steps 2 and 3 together give all levels (`ge_two_of`).

FIDELITY. This is a support file. It states no printed result: `goal_odd` and `goal_ge_two` have the two hypotheses `UNIT_REGK` and `UNIT_EXT`, which later files prove.
-/

set_option linter.unusedVariables false

set_option linter.style.longLine false

open Topology Filter

namespace LASTJ

open ODDPLAN

/-- ASM with no hypothesis -/
theorem unit_asm : VTX.UNIT_ASM := VTX.unitProof_ASM TAUG.unitProof_TAUK SEQU.unitProof_SEQ

/-- **THE ODD LEVELS** `m ≥ 3` from REGK and EXT alone -/
theorem goal_odd (h1 : VTX.UNIT_REGK) (h2 : VTX.UNIT_EXT) : GOAL fun m => Odd m ∧ 2 ≤ m := VTX.goal_odd_of_units h1 h2 unit_asm MOVEU.unitProof_MOVE

/-- the even levels, no hypothesis -/
theorem goal_even : GOAL fun m => Even m ∧ 2 ≤ m := fun B W _ _ M _ _ cs hM χ m hm st hst => EVEN.unit_even_text.1 EVEN.unitProof_EVEN B W M cs hM χ m (by omega) hm.1 st hst

/-- **EVERY LEVEL** `m ≥ 2` from REGK and EXT alone -/
theorem goal_ge_two (h1 : VTX.UNIT_REGK) (h2 : VTX.UNIT_EXT) : GOAL fun m => 2 ≤ m := ge_two_of (goal_odd h1 h2) goal_even

end LASTJ

open scoped Manifold ContDiff
