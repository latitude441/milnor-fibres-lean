/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RankOneEx
public import Library.MilnorTools.LeOfExt
public import Library.MilnorTools.LinkedMv

@[expose] public section

/-!
# The odd levels, from the vertex charts alone

HAND PROOF. `goal_odd_pair` gives the period theorem at the odd levels `m ≥ 3` from three statements about the constructed belts: the case of rank one, a chart at each vertex, and the case of rank two.
1. Rank one is `unit_one_std`.
2. `rank2P_std`: in rank two, `rank2P_of` needs a base point for the group (`base_odd`) and the statement for all belts, which is `unitProof_RANK2_odd`. The extra property of the belts is not used.
3. So only the vertex charts (`UNIT_VERTEXP`) remain, and `goal_odd_of_vertexP` is the statement with this one hypothesis.

FIDELITY. This is a support file. It states no printed result: the existence of the vertex charts is a hypothesis of `goal_odd_of_vertexP`.
-/

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace ODDPLAN

/-- RANK2 for the constructed belts at the odd levels -/
theorem rank2P_std : UNIT_RANK2P IsStd fun m => Odd m ∧ 2 ≤ m :=
  rank2P_of IsStd (fun B W _ _ M _ _ cs hM h2 χ m hm => base_odd B W M cs hM h2 χ m hm.1) fun B W _ _ M _ _ cs hM h2 χ m hm => unitProof_RANK2_odd B W M cs hM h2 χ m hm.1

theorem goal_odd_of_vertexP (h4 : UNIT_VERTEXP IsStd fun m => Odd m ∧ 2 ≤ m) : GOAL fun m => Odd m ∧ 2 ≤ m := goal_odd_pair unit_one_std h4 rank2P_std

end ODDPLAN
