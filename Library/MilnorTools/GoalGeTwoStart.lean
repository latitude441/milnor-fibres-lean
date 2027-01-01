/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GoalGeTwo
public import Library.MilnorTools.RegBall
public import Library.MilnorTools.SmulSimple

@[expose] public section

/-!
# The period theorem at every level `m ≥ 2`, from the start value alone

HAND PROOF. `goal_ge_two` gives the period theorem for all `m ≥ 2` from two statements, `UNIT_REGK` and `UNIT_EXT`.
1. `ext_closed`: `UNIT_EXT` is a theorem (`SCAL.unitProof_EXT`).
2. `regk_start`: `UNIT_REGK` follows from the start value of the section on the tube, with its walls and its seed (`UNIT_START`), by `REGKSEAM.regk_of` and the general step `REGKSEAM.unitProof_GENI`.
3. `goal_ge_two_start` puts 1 and 2 into `goal_ge_two`.

FIDELITY. This is a support file. It states no printed result: `goal_ge_two_start` still has the hypothesis `UNIT_START`, which a later file proves.
-/

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace LASTJ

open ODDPLAN

/-- EXT with no hypothesis -/
theorem ext_closed : VTX.UNIT_EXT := SCAL.unitProof_EXT

theorem regk_start (h : REGKSEAM.UNIT_START) : VTX.UNIT_REGK := REGKSEAM.regk_of h REGKSEAM.unitProof_GENI

/-- every level `m ≥ 2` from START alone -/
theorem goal_ge_two_start (h : REGKSEAM.UNIT_START) : GOAL fun m => 2 ≤ m := goal_ge_two (regk_start h) ext_closed

end LASTJ
