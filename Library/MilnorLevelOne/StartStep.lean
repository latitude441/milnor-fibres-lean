/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.SeamExtension
public import Library.MilnorLevelOne.LastStep
public import Library.MilnorLevelOne.ScaledSections

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace LASTJ
open _root_.LASTJ hiding ext_closed goal_odd regk_start unit_asm
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN

/-- EXT with no hypothesis -/
theorem ext_closed : VTX.UNIT_EXT := SCAL.unitProof_EXT

theorem regk_start (h : REGKSEAM.UNIT_START) : VTX.UNIT_REGK := REGKSEAM.regk_of h REGKSEAM.unitProof_GENI

/-- the odd levels `m ≥ 3` from START alone -/
theorem goal_odd_start (h : REGKSEAM.UNIT_START) : GOAL fun m => Odd m ∧ 1 ≤ m := goal_odd (regk_start h) ext_closed
end LASTJ
end K1
