/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexStep
public import Library.MilnorLevelOne.VertexMove

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedVariables false
set_option linter.style.longLine false
open Topology Filter

namespace LASTJ
open _root_.LASTJ hiding goal_odd unit_asm
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN

/-- ASM with no hypothesis -/
theorem unit_asm : VTX.UNIT_ASM := VTX.unitProof_ASM TAUG.unitProof_TAUK SEQU.unitProof_SEQ

/-- **THE ODD LEVELS** `m ≥ 3` from REGK and EXT alone -/
theorem goal_odd (h1 : VTX.UNIT_REGK) (h2 : VTX.UNIT_EXT) : GOAL fun m => Odd m ∧ 1 ≤ m := VTX.goal_odd_of_units h1 h2 unit_asm MOVEU.unitProof_MOVE
end LASTJ
open scoped Manifold ContDiff

namespace LASTJ
open _root_.LASTJ hiding goal_odd unit_asm
open DN HEARTN FREEN SMCD
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open K1.ENDN
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
end LASTJ
end K1
