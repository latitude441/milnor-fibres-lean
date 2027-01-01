/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FlipChain
public import Library.MilnorLevelOne.StartStep
public import Library.MilnorLevelOne.BeltSeeds
public import Library.MilnorLevelOne.WallCrossing
public import Library.MilnorLevelOne.WallExit

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1

namespace MPO
open _root_.MPO hiding start unitProof_CHN unitProof_XIT wall
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_LAB2 UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_LAB2 unitProof_XI
open K1.RSTART
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd
open K1.ODDPLAN

theorem wall : UNIT_WALL :=
  WALLN.wall_of ENDSEC.unitProof_END KAPU.unitProof_KAP CNTU.unitProof_CNT unitProof_CHN unitProof_XIT WALLX.unitProof_XIO

theorem start : REGKSEAM.UNIT_START :=
  start_of unitProof_HUB SECTU.unitProof_SECT wall SEEDU.unitProof_SEED

theorem period_odd : GOAL fun m => Odd m ∧ 1 ≤ m := LASTJ.goal_odd_start start
end MPO
end K1
