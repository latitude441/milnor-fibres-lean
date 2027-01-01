/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.LevelPort
public import MilnorFibres.ShortProofs.PeriodAppendix
public import MilnorFibres.ShortProofs.PeriodAllLevels
public import MilnorFibres.ShortProofs.CriterionPrinted
public import MilnorFibres.ShortProofs.LevelOneTypes
public import MilnorFibres.ShortProofs.EmbeddedRetract

@[expose] public section

/-!
# The period theorem in the form of the library, for every level `m ≥ 1`
-/
-- No time limit in this file: the proofs put long terms of other modules together.
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Statements for `m ≥ 1` that are put together by hand from the modules `K1.*`. -/
namespace LV1
/-- the period theorem in the form `GOAL`, for every level `m ≥ 1` -/
theorem MPO.period : ODDPLAN.GOAL fun m => 1 ≤ m := by
  intro B W _ _ M _ _ cs hM χ m hm st hst
  rcases Nat.even_or_odd m with h | h
  · exact LASTJ.goal_even B W M cs hM χ m ⟨h, by obtain ⟨k, hk⟩ := h; omega⟩ st hst
  · exact K1.LASTJ.goal_odd (K1.LASTJ.regk_start K1.MPO.start) K1.LASTJ.ext_closed B W M cs hM χ m ⟨h, hm⟩ st hst
end LV1
