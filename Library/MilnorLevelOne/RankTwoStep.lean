/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.PackageStep
public import Library.MilnorLevelOne.RankTwoTubes

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace ODDPLAN
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_of_vertexP goal_odd_pair goal_pkg plan_pkg rank2P_std unitProof_RANK2_odd

/-- RANK2 for the constructed belts at the odd levels -/
theorem rank2P_std : UNIT_RANK2P IsStd fun m => Odd m ∧ 1 ≤ m :=
  rank2P_of IsStd (fun B W _ _ M _ _ cs hM h2 χ m hm => base_odd B W M cs hM h2 χ m hm.1) fun B W _ _ M _ _ cs hM h2 χ m hm => unitProof_RANK2_odd B W M cs hM h2 χ m hm.1

/-- **The rank one step, the weak form**: VERTEX for the constructed belts, with the package for the smaller ranks as hypothesis. -/
theorem unit_one_std : UNIT_ONE IsStd fun m => Odd m ∧ 1 ≤ m := by
  intro B W _ _ M _ _ cs h1 χ m hm st hst
  obtain ⟨b⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  exact ONEP.one_pkg (b := b) (fun i => Fintype.card_le_one_iff.1 h1.le i b) hst (by omega) hm.1 IsStd fun R Hb h => absurd h (by omega)

/-- one open unit, the weak form -/
theorem goal_odd_of_vertexP (h4 : UNIT_VERTEXP IsStd fun m => Odd m ∧ 1 ≤ m) : GOAL fun m => Odd m ∧ 1 ≤ m := goal_odd_pair unit_one_std h4 rank2P_std
end ODDPLAN
end K1
