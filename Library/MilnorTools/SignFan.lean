/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SheetMemFacets
public import Library.MilnorTools.RfReflOfNotMem

@[expose] public section

/-!
# The sign law holds and the doubled cluster fan is complete

HAND PROOF. The sign law for the determinants of pairs of clusters is a theorem of the library (`SIGN1GAL.unitProof_SIGN1GAL`). By the implications proved before (the equivalences between the sign law, the unfolded doubled complex and the complete fan), it follows that the doubled complex of each irreducible system is unfolded, that its cones are a complete simplicial fan, and that the
formula for the traces holds. `unitProof_SIGN1FAN` is the conjunction. The file has no other argument.

FIDELITY. This is a support file. It states no printed result of the paper. There is no hypothesis on the type of the group; the group is irreducible.
-/

namespace SIGN1FAN

def UNIT_SIGN1FAN : Prop :=
  SIGFAN.SIGN1 ∧ F79.XiUnfoldedAll ∧ F74.XI ∧ SIGFAN.TRACES

end SIGN1FAN

theorem SIGN1FAN.unitProof_SIGN1FAN : SIGN1FAN.UNIT_SIGN1FAN := by
  have h : SIGFAN.SIGN1 := SIGN1GAL.unitProof_SIGN1GAL.1
  have U := SIGFAN.unitProof_SIGFAN
  exact ⟨h, U.1.mp h, U.2.1.mp h, U.2.2.1 h⟩
