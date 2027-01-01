/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RankMapField
public import Library.MilnorTools.RowTToNMul
public import Library.ParkingComplex.Step59.BaseApi
public import Mathlib
public import Library.MilnorTools.RotToPMul
public import Library.MilnorTools.CJCoordOther

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace TWLEV

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- `δ` keeps the Coxeter matrix and the colours -/
def Keeps {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (δ : Equiv.Perm B) : Prop :=
  (∀ i i', M (δ i) (δ i') = M i i') ∧ ∀ i, χ.colour (δ i) = χ.colour i

end TWLEV

set_option maxHeartbeats 400000

set_option maxHeartbeats 800000

set_option maxHeartbeats 800000

set_option maxHeartbeats 800000

set_option maxHeartbeats 800000

set_option maxHeartbeats 800000

set_option maxHeartbeats 400000
