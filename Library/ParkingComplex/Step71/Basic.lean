/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB

@[expose] public section

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Vocab

noncomputable def ePlus {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1))

noncomputable def eMinus {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1))

noncomputable def eDim {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : ℕ :=
  ePlus cs w + eMinus cs w

end Vocab

end F71
