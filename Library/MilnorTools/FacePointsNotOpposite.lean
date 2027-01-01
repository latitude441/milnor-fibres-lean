/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.ParkingComplex.Step2.Basic

@[expose] public section

namespace P5P63

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The colour of `J(F)`: white (`false`) for `F = S`, black (`true`) for `F = SR`. -/
def jcol : Refl → Bool
  | Refl.S => false
  | Refl.SR => true

end P5P63
