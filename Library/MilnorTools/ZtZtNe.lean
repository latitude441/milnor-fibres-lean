/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BiUnionMapAtomEmb
public import Library.ParkingComplex.Step78.FanPlug
public import Library.ParkingComplex.Step76.CertSound

@[expose] public section

namespace FUSSA1

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- The vertex map of multiplication by `ζ = exp(πi/L)`, `L = mh + 2`: `(1, v) ↦ (2, v)` and `(2, v) ↦ (1, R^(L-1) v)`. -/
noncomputable def zt {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    Cop Bool (FussVtx B) → Cop Bool (FussVtx B)
  | ⟨false, v⟩ => ⟨true, v⟩
  | ⟨true, v⟩ => ⟨false, (fuR χ m)^[m * χ.order + 1] v⟩

end FUSSA1
