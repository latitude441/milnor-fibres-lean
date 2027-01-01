/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step39.Basic

@[expose] public section

namespace F62

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def swapChi {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour := fun i => !χ.colour i
  comm := fun i j h => χ.comm i j (Bool.not_inj h)

noncomputable def negPt (v : CPFVtx B) : CPFVtx B :=
  ⟨v.root, -v.pt⟩

end Defs

def qSwap (Q : CoxFactor) : CoxFactor :=
  { Q with chi := swapChi Q.chi }

end F62
