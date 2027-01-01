/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main

@[expose] public section

namespace CAP12CW

/-- `γ` is a Coxeter element: the product of all the simple reflections, each once, in some order. -/
def IsCoxElt {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) : Prop :=
  ∃ l : List B, l.Nodup ∧ (∀ i, i ∈ l) ∧ γ = (l.map cs.simple).prod

end CAP12CW
