/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step32.Main

@[expose] public section

/-!
# A negative simple root is almost positive

HAND PROOF. The only statement, `negSimple_mem`, says that `-α_k` is an almost positive root. This is the second case of the definition: an almost
positive root is a positive root or the negative of a simple root.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace CoconnApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem negSimple_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (k : B) :
    -simpleRoot k ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inr ⟨k, rfl⟩)

end Internal

end CoconnApi

end F49
