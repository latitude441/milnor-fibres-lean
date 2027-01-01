/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step47.Shared

@[expose] public section

/-!
# The sum formula for a class product

HAND PROOF. `c_e v = v - ∑ 2 B(α_i, v) α_i`, with the sum over the simple roots of colour `e`. These
roots are orthogonal to each other, so each reflection subtracts its own term. The statement is
taken from an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

namespace ResApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prod_apply16 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.prod_apply cs (F20.Glue.ofF16 χ) c v

end Internal

end ResApi

end F47
