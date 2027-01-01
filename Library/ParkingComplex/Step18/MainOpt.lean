/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi

@[expose] public section

/-!
# The stabilizer of a face is the product of its factors

HAND PROOF. A presentation of the stabilizer of a face `σ` of `CPF(W)` gives irreducible Coxeter
groups `P_1, …, P_r` with homomorphisms to `W`. The product map from `P_1 × … × P_r` to `W` is
injective, and its image is the stabilizer of `σ`. The proof is in the file `OptApi` of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F18

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem pelt_injective_range {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (h : IsParaPres cs χ σ pres) :
    Function.Injective (pelt pres) ∧ Set.range (pelt pres) = (stabF cs σ : Set W) := by
  exact OptApi.pelt_injective_range cs χ σ pres h

end F18
