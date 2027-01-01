/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# The product of the factors is the stabiliser

HAND PROOF. Let a presentation of the stabiliser of a face `σ` as a product of factors be given. The map `pelt` multiplies the images of the elements
of the factors. The two statements say that this map is injective and that its image is the stabiliser of `σ`. Both are the two halves of one theorem
of an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Shared

section Group

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem range_pelt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) : Set.range (pelt pres) = (stabF cs σ : Set W) :=
  (F18.pelt_injective_range cs χ σ pres hP).2

theorem pelt_injective (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B))
    (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) : Function.Injective (pelt pres) :=
  (F18.pelt_injective_range cs χ σ pres hP).1

end Group

end Shared

end F53
