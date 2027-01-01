/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere

@[expose] public section

/-!
# The products of one colour

HAND PROOF. The product `c_b` of the simple reflections of one colour `b` acts by `c_b v = v - ∑ 2 B(α_i, v) α_i`, with the sum over the nodes `i` of
this colour, and `c_b² = 1`. The simple roots of one colour are orthogonal, so the reflections commute. Both facts are proved in an earlier file, and
here they are only restated in the notation that is needed.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F50

namespace LemmaD

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Internal

open Classical

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : Bicolouring cs)

theorem prod_apply_eq (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' _ (F16.Glue.toF9 χ) b v

theorem prod_mul_self_eq (b : Bool) : χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' _ (F16.Glue.toF9 χ) b

end Internal

end LemmaD

end F50
