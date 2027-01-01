/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt

@[expose] public section

/-!
# The Coxeter element has no fixed vector

HAND PROOF. For the bipartite Coxeter element `c` of a finite Coxeter group the map `1 - c` is
bijective on the geometric representation, and the vector `x_a` satisfies `x_a - c x_a = a`. The
proof is in the file `Opt` of this folder: `c` fixes only `0`, so `1 - c` is injective, and the
space has finite dimension.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  exact Opt.one_sub_cox_bijective cs χ

end OPT

end F16
