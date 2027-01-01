/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step48.Ao2
public import Library.ParkingComplex.Step48.Subw
public import Library.ParkingComplex.Step48.Facet
public import Library.ParkingComplex.Step48.Edge
public import Library.ParkingComplex.Step48.Fc
public import Library.ParkingComplex.Step48.Gamma

@[expose] public section

/-!
# Facets of the noncrossing complex: collected statement

HAND PROOF. The theorem `facet` repeats `Facet.facet`: a face `f` of the noncrossing complex has at most `n` elements, and it has `n` elements exactly
when the ordered product of its reflections is the Coxeter element `c`. The proof is there: `ℓ_T(u) = |f|` and `ℓ_T(u⁻¹ c) = n - |f|`, which is `0`
only for `u = c`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem facet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaJV χ) :
    f.card ≤ Fintype.card B ∧ (f.card = Fintype.card B ↔ jvProd χ f = χ.prod true * χ.prod false) := by
  exact Facet.facet cs χ f hf

end OPT

end F48
