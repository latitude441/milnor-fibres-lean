/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step47.Shared

@[expose] public section

/-!
# A diagram automorphism keeps each level

HAND PROOF. Let `δ` be a permutation of the simple roots that keeps the matrix and the colours. It
maps the set of the negatives of the white simple roots and the set of the black simple roots to
themselves; these are the levels `0` and `1`. It commutes with `R`, and `R` maps the level `i` onto
the level `i + 2` of the definition. So `δ` maps each level onto itself, by induction.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

namespace DiagApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem diag_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    ∀ i, Finsupp.mapDomain δ '' lev χ i = lev χ i := by
  refine Shared.image_lev_of_comm χ (Finsupp.mapDomain δ) (Shared.l0_rphi cs χ δ hδM hδc) ?_ ?_
  · rw [Shared.lev_zero]
    exact Shared.l0_negSimple cs χ δ hδM hδc false
  · rw [Shared.lev_one]
    ext b
    constructor
    · rintro ⟨a, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨δ j, (hδc j).trans hj, Shared.mapDomain_simpleRoot δ j⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨simpleRoot (δ.symm j), ⟨δ.symm j, ?_, rfl⟩, ?_⟩
      · have h := hδc (δ.symm j)
        rw [Equiv.apply_symm_apply] at h
        rw [← h]
        exact hj
      · rw [Shared.mapDomain_simpleRoot, Equiv.apply_symm_apply]

end Exports

end DiagApi

end F47
