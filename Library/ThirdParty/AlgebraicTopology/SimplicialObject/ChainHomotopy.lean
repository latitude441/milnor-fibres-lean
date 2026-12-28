/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialObject/ChainHomotopy.lean). -/

@[expose] public section

open CategoryTheory Opposite AlgebraicTopology

open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {X Y X' Y' : SimplicialObject C} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- If the families of two simplicial homotopies commute in degree `p` with a pair of morphisms
of simplicial objects, the induced chain homotopy components from degree `p` commute with the
induced chain maps. -/
lemma toChainHomotopy_hom_comm (H : Homotopy f g) (H' : Homotopy f' g') (u : X ⟶ X') (v : Y ⟶ Y')
    (p q : ℕ)
    (hu : ∀ i : Fin (p + 1), u.app (op ⦋p⦌) ≫ H'.h i = H.h i ≫ v.app (op ⦋p + 1⦌)) :
    ((alternatingFaceMapComplex C).map u).f p ≫ H'.toChainHomotopy.hom p q =
      H.toChainHomotopy.hom p q ≫ ((alternatingFaceMapComplex C).map v).f q := by
  rcases eq_or_ne (p + 1) q with rfl | h
  · simp [toChainHomotopy, Preadditive.comp_sum, Preadditive.sum_comp, hu]
  · simp [toChainHomotopy, h]

end CategoryTheory.SimplicialObject.Homotopy
