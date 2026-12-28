/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Preadditive.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/EqToHom.lean). -/

public section

namespace CategoryTheory.Functor

/-- A functor sends morphisms which agree up to equalities of their endpoints to morphisms which
agree in the same way. -/
theorem map_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y X' Y' : C}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hX : X = X') (hY : Y = Y') (h : f ≍ f') :
    F.map f ≍ F.map f' := by
  subst hX hY
  rw [eq_of_heq h]

end CategoryTheory.Functor
