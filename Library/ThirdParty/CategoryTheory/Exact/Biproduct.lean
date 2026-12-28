/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Library.ThirdParty.CategoryTheory.Exact.ExactStructure
public import Library.ThirdParty.CategoryTheory.Limits.Shapes.Biproduct

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/Biproduct.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ExactStructure

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- Adjoining an identity map as the second summand preserves inflations.  This is E2 applied to
the biproduct pushout square. -/
theorem isInflation_biprod_id (E : ExactStructure C) {X Y : C} {i : X ⟶ Y}
    (hi : E.IsInflation i) (Z : C) :
    E.IsInflation (Limits.biprod.map i (𝟙 Z)) := by
  have sq : IsPushout (Limits.biprod.inl : X ⟶ X ⊞ Z) i
      (Limits.biprod.map i (𝟙 Z)) (Limits.biprod.inl : Y ⟶ Y ⊞ Z) :=
    isPushout_biprod_inl_map i Z
  exact E.isStableUnderCobaseChange_inflations.of_isPushout sq hi

end ExactStructure

end TauCeti
