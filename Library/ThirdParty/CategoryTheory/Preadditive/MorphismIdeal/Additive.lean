/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.CategoryTheory.Preadditive.MorphismIdeal.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Preadditive/MorphismIdeal/Additive.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

namespace MorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C] (I : MorphismIdeal C)

/-- A quotient by a morphism ideal has a zero object whenever the original category does. -/
instance [HasZeroObject C] : HasZeroObject I.Quotient :=
  Functor.hasZeroObject_of_additive I.quotientFunctor

/-- Finite biproducts descend to the quotient by a morphism ideal. -/
noncomputable instance [HasFiniteProducts C] : HasFiniteBiproducts I.Quotient := by
  let := Functor.hasFiniteProducts_of_additive_of_essSurj I.quotientFunctor
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- Binary biproducts descend even without a zero object in the original category. -/
noncomputable instance [HasBinaryProducts C] : HasBinaryBiproducts I.Quotient where
  has_binary_biproduct X Y := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    let := HasBinaryBiproducts.of_hasBinaryProducts (C := C)
    let := preservesBinaryBiproducts_of_preservesBiproducts I.quotientFunctor
    exact Functor.hasBinaryBiproduct_of_preserves I.quotientFunctor X Y

end MorphismIdeal

end TauCeti
