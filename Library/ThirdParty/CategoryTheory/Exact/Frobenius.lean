/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.CategoryTheory.Exact.Injective

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/Frobenius.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

namespace ExactStructure

/-- A Frobenius exact structure has enough relative projectives and injectives, and these two
classes of objects coincide. -/
structure IsFrobenius (E : ExactStructure C) : Prop where
  /-- Every object admits a relative projective presentation. -/
  enoughProjectives : E.EnoughProjectives
  /-- Every object admits a relative injective presentation. -/
  enoughInjectives : E.EnoughInjectives
  /-- The relatively projective objects are exactly the relatively injective objects. -/
  projective_iff_injective : ∀ X : C, E.isProjective X ↔ E.isInjective X

namespace IsFrobenius

variable {E : ExactStructure C} (hE : E.IsFrobenius)

/-- In a Frobenius exact structure, relative injectivity is equivalent to relative projectivity. -/
@[simp]
theorem injective_iff_projective (hE : E.IsFrobenius) (X : C) :
    E.isInjective X ↔ E.isProjective X :=
  (IsFrobenius.projective_iff_injective hE X).symm

/-- In a Frobenius exact structure, the middle term of any relative injective presentation is
relatively projective. -/
theorem isProjective_I (hE : E.IsFrobenius) {X : C} (P : E.InjectivePresentation X) :
    E.isProjective P.I :=
  (hE.projective_iff_injective P.I).mpr P.isInjective

end IsFrobenius

end ExactStructure

end TauCeti
