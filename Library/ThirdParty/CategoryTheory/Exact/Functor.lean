/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.CategoryTheory.Exact.Abelian
public import Library.ThirdParty.CategoryTheory.Exact.Opposite
public import Library.ThirdParty.CategoryTheory.Exact.Split
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/Functor.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace ExactStructure

variable {C : Type u₁} {D : Type u₂} {K : Type u₃}

variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

variable [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

/-- An additive functor is **conflation-exact** when it maps every conflation of the source exact
structure to a conflation of the target exact structure.
This is exactness relative to two chosen Quillen exact structures. It is deliberately distinct
from `CategoryTheory.exactFunctor`, the property of preserving finite limits and finite colimits. -/
structure IsConflationExact (E : ExactStructure C) (E' : ExactStructure D) (F : C ⥤ D)
    [F.Additive] : Prop where
  /-- The image under `F` of a distinguished conflation is distinguished. -/
  map_conflation : ∀ {S : ShortComplex C}, E.Conflation S → E'.Conflation (S.map F)

end ExactStructure

end TauCeti
