/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Module.ULift
public import Mathlib.RingTheory.Finiteness.Defs
public import Library.ThirdParty.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.RingTheory.Finiteness.Small

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Category/ModuleCat/ULift.lean). -/

public section

noncomputable section

open CategoryTheory Limits

universe u v w w'

namespace ModuleCat

variable {R : Type v} [Ring R]

/-- Restricting the scalars of an `R`-module `M`, viewed as a `ULift.{u} R`-module via
`ULift.module`, along `ULift.up : R →+* ULift.{u} R` recovers `M` as an `R`-module. -/
def restrictScalarsUliftIso (M : Type w) [AddCommGroup M] [Module R M] :
    (restrictScalars.{w} ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
      (of (ULift.{u} R) M) ≅ of R M :=
  LinearEquiv.toModuleIso
    { __ := AddEquiv.refl M
      map_smul' := fun _ _ ↦ rfl }

/-- Evaluating the forward map of `ModuleCat.restrictScalarsUliftIso` is the identity on `M`. -/
@[simp]
theorem restrictScalarsUliftIso_hom_apply (M : Type w) [AddCommGroup M] [Module R M] (m : M) :
    (restrictScalarsUliftIso.{u} (R := R) M).hom m = m :=
  (rfl)

/-- Evaluating the inverse map of `ModuleCat.restrictScalarsUliftIso` is the identity on `M`. -/
@[simp]
theorem restrictScalarsUliftIso_inv_apply (M : Type w) [AddCommGroup M] [Module R M] (m : M) :
    (restrictScalarsUliftIso.{u} (R := R) M).inv m = m :=
  (rfl)

/-- A module is projective exactly when its universe lift `ModuleCat.of R (ULift M)` is, when the
ring is small in the universe of the module. The lift is stated in the form `simp` puts
`(uliftFunctor R).obj M` in. -/
@[simp]
theorem projective_ulift_iff [Small.{w} R] (M : ModuleCat.{w} R) :
    Projective (ModuleCat.of R (ULift.{w'} M)) ↔ Projective M :=
  ⟨fun h ↦ (uliftFunctor.{w'} R).projective_of_map_projective h,
    fun h ↦ (uliftFunctor.{w'} R).projective_obj_of_projective h⟩

/-- A module is injective exactly when its universe lift `ModuleCat.of R (ULift M)` is, when the
ring is small in the universe of the module. The lift is stated in the form `simp` puts
`(uliftFunctor R).obj M` in. -/
@[simp]
theorem injective_ulift_iff [Small.{w} R] (M : ModuleCat.{w} R) :
    Injective (ModuleCat.of R (ULift.{w'} M)) ↔ Injective M :=
  ⟨fun h ↦ (uliftFunctor.{w'} R).injective_of_map_injective h,
    fun h ↦ (uliftFunctor.{w'} R).injective_obj_of_injective h⟩

/-- For modules in the universe of the scalar ring, the universe lift preserves limits
indexed in the target universe. This applies to matching families on large sites. -/
noncomputable instance (priority := 100) uliftFunctor_preservesLimitsOfSize :
    PreservesLimitsOfSize.{w', max v w} (uliftFunctor.{w, v} R) where
  preservesLimitsOfShape := by
    intro J _
    have : PreservesLimitsOfShape J (uliftFunctor.{w, v} R ⋙ forget _) :=
      preservesLimitsOfShape_of_natIso (uliftFunctorForgetIso.{w} R).symm
    have : ReflectsLimitsOfShape J (forget (ModuleCat.{max v w} R)) :=
      ⟨by intro K; exact reflectsLimit_of_reflectsIsomorphisms K _⟩
    exact preservesLimitsOfShape_of_reflects_of_preserves (uliftFunctor.{w, v} R) (forget _)

/-- The universe lift of modules preserves filtered colimits indexed in the universe of its
source. -/
instance uliftFunctor_preservesFilteredColimitsOfSize :
    PreservesFilteredColimitsOfSize.{w', w'} (uliftFunctor.{w, w'} R) where
  preserves_filtered_colimits J _ _ := by
    have : PreservesColimitsOfShape J (uliftFunctor.{w, w'} R ⋙ forget _) :=
      preservesColimitsOfShape_of_natIso (uliftFunctorForgetIso.{w} R).symm
    have : PreservesFilteredColimitsOfSize.{w', w'} (forget (ModuleCat.{max w' w} R)) :=
      preservesFilteredColimitsOfSize_shrink.{w', max w' w, w', max w' w} _
    have : ReflectsColimitsOfShape J (forget (ModuleCat.{max w' w} R)) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves (uliftFunctor.{w, w'} R) (forget _)

end ModuleCat

end
