/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.CategoryTheory.Exact.ExactStructure
public import Library.ThirdParty.CategoryTheory.Exact.BaseChange
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.Monomorphisms

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/Abelian.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive ZeroObject

universe v u

section Abelian

variable (C : Type u) [Category.{v} C] [Abelian C]

private def ConflationClass.abelian : ConflationClass C where
  Conflation S := S.ShortExact
  isKernelCokernelPair _ hS := IsKernelCokernelPair.of_shortExact hS
  isClosedUnderIsomorphisms := ⟨fun e h => ShortComplex.shortExact_of_iso e h⟩

variable {C}

private theorem isInflation_abelian_of_mono {X Y : C} (i : X ⟶ Y) [Mono i] :
    (ConflationClass.abelian C).IsInflation i := by
  refine (ConflationClass.isInflation_iff (ConflationClass.abelian C) i).mpr
    ⟨cokernel i, cokernel.π i, cokernel.condition i, ?_⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

private theorem isDeflation_abelian_of_epi {Y Z : C} (p : Y ⟶ Z) [Epi p] :
    (ConflationClass.abelian C).IsDeflation p := by
  refine (ConflationClass.isDeflation_iff (ConflationClass.abelian C) p).mpr
    ⟨kernel p, kernel.ι p, kernel.condition p, ?_⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance

private theorem isInflation_abelian_iff {X Y : C} (i : X ⟶ Y) :
    (ConflationClass.abelian C).IsInflation i ↔ Mono i := by
  constructor
  · intro hi
    obtain ⟨Z, p, zero, hS⟩ :=
      (ConflationClass.isInflation_iff (ConflationClass.abelian C) i).mp hi
    exact hS.mono_f
  · intro _
    exact isInflation_abelian_of_mono i

private theorem isDeflation_abelian_iff {Y Z : C} (p : Y ⟶ Z) :
    (ConflationClass.abelian C).IsDeflation p ↔ Epi p := by
  constructor
  · intro hp
    obtain ⟨X, i, zero, hS⟩ :=
      (ConflationClass.isDeflation_iff (ConflationClass.abelian C) p).mp hp
    exact hS.epi_g
  · intro _
    exact isDeflation_abelian_of_epi p

variable (C)

/-- The canonical exact structure on an abelian category `C`, whose conflations are the
short exact short complexes. -/
noncomputable def ExactStructure.abelian : ExactStructure C where
  toConflationClass := ConflationClass.abelian C
  isInflation_id X := isInflation_abelian_of_mono (𝟙 X)
  isDeflation_id X := isDeflation_abelian_of_epi (𝟙 X)
  isInflation_comp i j hi hj := by
    rw [isInflation_abelian_iff] at hi hj ⊢
    infer_instance
  isDeflation_comp p q hp hq := by
    rw [isDeflation_abelian_iff] at hp hq ⊢
    infer_instance
  hasPushouts_inflations := by
    infer_instance
  isStableUnderCobaseChange_inflations := {
    of_isPushout := fun sq hf => by
      have hmono : (MorphismProperty.monomorphisms C) _ :=
        (isInflation_abelian_iff _).mp hf
      have hinst : (MorphismProperty.monomorphisms C).IsStableUnderCobaseChange :=
        inferInstance
      have hk : (MorphismProperty.monomorphisms C) _ :=
        hinst.of_isPushout sq hmono
      exact (isInflation_abelian_iff _).mpr hk
  }
  hasPullbacks_deflations := by
    infer_instance
  isStableUnderBaseChange_deflations := {
    of_isPullback := fun sq hg => by
      have hepi : (MorphismProperty.epimorphisms C) _ :=
        (isDeflation_abelian_iff _).mp hg
      have hinst : (MorphismProperty.epimorphisms C).IsStableUnderBaseChange :=
        inferInstance
      have hh : (MorphismProperty.epimorphisms C) _ :=
        hinst.of_isPullback sq hepi
      exact (isDeflation_abelian_iff _).mpr hh
  }

namespace ExactStructure

variable {C}

/-- The conflations of the canonical exact structure on an abelian category are the
short exact short complexes. -/
@[simp]
theorem abelian_conflation (S : ShortComplex C) :
    (ExactStructure.abelian C).Conflation S ↔ S.ShortExact :=
  Iff.rfl

/-- A morphism in an abelian category is an inflation of the canonical exact structure if and
only if it is a monomorphism. -/
@[simp]
theorem abelian_isInflation_iff {X Y : C} (i : X ⟶ Y) :
    (ExactStructure.abelian C).IsInflation i ↔ Mono i :=
  isInflation_abelian_iff i

/-- A morphism in an abelian category is a deflation of the canonical exact structure if and
only if it is an epimorphism. -/
@[simp]
theorem abelian_isDeflation_iff {Y Z : C} (p : Y ⟶ Z) :
    (ExactStructure.abelian C).IsDeflation p ↔ Epi p :=
  isDeflation_abelian_iff p

/-- In an abelian category, every monomorphism `i : X ⟶ Y` yields a canonical conflation
`X ⟶ Y ⟶ cokernel i`. -/
theorem abelian_conflation_of_mono {X Y : C} (i : X ⟶ Y) [Mono i] :
    (ExactStructure.abelian C).Conflation
      (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)) :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

/-- In an abelian category, every epimorphism `p : Y ⟶ Z` yields a canonical conflation
`kernel p ⟶ Y ⟶ Z`. -/
theorem abelian_conflation_of_epi {Y Z : C} (p : Y ⟶ Z) [Epi p] :
    (ExactStructure.abelian C).Conflation
      (ShortComplex.mk (kernel.ι p) p (kernel.condition p)) :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance

end ExactStructure

end Abelian

end TauCeti
