/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Library.ThirdParty.CategoryTheory.Exact.KernelCokernelPair

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/ShortComplex/ShortExact.lean). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The second map in the kernel sequence of an epimorphism is an epimorphism. -/
instance epi_kernelSequence_g {X Y : C} (f : X ⟶ Y) [Epi f] :
    Epi (ShortComplex.kernelSequence f).g :=
  (inferInstance : Epi f)

/-- The kernel sequence of an epimorphism is short exact. -/
lemma kernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Epi f] :
    (ShortComplex.kernelSequence f).ShortExact :=
  { exact := ShortComplex.kernelSequence_exact _ }

/-- The first map in the cokernel sequence of a monomorphism is a monomorphism. -/
instance mono_cokernelSequence_f {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (ShortComplex.cokernelSequence f).f :=
  (inferInstance : Mono f)

section Comp

variable {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)

/-- The morphism of short complexes from `Y ⟶ Z ⟶ cokernel b` to
`cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` given by the cokernel projections of `a` and
`a ≫ b` and the identity of `cokernel b`. -/
noncomputable def cokernelSequenceToSnakeInputL₃ :
    ShortComplex.cokernelSequence b ⟶ (kernelCokernelCompSequence.snakeInput a b).L₃ where
  τ₁ := cokernel.π a
  τ₂ := cokernel.π (a ≫ b)
  τ₃ := 𝟙 _
  comm₁₂ := cokernel.π_desc _ _ _
  comm₂₃ := (cokernel.π_desc _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
lemma cokernelSequenceToSnakeInputL₃_τ₁ :
    (cokernelSequenceToSnakeInputL₃ a b).τ₁ = cokernel.π a := by
  rw [cokernelSequenceToSnakeInputL₃]

@[simp]
lemma cokernelSequenceToSnakeInputL₃_τ₂ :
    (cokernelSequenceToSnakeInputL₃ a b).τ₂ = cokernel.π (a ≫ b) := by
  rw [cokernelSequenceToSnakeInputL₃]

@[simp]
lemma cokernelSequenceToSnakeInputL₃_τ₃ : (cokernelSequenceToSnakeInputL₃ a b).τ₃ = 𝟙 _ := by
  rw [cokernelSequenceToSnakeInputL₃]

end Comp

end TauCeti

namespace CategoryTheory.ShortComplex

open Limits

/-- In a short exact sequence, the initial map is a split monomorphism exactly when the final
map is a split epimorphism. -/
theorem ShortExact.isSplitMono_f_iff_isSplitEpi_g {C : Type u} [Category.{v} C] [Preadditive C]
    [Balanced C] {S : ShortComplex C} (hS : S.ShortExact) :
    IsSplitMono S.f ↔ IsSplitEpi S.g := by
  constructor
  · intro hf
    exact (Splitting.ofExactOfRetraction S hS.exact
      (retraction S.f) (IsSplitMono.id S.f) hS.epi_g).isSplitEpi_g
  · intro hg
    exact (Splitting.ofExactOfSection S hS.exact
      (section_ S.g) (IsSplitEpi.id S.g) hS.mono_f).isSplitMono_f

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.ShortComplex
