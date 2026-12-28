/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Library.ThirdParty.CategoryTheory.Exact.Biproduct
public import Library.ThirdParty.CategoryTheory.Exact.Opposite
public import Library.ThirdParty.CategoryTheory.Exact.Split
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/Bicartesian.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ExactStructure

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- The elementary triangular automorphism sending the graph of `-g` to the first biproduct
inclusion. -/
private noncomputable def graphIso {W Y : C} (g : W ⟶ Y) : W ⊞ Y ≅ W ⊞ Y where
  hom := biprod.desc (biprod.inl + g ≫ biprod.inr) biprod.inr
  inv := biprod.desc (biprod.inl - g ≫ biprod.inr) biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp
    · apply biprod.hom_ext <;> simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp
    · apply biprod.hom_ext <;> simp

/-- The graph map `(1, -g) : W ⟶ W ⊞ Y` is an inflation in every exact structure. -/
private theorem isInflation_graph (E : ExactStructure C) {W Y : C} (g : W ⟶ Y) :
    E.IsInflation (biprod.lift (𝟙 W) (-g)) := by
  apply E.isInflation_of_split_isInflation
  rw [split_isInflation_iff]
  exact ⟨Y, graphIso g, by simp [graphIso]⟩

/-- For a commutative square whose top map is an inflation, the first map `(f,-g)` of the
associated biproduct short complex is again an inflation. -/
private theorem isInflation_shortComplex_f (E : ExactStructure C)
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (sq : CommSq f g h i) (hf : E.IsInflation f) : E.IsInflation sq.shortComplex.f := by
  have hgraph : E.IsInflation (biprod.lift (𝟙 W) (-g)) := isInflation_graph E g
  have hsum : E.IsInflation (biprod.map f (𝟙 Y)) := E.isInflation_biprod_id hf Y
  have hfac : biprod.lift (𝟙 W) (-g) ≫ biprod.map f (𝟙 Y) =
      biprod.lift f (-g) := by
    apply biprod.hom_ext <;> simp
  change E.inflations (biprod.lift f (-g))
  rw [← hfac]
  exact E.isInflation_comp _ _ hgraph hsum

/-- The biproduct short complex associated to a pushout square of an inflation is a
conflation.
Its maps are `(f,-g) : W ⟶ X ⊞ Y` and `(h,i) : X ⊞ Y ⟶ Z`.  This is the
kernel--cokernel sequence underlying the bicartesian-square criterion. -/
theorem conflation_shortComplex_of_isPushout_of_isInflation (E : ExactStructure C)
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hf : E.IsInflation f) (hsq : IsPushout f g h i) :
    E.Conflation hsq.toCommSq.shortComplex := by
  let sq := hsq.toCommSq
  have hfirst : E.IsInflation sq.shortComplex.f := E.isInflation_shortComplex_f sq hf
  obtain ⟨Q, q, hq, hT⟩ :=
    (ConflationClass.isInflation_iff E.toConflationClass sq.shortComplex.f).mp hfirst
  let T := ShortComplex.mk sq.shortComplex.f q hq
  have hT' : E.Conflation T := by simpa [T] using hT
  have hpairT : IsKernelCokernelPair T := E.isKernelCokernelPair T hT'
  have hpushoutCokernel : IsColimit sq.cokernelCofork := hsq.isColimitCokernelCofork
  let e : Q ≅ Z :=
    IsColimit.coconePointUniqueUpToIso hpairT.gIsCokernel hpushoutCokernel
  have he : q ≫ e.hom = sq.shortComplex.g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hpairT.gIsCokernel hpushoutCokernel
      WalkingParallelPair.one
  exact E.conflation_of_iso (S := T) (T := sq.shortComplex)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
      (by dsimp [T]; rw [Category.id_comp, Category.comp_id])
      (by dsimp [T]; rw [Category.id_comp]; exact he.symm)) hT'

end ExactStructure

end TauCeti
