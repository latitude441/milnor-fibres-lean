/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Library.ThirdParty.Algebra.Category.ModuleCat.Colimits

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Category/ModuleCat/FilteredColimits.lean). -/

public noncomputable section

open CategoryTheory Limits

namespace ModuleCat

universe u v

/-- Forgetting modules preserves filtered colimits with no constraint between the ring universe
and the module universe. -/
instance forget_preservesFilteredColimits (R : Type v) [Ring R] :
    PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{u} R)) where
  preserves_filtered_colimits _ _ _ :=
    Limits.comp_preservesColimitsOfShape
      (CategoryTheory.forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})

end ModuleCat

namespace TauCeti.ModuleCat

section Bilinear

open IsFiltered _root_.ModuleCat

universe u v w

variable {R : Type*} [CommRing R] {J : Type u} [Category.{w} J] [IsFilteredOrEmpty J]
  {M N P : J ⥤ _root_.ModuleCat.{v} R} (μ : ∀ j, M.obj j →ₗ[R] N.obj j →ₗ[R] P.obj j)
  (hμ : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : M.obj j) (y : N.obj j),
    μ k ((M.map f).hom x) ((N.map f).hom y) = (P.map f).hom (μ j x y))

omit [IsFilteredOrEmpty J] in
include hμ in
/-- Moving the product of two elements along `α : l ⟶ l'` is the product of the moved elements. -/
private lemma μ_map_comp_map_comp {j k l l' : J} (f : j ⟶ l) (g : k ⟶ l) (α : l ⟶ l')
    (x : M.obj j) (y : N.obj k) :
    μ l' ((M.map (f ≫ α)).hom x) ((N.map (g ≫ α)).hom y) =
      (P.map α).hom (μ l ((M.map f).hom x) ((N.map g).hom y)) := by
  rw [M.map_comp, N.map_comp, _root_.ModuleCat.hom_comp, _root_.ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, hμ]

include hμ in
/-- The image in the colimit of the product of two elements, after moving them to a common later
member of the diagram, does not depend on that member. -/
private lemma colimit_ι_μ_eq [HasColimit P] {j k l l' : J} (f : j ⟶ l) (g : k ⟶ l)
    (f' : j ⟶ l') (g' : k ⟶ l') (x : M.obj j) (y : N.obj k) :
    (colimit.ι P l).hom (μ l ((M.map f).hom x) ((N.map g).hom y)) =
      (colimit.ι P l').hom (μ l' ((M.map f').hom x) ((N.map g').hom y)) := by
  obtain ⟨s, α, β, hf, hg⟩ := bowtie f f' g g'
  rw [← colimit.w P α, ← colimit.w P β, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← μ_map_comp_map_comp μ hμ, ← μ_map_comp_map_comp μ hμ, hf, hg]

/-- The product of an element of `M j` and an element of `N k`, computed at the chosen common
later member `max j k` and mapped to the colimit of `P`. -/
private noncomputable def colimitPairing [HasColimit P] (j k : J) :
    M.obj j →ₗ[R] N.obj k →ₗ[R] ↑(colimit P) :=
  ((μ (max j k)).compl₁₂ (M.map (leftToMax j k)).hom (N.map (rightToMax j k)).hom).compr₂
    (colimit.ι P (max j k)).hom

include hμ in
private lemma colimitPairing_apply [HasColimit P] {j k l : J} (f : j ⟶ l) (g : k ⟶ l)
    (x : M.obj j) (y : N.obj k) :
    colimitPairing μ j k x y = (colimit.ι P l).hom (μ l ((M.map f).hom x) ((N.map g).hom y)) :=
  colimit_ι_μ_eq μ hμ _ _ f g x y

include hμ in
/-- For a fixed element of `M j`, its products with the elements of the colimit of `N`. -/
private noncomputable def colimitMap₂Aux [HasColimit N] [HasColimit P] (j : J) :
    M.obj j →ₗ[R] ↑(colimit N) →ₗ[R] ↑(colimit P) :=
  (colimit.desc N
    { pt := .of R (M.obj j →ₗ[R] ↑(colimit P))
      ι :=
        { app k := _root_.ModuleCat.ofHom (colimitPairing μ j k).flip
          naturality k k' g := by
            refine _root_.ModuleCat.hom_ext (LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_)
            dsimp
            rw [colimitPairing_apply μ hμ (leftToMax j k') (rightToMax j k') x,
              colimitPairing_apply μ hμ (leftToMax j k') (g ≫ rightToMax j k') x y, N.map_comp,
              _root_.ModuleCat.hom_comp, LinearMap.comp_apply] } }).hom.flip

private lemma colimitMap₂Aux_apply [HasColimit N] [HasColimit P] (j k : J) (x : M.obj j)
    (y : N.obj k) :
    colimitMap₂Aux μ hμ j x ((colimit.ι N k).hom y) = colimitPairing μ j k x y := by
  simp [colimitMap₂Aux, ← ConcreteCategory.comp_apply]

include hμ in
/-- **Bilinear maps of filtered colimits of modules.** A family of bilinear maps
`μ j : M j × N j → P j`, natural in `j`, induces a bilinear map `colim M × colim N → colim P` of
the colimits over a filtered index category. It sends the images of `x : M j` and `y : N k` to the
image of the product of `x` and `y` computed at any common later member of the diagram
(`TauCeti.ModuleCat.colimitMap₂_ι_ι`). -/
noncomputable def colimitMap₂ [HasColimit M] [HasColimit N] [HasColimit P] :
    ↑(colimit M) →ₗ[R] ↑(colimit N) →ₗ[R] ↑(colimit P) :=
  (colimit.desc M
    { pt := .of R (↑(colimit N) →ₗ[R] ↑(colimit P))
      ι :=
        { app j := _root_.ModuleCat.ofHom (colimitMap₂Aux μ hμ j)
          naturality j j' f := by
            refine _root_.ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            dsimp
            refine colimit_linearMap_ext fun k y ↦ ?_
            simp only [colimitMap₂Aux_apply]
            rw [colimitPairing_apply μ hμ (leftToMax j' k) (rightToMax j' k),
              colimitPairing_apply μ hμ (f ≫ leftToMax j' k) (rightToMax j' k), M.map_comp,
              _root_.ModuleCat.hom_comp, LinearMap.comp_apply] } }).hom

include hμ in
/-- **The bilinear map of colimits on images.** `colimitMap₂ μ hμ` sends the images of `x : M j`
and `y : N k` to the image of `μ l x y`, after moving `x` and `y` to any common later member `l`
of the diagram. -/
theorem colimitMap₂_ι_ι [HasColimit M] [HasColimit N] [HasColimit P] {j k l : J} (f : j ⟶ l)
    (g : k ⟶ l) (x : M.obj j) (y : N.obj k) :
    colimitMap₂ μ hμ ((colimit.ι M j).hom x) ((colimit.ι N k).hom y) =
      (colimit.ι P l).hom (μ l ((M.map f).hom x) ((N.map g).hom y)) := by
  rw [colimitMap₂, ← ConcreteCategory.comp_apply, colimit.ι_desc]
  exact (colimitMap₂Aux_apply μ hμ j k x y).trans (colimitPairing_apply μ hμ f g x y)

include hμ in
/-- `colimitMap₂ μ hμ` sends the images of `x : M j` and `y : N j` to the image of `μ j x y`. -/
@[simp]
theorem colimitMap₂_ι [HasColimit M] [HasColimit N] [HasColimit P] (j : J) (x : M.obj j)
    (y : N.obj j) :
    colimitMap₂ μ hμ ((colimit.ι M j).hom x) ((colimit.ι N j).hom y) =
      (colimit.ι P j).hom (μ j x y) := by
  simp [colimitMap₂_ι_ι μ hμ (𝟙 j) (𝟙 j)]

end Bilinear

end TauCeti.ModuleCat
