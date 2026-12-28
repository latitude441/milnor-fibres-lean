/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Library.ThirdParty.CategoryTheory.Linear.Yoneda

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/LinearYoneda.lean). -/

public section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti.ChainComplex

variable {C : Type u} [Category.{v} C] {α : Type*} [AddRightCancelSemigroup α] [One α]
  (k : Type*) [Ring k]

section Preadditive

variable [Preadditive C] [Linear k C] (Y : C)

/-- The contravariant functor sending a chain complex `X` to the cochain complex of `k`-modules
`Hom(X, Y)`, which in degree `i` is the module of morphisms `X.X i ⟶ Y`. -/
@[expose]
noncomputable def linearYonedaFunctor : (ChainComplex C α)ᵒᵖ ⥤ CochainComplex (ModuleCat k) α :=
  (((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex _).op ⋙
    HomologicalComplex.unopFunctor _ _

instance : (linearYonedaFunctor (α := α) k Y).Additive :=
  inferInstanceAs ((((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex _).op ⋙
    HomologicalComplex.unopFunctor _ _).Additive

/-- The contravariant chain-to-cochain functor `Hom(-, Y)` preserves limits of shape `J` in the
opposite category of chain complexes, equivalently it sends colimits of shape `Jᵒᵖ` of chains to
limits of cochains. -/
instance linearYonedaFunctor_preservesLimitsOfShape {J : Type*} [Category* J]
    [HasColimitsOfShape Jᵒᵖ C] :
    PreservesLimitsOfShape J (linearYonedaFunctor (α := α) k Y) := by
  let _ : PreservesLimitsOfShape J
      (((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex (ComplexShape.down α)).op :=
    preservesLimitsOfShape_op _ _
  exact inferInstanceAs (PreservesLimitsOfShape J
    ((((linearYoneda k C).obj Y).rightOp.mapHomologicalComplex _).op ⋙
      HomologicalComplex.unopFunctor _ _))

/-- The contravariant chain-to-cochain functor `Hom(-, Y)` preserves products in the opposite
category of chain complexes, equivalently it sends coproducts of chains to products of cochains. -/
instance linearYonedaFunctor_preservesLimitsOfShape_discrete {ι : Type*}
    [HasColimitsOfShape (Discrete ι) C] :
    PreservesLimitsOfShape (Discrete ι) (linearYonedaFunctor (α := α) k Y) :=
  have : HasColimitsOfShape (Discrete ι)ᵒᵖ C :=
    hasColimitsOfShape_of_equivalence (Discrete.opposite ι).symm
  inferInstance

/-- `Hom(-, Y)` takes a chain homotopy between two chain maps `φ, ψ : X ⟶ X'` to a cochain
homotopy between the two maps `Hom(X', Y) ⟶ Hom(X, Y)` obtained by precomposition. -/
noncomputable def _root_.Homotopy.linearYonedaFunctorMap {X X' : ChainComplex C α} {φ ψ : X ⟶ X'}
    (h : Homotopy φ ψ) :
    Homotopy ((linearYonedaFunctor k Y).map φ.op) ((linearYonedaFunctor k Y).map ψ.op) :=
  (((linearYoneda k C).obj Y).rightOp.mapHomotopy h).unop

/-- `Hom(-, Y)` takes a chain homotopy equivalence to a cochain homotopy equivalence in
the opposite direction, with maps given by precomposition. -/
noncomputable def _root_.HomotopyEquiv.linearYonedaFunctorMap
    {X X' : ChainComplex C α} (h : _root_.HomotopyEquiv X X') :
    _root_.HomotopyEquiv ((linearYonedaFunctor k Y).obj (op X'))
      ((linearYonedaFunctor k Y).obj (op X)) where
  hom := (linearYonedaFunctor k Y).map h.hom.op
  inv := (linearYonedaFunctor k Y).map h.inv.op
  homotopyHomInvId := by
    simpa only [← Functor.map_comp, ← op_comp] using
      (h.homotopyInvHomId.linearYonedaFunctorMap k Y).trans
        (Homotopy.ofEq ((linearYonedaFunctor k Y).map_id _))
  homotopyInvHomId := by
    simpa only [← Functor.map_comp, ← op_comp] using
      (h.homotopyHomInvId.linearYonedaFunctorMap k Y).trans
        (Homotopy.ofEq ((linearYonedaFunctor k Y).map_id _))

/-- The forward map of the induced homotopy equivalence is precomposition with `h.hom`. -/
@[simp]
lemma _root_.HomotopyEquiv.linearYonedaFunctorMap_hom
    {X X' : ChainComplex C α} (h : _root_.HomotopyEquiv X X') :
    (h.linearYonedaFunctorMap k Y).hom =
      (linearYonedaFunctor k Y).map h.hom.op := (rfl)

/-- The inverse map of the induced homotopy equivalence is precomposition with `h.inv`. -/
@[simp]
lemma _root_.HomotopyEquiv.linearYonedaFunctorMap_inv
    {X X' : ChainComplex C α} (h : _root_.HomotopyEquiv X X') :
    (h.linearYonedaFunctorMap k Y).inv =
      (linearYonedaFunctor k Y).map h.inv.op := (rfl)

/-- The functor `Hom(-, Y)` takes a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of chain
complexes which is split in each degree to a short exact sequence
`0 ⟶ Hom(X₃, Y) ⟶ Hom(X₂, Y) ⟶ Hom(X₁, Y) ⟶ 0` of cochain complexes. -/
lemma shortExact_map_linearYonedaFunctor
    [HasKernels C] [HasCokernels C] [Balanced C] {S : ShortComplex (ChainComplex C α)}
    (hS : S.ShortExact) [∀ i, IsSplitMono (S.f.f i)] :
    (S.op.map (linearYonedaFunctor k Y)).ShortExact := by
  let := Preadditive.hasEqualizers_of_hasKernels (C := C)
  let := Preadditive.hasCoequalizers_of_hasCokernels (C := C)
  have := hS.exact.hasZeroObject
  have := hS.epi_g
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  let : (HomologicalComplex.eval C (ComplexShape.down α) i).PreservesHomology := {}
  have hi := hS.exact.map (HomologicalComplex.eval C _ i)
  have := hi.hasZeroObject
  exact ((ShortComplex.Splitting.ofExactOfRetraction _ hi (retraction (S.f.f i))
    (IsSplitMono.id (S.f.f i))
    (inferInstance : Epi ((HomologicalComplex.eval C _ i).map S.g))).op.map
      ((linearYoneda k C).obj Y)).shortExact

end Preadditive

section Abelian

variable [Abelian C] [Linear k C] (Y : C)

@[simp]
lemma linearYonedaFunctor_obj (X : (ChainComplex C α)ᵒᵖ) :
    (linearYonedaFunctor k Y).obj X = X.unop.linearYonedaObj k Y := rfl

/-- The map `Hom(X', Y) ⟶ Hom(X, Y)` induced by a chain map `X ⟶ X'` is precomposition. -/
@[simp]
lemma linearYonedaFunctor_map_f_hom_apply {X X' : (ChainComplex C α)ᵒᵖ} (φ : X ⟶ X') (i : α)
    (g : (X.unop.linearYonedaObj k Y).X i) :
    ConcreteCategory.hom (X := (X.unop.linearYonedaObj k Y).X i)
      (Y := (X'.unop.linearYonedaObj k Y).X i) (((linearYonedaFunctor k Y).map φ).f i) g =
        φ.unop.f i ≫ g := rfl

/-- The cochain homotopy induced by a chain homotopy `h` is precomposition with `h`. -/
@[simp]
lemma _root_.Homotopy.linearYonedaFunctorMap_hom_apply {X X' : ChainComplex C α} {φ ψ : X ⟶ X'}
    (h : Homotopy φ ψ) (i j : α) (g : (X'.linearYonedaObj k Y).X i) :
    ConcreteCategory.hom (X := (X'.linearYonedaObj k Y).X i) (Y := (X.linearYonedaObj k Y).X j)
      ((h.linearYonedaFunctorMap k Y).hom i j) g = h.hom j i ≫ g := (rfl)

/-- Postcomposition with a coefficient morphism induces a map of cochain complexes
`Hom(X, Y) ⟶ Hom(X, Z)`. -/
noncomputable def _root_.ChainComplex.linearYonedaObjMap (X : ChainComplex C α)
    {Y Z : C} (g : Y ⟶ Z) : X.linearYonedaObj k Y ⟶ X.linearYonedaObj k Z :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda k C).map g).rightOp.mapHomologicalComplex _).app X).op

/-- The coefficient map on cochains is postcomposition. -/
@[simp↓]
lemma _root_.ChainComplex.linearYonedaObjMap_f_hom_apply (X : ChainComplex C α)
    {Y Z : C} (g : Y ⟶ Z) (i : α) (a : X.X i ⟶ Y) :
    (X.linearYonedaObjMap k g).f i a = a ≫ g := (rfl)

/-- Identity coefficient maps induce identity maps of cochain complexes. -/
@[simp]
lemma _root_.ChainComplex.linearYonedaObjMap_id (X : ChainComplex C α) (Y : C) :
    X.linearYonedaObjMap k (𝟙 Y) = 𝟙 (X.linearYonedaObj k Y) := by
  ext i (a : X.X i ⟶ Y)
  exact Category.comp_id a

/-- Coefficient maps on cochain complexes preserve composition. -/
@[simp]
lemma _root_.ChainComplex.linearYonedaObjMap_comp (X : ChainComplex C α)
    {Y Z T : C} (g : Y ⟶ Z) (h : Z ⟶ T) :
    X.linearYonedaObjMap k (g ≫ h) = X.linearYonedaObjMap k g ≫ X.linearYonedaObjMap k h := by
  ext i (a : X.X i ⟶ Y)
  exact (Category.assoc a g h).symm

/-- Coefficient maps on cochain complexes are linear in the coefficient morphism: the coefficient
map of `r • g` is `r` times the coefficient map of `g`. -/
@[simp]
lemma _root_.ChainComplex.linearYonedaObjMap_smul {S : Type*} [CommRing S] [Linear S C]
    (X : ChainComplex C α) {Y Z : C} (r : S) (g : Y ⟶ Z) :
    X.linearYonedaObjMap S (r • g) = r • X.linearYonedaObjMap S g := by
  ext i (a : X.X i ⟶ Y)
  exact Linear.comp_smul _ _ _ a r g

/-- Coefficient maps commute with the maps induced by chain maps: postcomposing with `g : Y ⟶ Z`
and precomposing with `β : X ⟶ X'` can be done in either order. -/
@[reassoc]
lemma _root_.ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map {X X' : ChainComplex C α}
    (β : X ⟶ X') {Y Z : C} (g : Y ⟶ Z) :
    X'.linearYonedaObjMap k g ≫ (linearYonedaFunctor k Z).map β.op =
      (linearYonedaFunctor k Y).map β.op ≫ X.linearYonedaObjMap k g := by
  ext i (a : X'.X i ⟶ Y)
  exact (Category.assoc (β.f i) a g).symm

/-- The coefficient map sends the class of a cocycle to the class of its image. -/
@[simp]
lemma _root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply
    (X : ChainComplex C α) {Y Z : C} (g : Y ⟶ Z) (i : α)
    (a : (X.linearYonedaObj k Y).cycles i) :
    HomologicalComplex.homologyMap (X.linearYonedaObjMap k g) i
        ((X.linearYonedaObj k Y).homologyπ i a) =
      (X.linearYonedaObj k Z).homologyπ i
        (HomologicalComplex.cyclesMap (X.linearYonedaObjMap k g) i a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality _ i) a

/-- The coefficient map on cocycles is postcomposition. -/
@[simp↓]
lemma _root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply
    (X : ChainComplex C α) {Y Z : C} (g : Y ⟶ Z) (i : α)
    (a : (X.linearYonedaObj k Y).cycles i) :
    (X.linearYonedaObj k Z).iCycles i
        (HomologicalComplex.cyclesMap (X.linearYonedaObjMap k g) i a) =
      (X.linearYonedaObj k Y).iCycles i a ≫ g :=
  (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ i) a).trans
    (X.linearYonedaObjMap_f_hom_apply k g i _)

section Elementwise

variable {k Y} {X : ChainComplex C α}

/-- The differential of `Hom(X, Y)` is precomposition with the differential of `X`. -/
lemma linearYonedaObj_d_apply (i j : α) (g : (X.linearYonedaObj k Y).X i) :
    (X.linearYonedaObj k Y).d i j g = X.d j i ≫ g :=
  rfl

/-- A cocycle `a` of `Hom(X, Y)` vanishes on boundaries: `a ∘ d` is the zero of the module
`(X.linearYonedaObj k Y).X j`. -/
lemma d_comp_linearYonedaObj_iCycles (i j : α) (a : (X.linearYonedaObj k Y).cycles i) :
    X.d j i ≫ (X.linearYonedaObj k Y).iCycles i a = (0 : (X.linearYonedaObj k Y).X j) :=
  ConcreteCategory.congr_hom ((X.linearYonedaObj k Y).iCycles_d i j) a

/-- The coboundary of a cochain `g` of `Hom(X, Y)` is `g ∘ d`. -/
lemma linearYonedaObj_iCycles_toCycles_apply (i j : α) (g : (X.linearYonedaObj k Y).X i) :
    (X.linearYonedaObj k Y).iCycles j ((X.linearYonedaObj k Y).toCycles i j g) = X.d j i ≫ g :=
  ConcreteCategory.congr_hom ((X.linearYonedaObj k Y).toCycles_i i j) g

/-- A coboundary of `Hom(X, Y)` has zero cohomology class. -/
lemma linearYonedaObj_homologyπ_toCycles_apply (i j : α) (g : (X.linearYonedaObj k Y).X i) :
    (X.linearYonedaObj k Y).homologyπ j ((X.linearYonedaObj k Y).toCycles i j g) = 0 :=
  ConcreteCategory.congr_hom ((X.linearYonedaObj k Y).toCycles_comp_homologyπ i j) g

end Elementwise

section CoefficientSequence

/-- For a chain complex `X`, the covariant functor `Y ↦ Hom(X, Y)` from the coefficient category to
cochain complexes of `k`-modules. Its action on morphisms is postcomposition. -/
@[expose, simps]
noncomputable def _root_.ChainComplex.linearYonedaObjFunctor (X : ChainComplex C α) :
    C ⥤ CochainComplex (ModuleCat k) α where
  obj Y := X.linearYonedaObj k Y
  map g := X.linearYonedaObjMap k g
  map_id Y := X.linearYonedaObjMap_id k Y
  map_comp g h := X.linearYonedaObjMap_comp k g h

instance _root_.ChainComplex.linearYonedaObjFunctor_additive (X : ChainComplex C α) :
    (X.linearYonedaObjFunctor k).Additive where
  map_add {Y Z g h} := by
    ext i (a : X.X i ⟶ Y)
    exact Preadditive.comp_add _ _ _ a g h

/-- A chain map `β : X ⟶ X'` induces, by precomposition, a natural transformation from
`Hom(X', -)` to `Hom(X, -)`. -/
noncomputable def _root_.ChainComplex.linearYonedaObjFunctorMap {X X' : ChainComplex C α}
    (β : X ⟶ X') : X'.linearYonedaObjFunctor k ⟶ X.linearYonedaObjFunctor k where
  app Y := (linearYonedaFunctor k Y).map β.op
  naturality _ _ g := X.linearYonedaObjMap_comp_linearYonedaFunctor_map k β g

@[simp]
lemma _root_.ChainComplex.linearYonedaObjFunctorMap_app {X X' : ChainComplex C α} (β : X ⟶ X')
    (Y : C) :
    (ChainComplex.linearYonedaObjFunctorMap k β).app Y = (linearYonedaFunctor k Y).map β.op :=
  (rfl)

end CoefficientSequence

end Abelian

end TauCeti.ChainComplex
