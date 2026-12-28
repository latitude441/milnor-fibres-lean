/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Cohomology.Relative
public import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Cohomology/HomotopyInvariance.lean). -/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopCat.Homotopy

variable {X Y : TopCat.{w}} {f g : X ⟶ Y} (H : Homotopy f g)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- A homotopy between continuous maps induces a cochain homotopy between the induced maps of
singular cochain complexes. -/
@[no_expose]
def singularCochainComplexMap :
    _root_.Homotopy (singularCochainComplexMap (R := R) (k := k) (M := M) f)
      (singularCochainComplexMap g) :=
  (H.toSSet.chainComplexMap R).linearYonedaFunctorMap k M

/-- The cochain homotopy induced by a homotopy of continuous maps is precomposition with the
chain homotopy it induces on singular chains. -/
@[simp]
lemma singularCochainComplexMap_hom_apply (p q : ℕ) (x : (Y.singularCochainComplex R k M).X p) :
    ConcreteCategory.hom ((H.singularCochainComplexMap R k M).hom p q) x =
        (H.toSSet.chainComplexMap R).hom q p ≫ x :=
  (H.toSSet.chainComplexMap R).linearYonedaFunctorMap_hom_apply k M p q x

include H in
/-- Homotopic continuous maps induce the same map on singular cohomology. -/
lemma congr_singularCohomologyMap (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n =
      TopCat.singularCohomologyMap g n :=
  (H.singularCochainComplexMap R k M).homologyMap_eq n

end TopCat.Homotopy

namespace ContinuousMap.HomotopyEquiv

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (e : ContinuousMap.HomotopyEquiv X Y)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- A homotopy equivalence induces an isomorphism on singular cohomology in every degree, with
forward map induced by pullback along `e` and inverse induced by pullback along `e.symm`. -/
@[no_expose]
def singularCohomologyIso (n : ℕ) :
    (TopCat.of Y).singularCohomology R k M n ≅ (TopCat.of X).singularCohomology R k M n where
  hom := TopCat.singularCohomologyMap (TopCat.ofHom e.toFun) n
  inv := TopCat.singularCohomologyMap (TopCat.ofHom e.invFun) n
  hom_inv_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    exact TopCat.Homotopy.congr_singularCohomologyMap e.right_inv.some R k M n
  inv_hom_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    exact TopCat.Homotopy.congr_singularCohomologyMap e.left_inv.some R k M n

/-- The forward map of `ContinuousMap.HomotopyEquiv.singularCohomologyIso` is pullback along `e`. -/
@[simp]
lemma singularCohomologyIso_hom (n : ℕ) :
    (e.singularCohomologyIso R k M n).hom =
      TopCat.singularCohomologyMap (TopCat.ofHom e.toFun) n := (rfl)

/-- The inverse map of `ContinuousMap.HomotopyEquiv.singularCohomologyIso` is pullback along
`e.symm`. -/
@[simp]
lemma singularCohomologyIso_inv (n : ℕ) :
    (e.singularCohomologyIso R k M n).inv =
      TopCat.singularCohomologyMap (TopCat.ofHom e.invFun) n := (rfl)

end ContinuousMap.HomotopyEquiv

namespace TopPair.Homotopy

variable {P P' : TopPair.{w}} {f g : P ⟶ P'} (H : Homotopy f g)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- A homotopy between maps of topological pairs induces a cochain homotopy between the induced
maps of relative singular cochain complexes. -/
@[no_expose]
def singularCochainComplexMap :
    _root_.Homotopy (singularCochainComplexMap (R := R) (k := k) (M := M) f)
      (singularCochainComplexMap g) :=
  (H.singularChainComplexMap R).linearYonedaFunctorMap k M

/-- The cochain homotopy induced by a homotopy of maps of pairs is precomposition with the chain
homotopy it induces on relative singular chains. -/
@[simp]
lemma singularCochainComplexMap_hom_apply (p q : ℕ) (x : (P'.singularCochainComplex R k M).X p) :
    ConcreteCategory.hom ((H.singularCochainComplexMap R k M).hom p q) x =
        (H.singularChainComplexMap R).hom q p ≫ x :=
  (H.singularChainComplexMap R).linearYonedaFunctorMap_hom_apply k M p q x

end TopPair.Homotopy
