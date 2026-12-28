/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Equiv
public import Library.ThirdParty.Topology.Category.TopPair

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Homotopy/Invariance.lean). -/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair.Homotopy

variable {P P' : TopPair.{w}} {f g : P ⟶ P'} (H : Homotopy f g)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- A homotopy between maps of topological pairs induces a chain homotopy between the induced
maps of relative singular chain complexes. -/
@[no_expose]
def singularChainComplexMap :
    _root_.Homotopy (P.singularChainComplexMap f R) (P.singularChainComplexMap g R) :=
  H.toSSetPair.chainComplexMap R

include H in
/-- Homotopic maps of topological pairs induce the same map on relative singular homology. -/
lemma congr_singularHomologyMap [CategoryWithHomology C] (n : ℕ) :
    P.singularHomologyMap f R n = P.singularHomologyMap g R n :=
  H.toSSetPair.congr_homologyMap R n

end TopPair.Homotopy

namespace TopPair

variable {P P' : TopPair.{w}} {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- Maps of topological pairs which are inverse to each other up to homotopy induce isomorphisms
on relative singular homology. -/
lemma isIso_singularHomologyMap (f : P ⟶ P') (f' : P' ⟶ P) (H : Homotopy (f ≫ f') (𝟙 P))
    (H' : Homotopy (f' ≫ f) (𝟙 P')) (R : C) (n : ℕ) :
    IsIso (P.singularHomologyMap f R n) := by
  refine SSetPair.isIso_homologyMap _ (toSSetPair.map f') ?_ ?_ R n
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact H.toSSetPair
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact H'.toSSetPair

end TopPair

namespace ContinuousMap.HomotopyEquiv

open AlgebraicTopology

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (e : ContinuousMap.HomotopyEquiv X Y)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
  (R : C)

/-- A homotopy equivalence induces an isomorphism on singular homology in every degree, with
inverse induced by the homotopy inverse. -/
@[no_expose]
def singularHomologyIso (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).obj (TopCat.of X) ≅
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of Y) where
  hom := ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor e.left_inv.some R n
  inv_hom_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor e.right_inv.some R n

@[simp]
lemma singularHomologyIso_hom (n : ℕ) :
    (e.singularHomologyIso R n).hom =
      ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.toFun) := (rfl)

@[simp]
lemma singularHomologyIso_inv (n : ℕ) :
    (e.singularHomologyIso R n).inv =
      ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.invFun) := (rfl)

/-- A homotopy equivalence induces isomorphisms on the homology of the singular simplicial sets,
in the form `SSet.homologyMap (TopCat.toSSet.map _)` used for the homology of pairs. -/
theorem isIso_homologyMap (n : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) R n) :=
  (e.singularHomologyIso R n).isIso_hom

end ContinuousMap.HomotopyEquiv

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

/-- **A homotopy equivalence of pairs induces isomorphisms on relative singular homology.** A map
of pairs `f : (X, A) ⟶ (X', A')` whose maps of spaces `X → X'` and `A → A'` are homotopy
equivalences induces isomorphisms `Hₙ(X, A) ≅ Hₙ(X', A')`, by the five lemma. -/
theorem isIso_singularHomologyMap_of_homotopyEquiv {P P' : TopPair.{w}} (f : P ⟶ P')
    (e₁ : ContinuousMap.HomotopyEquiv P.fst P'.fst) (e₂ : ContinuousMap.HomotopyEquiv P.snd P'.snd)
    (h₁ : Hom.fst f = TopCat.ofHom e₁.toFun) (h₂ : Hom.snd f = TopCat.ofHom e₂.toFun) (R : C)
    (n : ℕ) : IsIso (P.singularHomologyMap f R n) := by
  have hfst (m : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R m) :=
    h₁ ▸ e₁.isIso_homologyMap R m
  have hsnd (m : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R m) :=
    h₂ ▸ e₂.isIso_homologyMap R m
  exact isIso_singularHomologyMap_of_isIso R f n (hfst n) (hsnd n) (fun m _ ↦ hfst m)
    fun m _ ↦ hsnd m

end TopPair

namespace ContinuousMap

open TauCeti

variable (k : Type w) [Ring k] (n : ℕ)

/-- Homotopic continuous maps induce the same map on singular homology. -/
theorem singularHomologyMap_eq_of_homotopic {Y Z : Type w} [TopologicalSpace Y]
    [TopologicalSpace Z] {g g' : C(Y, Z)} (H : g.Homotopic g') :
    singularHomologyMap k n g = singularHomologyMap k n g' :=
  congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom g) (g := TopCat.ofHom g') H.some (ModuleCat.of k k) n)

/-- A homotopy equivalence induces a bijection on singular homology. -/
theorem HomotopyEquiv.bijective_singularHomologyMap {Y Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (e : ContinuousMap.HomotopyEquiv Y Z) : Function.Bijective (singularHomologyMap k n e.toFun) :=
  ConcreteCategory.bijective_of_isIso (e.singularHomologyIso (ModuleCat.of k k) n).hom

end ContinuousMap
