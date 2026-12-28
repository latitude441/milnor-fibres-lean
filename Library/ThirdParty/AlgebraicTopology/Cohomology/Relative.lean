/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Homology.LinearYoneda
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Library.ThirdParty.Algebra.Homology.ShortComplex.ShortExact
public import Library.ThirdParty.AlgebraicTopology.Cohomology.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Empty
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Excision
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Restrict
public import Library.ThirdParty.AlgebraicTopology.Singular.Relative

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Cohomology/Relative.lean). -/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace SSetPair

open TauCeti.ChainComplex

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}

/-- The map of relative cochain complexes `Hom(C(Q; R), M) ⟶ Hom(C(P; R), M)` induced by a map
`f : P ⟶ Q` of pairs of simplicial sets: precomposition with the relative chain map of `f`. -/
abbrev cochainComplexMap {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    (Q.chainComplex R).linearYonedaObj k M ⟶ (P.chainComplex R).linearYonedaObj k M :=
  (linearYonedaFunctor k M).map (chainComplexMap f R).op

@[simp]
lemma cochainComplexMap_id (P : SSetPair.{w}) :
    cochainComplexMap (R := R) (k := k) (M := M) (𝟙 P) = 𝟙 _ := by
  simp [cochainComplexMap]

end SSetPair

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The relative singular cochain complex of a topological pair: in degree `n`, the `k`-module of
morphisms from the relative singular `n`-chains with coefficients in `R` to `M`. -/
abbrev singularCochainComplex : CochainComplex (ModuleCat.{v} k) ℕ :=
  (P.singularChainComplex R).linearYonedaObj k M

variable {P R k M}

/-- The cochain map on relative singular cochains induced by a map of topological pairs. -/
abbrev singularCochainComplexMap {P P' : TopPair.{w}} (f : P ⟶ P') :
    P'.singularCochainComplex R k M ⟶ P.singularCochainComplex R k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (singularChainComplexMap f R).op

/-- The relative cochain map is the image under `Hom(-, M)` of the relative singular chain map
of the associated simplicial-set pair. -/
lemma singularCochainComplexMap_eq {P P' : TopPair.{w}} (f : P ⟶ P') :
    singularCochainComplexMap (R := R) (k := k) (M := M) f =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSetPair.chainComplexMap (toSSetPair.map f) R).op := rfl

/-- The cochain map on ambient spaces is the image under `Hom(-, M)` of the ambient component
of the induced simplicial-set-pair map. -/
lemma singularCochainComplexMap_fst_eq {P P' : TopPair.{w}} (f : P ⟶ P') :
    TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) (Hom.fst f) =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSet.chainComplexMap (toSSetPair.map f).right R).op := by
  rw [toSSetPair_map_right]
  rfl

/-- The degree-`n` component of the cochain map induced by `f` acts by precomposition with the
degree-`n` component of the induced relative singular chain map. -/
@[simp]
lemma singularCochainComplexMap_f_apply {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (g : (P'.singularCochainComplex R k M).X n) :
    (singularCochainComplexMap (R := R) (k := k) (M := M) f).f n g =
      (singularChainComplexMap f R).f n ≫ g := rfl

@[simp]
lemma singularCochainComplexMap_id (P : TopPair.{w}) :
    singularCochainComplexMap (R := R) (k := k) (M := M) (𝟙 P) = 𝟙 _ := by
  simp [singularCochainComplexMap, singularChainComplexMap]

@[reassoc]
lemma singularCochainComplexMap_comp {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'') :
    singularCochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      singularCochainComplexMap g ≫ singularCochainComplexMap f := by
  simp [singularCochainComplexMap, singularChainComplexMap]

variable (P R k M)

/-- The relative singular cohomology of a topological pair in degree `n`. -/
protected abbrev singularCohomology (n : ℕ) : ModuleCat.{v} k :=
  (P.singularCochainComplex R k M).homology n

variable {P R k M}

/-- The map on relative singular cohomology induced by a map of topological pairs. -/
protected abbrev singularCohomologyMap {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    P'.singularCohomology R k M n ⟶ P.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (singularCochainComplexMap f) n

@[simp]
lemma singularCohomologyMap_id (P : TopPair.{w}) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (𝟙 P) n = 𝟙 _ := by
  simp [TopPair.singularCohomologyMap]

@[reassoc]
lemma singularCohomologyMap_comp {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'') (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (f ≫ g) n =
      TopPair.singularCohomologyMap g n ≫ TopPair.singularCohomologyMap f n := by
  simp [TopPair.singularCohomologyMap, singularCochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp]

/-- `TopPair.singularCohomologyMap_comp` evaluated at a class: the map induced by a composite of
maps of pairs is the composite of the induced maps. -/
lemma singularCohomologyMap_comp_apply {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'')
    (n : ℕ) (x : P''.singularCohomology R k M n) :
    TopPair.singularCohomologyMap (f ≫ g) n x =
      TopPair.singularCohomologyMap f n (TopPair.singularCohomologyMap g n x) := by
  rw [singularCohomologyMap_comp, ConcreteCategory.comp_apply]

variable (R k M)

/-- Relative singular cohomology in degree `n` as a contravariant functor from topological pairs
to `k`-modules. -/
@[expose, simps]
def singularCohomologyFunctor (n : ℕ) : TopPair.{w}ᵒᵖ ⥤ ModuleCat.{v} k where
  obj P := P.unop.singularCohomology R k M n
  map f := TopPair.singularCohomologyMap f.unop n
  map_comp f g := singularCohomologyMap_comp g.unop f.unop n

section LongExactSequence

variable (P)

/-- The cochain sequence `C*(X, A) ⟶ C*(X) ⟶ C*(A)` of a topological pair `(X, A)`: its maps are
induced by the quotient map from the chains of `X` to the relative chains of `(X, A)`, and by the
inclusion of `A` into `X`. -/
abbrev singularCochainComplexShortComplex : ShortComplex (CochainComplex (ModuleCat.{v} k) ℕ) :=
  ShortComplex.mk (X₁ := P.singularCochainComplex R k M) (X₂ := P.fst.singularCochainComplex R k M)
    (X₃ := P.snd.singularCochainComplex R k M)
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).map (P.singularChainComplexπ R).op)
    (TopCat.singularCochainComplexMap P.map)
    ((P.singularChainComplexShortComplex R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor k M)).zero

/-- The cochain sequence of a pair is the image under `Hom(-, M)` of its singular chain
sequence. -/
lemma singularCochainComplexShortComplex_eq_map :
    P.singularCochainComplexShortComplex R k M =
      (P.singularChainComplexShortComplex R).op.map
        (TauCeti.ChainComplex.linearYonedaFunctor k M) := rfl

/-- The first map of the cochain sequence is the image under `Hom(-, M)` of the quotient map
from ambient to relative singular chains. -/
@[simp]
lemma singularCochainComplexShortComplex_f_eq :
    (P.singularCochainComplexShortComplex R k M).f =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map (P.singularChainComplexπ R).op := rfl

/-- The second map of the cochain sequence is restriction from the ambient space to the
subspace. -/
@[simp]
lemma singularCochainComplexShortComplex_g_eq :
    (P.singularCochainComplexShortComplex R k M).g =
      TopCat.singularCochainComplexMap P.map := rfl

/-- The cochain sequence `0 ⟶ C*(X, A) ⟶ C*(X) ⟶ C*(A) ⟶ 0` of a topological pair is short
exact. -/
lemma shortExact_singularCochainComplexShortComplex :
    (P.singularCochainComplexShortComplex R k M).ShortExact :=
  by
    rw [singularCochainComplexShortComplex_eq_map]
    exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M
      (P.shortExact_singularChainComplexShortComplex R)

/-- The map `Hⁿ(X, A) ⟶ Hⁿ(X)` from relative to absolute singular cohomology, induced by the
quotient map from the singular chains of `X` to the relative chains of `(X, A)`. -/
abbrev singularCohomologyπ (n : ℕ) :
    P.singularCohomology R k M n ⟶ P.fst.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex R k M).f n

/-- The map from relative to absolute zeroth singular cohomology is a monomorphism. -/
instance : Mono (P.singularCohomologyπ R k M 0) := by
  let _ : Mono (P.singularCochainComplexShortComplex R k M).f :=
    (P.shortExact_singularCochainComplexShortComplex R k M).mono_f
  let _ : Mono ((P.singularCochainComplexShortComplex R k M).f.f 0) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) 0)
      (P.singularCochainComplexShortComplex R k M).f
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
    (P.singularCochainComplexShortComplex R k M).f 0 fun i h ↦ by
      rw [ComplexShape.up_Rel] at h
      omega

/-- For a pair `(X, A)` with `A` empty, the map `Hⁿ(X, A) ⟶ Hⁿ(X)` is an isomorphism: the relative
singular chains of `(X, ∅)` are the singular chains of `X`. -/
instance isIso_singularCohomologyπ_of_isEmpty [IsEmpty P.snd] (n : ℕ) :
    IsIso (P.singularCohomologyπ R k M n) := by
  have : IsIso (P.singularChainComplexπ R) := SSetPair.isIso_chainComplexπ _ R
  have : IsIso (P.singularCochainComplexShortComplex R k M).f := by
    rw [singularCochainComplexShortComplex_f_eq]
    exact Functor.map_isIso _ _
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isIso _

variable {P R k M}

/-- The morphism of cochain sequences `C*(Y, B) ⟶ C*(Y) ⟶ C*(B)` to `C*(X, A) ⟶ C*(X) ⟶ C*(A)`
induced by a map of pairs `(X, A) ⟶ (Y, B)`. -/
def singularCochainComplexShortComplexMap {P P' : TopPair.{w}} (f : P ⟶ P') :
    P'.singularCochainComplexShortComplex R k M ⟶ P.singularCochainComplexShortComplex R k M where
  τ₁ := singularCochainComplexMap f
  τ₂ := TopCat.singularCochainComplexMap (Hom.fst f)
  τ₃ := TopCat.singularCochainComplexMap (Hom.snd f)
  comm₁₂ := by
    have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
      (((SSetPair.chainComplexFunctorπ C).app R).naturality (toSSetPair.map f))
    simp only [op_comp, Functor.map_comp] at h
    rw [singularCochainComplexMap_eq, singularCochainComplexMap_fst_eq,
      singularCochainComplexShortComplex_f_eq]
    exact h.symm
  comm₂₃ := by
    rw [← TopCat.singularCochainComplexMap_comp, ← TopCat.singularCochainComplexMap_comp, Hom.w]

@[simp]
lemma singularCochainComplexShortComplexMap_τ₁ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₁ =
      singularCochainComplexMap f := (rfl)

@[simp]
lemma singularCochainComplexShortComplexMap_τ₂ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₂ =
      TopCat.singularCochainComplexMap (Hom.fst f) := (rfl)

@[simp]
lemma singularCochainComplexShortComplexMap_τ₃ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₃ =
      TopCat.singularCochainComplexMap (Hom.snd f) := (rfl)

end LongExactSequence

end TopPair

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}}

/-- The restriction `Hⁿ(X, X ∖ S) ⟶ Hⁿ(X, X ∖ T)` for `S ⊆ T`, induced by the identity of `X`. -/
abbrev singularCohomologyComplRestrict {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    (TopPair.ofSubset Sᶜ).singularCohomology R k M n ⟶
      (TopPair.ofSubset Tᶜ).singularCohomology R k M n :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl h)) n

variable {R k M}

/-- Restricting from the complement of `S` to the complement of `T`, then to the complement of
`Q`, is restricting from the complement of `S` to the complement of `Q`. -/
@[simp]
lemma singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict {S T Q : Set X}
    (h : S ⊆ T) (h' : T ⊆ Q) (n : ℕ) (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    singularCohomologyComplRestrict R k M h' n (singularCohomologyComplRestrict R k M h n a) =
      singularCohomologyComplRestrict R k M (h.trans h') n a := by
  rw [← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (mapsTo_id_compl (h.trans h'))
      (Category.id_comp _)]

end TopCat
