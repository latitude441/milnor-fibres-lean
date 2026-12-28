/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Contractible
public import Library.ThirdParty.AlgebraicTopology.Singular.Empty
public import Library.ThirdParty.AlgebraicTopology.Singular.Excision
public import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
public import Library.ThirdParty.AlgebraicTopology.Singular.Sphere
public import Library.ThirdParty.Compat437
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval
public import Library.ThirdParty.Topology.Category.TopPair
public import Library.ThirdParty.Topology.Homotopy.PuncturedStarConvex

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/LocalHomology/Basic.lean). -/

public section

noncomputable section

open CategoryTheory Limits Metric Module

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

section Chart

variable {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [TopologicalSpace E]
  [T1Space E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)

/-- The local homology of `M` at a point `x` in the source of an open partial homeomorphism
`φ : M → E` is that of `E` at `φ x`: excision onto the source of `φ`, the homeomorphism of the
source with the target, and excision onto the target give `Hₖ(M, M ∖ {x}) ≅ Hₖ(E, E ∖ {φ x})`
(`TauCeti.singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom`). -/
def singularHomologyComplSingletonIsoOfChart (k : ℕ) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R k ≅
      (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomology R k :=
  haveI := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of M) φ.open_source isClosed_singleton (Set.singleton_subset_iff.2 hx) k
  haveI := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of E) φ.open_target isClosed_singleton
    (Set.singleton_subset_iff.2 (φ.map_source hx)) k
  (asIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ) R k)).symm ≪≫
    asIso (TopPair.singularHomologyMap (TopPair.ofSubsetIso
      (X := TopCat.of φ.source) (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
      (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {φ x}ᶜ)
      fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom R k) ≪≫
    asIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of E) φ.target {φ x}ᶜ) R k)

/-- The isomorphism `TauCeti.singularHomologyComplSingletonIsoOfChart` commutes with the
excision maps from the source and target of `φ` and the homeomorphism between them. -/
@[reassoc]
lemma singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
    (k : ℕ) :
    TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ) R k ≫
        (singularHomologyComplSingletonIsoOfChart R φ hx k).hom =
      TopPair.singularHomologyMap (TopPair.ofSubsetIso
          (X := TopCat.of φ.source) (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
          (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {φ x}ᶜ)
          fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom R k ≫
        TopPair.singularHomologyMap
          (TopPair.excisionMap (X := TopCat.of E) φ.target {φ x}ᶜ) R k := by
  simp [singularHomologyComplSingletonIsoOfChart]

end Chart

variable {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)

/-- **Local homology at a point with a Euclidean chart.** For `x` in the source of an open
partial homeomorphism `φ : M → E`, the local homology `Hₖ₊₁(M, M ∖ {x})` is the degree-`k`
reduced homology of the unit sphere of `E`.  It is
`TauCeti.singularHomologyComplSingletonIsoOfChart`, followed by the reduced connecting morphism
of the pair `(E, E ∖ {φ x})`, an isomorphism since `E` is contractible, and by
`TauCeti.complSingletonHomotopyEquivSphere`. -/
def singularHomologyComplSingletonIso (k : ℕ) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R (k + 1) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : E) 1)) :=
  haveI : ContractibleSpace (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst :=
    inferInstanceAs (ContractibleSpace E)
  singularHomologyComplSingletonIsoOfChart R φ hx (k + 1) ≪≫
    asIso ((TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ R k) ≪≫
    (complSingletonHomotopyEquivSphere (φ x)).reducedSingularHomologyIso R k

/-- `TauCeti.singularHomologyComplSingletonIso` is the chart isomorphism followed by the reduced
connecting morphism of `(E, E ∖ {φ x})` and the map induced by
`TauCeti.complSingletonHomotopyEquivSphere`. -/
@[simp]
lemma singularHomologyComplSingletonIso_hom (k : ℕ) :
    (singularHomologyComplSingletonIso R φ hx k).hom =
      (singularHomologyComplSingletonIsoOfChart R φ hx (k + 1)).hom ≫
        (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ R k ≫
          (reducedSingularHomologyFunctor R k).map
            (TopCat.ofHom (complSingletonHomotopyEquivSphere (φ x)).toFun) := by
  have : ContractibleSpace (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst :=
    inferInstanceAs (ContractibleSpace E)
  rw [singularHomologyComplSingletonIso, Iso.trans_hom]
  exact congrArg (_ ≫ ·) ((Iso.trans_hom _ _).trans (congrArg₂ (· ≫ ·) (asIso_hom _)
    (ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom R _ k)))

/-- The inverse of `TauCeti.singularHomologyComplSingletonIso` is the map induced by the homotopy
inverse of `TauCeti.complSingletonHomotopyEquivSphere`, followed by the inverse of the reduced
connecting morphism of `(E, E ∖ {φ x})` and the inverse of the chart isomorphism. -/
@[simp]
lemma singularHomologyComplSingletonIso_inv (k : ℕ) :
    (singularHomologyComplSingletonIso R φ hx k).inv =
      (reducedSingularHomologyFunctor R k).map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (φ x)).invFun) ≫
        inv ((TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ R k)
            (I := @TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace _ _ _ _ _ R
              (inferInstanceAs (ContractibleSpace E)) k) ≫
          (singularHomologyComplSingletonIsoOfChart R φ hx (k + 1)).inv := by
  have : ContractibleSpace (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst :=
    inferInstanceAs (ContractibleSpace E)
  rw [singularHomologyComplSingletonIso, Iso.trans_inv]
  exact (congrArg (· ≫ _) ((Iso.trans_inv _ _).trans (congrArg₂ (· ≫ ·)
    (ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_inv R
      (complSingletonHomotopyEquivSphere (φ x)) k)
    (asIso_inv
      ((TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ R k))))).trans
    (Category.assoc _ _ _)

/-- **Local homology of a zero-dimensional chart**: at a point with a chart to a zero-dimensional
real normed space, the local homology `H₀(M, M ∖ {x})` is one copy of the coefficients.  Since `E`
is a point, `E ∖ {φ x}` is empty, so it is `TauCeti.singularHomologyComplSingletonIsoOfChart`
followed by the inverse of the quotient map from `H₀(E)` and by the augmentation of `H₀(E)`. -/
def singularHomologyComplSingletonIsoOfFinrankEqZero [FiniteDimensional ℝ E]
    (h : finrank ℝ E = 0) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R 0 ≅ R :=
  haveI : IsEmpty (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).snd :=
    have : Subsingleton E := Module.finrank_zero_iff.1 h
    ⟨fun z ↦ z.2 (Subsingleton.elim _ _)⟩
  haveI : IsIso ((TopPair.toSSetPair.obj
      (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E)))).right.homology₀ε R) :=
    haveI : PathConnectedSpace (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst :=
      inferInstanceAs (PathConnectedSpace E)
    inferInstanceAs
      (IsIso ((TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst.singularHomology₀ε R))
  singularHomologyComplSingletonIsoOfChart R φ hx 0 ≪≫
    (asIso ((TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyπ R 0)).symm ≪≫
    asIso ((TopPair.toSSetPair.obj
      (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E)))).right.homology₀ε R)

/-- The generator of the local homology `H₀(M, M ∖ {x})` of a zero-dimensional chart is the class
of the point `φ x` of `E`, carried by the quotient map and the inverse of the chart isomorphism. -/
@[simp]
lemma singularHomologyComplSingletonIsoOfFinrankEqZero_inv [FiniteDimensional ℝ E]
    (h : finrank ℝ E = 0) :
    (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).inv =
      singularHomology₀Section R (X := (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst) (φ x) ≫
        (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyπ R 0 ≫
          (singularHomologyComplSingletonIsoOfChart R φ hx 0).inv := by
  simp only [singularHomologyComplSingletonIsoOfFinrankEqZero, Iso.trans_inv, Iso.symm_inv,
    asIso_hom, asIso_inv, Category.assoc]
  have : PathConnectedSpace (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst :=
    inferInstanceAs (PathConnectedSpace E)
  have : IsIso ((TopPair.toSSetPair.obj
      (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E)))).right.homology₀ε R) :=
    inferInstanceAs
      (IsIso ((TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).fst.singularHomology₀ε R))
  congr 1
  exact IsIso.inv_eq_of_inv_hom_id (singularHomology₀Section_singularHomology₀ε R _)

/-- **Local homology in the top degree**: at a point with a chart to a real normed space of
dimension `n + 1`, the local homology `Hₙ₊₁(M, M ∖ {x})` is one copy of the coefficients.  It is
`TauCeti.singularHomologyComplSingletonIso` followed by the map on reduced homology induced by the
homeomorphism of the unit sphere of `E` with `TopCat.sphere n`
(`TauCeti.sphereHomeomorphOfFinrankEq` and `TauCeti.diskBoundaryHomeomorph`), and by
`TauCeti.reducedSingularHomologyTopCatSphereIso`. -/
def singularHomologyComplSingletonIsoOfFinrankEq {n : ℕ} (h : finrank ℝ E = n + 1) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R (n + 1) ≅ R :=
  haveI := Module.finite_of_finrank_eq_succ h
  singularHomologyComplSingletonIso R φ hx n ≪≫
    (reducedSingularHomologyFunctor R n).mapIso (TopCat.isoOfHomeo
      ((sphereHomeomorphOfFinrankEq
          (h.trans (finrank_euclideanSpace_ulift_fin.{w} (n + 1)).symm)).trans
        (diskBoundaryHomeomorph (n + 1)).symm : sphere (0 : E) 1 ≃ₜ TopCat.sphere.{w} n)) ≪≫
    reducedSingularHomologyTopCatSphereIso R n

/-- `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq` is
`TauCeti.singularHomologyComplSingletonIso`, followed by the map on reduced homology induced by the
homeomorphism of the unit sphere of `E` with `TopCat.sphere n`, and by
`TauCeti.reducedSingularHomologyTopCatSphereIso`. -/
@[simp]
lemma singularHomologyComplSingletonIsoOfFinrankEq_hom {n : ℕ} (h : finrank ℝ E = n + 1) :
    haveI := Module.finite_of_finrank_eq_succ h
    (singularHomologyComplSingletonIsoOfFinrankEq R φ hx h).hom =
      (singularHomologyComplSingletonIso R φ hx n).hom ≫
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom
          (((sphereHomeomorphOfFinrankEq
              (h.trans (finrank_euclideanSpace_ulift_fin.{w} (n + 1)).symm)).trans
            (diskBoundaryHomeomorph (n + 1)).symm : sphere (0 : E) 1 ≃ₜ TopCat.sphere.{w} n) :
            C(sphere (0 : E) 1, TopCat.sphere.{w} n))) ≫
          (reducedSingularHomologyTopCatSphereIso R n).hom :=
  (rfl)

/-- The inverse of `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq` is the inverse of
`TauCeti.reducedSingularHomologyTopCatSphereIso`, followed by the map on reduced homology induced
by the homeomorphism of `TopCat.sphere n` with the unit sphere of `E`, and by the inverse of
`TauCeti.singularHomologyComplSingletonIso`. -/
@[simp]
lemma singularHomologyComplSingletonIsoOfFinrankEq_inv {n : ℕ} (h : finrank ℝ E = n + 1) :
    haveI := Module.finite_of_finrank_eq_succ h
    (singularHomologyComplSingletonIsoOfFinrankEq R φ hx h).inv =
      (reducedSingularHomologyTopCatSphereIso R n).inv ≫
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom
          (((sphereHomeomorphOfFinrankEq
              (h.trans (finrank_euclideanSpace_ulift_fin.{w} (n + 1)).symm)).trans
            (diskBoundaryHomeomorph (n + 1)).symm : sphere (0 : E) 1 ≃ₜ TopCat.sphere.{w} n).symm :
            C(TopCat.sphere.{w} n, sphere (0 : E) 1))) ≫
          (singularHomologyComplSingletonIso R φ hx n).inv := by
  simp [singularHomologyComplSingletonIsoOfFinrankEq]
  rfl

end TauCeti
