/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Compat437Sph
public import Library.ThirdParty.Compat437
public import Mathlib.Topology.LocalAtTarget
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.LocalHomology.Basic
public import Library.ThirdParty.AlgebraicTopology.Sphere.CubeQuotient
public import Library.ThirdParty.Algebra.Group.ZMultiples

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Sphere.lean). -/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology AlgebraicTopology

open scoped unitInterval Topology.Homotopy

universe w

namespace TauCeti

private lemma diskBoundary_ext_iff {m : ℕ} {x y : TopCat.diskBoundary.{w} m} :
    x = y ↔ x.down = y.down :=
  ULift.ext_iff

variable (n : ℕ)

/-- The collapse `x ↦ (2 √(1 - ‖x‖²) x, 2 ‖x‖² - 1)` of the disk `𝔻 (n + 1)` onto the boundary
sphere `∂𝔻 (n + 2)` in universe `w`, through which `TauCeti.diskBoundaryGenLoop (n + 1)`
factors. -/
private def diskToDiskBoundary :
    TopCat.disk.{w} (n + 1) ⟶ TopCat.diskBoundary.{w} (n + 2) :=
  TopCat.ofHom (X := TopCat.disk.{w} (n + 1)) (Y := TopCat.diskBoundary.{w} (n + 2))
    ((ContinuousMap.mk ULift.up continuous_uliftUp).comp
      ((closedBallToSphere (n + 1)).comp ⟨ULift.down, continuous_uliftDown⟩))

private lemma diskToDiskBoundary_apply_down (z : TopCat.disk.{w} (n + 1)) :
    (diskToDiskBoundary.{w} n z).down = closedBallToSphere (n + 1)
      (z : ULift.{w} (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).down :=
  (rfl)

/-- Only the boundary sphere of the disk goes to the north pole. -/
private lemma diskToDiskBoundary_eq_diskBoundaryNorthPole_iff {z : TopCat.disk.{w} (n + 1)} :
    diskToDiskBoundary.{w} n z = diskBoundaryNorthPole.{w} (n + 1) ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion.{w} (n + 1)) := by
  rw [diskBoundary_ext_iff, diskToDiskBoundary_apply_down, diskBoundaryNorthPole_down,
    closedBallToSphere_eq_sphereNorthPole_iff, mem_range_diskBoundaryInclusion_iff]

/-- The interior of the disk, the preimage of the complement of the north pole. -/
private abbrev diskCollapseInterior : Set (TopCat.disk.{w} (n + 1)) :=
  diskToDiskBoundary.{w} n ⁻¹' {diskBoundaryNorthPole.{w} (n + 1)}ᶜ

/-- The collapse map is a bijection from the interior of the disk onto the complement of the
north pole. -/
private lemma bijOn_diskToDiskBoundary :
    BijOn (diskToDiskBoundary.{w} n) (diskCollapseInterior.{w} n)
      {diskBoundaryNorthPole.{w} (n + 1)}ᶜ := by
  refine ⟨fun _ hz ↦ hz, fun z hz w _ h ↦ ?_, fun y hy ↦ ?_⟩
  · rw [diskBoundary_ext_iff, diskToDiskBoundary_apply_down, diskToDiskBoundary_apply_down,
      closedBallToSphere_eq_closedBallToSphere_iff] at h
    rcases h with h | ⟨h, -⟩
    · exact ULift.ext h
    · exact (hz ((diskToDiskBoundary_eq_diskBoundaryNorthPole_iff n).2
        ((mem_range_diskBoundaryInclusion_iff _).2 h))).elim
  · obtain ⟨z, hz⟩ := closedBallToSphere_surjective (n := n + 1) y.down
    have hz' : diskToDiskBoundary.{w} n
        (ULift.up z : ULift.{w} (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) = y :=
      ULift.ext ((diskToDiskBoundary_apply_down n _).trans hz)
    exact ⟨_, Set.mem_compl_singleton_iff.2 (hz' ▸ hy), hz'⟩

/-- On the interior of the disk the collapse map is an open embedding. -/
private lemma isOpenEmbedding_diskToDiskBoundary_domRestrict :
    IsOpenEmbedding ((diskCollapseInterior.{w} n).domRestrict (diskToDiskBoundary.{w} n)) := by
  refine ⟨IsEmbedding.subtypeVal.comp (g := Subtype.val)
      (f := ({diskBoundaryNorthPole.{w} (n + 1)}ᶜ :
        Set (TopCat.diskBoundary.{w} (n + 2))).restrictPreimage (diskToDiskBoundary.{w} n))
      (IsClosedEmbedding.of_continuous_injective_isClosedMap
        ((diskToDiskBoundary.{w} n).hom.continuous.restrictPreimage) ?_
        (IsClosedMap.restrictPreimage
          (diskToDiskBoundary.{w} n).hom.continuous.isClosedMap _)).isEmbedding,
    ?_⟩
  · exact fun z w h ↦ Subtype.ext ((bijOn_diskToDiskBoundary n).injOn z.property w.property
      (congrArg Subtype.val h))
  · rw [range_domRestrict, (bijOn_diskToDiskBoundary n).image_eq]
    exact isOpen_compl_singleton

/-- The collapse map as an open partial homeomorphism from the interior of the disk onto the
complement of the north pole. -/
private def diskToDiskBoundaryChart :
    OpenPartialHomeomorph (TopCat.disk.{w} (n + 1)) (TopCat.diskBoundary.{w} (n + 2)) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((bijOn_diskToDiskBoundary.{w} n).toPartialEquiv _ _ _)
    (diskToDiskBoundary.{w} n).hom.continuous.continuousOn
    (isOpenEmbedding_diskToDiskBoundary_domRestrict.{w} n).isOpenMap
    (isOpen_compl_singleton.preimage (diskToDiskBoundary.{w} n).hom.continuous)

private lemma diskToDiskBoundaryChart_apply (z : TopCat.disk.{w} (n + 1)) :
    diskToDiskBoundaryChart.{w} n z = diskToDiskBoundary.{w} n z :=
  (rfl)

/-- The south pole of `∂𝔻 (n + 2)`, the image of the centre of the disk. -/
private abbrev southPole : TopCat.diskBoundary.{w} (n + 2) :=
  diskToDiskBoundaryChart.{w} n (diskCenter.{w} (n + 1))

/-- Only the centre of the disk goes to the south pole. -/
private lemma diskToDiskBoundary_eq_southPole_iff {z : TopCat.disk.{w} (n + 1)} :
    diskToDiskBoundary.{w} n z = southPole.{w} n ↔ z = diskCenter.{w} (n + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [southPole, diskToDiskBoundaryChart_apply, diskBoundary_ext_iff,
    diskToDiskBoundary_apply_down, diskToDiskBoundary_apply_down,
    closedBallToSphere_eq_closedBallToSphere_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact ULift.ext h
  · simp at h

private lemma southPole_ne_diskBoundaryNorthPole :
    southPole.{w} n ≠ diskBoundaryNorthPole.{w} (n + 1) := by
  rw [Ne, southPole, diskToDiskBoundaryChart_apply, diskToDiskBoundary_eq_diskBoundaryNorthPole_iff]
  exact diskCenter_notMem_range_diskBoundaryInclusion (n + 1)

private lemma diskCenter_mem_diskToDiskBoundaryChart_source :
    diskCenter.{w} (n + 1) ∈ (diskToDiskBoundaryChart.{w} n).source :=
  southPole_ne_diskBoundaryNorthPole n

private lemma mapsTo_diskToDiskBoundary_compl :
    MapsTo (diskToDiskBoundary.{w} n)
      ({diskCenter.{w} (n + 1)}ᶜ : Set (TopCat.disk.{w} (n + 1)))
      ({southPole.{w} n}ᶜ : Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2)))) :=
  fun _ hz h ↦ hz ((diskToDiskBoundary_eq_southPole_iff n).1 h)

/-- The collapse map as a map of pairs
`(𝔻 (n + 1), 𝔻 (n + 1) ∖ {0}) ⟶ (∂𝔻 (n + 2), ∂𝔻 (n + 2) ∖ {s})`. -/
private def diskToDiskBoundaryPairMap :
    TopPair.ofSubset ({diskCenter.{w} (n + 1)}ᶜ : Set (TopCat.disk.{w} (n + 1))) ⟶
      TopPair.ofSubset
        ({southPole.{w} n}ᶜ : Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2)))) :=
  TopPair.ofSubsetMap (diskToDiskBoundary.{w} n) (mapsTo_diskToDiskBoundary_compl n)

section Universe

variable {C : Type*} [Category C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Local homology at the centre of the disk.** The collapse map induces isomorphisms
`Hₖ(𝔻 (n + 1), 𝔻 (n + 1) ∖ {0}) ≅ Hₖ(∂𝔻 (n + 2), ∂𝔻 (n + 2) ∖ {s})` in any universe `w`, since it is
a homeomorphism near the centre. -/
private lemma isIso_singularHomologyMap_diskToDiskBoundaryPairMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (diskToDiskBoundaryPairMap.{w} n) R k) := by
  have hx := diskCenter_mem_diskToDiskBoundaryChart_source.{w} n
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of (TopCat.disk.{w} (n + 1))) (diskToDiskBoundaryChart.{w} n).open_source
    isClosed_singleton (singleton_subset_iff.2 hx) k
  have hfac := singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
    R (diskToDiskBoundaryChart.{w} n) hx k
  rw [← TopPair.singularHomologyMap_comp] at hfac
  have hpair : TopPair.excisionMap (X := TopCat.of (TopCat.disk.{w} (n + 1)))
      (diskToDiskBoundaryChart.{w} n).source {diskCenter.{w} (n + 1)}ᶜ ≫
        diskToDiskBoundaryPairMap.{w} n =
      (TopPair.ofSubsetIso (X := TopCat.of (diskToDiskBoundaryChart.{w} n).source)
        (Y := TopCat.of (diskToDiskBoundaryChart.{w} n).target)
        (diskToDiskBoundaryChart.{w} n).toHomeomorphSourceTarget
        (B := Subtype.val ⁻¹' {diskCenter.{w} (n + 1)}ᶜ)
        (B' := Subtype.val ⁻¹' {diskToDiskBoundaryChart.{w} n (diskCenter.{w} (n + 1))}ᶜ)
        fun z ↦ ((diskToDiskBoundaryChart.{w} n).injOn.eq_iff z.property hx).not.symm).hom ≫
      TopPair.excisionMap (X := TopCat.of (TopCat.diskBoundary.{w} (n + 2)))
        (diskToDiskBoundaryChart.{w} n).target
        {diskToDiskBoundaryChart.{w} n (diskCenter.{w} (n + 1))}ᶜ := by
    apply TopPair.hom_ext_of_fst
    ext z
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    erw [TopPair.excisionMap_fst_apply, TopPair.excisionMap_fst_apply, TopPair.ofSubsetIso_hom,
      TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    rfl
  rw [← hpair, TopPair.singularHomologyMap_comp, cancel_epi] at hfac
  rw [← hfac]
  infer_instance

private lemma mapsTo_id_diskBoundaryNorthPole :
    MapsTo (𝟙 (TopCat.of (TopCat.diskBoundary.{w} (n + 2))))
      ({diskBoundaryNorthPole.{w} (n + 1)} : Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2))))
      ({southPole.{w} n}ᶜ : Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2)))) := by
  rintro _ rfl h
  exact southPole_ne_diskBoundaryNorthPole n h.symm

private lemma diskHomeomorphCube_symm_diskHomeomorphCube_down (z : TopCat.disk.{w} (n + 1)) :
    ((diskHomeomorphCube.{0} (n + 1)).symm (diskHomeomorphCube.{w} (n + 1) z)).down =
      (z : ULift.{w} (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).down := by
  let z₀ : TopCat.disk.{0} (n + 1) :=
    (ULift.up (z : ULift.{w} (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).down :
      ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  have hz : diskHomeomorphCube.{w} (n + 1) z = diskHomeomorphCube.{0} (n + 1) z₀ := by
    rw [diskHomeomorphCube_apply, diskHomeomorphCube_apply]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_diskHomeomorphClosedBall_apply, coe_diskHomeomorphClosedBall_apply]
  rw [hz, Homeomorph.symm_apply_apply]

/-- The tautological loop on `∂𝔻 (n + 2)`, read on the disk, is the collapse map: the composite
`(𝔻 (n + 1), ∂𝔻 (n + 1)) ⟶ (Iⁿ⁺¹, ∂Iⁿ⁺¹) ⟶ (∂𝔻 (n + 2), {N}) ⟶ (∂𝔻 (n + 2), ∂𝔻 (n + 2) ∖ {s})`
equals
`(𝔻 (n + 1), ∂𝔻 (n + 1)) ⟶ (𝔻 (n + 1), 𝔻 (n + 1) ∖ {0}) ⟶ (∂𝔻 (n + 2), ∂𝔻 (n + 2) ∖ {s})`. -/
private lemma diskBoundaryPairToCube_comp_toCubeBoundaryPairHom :
    diskBoundaryPairToCube.{w} (n + 1) ≫
        GenLoop.toCubeBoundaryPairHom (diskBoundaryGenLoop.{w} (n + 1)) ≫
          TopPair.ofSubsetMap (𝟙 _) (mapsTo_id_diskBoundaryNorthPole.{w} n) =
      diskBoundaryPairToComplDiskCenter.{w} (n + 1) ≫ diskToDiskBoundaryPairMap.{w} n := by
  apply TopPair.hom_ext_of_fst
  ext z
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply,
    GenLoop.toCubeBoundaryPairHom_fst_apply, diskBoundaryPairToCube_fst_apply_down]
  erw [TopPair.ofSubsetMap_fst_apply, ConcreteCategory.id_apply]
  apply ULift.ext
  rw [diskBoundaryGenLoop_apply_down, sphereGenLoop_apply, cubeToSphere_apply]
  erw [diskHomeomorphCube_symm_diskHomeomorphCube_down, diskBoundaryPairToComplDiskCenter_fst]
  rfl

/-- **The Hurewicz class of the tautological loop generates the top homology of the lifted sphere**
in every universe `w`: `GenLoop.hurewicz R (diskBoundaryGenLoop (n + 1))` is an isomorphism
`R ≅ Hₙ₊₁(∂𝔻 (n + 2); R)`. -/
instance isIso_hurewicz_diskBoundaryGenLoop :
    IsIso (GenLoop.hurewicz R (diskBoundaryGenLoop.{w} (n + 1))) := by
  have hN := mapsTo_id_diskBoundaryNorthPole.{w} n
  have hπ : (singularHomologyIsoOfSubsetSingleton R n (diskBoundaryNorthPole.{w} (n + 1))).hom ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) hN) R (n + 1) =
        (TopPair.ofSubset ({southPole.{w} n}ᶜ :
          Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2))))).singularHomologyπ R (n + 1) := by
    have h := TopPair.singularHomologyπ_naturality (R := R) (TopPair.ofSubsetMap (𝟙 _) hN) (n + 1)
    erw [TopPair.ofSubsetMap_fst, CategoryTheory.Functor.map_id, SSet.homologyMap_id,
      Category.id_comp] at h
    rw [singularHomologyIsoOfSubsetSingleton_hom]
    exact h.symm
  have : ContractibleSpace (TopPair.ofSubset ({southPole.{w} n}ᶜ :
      Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2))))).snd :=
    contractibleSpace_diskBoundary_compl_singleton (southPole.{w} n)
  have : IsIso (X := ((singularHomologyFunctor C (n + 1)).obj R).obj
      (TopCat.of (TopCat.diskBoundary.{w} (n + 2))))
      ((TopPair.ofSubset ({southPole.{w} n}ᶜ :
        Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2))))).singularHomologyπ R (n + 1)) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace _ R n
  have := isIso_singularHomologyMap_diskBoundaryPairToComplDiskCenter.{w} R (n + 1) (n + 1)
  have := isIso_singularHomologyMap_diskToDiskBoundaryPairMap.{w} n R (n + 1)
  have hfac : GenLoop.hurewicz R (diskBoundaryGenLoop.{w} (n + 1)) ≫
      (TopPair.ofSubset ({southPole.{w} n}ᶜ :
        Set (TopCat.of (TopCat.diskBoundary.{w} (n + 2))))).singularHomologyπ R (n + 1) =
      (singularHomologyDiskBoundaryPairIso.{w} R (n + 1)).inv ≫
        TopPair.singularHomologyMap (diskBoundaryPairToComplDiskCenter.{w} (n + 1)) R (n + 1) ≫
          TopPair.singularHomologyMap (diskToDiskBoundaryPairMap.{w} n) R (n + 1) := by
    rw [← hπ, GenLoop.hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom_assoc,
      singularHomologyCubeBoundaryPairIso_inv, Category.assoc,
      ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
      diskBoundaryPairToCube_comp_toCubeBoundaryPairHom, TopPair.singularHomologyMap_comp]
  exact IsIso.of_isIso_fac_right hfac

/-- **The collapse of the boundary of the cube onto `∂𝔻 (n + 2)` induces an isomorphism on relative
homology** in every universe `w`. -/
instance isIso_singularHomologyMap_toCubeBoundaryPairHom_diskBoundaryGenLoop :
    IsIso (TopPair.singularHomologyMap
      (GenLoop.toCubeBoundaryPairHom.{w} (diskBoundaryGenLoop.{w} (n + 1))) R (n + 1)) := by
  rw [← Iso.hom_inv_id_assoc (singularHomologyCubeBoundaryPairIso.{w} R (n + 1))
    (TopPair.singularHomologyMap _ R (n + 1)),
    ← GenLoop.hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom]
  infer_instance

end Universe

section Small

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- **The Hurewicz class of the tautological loop generates the top homology of the sphere.**
The class of `TauCeti.cubeToSphere : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (Sⁿ⁺¹, N)` under the Hurewicz map is an
isomorphism `R ≅ Hₙ₊₁(Sⁿ⁺¹; R)`: the collapse of the boundary of the cube sends the fundamental
class of the cube to a fundamental class of the sphere. -/
instance isIso_hurewicz_sphereGenLoop :
    IsIso (GenLoop.hurewicz R (sphereGenLoop (n + 1))) := by
  let e : TopCat.diskBoundary.{0} (n + 2) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    Homeomorph.ulift
  let f : C(TopCat.diskBoundary.{0} (n + 2), sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    e.toContinuousMap
  have hN : f (diskBoundaryNorthPole.{0} (n + 1)) = sphereNorthPole (n + 1) :=
    diskBoundaryNorthPole_down.{0} (n + 1)
  have hloop : GenLoop.map f hN (diskBoundaryGenLoop.{0} (n + 1)) = sphereGenLoop (n + 1) := by
    apply Subtype.ext
    refine ContinuousMap.ext fun y ↦ ?_
    rw [DFunLike.congr_fun (GenLoop.coe_map _ _ _) y]
    exact diskBoundaryGenLoop_apply_down.{0} (n + 1) y
  have : IsIso (TopCat.ofHom f) :=
    TopCat.isIso_of_bijective_of_isClosedMap _ e.bijective e.isClosedMap
  rw [← hloop, GenLoop.hurewicz_map]
  infer_instance

/-- **The collapse of the boundary of the cube induces an isomorphism on relative homology.** The
map of pairs `TauCeti.cubeToSphere : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (Sⁿ⁺¹, N)` induces an isomorphism
`Hₙ₊₁(Iⁿ⁺¹, ∂Iⁿ⁺¹; R) ≅ Hₙ₊₁(Sⁿ⁺¹, N; R)`. -/
instance isIso_singularHomologyMap_toCubeBoundaryPairHom_sphereGenLoop :
    IsIso (TopPair.singularHomologyMap
      (GenLoop.toCubeBoundaryPairHom.{0} (sphereGenLoop (n + 1))) R (n + 1)) := by
  rw [← Iso.hom_inv_id_assoc (singularHomologyCubeBoundaryPairIso R (n + 1))
    (TopPair.singularHomologyMap _ R (n + 1)),
    ← GenLoop.hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom]
  infer_instance

end Small

end TauCeti

namespace GenLoop

open TauCeti

section Small

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C) {n : ℕ}
  {X : Type} [TopologicalSpace X] {x : X}

/-- **Every Hurewicz class is the image of that of the tautological loop**: the Hurewicz class of
a generalized loop `p` is the image of the Hurewicz class of `TauCeti.sphereGenLoop (n + 1)` under
`(GenLoop.toSphere p)_* : Hₙ₊₁(Sⁿ⁺¹; R) ⟶ Hₙ₊₁(X; R)`. -/
theorem hurewicz_eq_hurewicz_sphereGenLoop_comp (p : Ω^ (Fin (n + 1)) X x) :
    hurewicz R p = hurewicz R (sphereGenLoop (n + 1)) ≫
      ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom (toSphere p)) := by
  rw [← hurewicz_map R (toSphere p) (toSphere_sphereNorthPole p), map_toSphere_sphereGenLoop]

end Small

section Universe

variable {C : Type*} [Category C] [HasCoproducts.{w} C] [Abelian C] (R : C) {n : ℕ}
  {X : Type w} [TopologicalSpace X] {x : X}

/-- **Every Hurewicz class in universe `w` is the image of that of `diskBoundaryGenLoop`**: the
Hurewicz class of `p` is the image of `GenLoop.hurewicz R (diskBoundaryGenLoop (n + 1))` under
`(GenLoop.diskBoundaryMap p)_* : Hₙ₊₁(∂𝔻 (n + 2); R) ⟶ Hₙ₊₁(X; R)`. -/
theorem hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp (p : Ω^ (Fin (n + 1)) X x) :
    hurewicz R p = hurewicz R (diskBoundaryGenLoop.{w} (n + 1)) ≫
      ((singularHomologyFunctor C (n + 1)).obj R).map (diskBoundaryMap (X := TopCat.of X) p) :=
  (congrArg (hurewicz R) (map_diskBoundaryMap_diskBoundaryGenLoop (X := TopCat.of X) p)).symm.trans
    (hurewicz_map R (diskBoundaryMap (X := TopCat.of X) p).hom
      (diskBoundaryMap_diskBoundaryNorthPole (X := TopCat.of X) p)
      (diskBoundaryGenLoop.{w} (n + 1)))

end Universe

end GenLoop

namespace HomotopyGroup

open TauCeti

section Transport

variable {X : Type w} [TopologicalSpace X] {x y : X}
  {C : Type*} [Category C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)

/-- **The Hurewicz map is invariant under base-point change.** Transporting a class of
`πₙ₊₁(X, x)` along a path does not change its Hurewicz class in `Hₙ₊₁(X; R)`. -/
@[simp]
theorem hurewicz_homotopyGroupTransport (γ : Path x y) (a : HomotopyGroup (Fin (n + 1)) X x) :
    hurewicz R n (homotopyGroupTransport γ a) = hurewicz R n a := by
  induction a using Quotient.inductionOn with | h f => ?_
  rw [homotopyGroupTransport_mk, hurewicz_mk, hurewicz_mk,
    GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp (p := GenLoop.transport γ f),
    GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp (p := f)]
  obtain ⟨H⟩ := (GenLoop.collarHomotopyAlong γ f).homotopic_toSphere
  let H' : (GenLoop.diskBoundaryMap (X := TopCat.of X) f).hom.Homotopy
      (GenLoop.diskBoundaryMap (X := TopCat.of X) (GenLoop.transport γ f)).hom :=
    (H.compContinuousMap ⟨ULift.down, continuous_uliftDown⟩).cast
      (ContinuousMap.ext fun s ↦ (GenLoop.diskBoundaryMap_apply (X := TopCat.of X) f s).symm)
      (ContinuousMap.ext fun s ↦ (GenLoop.diskBoundaryMap_apply (X := TopCat.of X) _ s).symm)
  exact congrArg (_ ≫ ·) (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := GenLoop.diskBoundaryMap (X := TopCat.of X) (GenLoop.transport γ f))
    (g := GenLoop.diskBoundaryMap (X := TopCat.of X) f) H'.symm R (n + 1))

end Transport

/-- The integral Hurewicz homomorphism is invariant under base-point change. -/
@[simp]
theorem hurewiczIntHom_homotopyGroupTransport {X : Type} [TopologicalSpace X] {x y : X}
    (γ : Path x y) {n : ℕ} (a : HomotopyGroup (Fin (n + 1)) X x) :
    hurewiczIntHom X y n (Additive.ofMul (homotopyGroupTransport γ a)) =
      hurewiczIntHom X x n (Additive.ofMul a) := by
  rw [hurewiczIntHom_apply, hurewiczIntHom_apply, toMul_ofMul, toMul_ofMul,
    hurewicz_homotopyGroupTransport]

variable {X : Type} [TopologicalSpace X] {x y : X}

/-- The universe-polymorphic integral Hurewicz homomorphism is invariant under base-point
change. -/
@[simp]
theorem hurewiczUliftIntHom_homotopyGroupTransport {X : Type w} [TopologicalSpace X] {x y : X}
    (γ : Path x y) {n : ℕ} (a : HomotopyGroup (Fin (n + 1)) X x) :
    hurewiczUliftIntHom X y n (Additive.ofMul (homotopyGroupTransport γ a)) =
      hurewiczUliftIntHom X x n (Additive.ofMul a) := by
  rw [hurewiczUliftIntHom_apply, hurewiczUliftIntHom_apply, toMul_ofMul, toMul_ofMul,
    hurewicz_homotopyGroupTransport]

end HomotopyGroup
