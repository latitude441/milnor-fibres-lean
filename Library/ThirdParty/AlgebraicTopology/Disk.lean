/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Homotopy.Contractible
public import Library.ThirdParty.Topology.Category.TopPair
public import Library.ThirdParty.Topology.Homotopy.Cube.Radius
public import Library.ThirdParty.Topology.Homotopy.Extension.Ball
public import Library.ThirdParty.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.Contractible
public import Library.ThirdParty.Topology.Homotopy.HomotopyEquiv
public import Library.ThirdParty.Topology.Homotopy.PuncturedStarConvex

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Disk.lean). -/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.TopCat

/-- The `n`-dimensional Euclidean disk is contractible. -/
instance contractibleSpace_disk (n : ℕ) :
    ContractibleSpace (TopCat.disk n) := by
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.contractibleSpace_closedBall (x := 0) (r := 1) (by norm_num)
  exact inferInstanceAs
    (ContractibleSpace (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The boundary of the `n`-dimensional disk is path-connected when `n ≥ 2`. -/
lemma pathConnectedSpace_diskBoundary {n : ℕ} (hn : 2 ≤ n) :
    PathConnectedSpace (TopCat.diskBoundary n) := by
  change PathConnectedSpace (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
  let _ : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere
        (E := EuclideanSpace ℝ (Fin n))
        (by
          rw [← Module.finrank_eq_rank]
          norm_num [finrank_euclideanSpace_fin]
          omega)
        0 (by norm_num))
  exact Homeomorph.ulift.symm.pathConnectedSpace

/-- The sphere `TopCat.sphere (n + 1)` of positive dimension, the boundary of the `(n + 2)`-disk,
is path-connected. -/
instance pathConnectedSpace_sphere (n : ℕ) : PathConnectedSpace (TopCat.sphere.{u} (n + 1)) :=
  pathConnectedSpace_diskBoundary (by omega)

/-- The `n`-dimensional disk is a `T₃` space, in particular Hausdorff, being homeomorphic to a
closed ball in Euclidean space. -/
instance t3Space_disk (n : ℕ) : T3Space (TopCat.disk.{u} n) :=
  inferInstanceAs (T3Space (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The `n`-dimensional disk is compact, being homeomorphic to a closed ball in Euclidean space. -/
instance compactSpace_disk (n : ℕ) : CompactSpace (TopCat.disk.{u} n) :=
  inferInstanceAs (CompactSpace (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The inclusion `∂𝔻 n ⟶ 𝔻 n` of the boundary sphere of the disk is a closed embedding, being an
injective map from a compact space to a Hausdorff one. -/
theorem isClosedEmbedding_diskBoundaryInclusion (n : ℕ) :
    Topology.IsClosedEmbedding (TopCat.diskBoundaryInclusion.{u} n) :=
  (TopCat.diskBoundaryInclusion n).hom.continuous.isClosedEmbedding
    ((TopCat.mono_iff_injective _).1 inferInstance)

/-- The inclusion `∂𝔻 n ⟶ 𝔻 n` of the boundary sphere of the disk keeps the underlying vector of
`EuclideanSpace ℝ (Fin n)`. -/
lemma coe_diskBoundaryInclusion_apply_down (n : ℕ) (s : TopCat.diskBoundary.{u} n) :
    ((TopCat.diskBoundaryInclusion n s :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      ((s : ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- A point of the boundary sphere has norm `1` in the disk. -/
@[simp]
theorem norm_diskBoundaryInclusion {n : ℕ} (s : TopCat.diskBoundary.{u} n) :
    ‖(TopCat.diskBoundaryInclusion n s).down.1‖ = 1 :=
  mem_sphere_zero_iff_norm.1 s.down.2

end TauCeti.TopCat

namespace TauCeti

/-- The standard pair consisting of the `n`-dimensional disk and its boundary, used to express
relative singular homology of the disk with respect to its boundary. -/
abbrev diskBoundaryPair (n : ℕ) : TopPair.{u} :=
  TopPair.of (TopCat.diskBoundaryInclusion n)
    (TopCat.isClosedEmbedding_diskBoundaryInclusion n).isEmbedding

@[simp]
lemma diskBoundaryPair_fst (n : ℕ) :
    (diskBoundaryPair n).fst = TopCat.disk n := rfl

@[simp]
lemma diskBoundaryPair_snd (n : ℕ) :
    (diskBoundaryPair n).snd = TopCat.diskBoundary n := rfl

/-- The ambient space of the pair consisting of a disk and its boundary is contractible.  This
lets instances about pairs with contractible ambient space apply to `diskBoundaryPair n`. -/
instance contractibleSpace_diskBoundaryPair_fst (n : ℕ) :
    ContractibleSpace (diskBoundaryPair.{u} n).fst :=
  TopCat.contractibleSpace_disk n

/-- Mathlib's boundary `TopCat.diskBoundary n` of the `n`-disk, the universe lift of the unit
sphere of `EuclideanSpace ℝ (Fin n)`, is homeomorphic to the unit sphere of the Euclidean space
`EuclideanSpace ℝ (ULift (Fin n))` of the same dimension in the lifted universe. -/
def diskBoundaryHomeomorph (n : ℕ) :
    TopCat.diskBoundary.{u} n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1 :=
  Homeomorph.ulift.trans <|
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)))
      |>.toHomeomorph.subtype fun x ↦ by simp

/-- The coordinates of the point of the boundary sphere corresponding to a point of the unit sphere
of `EuclideanSpace ℝ (ULift (Fin n))` under `TauCeti.diskBoundaryHomeomorph`. -/
lemma diskBoundaryHomeomorph_symm_apply_down_apply {n : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) (i : Fin n) :
    ((((diskBoundaryHomeomorph n).symm v : TopCat.diskBoundary.{u} n) :
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) i = (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) (ULift.up i) := by
  rw [diskBoundaryHomeomorph]
  rfl

/-- The antipodal map `x ↦ -x` of the boundary sphere `TopCat.diskBoundary n` of the `n`-disk. -/
def diskBoundaryNeg (n : ℕ) : TopCat.diskBoundary.{u} n ⟶ TopCat.diskBoundary.{u} n :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (-x.down), by fun_prop⟩

@[simp]
lemma diskBoundaryNeg_apply_down {n : ℕ} (x : TopCat.diskBoundary.{u} n) :
    (diskBoundaryNeg n x).down = -x.down :=
  (rfl)

/-- The antipodal map of the boundary sphere of a disk is an involution. -/
@[simp]
lemma diskBoundaryNeg_diskBoundaryNeg_apply {n : ℕ} (x : TopCat.diskBoundary.{u} n) :
    diskBoundaryNeg n (diskBoundaryNeg n x) = x :=
  ULift.ext (neg_neg x.down)

/-- The homeomorphism from the Euclidean closed unit disk `TopCat.disk n` onto the closed unit ball
of the sup norm on `Fin n → ℝ`: the radial rescaling `ContinuousLinearEquiv.unitBallHomeomorph` of
the coordinate identification `EuclideanSpace.equiv` (`TauCeti.coe_diskHomeomorphClosedBall_apply`).
It carries the boundary sphere onto the unit sphere of the sup norm
(`TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff`). -/
def diskHomeomorphClosedBall (n : ℕ) : TopCat.disk.{u} n ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 :=
  Homeomorph.ulift.trans <| ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.image _).trans
    (Homeomorph.setCongr (EuclideanSpace.equiv (Fin n) ℝ).image_unitBallHomeomorph_closedBall)

@[simp]
lemma coe_diskHomeomorphClosedBall_apply {n : ℕ} (z : TopCat.disk.{u} n) :
    (diskHomeomorphClosedBall n z : Fin n → ℝ) =
      (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph
        ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
          EuclideanSpace ℝ (Fin n)) :=
  (rfl)

/-- A point of the Euclidean disk `TopCat.disk n` lies on its boundary sphere exactly when it has
norm one. -/
lemma mem_range_diskBoundaryInclusion_iff {n : ℕ} (z : TopCat.disk.{u} n) :
    z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) ↔
      ‖((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n))‖ = 1 := by
  refine ⟨?_, fun h ↦ ⟨ULift.up ⟨_, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩
  rintro ⟨s, rfl⟩
  exact mem_sphere_zero_iff_norm.1
    (s : ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down.2

/-- The centre `0` of the Euclidean disk `TopCat.disk n`. -/
def diskCenter (n : ℕ) : TopCat.disk.{u} n :=
  (ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
    ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

@[simp]
lemma coe_diskCenter_down (n : ℕ) :
    (((diskCenter.{u} n : TopCat.disk.{u} n) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) = 0 :=
  (rfl)

/-- The centre of the disk does not lie on its boundary sphere. -/
lemma diskCenter_notMem_range_diskBoundaryInclusion (n : ℕ) :
    diskCenter.{u} n ∉ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  rw [mem_range_diskBoundaryInclusion_iff, coe_diskCenter_down]
  simp

/-- The straight-line contraction of the disk `TopCat.disk n` onto its centre: at time `t` it
sends `x` to `(1 - t) • x`. -/
def diskContraction (n : ℕ) :
    (ContinuousMap.id (TopCat.disk.{u} n)).Homotopy
      (ContinuousMap.const (TopCat.disk.{u} n) (diskCenter n)) where
  toFun p := (ULift.up ⟨(unitInterval.symm p.1 : ℝ) •
      ((p.2 : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)),
      (convex_closedBall _ _).smul_mem_of_zero_mem (Metric.mem_closedBall_self zero_le_one)
        (p.2 : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down.2
        (unitInterval.symm p.1).2⟩ :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
  continuous_toFun := continuous_uliftUp.comp <| Continuous.subtype_mk
    ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))) _
  map_zero_left _ := ULift.ext (Subtype.ext (by simp))
  map_one_left _ := ULift.ext (Subtype.ext (by simp))

/-- The straight-line contraction sends `x` at time `t` to `(1 - t) • x`. -/
@[simp]
lemma coe_diskContraction_apply_down (n : ℕ) (t : unitInterval) (x : TopCat.disk.{u} n) :
    (((diskContraction n (t, x) : TopCat.disk.{u} n) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      (1 - (t : ℝ)) • ((x : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) :=
  (rfl)

/-- A point of the disk is sent to the unit sphere of the sup norm by
`TauCeti.diskHomeomorphClosedBall` exactly when it lies on the boundary sphere. -/
lemma norm_diskHomeomorphClosedBall_eq_one_iff {n : ℕ} (z : TopCat.disk.{u} n) :
    ‖(diskHomeomorphClosedBall n z : Fin n → ℝ)‖ = 1 ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  rw [coe_diskHomeomorphClosedBall_apply, ← mem_sphere_zero_iff_norm,
    mem_range_diskBoundaryInclusion_iff, ← mem_sphere_zero_iff_norm]
  conv_lhs => rw [← (EuclideanSpace.equiv (Fin n) ℝ).image_unitBallHomeomorph_sphere]
  exact (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.injective.mem_set_image

/-- The dimension of the Euclidean space `EuclideanSpace ℝ (ULift (Fin n))`. -/
lemma finrank_euclideanSpace_ulift_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin n))) = n := by
  rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]

/-- A disk boundary is Hausdorff, as a lifted subspace of Euclidean space. -/
instance t2Space_diskBoundary (n : ℕ) : T2Space (TopCat.diskBoundary.{u} n) :=
  inferInstanceAs (T2Space (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The boundary of the `0`-disk is empty. -/
instance isEmpty_diskBoundary_zero : IsEmpty (TopCat.diskBoundary.{u} 0) :=
  have : Subsingleton (EuclideanSpace ℝ (ULift.{u} (Fin 0))) :=
    Module.finrank_zero_iff.mp (finrank_euclideanSpace_ulift_fin 0)
  have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 0))) 1) :=
    Set.isEmpty_coe_sort.mpr (Metric.sphere_eq_empty_of_subsingleton one_ne_zero)
  (diskBoundaryHomeomorph 0).toEquiv.isEmpty

/-- The boundary sphere of a disk of positive dimension is nonempty. -/
instance nonempty_diskBoundary_succ (n : ℕ) : Nonempty (TopCat.diskBoundary.{u} (n + 1)) :=
  ⟨ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-- The boundary sphere of the `n`-disk is nonempty exactly when `n ≠ 0`. -/
@[simp]
theorem nonempty_diskBoundary_iff {n : ℕ} : Nonempty (TopCat.diskBoundary.{u} n) ↔ n ≠ 0 := by
  cases n
  · simpa using not_nonempty_iff.2 isEmpty_diskBoundary_zero
  · simpa using nonempty_diskBoundary_succ _

/-- The `n`-sphere is nonempty. -/
instance nonempty_topCatSphere (n : ℕ) : Nonempty (TopCat.sphere.{u} n) :=
  nonempty_diskBoundary_succ n

/-- The subspace of the pair consisting of the `0`-disk and its boundary is empty.  This lets
instances about pairs with empty subspace apply to `diskBoundaryPair 0`. -/
instance isEmpty_diskBoundaryPair_zero_snd : IsEmpty (diskBoundaryPair.{u} 0).snd :=
  inferInstanceAs (IsEmpty (TopCat.diskBoundary.{u} 0))

section CubePair

open scoped unitInterval Topology

variable (n : ℕ)

/-- The cube `Iⁿ` and its boundary `∂Iⁿ` as a topological pair, lifted to the universe `w`. -/
abbrev cubeBoundaryPair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (ULift.{u} (I^(Fin n))))
    (ULift.down ⁻¹' Cube.boundary (Fin n))

/-- A singular `m`-cube of the ambient space of a pair `P` sending the boundary of the cube into
the subspace, as a map of pairs `(Iᵐ, ∂Iᵐ) ⟶ P`. -/
def cubeBoundaryPairHom {P : TopPair.{u}} {m : ℕ} (c : C(I^(Fin m), P.fst))
    (hc : Set.MapsTo c (Cube.boundary (Fin m)) (Set.range P.map)) :
    cubeBoundaryPair.{u} m ⟶ P :=
  TopPair.ofHom (TopCat.ofHom (c.comp ⟨ULift.down, continuous_uliftDown⟩))
    (TopCat.ofHom (P.liftSnd ((c.comp ⟨ULift.down, continuous_uliftDown⟩).comp
      ⟨Subtype.val, continuous_subtype_val⟩) fun z ↦ hc z.2))
    (by ext z; exact TopPair.map_liftSnd _ _ z)

@[simp]
lemma cubeBoundaryPairHom_fst_apply {P : TopPair.{u}} {m : ℕ} (c : C(I^(Fin m), P.fst))
    (hc : Set.MapsTo c (Cube.boundary (Fin m)) (Set.range P.map))
    (z : (cubeBoundaryPair.{u} m).fst) :
    TopPair.Hom.fst (cubeBoundaryPairHom c hc) z = c z.down :=
  (rfl)

/-- The ambient map of `TauCeti.cubeBoundaryPairHom c hc` is `c` precomposed with `ULift.down`. -/
lemma cubeBoundaryPairHom_fst_hom {P : TopPair.{u}} {m : ℕ} (c : C(I^(Fin m), P.fst))
    (hc : Set.MapsTo c (Cube.boundary (Fin m)) (Set.range P.map)) :
    (TopPair.Hom.fst (cubeBoundaryPairHom c hc)).hom = c.comp ⟨ULift.down, continuous_uliftDown⟩ :=
  (rfl)

/-- The pair `Y × (Iᵐ, ∂Iᵐ)`, whose cube is lifted to the universe of `Y`, is the pair of
`Y × Iᵐ` over the boundary of the cube, the preimage of `∂Iᵐ` under the projection
`Y × Iᵐ → Iᵐ`. This identifies the relative homology of `Y × (Iᵐ, ∂Iᵐ)` with the relative
homology of a space over the cube restricted to the boundary. -/
def cubeBoundaryPairProdLeftIso (Y : TopCat.{u}) (m : ℕ) :
    (cubeBoundaryPair.{u} m).prodLeft Y ≅
      TopPair.ofSubset (X := TopCat.of (Y × (Fin m → I)))
        (ContinuousMap.snd ⁻¹' Cube.boundary (Fin m)) where
  hom := TopPair.ofHom
    (TopCat.ofHom ((ContinuousMap.id _).prodMap ⟨ULift.down, continuous_uliftDown⟩))
    (TopCat.ofHom ⟨fun x ↦ ⟨(x.1, x.2.1.down), x.2.2⟩, by fun_prop⟩) rfl
  inv := TopPair.ofHom
    (TopCat.ofHom ((ContinuousMap.id _).prodMap ⟨ULift.up, continuous_uliftUp⟩))
    (TopCat.ofHom ⟨fun x ↦ (x.1.1, ⟨ULift.up x.1.2, x.2⟩), by fun_prop⟩) rfl
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

/-- `TauCeti.cubeBoundaryPairProdLeftIso` lowers the cube coordinate out of `ULift`. -/
@[simp]
theorem cubeBoundaryPairProdLeftIso_hom_fst_apply (Y : TopCat.{u}) (m : ℕ)
    (z : Y × ULift.{u} (Fin m → I)) :
    TopPair.Hom.fst (cubeBoundaryPairProdLeftIso Y m).hom z = (z.1, z.2.down) :=
  (rfl)

/-- The inverse of `TauCeti.cubeBoundaryPairProdLeftIso` lifts the cube coordinate to `ULift`. -/
@[simp]
theorem cubeBoundaryPairProdLeftIso_inv_fst_apply (Y : TopCat.{u}) (m : ℕ)
    (z : Y × (Fin m → I)) :
    TopPair.Hom.fst (cubeBoundaryPairProdLeftIso Y m).inv z = (z.1, ULift.up z.2) :=
  (rfl)

/-- The homeomorphism from the Euclidean disk `Dⁿ` onto the cube `Iⁿ`: the radial rescaling of the
disk onto the closed unit ball of the sup norm on `Fin n → ℝ`, followed by the inverse of the affine
homeomorphism `TauCeti.cubeHomeomorphClosedBall` of the cube onto that ball. -/
def diskHomeomorphCube : TopCat.disk.{u} n ≃ₜ (I^(Fin n)) :=
  (diskHomeomorphClosedBall n).trans (cubeHomeomorphClosedBall (Fin n)).symm

variable {n} in
/-- `TauCeti.diskHomeomorphCube` is the radial rescaling of the disk onto the closed unit ball of
the sup norm, followed by the inverse of the affine homeomorphism of the cube onto that ball. -/
lemma diskHomeomorphCube_apply (z : TopCat.disk.{u} n) :
    diskHomeomorphCube n z =
      (cubeHomeomorphClosedBall (Fin n)).symm (diskHomeomorphClosedBall n z) := by
  rw [diskHomeomorphCube, Homeomorph.trans_apply]

variable {n} in
/-- `TauCeti.diskHomeomorphCube` carries the boundary sphere of the disk onto the boundary of the
cube. -/
theorem diskHomeomorphCube_mem_boundary_iff (z : TopCat.disk.{u} n) :
    diskHomeomorphCube n z ∈ Cube.boundary (Fin n) ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  rw [← norm_diskHomeomorphClosedBall_eq_one_iff, ← norm_cubeHomeomorphClosedBall_eq_one_iff,
    diskHomeomorphCube, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

variable {n} in
/-- The point of the closed ball corresponding to a point of the cube has norm one exactly when the
point lies on the boundary of the cube. -/
theorem norm_down_diskHomeomorphCube_symm_eq_one_iff (y : I^(Fin n)) :
    ‖(((diskHomeomorphCube.{u} n).symm y :
        ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
          EuclideanSpace ℝ (Fin n))‖ = 1 ↔ y ∈ Cube.boundary (Fin n) := by
  rw [← mem_range_diskBoundaryInclusion_iff, ← diskHomeomorphCube_mem_boundary_iff,
    Homeomorph.apply_symm_apply]

/-- The homeomorphism `TauCeti.diskHomeomorphCube` as an isomorphism in `TopCat` from the disk
onto the lifted cube. -/
private def diskIsoCube : TopCat.disk.{u} n ≅ TopCat.of (ULift.{u} (I^(Fin n))) :=
  TopCat.isoOfHomeo ((diskHomeomorphCube n).trans Homeomorph.ulift.{u}.symm)

/-- The homeomorphism `TauCeti.diskHomeomorphCube` as a map of pairs `(Dⁿ, Sⁿ⁻¹) ⟶ (Iⁿ, ∂Iⁿ)`. -/
def diskBoundaryPairToCube : diskBoundaryPair.{u} n ⟶ cubeBoundaryPair.{u} n :=
  TopPair.ofHom (diskIsoCube n).hom
    (TopCat.ofHom ⟨fun s ↦ ⟨ULift.up (diskHomeomorphCube n (TopCat.diskBoundaryInclusion n s)),
      (diskHomeomorphCube_mem_boundary_iff _).2 ⟨s, rfl⟩⟩,
      (continuous_uliftUp.comp ((diskHomeomorphCube n).continuous.comp
        (TopCat.diskBoundaryInclusion n).hom.continuous)).subtype_mk _⟩)
    (by ext; rfl)

variable {n} in
/-- On the disk, `TauCeti.diskBoundaryPairToCube` is `TauCeti.diskHomeomorphCube`. -/
lemma diskBoundaryPairToCube_fst_apply_down (z : (diskBoundaryPair.{u} n).fst) :
    (TopPair.Hom.fst (diskBoundaryPairToCube.{u} n) z).down = diskHomeomorphCube n z :=
  (rfl)

variable {n} in
/-- On the boundary sphere, `TauCeti.diskBoundaryPairToCube` is `TauCeti.diskHomeomorphCube`. -/
lemma diskBoundaryPairToCube_snd_apply_down (s : (diskBoundaryPair.{u} n).snd) :
    (TopPair.Hom.snd (diskBoundaryPairToCube.{u} n) s).1.down =
      diskHomeomorphCube n (TopCat.diskBoundaryInclusion n s) := by
  rw [diskBoundaryPairToCube]
  rfl

private lemma surjective_snd_diskBoundaryPairToCube :
    Function.Surjective (TopPair.Hom.snd (diskBoundaryPairToCube.{u} n)) := by
  rintro ⟨y, hy⟩
  obtain ⟨s, hs⟩ := (diskHomeomorphCube_mem_boundary_iff ((diskHomeomorphCube n).symm y.down)).1
    (by rwa [Homeomorph.apply_symm_apply])
  refine ⟨s, Subtype.ext (ULift.ext ?_)⟩
  change diskHomeomorphCube n (TopCat.diskBoundaryInclusion n s) = y.down
  rw [hs, Homeomorph.apply_symm_apply]

/-- **The disk pair is the cube pair**: `TauCeti.diskBoundaryPairToCube` is an isomorphism of
pairs `(Dⁿ, Sⁿ⁻¹) ≅ (Iⁿ, ∂Iⁿ)`. -/
def diskBoundaryPairIsoCube : diskBoundaryPair.{u} n ≅ cubeBoundaryPair.{u} n :=
  have : IsIso (TopPair.Hom.fst (diskBoundaryPairToCube.{u} n)) :=
    inferInstanceAs (IsIso (diskIsoCube n).hom)
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd _ (surjective_snd_diskBoundaryPairToCube n)
  asIso (diskBoundaryPairToCube n)

@[simp]
lemma diskBoundaryPairIsoCube_hom : (diskBoundaryPairIsoCube.{u} n).hom =
    diskBoundaryPairToCube n :=
  (rfl)

/-- A point of the boundary of the `1`-disk is sent by the radial rescaling onto the sup-norm ball
to a point of absolute value `1` with the sign of its coordinate. -/
lemma diskHomeomorphClosedBall_one_apply_zero_of_mem (z : TopCat.disk.{u} 1)
    (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} 1)) :
    ∃ r : ℝ, 0 ≤ r ∧ (diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) 0 =
      r * ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 ∧ |(diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) 0| = 1 := by
  set x := ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
    EuclideanSpace ℝ (Fin 1))
  have hu : (diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) =
      gaugeRescale ((EuclideanSpace.equiv (Fin 1) ℝ) '' Metric.closedBall 0 1)
        (Metric.closedBall 0 1) (EuclideanSpace.equiv (Fin 1) ℝ x) := by
    rw [coe_diskHomeomorphClosedBall_apply, ContinuousLinearEquiv.unitBallHomeomorph_apply]
  have h := (norm_diskHomeomorphClosedBall_eq_one_iff z).2 hz
  refine ⟨gauge ((EuclideanSpace.equiv (Fin 1) ℝ) '' Metric.closedBall 0 1)
      (EuclideanSpace.equiv (Fin 1) ℝ x) /
    gauge (Metric.closedBall (0 : Fin 1 → ℝ) 1) (EuclideanSpace.equiv (Fin 1) ℝ x),
    div_nonneg (gauge_nonneg _) (gauge_nonneg _), ?_, ?_⟩
  · rw [hu, gaugeRescale_def, Pi.smul_apply, smul_eq_mul]
    rfl
  · rw [← Real.norm_eq_abs]
    refine Eq.trans ?_ h
    exact (norm_le_pi_norm _ 0).antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by rw [Subsingleton.elim i 0])

/-- The homeomorphism of the `1`-disk onto the interval sends the boundary point with positive
coordinate to `1`. -/
lemma diskHomeomorphCube_one_of_pos (z : TopCat.disk.{u} 1)
    (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} 1))
    (hpos : 0 < ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
      EuclideanSpace ℝ (Fin 1)) 0) :
    diskHomeomorphCube 1 z = fun _ ↦ 1 := by
  obtain ⟨r, hr, hu, habs⟩ := diskHomeomorphClosedBall_one_apply_zero_of_mem z hz
  have h1 : (diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) 0 = 1 := by
    rw [hu] at habs ⊢
    rw [abs_of_nonneg (mul_nonneg hr hpos.le)] at habs
    exact habs
  funext i
  rw [Subsingleton.elim i 0]
  ext
  rw [diskHomeomorphCube_apply, coe_cubeHomeomorphClosedBall_symm_apply, h1]
  norm_num

/-- The homeomorphism of the `1`-disk onto the interval sends the boundary point with negative
coordinate to `0`. -/
lemma diskHomeomorphCube_one_of_neg (z : TopCat.disk.{u} 1)
    (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} 1))
    (hneg : ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
      EuclideanSpace ℝ (Fin 1)) 0 < 0) :
    diskHomeomorphCube 1 z = fun _ ↦ 0 := by
  obtain ⟨r, hr, hu, habs⟩ := diskHomeomorphClosedBall_one_apply_zero_of_mem z hz
  have h1 : (diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) 0 = -1 := by
    rw [hu] at habs ⊢
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hneg.le)] at habs
    linarith
  funext i
  rw [Subsingleton.elim i 0]
  ext
  rw [diskHomeomorphCube_apply, coe_cubeHomeomorphClosedBall_symm_apply, h1]
  norm_num

/-- The cube `Iⁿ` is contractible, being homeomorphic to the disk. -/
instance contractibleSpace_cubeBoundaryPair_fst (n : ℕ) :
    ContractibleSpace (cubeBoundaryPair.{u} n).fst :=
  ((diskHomeomorphCube.{u} n).trans Homeomorph.ulift.symm).symm.contractibleSpace

end CubePair

end TauCeti

namespace LinearIsometryEquiv

section ClosedBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The homeomorphism `x ↦ e x` from the closed unit ball of `E` onto the disk `TopCat.disk n`
induced by a linear isometry `e` of `E` onto `EuclideanSpace ℝ (Fin n)`. For instance, through
`LinearIsometryEquiv.piLpCongrLeft`, a bijection `ι ≃ Fin n` of coordinates identifies the closed
unit ball of `EuclideanSpace ℝ ι` with the disk. -/
def closedBallHomeomorphDisk : Metric.closedBall (0 : E) 1 ≃ₜ TopCat.disk.{u} n :=
  (e.toHomeomorph.subtype fun x ↦ by simp).trans Homeomorph.ulift.symm

@[simp]
lemma coe_closedBallHomeomorphDisk_apply_down (x : Metric.closedBall (0 : E) 1) :
    ((e.closedBallHomeomorphDisk.{u} x).down : EuclideanSpace ℝ (Fin n)) = e x :=
  (rfl)

@[simp]
lemma coe_closedBallHomeomorphDisk_symm_apply (z : TopCat.disk.{u} n) :
    (e.closedBallHomeomorphDisk.symm z : E) = e.symm z.down :=
  (rfl)

end ClosedBall

variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The homeomorphism `x ↦ e x` of the disk `TopCat.disk n` induced by a linear isometry `e` of
`EuclideanSpace ℝ (Fin n)`. It restricts on the boundary sphere to
`LinearIsometryEquiv.diskBoundaryIso e`
(`LinearIsometryEquiv.diskBoundaryIso_hom_comp_diskBoundaryInclusion`). -/
def diskIso : TopCat.disk.{u} n ≅ TopCat.disk.{u} n :=
  TopCat.isoOfHomeo <| Homeomorph.ulift.trans <|
    (e.toHomeomorph.subtype fun x ↦ by simp).trans Homeomorph.ulift.symm

/-- The homeomorphism `x ↦ e x` of the boundary sphere `TopCat.diskBoundary n` of the disk induced
by a linear isometry `e` of `EuclideanSpace ℝ (Fin n)`. -/
def diskBoundaryIso : TopCat.diskBoundary.{u} n ≅ TopCat.diskBoundary.{u} n :=
  TopCat.isoOfHomeo <| Homeomorph.ulift.trans <|
    (e.toHomeomorph.subtype fun x ↦ by simp).trans Homeomorph.ulift.symm

@[simp]
lemma coe_diskIso_hom_apply_down (z : TopCat.disk.{u} n) :
    ((e.diskIso.hom z).down : EuclideanSpace ℝ (Fin n)) = e z.down :=
  (rfl)

@[simp]
lemma coe_diskIso_inv_apply_down (z : TopCat.disk.{u} n) :
    ((e.diskIso.inv z).down : EuclideanSpace ℝ (Fin n)) = e.symm z.down :=
  (rfl)

@[simp]
lemma coe_diskBoundaryIso_hom_apply_down (z : TopCat.diskBoundary.{u} n) :
    ((e.diskBoundaryIso.hom z).down : EuclideanSpace ℝ (Fin n)) = e z.down :=
  (rfl)

@[simp]
lemma coe_diskBoundaryIso_inv_apply_down (z : TopCat.diskBoundary.{u} n) :
    ((e.diskBoundaryIso.inv z).down : EuclideanSpace ℝ (Fin n)) = e.symm z.down :=
  (rfl)

/-- The antipodal map `TauCeti.diskBoundaryNeg` of the boundary sphere is induced by the linear
isometry `x ↦ -x`. -/
@[simp]
lemma diskBoundaryIso_neg_hom :
    (LinearIsometryEquiv.neg ℝ).diskBoundaryIso.hom = TauCeti.diskBoundaryNeg.{u} n := by
  ext z
  refine ULift.ext (Subtype.ext ?_)
  simp

end LinearIsometryEquiv

end
