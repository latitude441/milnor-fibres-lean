/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Compression.Deformation
public import Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Cubical/Compression/Retraction.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology unitInterval Finsupp Set

namespace TauCeti

section Cubes

variable {X : Type*} [TopologicalSpace X] {A : Set X} {n : ℕ∞}

namespace SubspaceCubeDeformation

variable (D : SubspaceCubeDeformation A n)

/-- A cube with values in `A` is fixed by the deformation. -/
theorem endCube_of_range_subset {m : ℕ} {c : SingularCube X m} (hc : range c ⊆ A) :
    D.endCube c = c := by
  ext y
  simp [D.homotopy_of_range_subset hc]

/-- The deformation of a cube whose faces have dimension less than `n` ends in a cube sending the
boundary of the cube into `A`. -/
theorem mapsTo_endCube_boundary {m : ℕ} (hm : (m : ℕ∞) < n) (c : SingularCube X (m + 1)) :
    MapsTo (D.endCube c) (Cube.boundary (Fin (m + 1))) A := by
  rintro y ⟨i, hi⟩
  rw [CubeDeformation.endCube_apply, ← Fin.insertNth_self_removeNth i y,
    D.homotopy_insertNth c i hi]
  exact D.homotopy_one_mem hm _ _

/-- The cube swept out by the constant deformation of a cube with values in `A` does not depend on
the time coordinate. -/
theorem isDegenerate_sweep_of_range_subset {m : ℕ} {c : SingularCube X m} (hc : range c ⊆ A) :
    (D.sweep c).IsDegenerate :=
  SingularCube.isDegenerate_iff.2 ⟨0, SingularCube.isDegenerateAt_iff.2 fun y t ↦ by
    simp [D.homotopy_of_range_subset hc]⟩

variable (R : Type*) [Ring R]

section Map

variable {Y : Type*} [TopologicalSpace Y] {f : C(Y, X)} (D : SubspaceCubeDeformation (range f) n)

/-- The end of a deformation into the range of `f` fixes the chains pushed forward along `f`. -/
@[simp]
theorem endChain_map {m : ℕ} (g : NormalizedCubicalChain Y R m) :
    D.endChain R m (NormalizedCubicalChain.map R f m g) = NormalizedCubicalChain.map R f m g := by
  induction g using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]
  | ofCube c =>
    rw [NormalizedCubicalChain.map_ofCube, CubeDeformation.endChain_ofCube,
      D.endCube_of_range_subset]
    rintro _ ⟨y, rfl⟩
    exact ⟨c y, rfl⟩

/-- The swept-cube operator of a deformation into the range of `f` kills the chains pushed forward
along `f`, whose deformations are constant. -/
@[simp]
theorem prismChain_map {m : ℕ} (g : NormalizedCubicalChain Y R m) :
    D.prismChain R m (NormalizedCubicalChain.map R f m g) = 0 := by
  induction g using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]
  | ofCube c =>
    rw [NormalizedCubicalChain.map_ofCube, CubeDeformation.prismChain_ofCube, neg_eq_zero]
    refine NormalizedCubicalChain.ofCube_eq_zero R (D.isDegenerate_sweep_of_range_subset ?_)
    rintro _ ⟨y, rfl⟩
    exact ⟨c y, rfl⟩

end Map

end SubspaceCubeDeformation

namespace SubspaceCubeDeformation

section Retract

variable (D : SubspaceCubeDeformation A n)

/-- Below dimension `n`, the cube of `A` at the end of the deformation of the singular cube `c` of
`X`. -/
def retract {m : ℕ} (hm : (m : ℕ∞) < n) (c : SingularCube X m) : SingularCube A m where
  toFun y := ⟨D.homotopy c (1, y), D.homotopy_one_mem hm c y⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_retract_apply {m : ℕ} (hm : (m : ℕ∞) < n) (c : SingularCube X m) (y : Fin m → I) :
    (D.retract hm c y : X) = D.homotopy c (1, y) :=
  (rfl)

/-- Read in `X`, the cube `D.retract hm c` is the end of the deformation of `c`. -/
@[simp]
theorem subtypeVal_comp_retract {m : ℕ} (hm : (m : ℕ∞) < n) (c : SingularCube X m) :
    (ContinuousMap.subtypeVal A).comp (D.retract hm c) = D.endCube c := by
  ext y
  simp

/-- The deformation fixes the cubes of `A`. -/
@[simp]
theorem retract_subtypeVal_comp {m : ℕ} (hm : (m : ℕ∞) < n) (c : SingularCube A m) :
    D.retract hm ((ContinuousMap.subtypeVal A).comp c) = c := by
  have hc : range ((ContinuousMap.subtypeVal A).comp c) ⊆ A := by
    rintro _ ⟨y, rfl⟩
    exact (c y).property
  ext y
  simp [D.homotopy_of_range_subset hc]

/-- The end of the deformation commutes with the faces at the endpoints of the interval. -/
theorem face_retract {m : ℕ} (hm : ((m + 1 : ℕ) : ℕ∞) < n) (c : SingularCube X (m + 1))
    (i : Fin (m + 1)) {t : I} (ht : t = 0 ∨ t = 1) :
    SingularCube.face i t (D.retract hm c) =
      D.retract ((Nat.cast_le.2 m.le_succ).trans_lt hm) (SingularCube.face i t c) := by
  ext y
  simp [D.homotopy_insertNth c i ht]

/-- If `c` does not depend on its coordinate `i`, then neither does the end of its
deformation. -/
theorem isDegenerateAt_retract {m : ℕ} (hm : (m : ℕ∞) < n) {c : SingularCube X m} {i : Fin m}
    (hc : c.IsDegenerateAt i) : (D.retract hm c).IsDegenerateAt i := by
  rw [← SingularCube.isDegenerateAt_comp_iff_of_injective (ContinuousMap.subtypeVal A)
    Subtype.val_injective, subtypeVal_comp_retract]
  exact D.isDegenerateAt_endCube hc

/-- The end of the deformation of a degenerate cube is degenerate. -/
theorem isDegenerate_retract {m : ℕ} (hm : (m : ℕ∞) < n) {c : SingularCube X m}
    (hc : c.IsDegenerate) : (D.retract hm c).IsDegenerate :=
  (SingularCube.isDegenerate_iff.1 hc).elim fun _ hi ↦
    (D.isDegenerateAt_retract hm hi).isDegenerate

end Retract

variable (D : SubspaceCubeDeformation A ⊤) (R : Type*) [Ring R]

/-- The retraction onto the cubes of `A`, on normalized cubical chains. -/
def retractChain (m : ℕ) : NormalizedCubicalChain X R m →ₗ[R] NormalizedCubicalChain A R m :=
  Submodule.mapQ _ _ (lmapDomain R R (D.retract (ENat.natCast_lt_top m))) fun _ hg ↦
    CubicalChain.lmapDomain_mem_degenerate R
      (fun _ ↦ D.isDegenerate_retract (ENat.natCast_lt_top m)) hg

@[simp]
theorem retractChain_ofCube {m : ℕ} (c : SingularCube X m) :
    D.retractChain R m (NormalizedCubicalChain.ofCube X R c) =
      NormalizedCubicalChain.ofCube A R (D.retract (ENat.natCast_lt_top m) c) := by
  simp [retractChain, NormalizedCubicalChain.ofCube_def, lmapDomain_apply]

/-- **The retraction is a left inverse of the inclusion** on normalized cubical chains, since the
deformation fixes the cubes of `A`. -/
@[simp]
theorem retractChain_map_subtypeVal {m : ℕ} (g : NormalizedCubicalChain A R m) :
    D.retractChain R m (NormalizedCubicalChain.map R (ContinuousMap.subtypeVal A) m g) = g := by
  induction g using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]
  | ofCube c => simp

/-- Read in `X`, the retraction onto the cubes of `A` is the end of the deformation. -/
@[simp]
theorem map_subtypeVal_retractChain {m : ℕ} (g : NormalizedCubicalChain X R m) :
    NormalizedCubicalChain.map R (ContinuousMap.subtypeVal A) m (D.retractChain R m g) =
      D.endChain R m g := by
  induction g using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]
  | ofCube c => simp

/-- The retraction commutes with the boundary. -/
theorem boundary_retractChain (m : ℕ) (g : NormalizedCubicalChain X R (m + 1)) :
    NormalizedCubicalChain.boundary A R m (D.retractChain R (m + 1) g) =
      D.retractChain R m (NormalizedCubicalChain.boundary X R m g) := by
  induction g using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]
  | ofCube c =>
    simp [D.face_retract (ENat.natCast_lt_top (m + 1)) c _ (Or.inl rfl),
      D.face_retract (ENat.natCast_lt_top (m + 1)) c _ (Or.inr rfl)]

end SubspaceCubeDeformation

end Cubes

universe u

namespace SubspaceCubeDeformation

variable {X : TopCat.{u}} {A : Set X} (D : SubspaceCubeDeformation A ⊤) (R : Type u) [Ring R]

/-- The retraction onto the cubes of `A`, as a chain map from the normalized cubical chains of `X`
to those of `A`. -/
def retractChainMap :
    (normalizedCubicalChainComplex R).obj X ⟶ (normalizedCubicalChainComplex R).obj (TopCat.of A) :=
  ChainComplex.ofHom (fun m ↦ ModuleCat.ofHom (D.retractChain R m)) fun m ↦ by
    ext g
    exact (normalizedCubicalChainComplex_obj_d_apply (TopCat.of A) m _).trans
      ((D.boundary_retractChain R m g).trans
        (congrArg _ (normalizedCubicalChainComplex_obj_d_apply X m g).symm))

@[simp]
theorem retractChainMap_f_apply (m : ℕ) (g : NormalizedCubicalChain X R m) :
    (D.retractChainMap R).f m g = D.retractChain R m g :=
  (rfl)

/-- The retraction chain map is a left inverse of the chain map induced by the inclusion of
`A`. -/
@[reassoc (attr := simp)]
theorem normalizedCubicalChainComplex_map_comp_retractChainMap :
    (normalizedCubicalChainComplex R).map (TopCat.ofHom (ContinuousMap.subtypeVal A)) ≫
      D.retractChainMap R = 𝟙 _ := by
  ext m g
  exact D.retractChain_map_subtypeVal R g

/-- Followed by the inclusion of `A`, the retraction chain map is the end of the deformation. -/
@[reassoc (attr := simp)]
theorem retractChainMap_comp_normalizedCubicalChainComplex_map :
    D.retractChainMap R ≫
        (normalizedCubicalChainComplex R).map (TopCat.ofHom (ContinuousMap.subtypeVal A)) =
      D.endChainMap R := by
  ext m g
  exact (D.map_subtypeVal_retractChain R g).trans (D.endChainMap_f_apply R m g).symm

/-- **The chain homotopy from the identity to the composite of the retraction and the inclusion of
`A`**, given in degree `m` by the swept-cube operator `-D.prismChain R m`. -/
def retractHomotopy :
    Homotopy (𝟙 _) (D.retractChainMap R ≫
      (normalizedCubicalChainComplex R).map (TopCat.ofHom (ContinuousMap.subtypeVal A))) :=
  (D.endHomotopy R).trans
    (Homotopy.ofEq (D.retractChainMap_comp_normalizedCubicalChainComplex_map R).symm)

@[simp]
theorem retractHomotopy_hom_succ (m : ℕ) (g : NormalizedCubicalChain X R m) :
    (D.retractHomotopy R).hom m (m + 1) g = -D.prismChain R m g := by
  simpa [retractHomotopy] using D.endHomotopy_hom_succ R m g

/-- **The inclusion of `A` induces a chain homotopy equivalence of normalized cubical chains**,
with the retraction as homotopy inverse. -/
def normalizedCubicalChainComplexHomotopyEquiv :
    HomotopyEquiv ((normalizedCubicalChainComplex R).obj (TopCat.of A))
      ((normalizedCubicalChainComplex R).obj X) where
  hom := (normalizedCubicalChainComplex R).map (TopCat.ofHom (ContinuousMap.subtypeVal A))
  inv := D.retractChainMap R
  homotopyHomInvId := Homotopy.ofEq (D.normalizedCubicalChainComplex_map_comp_retractChainMap R)
  homotopyInvHomId := (D.retractHomotopy R).symm

@[simp]
theorem normalizedCubicalChainComplexHomotopyEquiv_hom :
    (D.normalizedCubicalChainComplexHomotopyEquiv R).hom =
      (normalizedCubicalChainComplex R).map (TopCat.ofHom (ContinuousMap.subtypeVal A)) :=
  (rfl)

@[simp]
theorem normalizedCubicalChainComplexHomotopyEquiv_inv :
    (D.normalizedCubicalChainComplexHomotopyEquiv R).inv = D.retractChainMap R :=
  (rfl)

end SubspaceCubeDeformation

end TauCeti
