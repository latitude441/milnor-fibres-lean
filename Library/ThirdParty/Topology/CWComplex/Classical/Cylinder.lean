/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Compat437
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval
public import Library.ThirdParty.Topology.MetricSpace.Isometry.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/CWComplex/Classical/Cylinder.lean). -/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex unitInterval

universe u

namespace Topology.RelCWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {Y : Type*} [TopologicalSpace Y]
  [CompactSpace Y] [RegularSpace Y]

/-- **The product of a relative CW complex with a compact regular space has the weak topology**:
a subset `A` of `C ×ˢ univ` in `X × Y` is closed if and only if its intersections with the products
`closedCell n j ×ˢ univ` and with `D ×ˢ univ` are closed. -/
theorem closed_prod (C : Set X) {D : Set X} [RelCWComplex C D] (A : Set (X × Y))
    (hA : A ⊆ C ×ˢ univ) :
    IsClosed A ↔
      (∀ n (j : cell C n), IsClosed (A ∩ closedCell n j ×ˢ univ)) ∧ IsClosed (A ∩ D ×ˢ univ) := by
  refine ⟨fun h ↦ ⟨fun n j ↦ h.inter (isClosed_closedCell.prod isClosed_univ),
    h.inter ((isClosedBase C).prod isClosed_univ)⟩, fun ⟨hcell, hD⟩ ↦ ?_⟩
  have hslice {K : Set X} (hK : IsClosed (A ∩ K ×ˢ univ)) {x : X} (hx : x ∈ K) :
      IsClosed {y | (x, y) ∈ A} := by
    convert hK.preimage (Continuous.prodMk_right x) using 1
    ext y
    simp [hx]
  have hslice' (x : X) : IsClosed {y | (x, y) ∈ A} := by
    by_cases hxC : x ∈ C
    · rw [← RelCWComplex.union (C := C), mem_union, mem_iUnion₂] at hxC
      obtain hxD | ⟨n, j, hxj⟩ := hxC
      exacts [hslice hD hxD, hslice (hcell n j) hxj]
    · convert isClosed_empty using 1
      exact eq_empty_of_forall_notMem fun y (hy : (x, y) ∈ A) ↦ hxC (hA hy).1
  have hproj {F : Set Y} (hF : IsClosed F) : IsClosed (Prod.fst '' (A ∩ univ ×ˢ F)) := by
    have hK {K : Set X} (hK : IsClosed (A ∩ K ×ˢ univ)) :
        IsClosed (Prod.fst '' (A ∩ univ ×ˢ F) ∩ K) := by
      rw [← image_inter_preimage, ← prod_univ, inter_right_comm]
      exact isClosedMap_fst_of_compactSpace _ (hK.inter (isClosed_univ.prod hF))
    refine (RelCWComplex.closed C _ ?_).2 ⟨fun n j ↦ hK (hcell n j), hK hD⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (hA hp.1).1
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨x, t⟩ hxt ↦ ?_)
  obtain ⟨F, hF, hFc, hFA⟩ :=
    exists_mem_nhds_isClosed_subset ((hslice' x).isOpen_compl.mem_nhds hxt)
  have hx : x ∉ Prod.fst '' (A ∩ univ ×ˢ F) := by
    rintro ⟨⟨_, s⟩, ⟨hs, -, hsF⟩, rfl⟩
    exact hFA hsF hs
  filter_upwards [prod_mem_nhds ((hproj hFc).isOpen_compl.mem_nhds hx) hF]
  rintro ⟨x', s⟩ ⟨hx', hs⟩ hxs
  exact hx' ⟨(x', s), ⟨hxs, mem_univ x', hs⟩, rfl⟩

end Topology.RelCWComplex

namespace TauCeti

/-- The characteristic map of the open interval `(0, 1)` as a `1`-cell, read on `ℝ`:
`t ↦ projIcc 0 1 _ ((t + 1) / 2)`, which is `(t + 1) / 2` on `[-1, 1]`, carrying `[-1, 1]` onto
`I`, `(-1, 1)` onto `(0, 1)` and `{-1, 1}` onto `{0, 1}`. -/
private def intervalCellMap : PartialEquiv ℝ I where
  toFun t := projIcc 0 1 zero_le_one ((t + 1) / 2)
  invFun s := 2 * s - 1
  source := ball 0 1
  target := Ioo 0 1
  map_source' t ht := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo] at ht
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, mem_Ioo, ← coe_pos, ← coe_lt_one]
    constructor <;> dsimp only <;> linarith
  map_target' s hs := by
    rw [mem_Ioo, ← coe_pos, ← coe_lt_one] at hs
    rw [Real.ball_eq_Ioo, mem_Ioo]
    constructor <;> linarith
  left_inv' t ht := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo] at ht
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    dsimp only
    ring
  right_inv' s _ := by
    rw [sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero, projIcc_val]

private theorem intervalCellMap_source : intervalCellMap.source = ball 0 1 :=
  (rfl)

private theorem intervalCellMap_apply (t : ℝ) :
    intervalCellMap t = projIcc 0 1 zero_le_one ((t + 1) / 2) :=
  (rfl)

private theorem continuous_intervalCellMap : Continuous intervalCellMap :=
  (continuous_projIcc (h := zero_le_one)).comp (by fun_prop : Continuous fun t : ℝ ↦ (t + 1) / 2)

private theorem continuous_intervalCellMap_symm : Continuous intervalCellMap.symm :=
  (continuous_const.mul continuous_subtypeVal).sub continuous_const

private theorem image_ball_intervalCellMap : intervalCellMap '' ball 0 1 = Ioo 0 1 :=
  intervalCellMap_source ▸ intervalCellMap.image_source_eq_target

private theorem image_closedBall_intervalCellMap : intervalCellMap '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun s ↦ ⟨2 * s - 1, ?_, ?_⟩
  · rw [Real.closedBall_eq_Icc, zero_sub, zero_add, mem_Icc]
    constructor <;> linarith [s.property.1, s.property.2]
  · rw [intervalCellMap_apply, sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero, projIcc_val]

private theorem image_sphere_intervalCellMap : intervalCellMap '' sphere 0 1 = {0, 1} := by
  rw [Real.sphere_eq_pair 0 zero_le_one, image_pair, intervalCellMap_apply, intervalCellMap_apply]
  norm_num [projIcc_left, projIcc_right]

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- The characteristic map of the cylinder on the `n`-cell `i` of `C`: the product of the
characteristic map of `i` with that of the interval, after splitting off the last coordinate. -/
private def cylinderCellMap {n : ℕ} (i : cell C n) : PartialEquiv (Fin (n + 1) → ℝ) (X × I) :=
  (Fin.initLastIsometry ℝ n).toEquiv.transPartialEquiv ((map n i).prod intervalCellMap)

private theorem cylinderCellMap_apply {n : ℕ} (i : cell C n) (x : Fin (n + 1) → ℝ) :
    cylinderCellMap i x = Prod.map (map n i) intervalCellMap (Fin.initLastIsometry ℝ n x) :=
  (rfl)

private theorem image_cylinderCellMap {n : ℕ} (i : cell C n) (s : Set (Fin (n + 1) → ℝ)) :
    cylinderCellMap i '' s =
      Prod.map (map n i) intervalCellMap '' (Fin.initLastIsometry ℝ n '' s) := by
  rw [image_image]
  exact image_congr fun x _ ↦ cylinderCellMap_apply i x

private theorem image_ball_cylinderCellMap {n : ℕ} (i : cell C n) :
    cylinderCellMap i '' ball 0 1 = openCell n i ×ˢ Ioo 0 1 := by
  rw [image_cylinderCellMap, Fin.image_ball_initLastIsometry, prodMap_image_prod,
    image_ball_intervalCellMap, openCell]

private theorem image_closedBall_cylinderCellMap {n : ℕ} (i : cell C n) :
    cylinderCellMap i '' closedBall 0 1 = closedCell n i ×ˢ univ := by
  rw [image_cylinderCellMap, Fin.image_closedBall_initLastIsometry, prodMap_image_prod,
    image_closedBall_intervalCellMap, closedCell]

private theorem image_sphere_cylinderCellMap {n : ℕ} (i : cell C n) :
    cylinderCellMap i '' sphere 0 1 = cellFrontier n i ×ˢ univ ∪ closedCell n i ×ˢ {0, 1} := by
  simp only [image_cylinderCellMap, Fin.image_sphere_initLastIsometry, image_union,
    prodMap_image_prod, image_closedBall_intervalCellMap, image_sphere_intervalCellMap,
    cellFrontier, closedCell]

private theorem source_cylinderCellMap {n : ℕ} (i : cell C n) :
    (cylinderCellMap i).source = ball 0 1 := by
  simp only [cylinderCellMap, Equiv.transPartialEquiv_source, PartialEquiv.prod_source, source_eq,
    intervalCellMap_source, IsometryEquiv.coe_toEquiv, Fin.preimage_ball_prod_initLastIsometry]

variable (C D) in
/-- The cells of the cylinder on `(C, D)`: there are no `0`-cells, and the `(n + 1)`-cells are the
`n`-cells of `C`. It is reducible so that `CylinderCell C D (n + 1)` and `cell C n` are
identified by instance-transparency unification, as `rw` and `simp` need. -/
@[reducible] private def CylinderCell : ℕ → Type u
  | 0 => PEmpty
  | n + 1 => cell C n

/-- The characteristic maps of the cylinder on `(C, D)`. -/
private def cylinderMap : (n : ℕ) → CylinderCell C D n → PartialEquiv (Fin n → ℝ) (X × I)
  | 0, i => PEmpty.elim i
  | _ + 1, i => cylinderCellMap i

private theorem cylinderMap_succ {n : ℕ} (i : CylinderCell C D (n + 1)) :
    cylinderMap (n + 1) i = cylinderCellMap (C := C) (n := n) i :=
  (rfl)

/-- A family of finite sets of cells of `C`, shifted up one dimension to cells of the cylinder. -/
private def cylinderFinset (J : (n : ℕ) → Finset (cell C n)) :
    (n : ℕ) → Finset (CylinderCell C D n)
  | 0 => ∅
  | n + 1 => J n

variable [T2Space X]

variable (C D) in
/-- **The cylinder on a relative CW complex.** For a relative CW complex `(C, D)` in a Hausdorff
space `X`, the cylinder `C ×ˢ univ` in `X × I` is a CW complex relative to
`C ×ˢ {0, 1} ∪ D ×ˢ univ`. Its `(n + 1)`-cells are the `n`-cells of `C`
(`TauCeti.cellCylinderEquiv`), with characteristic maps
`x ↦ (φ (Fin.init x), projIcc 0 1 _ ((x (Fin.last n) + 1) / 2))`
(`TauCeti.map_relCWComplexCylinder_apply`), and it has no `0`-cells.
It is not an instance: the base of a relative CW complex is an `outParam`, and `C ×ˢ univ` carries
other relative CW structures. -/
@[instance_reducible]
def relCWComplexCylinder : RelCWComplex (C ×ˢ (univ : Set I)) (C ×ˢ {0, 1} ∪ D ×ˢ univ) where
  cell := CylinderCell C D
  map := cylinderMap
  source_eq
    | 0, i => PEmpty.elim i
    | _ + 1, i => source_cylinderCellMap i
  continuousOn
    | 0, i => PEmpty.elim i
    | n + 1, i => ((continuousOn n i).prodMap continuous_intervalCellMap.continuousOn).comp
        (Fin.initLastIsometry ℝ n).continuous.continuousOn fun x hx ↦
          ⟨(Fin.image_closedBall_initLastIsometry (α := ℝ) n 1 ▸ mem_image_of_mem _ hx).1,
            mem_univ _⟩
  continuousOn_symm
    | 0, i => PEmpty.elim i
    | n + 1, i => (Fin.initLastIsometry ℝ n).symm.continuous.comp_continuousOn
        ((continuousOn_symm n i).prodMap continuous_intervalCellMap_symm.continuousOn)
  pairwiseDisjoint' := by
    rintro ⟨_ | n, i⟩ - ⟨_ | m, j⟩ - hne
    · exact PEmpty.elim i
    · exact PEmpty.elim i
    · exact PEmpty.elim j
    simp only [Function.onFun, cylinderMap_succ, image_ball_cylinderCellMap]
    refine disjoint_prod.2 (Or.inl (disjoint_openCell_of_ne fun h ↦ hne ?_))
    obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.1 h
    rw [eq_of_heq hij]
  disjointBase'
    | 0, i => PEmpty.elim i
    | n + 1, i => by
      rw [cylinderMap_succ, image_ball_cylinderCellMap]
      refine disjoint_union_right.2 ⟨disjoint_prod.2 (Or.inr ?_),
        disjoint_prod.2 (Or.inl (disjointBase n i))⟩
      rw [disjoint_right]
      rintro s (rfl | rfl) hs <;> simp at hs
  mapsTo
    | 0, i => PEmpty.elim i
    | n + 1, i => by
      obtain ⟨J, hJ⟩ := cellFrontier_subset_base_union_finite_closedCell n i
      refine ⟨cylinderFinset J, ?_⟩
      rw [mapsTo_iff_image_subset, cylinderMap_succ, image_sphere_cylinderCellMap]
      rintro ⟨x, s⟩ (⟨hx, -⟩ | ⟨hx, hs⟩)
      · rcases hJ hx with hxD | hx
        · exact Or.inl (Or.inr ⟨hxD, mem_univ s⟩)
        obtain ⟨m, hm, j, hj, hxj⟩ : ∃ m < n, ∃ j ∈ J m, x ∈ closedCell m j := by simpa using hx
        refine Or.inr (mem_iUnion₂.2 ⟨m + 1, by omega, mem_iUnion₂.2 ⟨j, hj, ?_⟩⟩)
        rw [cylinderMap_succ, image_closedBall_cylinderCellMap]
        exact ⟨hxj, mem_univ s⟩
      · exact Or.inl (Or.inl ⟨closedCell_subset_complex n i hx, hs⟩)
  closed' A hA h := by
    refine (closed_prod C A hA).2 ⟨fun n i ↦ ?_, ?_⟩
    · simpa only [cylinderMap_succ, image_closedBall_cylinderCellMap] using h.1 (n + 1) i
    · rw [← inter_eq_right.2 (subset_union_right : D ×ˢ (univ : Set I) ⊆ C ×ˢ {0, 1} ∪ _),
        ← inter_assoc]
      exact h.2.inter ((isClosedBase C).prod isClosed_univ)
  isClosedBase :=
    (RelCWComplex.isClosed.prod (toFinite _).isClosed).union ((isClosedBase C).prod isClosed_univ)
  union' := by
    refine subset_antisymm (union_subset (union_subset (prod_mono subset_rfl (subset_univ _))
      (prod_mono base_subset_complex subset_rfl)) (iUnion₂_subset ?_)) ?_
    · rintro (_ | n) i
      · exact PEmpty.elim i
      rw [cylinderMap_succ, image_closedBall_cylinderCellMap]
      exact prod_mono (closedCell_subset_complex n i) subset_rfl
    · rintro ⟨x, s⟩ ⟨hx, -⟩
      rw [← RelCWComplex.union (C := C), mem_union, mem_iUnion₂] at hx
      obtain hxD | ⟨n, i, hxi⟩ := hx
      · exact Or.inl (Or.inr ⟨hxD, mem_univ s⟩)
      refine Or.inr (mem_iUnion₂.2 ⟨n + 1, i, ?_⟩)
      rw [cylinderMap_succ, image_closedBall_cylinderCellMap]
      exact ⟨hxi, mem_univ s⟩

/-- The cylinder on a relative CW complex has no `0`-cells. -/
instance isEmpty_cell_relCWComplexCylinder_zero :
    IsEmpty (@cell (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) 0) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The `(n + 1)`-cells of the cylinder on a relative CW complex `(C, D)` are the `n`-cells
of `C`. -/
def cellCylinderEquiv (n : ℕ) :
    @cell (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) (n + 1) ≃ cell C n :=
  Equiv.refl _

variable {n : ℕ} (i : @cell (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) (n + 1))

private theorem map_relCWComplexCylinder :
    @map (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) (n + 1) i =
      cylinderCellMap (cellCylinderEquiv n i) :=
  (rfl)

/-- The characteristic map of the cylinder on an `n`-cell with characteristic map `φ` is
`x ↦ (φ (Fin.init x), projIcc 0 1 _ ((x (Fin.last n) + 1) / 2))`; on the closed unit ball its
interval coordinate is `(x (Fin.last n) + 1) / 2`. -/
@[simp]
theorem map_relCWComplexCylinder_apply (x : Fin (n + 1) → ℝ) :
    @map (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) (n + 1) i x =
      (map n (cellCylinderEquiv n i) (Fin.init x),
        projIcc 0 1 zero_le_one ((x (Fin.last n) + 1) / 2)) := by
  rw [map_relCWComplexCylinder, cylinderCellMap_apply, Fin.initLastIsometry_apply, Prod.map_apply,
    intervalCellMap_apply]

/-- The open cell of the cylinder on an `n`-cell is the product of the open cell with the open
interval `(0, 1)`. -/
@[simp]
theorem openCell_relCWComplexCylinder :
    @openCell (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) (n + 1) i =
      openCell n (cellCylinderEquiv n i) ×ˢ Ioo 0 1 := by
  simp only [openCell, map_relCWComplexCylinder, image_ball_cylinderCellMap]

/-- The closed cell of the cylinder on an `n`-cell is the product of the closed cell with `I`. -/
@[simp]
theorem closedCell_relCWComplexCylinder :
    @closedCell (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) (n + 1) i =
      closedCell n (cellCylinderEquiv n i) ×ˢ univ := by
  simp only [closedCell, map_relCWComplexCylinder, image_closedBall_cylinderCellMap]

/-- The boundary of the cylinder on an `n`-cell is the cylinder on the boundary of the cell
together with the two ends of the cylinder on the closed cell. -/
@[simp]
theorem cellFrontier_relCWComplexCylinder :
    @cellFrontier (X × I) _ (C ×ˢ univ) _ (relCWComplexCylinder C D) (n + 1) i =
      cellFrontier n (cellCylinderEquiv n i) ×ˢ univ ∪
        closedCell n (cellCylinderEquiv n i) ×ˢ {0, 1} := by
  simp only [cellFrontier, map_relCWComplexCylinder, image_sphere_cylinderCellMap]

end TauCeti
