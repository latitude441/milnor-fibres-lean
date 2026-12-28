/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Basic
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Cubical/Relative.lean). -/

public section

noncomputable section

open CategoryTheory Limits TauCeti

open scoped Topology.Homotopy

universe u

namespace GenLoop

variable (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X] {x : X} {m : ℕ}

/-- The cubical Hurewicz class of a generalized loop `p` at `x`, read in the relative cubical
homology of `(X, {x})`, is the class of `p` as a relative cycle. -/
theorem homologyMap_π_cubicalHurewicz (p : Ω^ (Fin (m + 1)) X x) :
    HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset ({x} : Set (TopCat.of X))).map)) (m + 1) (cubicalHurewicz k p) =
      ((TopPair.ofSubset ({x} : Set (TopCat.of X))).cubicalChainComplex k).homologyπ (m + 1)
        (TopPair.cubicalCycleOfCube k _ (mapsTo_boundary_range_ofSubset p)) := by
  let K := (normalizedCubicalChainComplex k).obj (TopPair.ofSubset ({x} : Set (TopCat.of X))).fst
  let z : K.cycles (m + 1) := K.moduleCatCyclesMk
    (NormalizedCubicalChain.ofCube (TopPair.ofSubset ({x} : Set (TopCat.of X))).fst k p.val) m
    (by simp)
    (by rw [normalizedCubicalChainComplex_obj_d_apply]; exact boundary_ofCube_eq_zero k p)
  rw [← homologyπ_eq_cubicalHurewicz k p (z := z)
    (HomologicalComplex.iCycles_moduleCatCyclesMk ..)]
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (cokernel.π
    ((normalizedCubicalChainComplex k).map (TopPair.ofSubset ({x} : Set (TopCat.of X))).map))
      (m + 1)) z
  simp only [ConcreteCategory.comp_apply] at h
  refine h.trans (congrArg _ ?_)
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  refine Eq.trans ?_ ((TopPair.iCycles_cubicalCycleOfCube k _ _).trans
    (TopPair.cubicalChainOfCube_def k _)).symm
  exact congrArg _ ((HomologicalComplex.iCycles_moduleCatCyclesMk ..).trans
    (normalizedCubicalChainComplexXEquiv_symm_apply _ _ _).symm)

end GenLoop
