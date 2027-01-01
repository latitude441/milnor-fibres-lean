/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import Library.ThirdParty.Compat437
public import Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
public import Library.MilnorBase.ThirdParty.PathHomotopy
public import Library.ThirdParty.Algebra.Homology.ModuleCat.Basic
public import Library.ThirdParty.Algebra.Homology.ShortComplex.ModuleCat
public import Library.ThirdParty.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import Library.ThirdParty.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Path
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Homotopy.Equiv
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.LoopSpace
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.Basic
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.TransAt
public import Mathlib.Topology.Homotopy.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
public import Library.ThirdParty.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import Library.ThirdParty.Algebra.Category.ModuleCat.Colimits
public import Library.ThirdParty.AlgebraicTopology.Singular.Reduced
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Skeleton
public import Library.ThirdParty.AlgebraicTopology.Singular.Sphere
public import Library.ThirdParty.Analysis.Normed.Module.BallParts.Homeomorph
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Library.ThirdParty.Topology.CWComplex.Classical.Sphere.Basic
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.BasepointChange
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Homeomorph
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Basic
public import Library.ThirdParty.Topology.Homotopy.PuncturedStarConvex

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Sphere/HomotopyGroup.lean). -/

public section

noncomputable section

open Metric Set Module CategoryTheory Limits Topology.RelCWComplex

open scoped Topology Topology.Homotopy

namespace TauCeti

/-- **Spheres are `(n - 1)`-connected** (Hatcher, Corollary 4.9). For the unit sphere `Sⁿ` of an
`(n + 1)`-dimensional real normed space, the homotopy set `πₖ(Sⁿ, x)` is trivial for every
`k = Nat.card N < n`. In degree zero this says that `Sⁿ` is path connected for `n ≥ 1`. For an
infinite index set `N` the cardinality `Nat.card N` is `0` and the homotopy set is trivial, as it
is for every space (`HomotopyGroup.subsingleton_of_infinite`). -/
theorem subsingleton_homotopyGroup_sphere_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {N : Type*} (hN : Nat.card N < n) (x : sphere (0 : E) 1) :
    Subsingleton (HomotopyGroup N (sphere (0 : E) 1) x) := by
  by_cases hfin : Finite N
  swap
  ·
    have := not_finite_iff_infinite.1 hfin
    infer_instance
  have := Fintype.ofFinite N
  have := Module.finite_of_finrank_eq_succ hE
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  let F := EuclideanSpace ℝ (Fin (m + 2))
  have hF : Fintype.card (Fin (m + 2)) = m + 1 + 1 := Fintype.card_fin _
  let _ := sphereCWComplex hF
  have hA := skeletonLT_sphereCWComplex hF (k := m + 1) (by simp) le_rfl
  have hp : spherePole hF ∈ (skeletonLT (sphere (0 : F) 1) (m + 1) : Set F) :=
    hA ▸ mem_singleton _
  have : Subsingleton (skeletonLT (sphere (0 : F) 1) (m + 1)) :=
    (hA ▸ subsingleton_singleton : Set.Subsingleton _).coe_sort
  have hpole := (surjective_homotopyGroupMap_skeletonLT (N := N) (by omega) rfl
    (skeletonLT (sphere (0 : F) 1) _).subset_complex ⟨_, hp⟩).subsingleton
  have : PathConnectedSpace (sphere (0 : F) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega)
      0 zero_le_one
  let h := sphereHomeomorphOfFinrankEq (hE.trans (finrank_euclideanSpace_fin (n := m + 2)).symm :
    finrank ℝ E = finrank ℝ F)
  exact (HomotopyGroup.homeomorphEquiv (N := N) h x).subsingleton_congr.mpr
    (subsingleton_homotopyGroup_of_pathConnectedSpace hpole)

end TauCeti
