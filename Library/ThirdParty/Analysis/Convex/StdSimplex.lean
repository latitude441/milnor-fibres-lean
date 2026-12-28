/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Analysis/Convex/StdSimplex.lean). -/

public section

open Set Finset Convexity

namespace Convexity.StdSimplex

/-- A vector is a weight vector of the standard simplex if and only if its coordinates are
nonnegative and sum to one. -/
theorem mem_range_toFun_comp_weights_iff {R : Type*} [Semiring R] [PartialOrder R]
    {X : Type*} [Fintype X] {x : X → R} :
    x ∈ (range fun t : StdSimplex R X => ⇑t.weights) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rw [range_toFun_comp_weights]
  simp

/-- The weight vectors of the standard simplex form a convex set. -/
theorem convex_range_toFun_comp_weights (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (X : Type*) :
    Convex R (range fun t : StdSimplex R X => ⇑t.weights) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b ha hb hab
  refine ⟨⟨a • s.weights + b • t.weights, ?_, ?_⟩, rfl⟩
  · intro x
    simpa using add_nonneg (mul_nonneg ha (s.nonneg x)) (mul_nonneg hb (t.nonneg x))
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum, s.total, t.total,
      hab]

end Convexity.StdSimplex

namespace TauCeti

variable {ι : Type*}

section Boundary

variable (ι) in
/-- The relative boundary of the standard simplex: its points with some vanishing coordinate. -/
def stdSimplexBoundary : Set (ι → ℝ) :=
  {y ∈ (range fun s : StdSimplex ℝ ι => ⇑s.weights) | ∃ i, y i = 0}

/-- Membership in the relative boundary of the standard simplex. -/
@[simp]
theorem mem_stdSimplexBoundary {x : ι → ℝ} :
    x ∈ stdSimplexBoundary ι ↔ x ∈ (range fun s : StdSimplex ℝ ι => ⇑s.weights) ∧ ∃ i, x i = 0 :=
  Iff.rfl

variable [Finite ι]

end Boundary

/-- A face of the standard simplex, the convex hull of a set of vertices `Pi.single i 1`,
consists of weight vectors of `Convexity.StdSimplex`. -/
theorem convexHull_pi_single_subset_range_toFun_comp_weights [DecidableEq ι] (s : Set ι) :
    convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' s) ⊆
      range fun t : StdSimplex ℝ ι => ⇑t.weights := by
  refine convexHull_min (fun _ hi => ?_) (StdSimplex.convex_range_toFun_comp_weights ℝ ι)
  obtain ⟨i, _, rfl⟩ := hi
  exact ⟨StdSimplex.single i, by
    ext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]⟩

variable [Fintype ι]

/-- Membership in a face of the standard simplex is nonnegativity, total mass one,
and vanishing of the coordinates outside the face. The empty face has empty convex hull. -/
@[simp]
theorem mem_convexHull_pi_single_iff [DecidableEq ι] {s : Set ι} {x : ι → ℝ} :
    x ∈ convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' s) ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ ∀ i ∉ s, x i = 0 := by
  constructor
  · intro hx
    have hsimplex : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
      StdSimplex.mem_range_toFun_comp_weights_iff.1
        (convexHull_pi_single_subset_range_toFun_comp_weights s hx)
    refine ⟨hsimplex.1, hsimplex.2, fun i hi => ?_⟩
    apply convexHull_min (fun _ hz => ?_) (convex_hyperplane (LinearMap.proj i).isLinear 0) hx
    obtain ⟨j, hj, rfl⟩ := hz
    simp [ne_of_mem_of_not_mem hj hi]
  · rintro ⟨hnonneg, hsum, hsupp⟩
    classical
    have hmem (i : ι) (hi : x i ≠ 0) : i ∈ s := by_contra fun his => hi (hsupp i his)
    have hsums : ∑ i ∈ univ with i ∈ s, x i = 1 := by
      rw [sum_filter_of_ne fun i _ => hmem i, hsum]
    have hrepr : ∑ i ∈ univ with i ∈ s, x i • Pi.single i (1 : ℝ) = x := by
      rw [sum_filter_of_ne fun i _ hi => hmem i (left_ne_zero_of_smul hi), ← pi_eq_sum_univ']
    rw [← hrepr]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hnonneg i) hsums
      (fun i hi => subset_convexHull ℝ _ ⟨i, (mem_filter.mp hi).2, rfl⟩)

end TauCeti
