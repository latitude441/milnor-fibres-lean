/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Library.ThirdParty.Algebra.BigOperators.Finset.PartialSum

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Geometry/Convex/ConvexSpace/Defs.lean). -/

public section

namespace Convexity.StdSimplex

section AddCommMonoid

variable {R : Type*} [LE R] [AddCommMonoid R] [One R]

/-- The three weights of a point of the standard `2`-simplex add up to `1`. -/
@[simp]
theorem total_fin_three (x : StdSimplex R (Fin 3)) :
    x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_three] using x.total

end AddCommMonoid

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {X Y : Type*}

/-- Along an injective map, the weight at the image of a point is the weight at that point. -/
theorem weights_map_apply_of_injective {f : X → Y} (hf : f.Injective) (x : StdSimplex R X)
    (a : X) : (x.map f).weights (f a) = x.weights a :=
  Finsupp.mapDomain_apply_of_injective hf _ _

/-- A point of `StdSimplex R Y` whose weights are supported on the range of an injective map
`f : X → Y`, pulled back to `StdSimplex R X`: a right inverse of `StdSimplex.map f` on its range
(`StdSimplex.map_comap`), and a left inverse of it (`StdSimplex.comap_map`). -/
noncomputable def comap {f : X → Y} (hf : f.Injective) (y : StdSimplex R Y)
    (h : ↑y.weights.support ⊆ Set.range f) : StdSimplex R X where
  weights := Finsupp.comapDomain f y.weights hf.injOn
  nonneg a := by simp
  total := by
    have := y.total
    rwa [← Finsupp.mapDomain_comapDomain f hf y.weights h,
      Finsupp.sum_mapDomain_index (by simp) (by simp)] at this

omit [IsStrictOrderedRing R] in
/-- The weights of a pulled back point are the pulled back weights. -/
theorem weights_comap {f : X → Y} (hf : f.Injective) (y : StdSimplex R Y)
    (h : ↑y.weights.support ⊆ Set.range f) :
    (comap hf y h).weights = Finsupp.comapDomain f y.weights hf.injOn :=
  (rfl)

omit [IsStrictOrderedRing R] in
/-- The weight of a pulled back point at `a` is the weight of the point at `f a`. -/
@[simp]
theorem weights_comap_apply {f : X → Y} (hf : f.Injective) (y : StdSimplex R Y)
    (h : ↑y.weights.support ⊆ Set.range f) (a : X) :
    (comap hf y h).weights a = y.weights (f a) := by
  rw [weights_comap, Finsupp.comapDomain_apply]

/-- Pulling back a point along an injective map whose range contains its support, and then mapping
forward again, recovers the point. -/
@[simp]
theorem map_comap {f : X → Y} (hf : f.Injective) (y : StdSimplex R Y)
    (h : ↑y.weights.support ⊆ Set.range f) : (comap hf y h).map f = y := by
  rw [← weights_inj, weights_map, weights_comap]
  exact Finsupp.mapDomain_comapDomain f hf y.weights h

/-- Mapping a point forward along an injective map and pulling it back again recovers the
point. -/
@[simp]
theorem comap_map {f : X → Y} (hf : f.Injective) (x : StdSimplex R X)
    (h : ↑(x.map f).weights.support ⊆ Set.range f) : comap hf (x.map f) h = x := by
  ext a
  rw [weights_comap_apply, weights_map_apply_of_injective hf]

end Convexity.StdSimplex
