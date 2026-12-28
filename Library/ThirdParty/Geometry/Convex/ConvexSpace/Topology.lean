/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Library.ThirdParty.Algebra.BigOperators.Finset.PartialSum

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Geometry/Convex/ConvexSpace/Topology.lean). -/

public section

namespace Convexity.StdSimplex

variable {R : Type*} [PartialOrder R] {M N : Type*}

section Semiring

variable [Semiring R] [IsStrictOrderedRing R]

/-- The weights of the affine map with vertices `v`, evaluated at a point with finitely many
vertices, are the corresponding convex combinations of the weights of the vertices. -/
@[simp]
lemma weights_affineMapMk_apply [Fintype M] (v : M → StdSimplex R N) (w : StdSimplex R M)
    (n : N) :
    (affineMapMk v w).weights n = ∑ m, w.weights m * (v m).weights n := by
  simp [affineMapMk_apply, iConvexComb, Finsupp.sum_mapDomain_index, add_smul,
    Finsupp.sum_fintype]

end Semiring

variable [Ring R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- An equivalence of vertex types induces a homeomorphism of standard simplices,
with inverse induced by the inverse equivalence. -/
noncomputable def _root_.Equiv.stdSimplexHomeomorph (e : M ≃ N) :
    StdSimplex R M ≃ₜ StdSimplex R N where
  toFun := map e
  invFun := map e.symm
  left_inv x := by
    rw [← map_comp, Equiv.symm_comp_self, map_id]
  right_inv x := by
    rw [← map_comp, Equiv.self_comp_symm, map_id]
  continuous_toFun := continuous_map R e
  continuous_invFun := continuous_map R e.symm

/-- The simplex reindexing homeomorphism acts by Mathlib's standard simplex map. -/
@[simp]
lemma _root_.Equiv.coe_stdSimplexHomeomorph (e : M ≃ N) :
    ⇑(e.stdSimplexHomeomorph (R := R)) = map e := (rfl)

/-- Inverting the simplex reindexing homeomorphism inverts the vertex equivalence. -/
@[simp]
lemma _root_.Equiv.stdSimplexHomeomorph_symm (e : M ≃ N) :
    (e.stdSimplexHomeomorph (R := R)).symm = e.symm.stdSimplexHomeomorph := (rfl)

/-- An affine map between standard simplices is continuous. -/
lemma continuous_affineMapMk (v : M → StdSimplex R N) :
    Continuous (affineMapMk (R := R) v) := by
  classical
  rw [continuous_iff]
  intro ι _ g
  have := Fintype.ofFinite ι
  let S : Finset N := Finset.univ.biUnion fun i ↦ (v (g i)).weights.support
  have hS (i : ι) : v (g i) ∈ Set.range (map ((↑) : S → N)) := by
    refine (mem_range_map_iff _ _).2 fun n hn ↦ by_contra fun h ↦ hn ⟨⟨n, ?_⟩, rfl⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩
  choose u hu using hS
  have hcomp : ⇑(affineMapMk (R := R) v) ∘ map g = map (↑) ∘ affineMapMk u := by
    funext w
    simp [affineMapMk_apply, map_iConvexComb, hu]
  rw [hcomp]
  refine (continuous_map R _).comp ?_
  rw [(isEmbedding_toFun_comp_weights R S).continuous_iff, continuous_pi_iff]
  intro n
  simp only [Function.comp_def, weights_affineMapMk_apply]
  fun_prop

/-- The affine map with vertices `v` between standard simplices, as a continuous map. -/
noncomputable def continuousAffineMapMk (v : M → StdSimplex R N) :
    C(StdSimplex R M, StdSimplex R N) :=
  ⟨affineMapMk v, continuous_affineMapMk v⟩

@[simp]
lemma continuousAffineMapMk_apply (v : M → StdSimplex R N) (w : StdSimplex R M) :
    continuousAffineMapMk v w = affineMapMk v w := (rfl)

/-- The prefix sums of the weights of a continuously varying point of a standard simplex on
`Fin n` vary continuously. -/
@[fun_prop]
lemma continuous_prefixSum_weights {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    {f : Z → StdSimplex R (Fin n)} (hf : Continuous f) (N : ℕ) :
    Continuous fun z ↦ TauCeti.prefixSum N (f z).weights := by
  simp only [TauCeti.prefixSum_def]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_weights_apply R j).comp hf

/-- A standard simplex over a Hausdorff ring is Hausdorff. -/
instance t2Space [T2Space R] : T2Space (StdSimplex R N) :=
  .of_injective_continuous (f := fun t : StdSimplex R N ↦ ⇑t.weights)
    (fun _ _ h ↦ ext (DFunLike.coe_injective h)) (continuous_pi (continuous_weights_apply R))

end Convexity.StdSimplex
