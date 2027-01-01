/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Tool42.Main
public import Library.ParkingComplex.Tool43.Main
public import Library.ParkingComplex.Tool45.Main

@[expose] public section

/-!
# The star of a real chamber

HAND PROOF. The theorem `xiStar_glue` describes the facets of the doubled complex that contain the real vertices of a chamber `g`: they are exactly
the sets given by a choice of one of two vertices at each node. It is an earlier theorem for a copy of the doubled complex with another vertex type.
The file gives the injective map between the two vertex types and shows that it carries facets, the set of real vertices and the sets for a choice of
signs to each other, by a comparison of elements. It supplies the inputs: the decoration, the levels, the values of `x` at simple roots and their
negatives, and the rule for adjacent pairs.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.StarGlue

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

def toX45 (B : Type) : XiVtx B ↪ HXT45.XiVtx B where
  toFun v := ⟨v.half, v.vtx⟩
  inj' a b h := by
    cases a
    cases b
    injection h with h1 h2
    subst h1
    subst h2
    rfl

section Transport

attribute [local instance] HXT45.XiVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_xiFacets45_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (F : Finset (XiVtx B)) :
    F.map (toX45 B) ∈ HXT45.xiFacets cs χ ω k ↔ F ∈ xiFacets cs χ ω k := by
  have hf : ∀ p : Finset (CPFVtx B) × Finset (CPFVtx B),
      (p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)).map (toX45 B) =
        p.1.image (HXT45.XiVtx.mk false) ∪ p.2.image (HXT45.XiVtx.mk true) := by
    intro p
    ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨x, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, rfl⟩
  unfold HXT45.xiFacets xiFacets
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hpF⟩
    refine ⟨p, hp, ?_⟩
    apply Finset.map_injective (toX45 B)
    rw [hf p]
    exact hpF
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (hf p).symm⟩

theorem starBase45 [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) :
    HXT45.starBase cs χ g = (starBase cs χ g).map (toX45 B) := by
  ext u
  simp only [HXT45.starBase, starBase, Finset.mem_union, Finset.mem_image, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, hi, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨x, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩

theorem starFacet45 [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W)
    (e : B → Bool) : HXT45.starFacet cs χ g e = (starFacet cs χ g e).map (toX45 B) := by
  ext u
  simp only [HXT45.starFacet, HXT45.starCluster, starFacet, starCluster, Finset.mem_union, Finset.mem_image,
    Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨a, ⟨i, rfl⟩, rfl⟩ | ⟨b, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨x, (⟨a, ⟨i, rfl⟩, rfl⟩ | ⟨b, ⟨j, rfl⟩, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩

end Transport

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiStar_glue (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    XiStar cs χ ω k := by
  intro g F
  have hDEC := HXT41.eq_kDec_of_isDecoration cs hM χ hk
  have key := HXT45.xi_star cs hM χ hω k (HXT41.levIdx_eq cs hM χ)
    (fun hj => HXT42.xv_simpleRoot_black cs χ hω hj) (fun hi => HXT42.xv_neg_simpleRoot_white cs χ hω hi)
    (fun ha hb g g' => HXT43.mixedAdj_iff cs χ hω k hDEC (HXT41.levIdx_spec cs hM χ)
      (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω) ha hb g g') g (F.map (toX45 B))
  rw [mem_xiFacets45_iff, starBase45, Finset.map_subset_map] at key
  simp only [starFacet45, Finset.map_inj] at key
  exact key

end Glue

end F78.StarGlue
