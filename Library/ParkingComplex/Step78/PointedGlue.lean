/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Tool42.Main
public import Library.ParkingComplex.Tool43.Main
public import Library.ParkingComplex.Tool44.Main

@[expose] public section

/-!
# Decorations exist, and the condition on real points

HAND PROOF. (1) A decoration of the almost positive roots exists; this is an earlier theorem. (2) `xiPointed_glue`: let `F` be a facet of the doubled
complex and `l_v ≥ 0` with `∑ l_v sin θ_v y_v = 0`. Then `l_v = 0` for each `v` with `sin θ_v ≠ 0`. This is an earlier theorem for a copy of the
doubled complex with another vertex type. The file gives the map between the two types and shows that it sends facets to facets. It supplies the
inputs: the decoration is the level, the signs of the products `B(a, x_b)`, the products along a sheet, and the levels in terms of alternating
products.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.PointedGlue

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

def toX44 (B : Type) : XiVtx B ↪ HXT44.XiVtx B where
  toFun v := ⟨v.half, v.vtx⟩
  inj' a b h := by
    cases a
    cases b
    injection h with h1 h2
    subst h1
    subst h2
    rfl

theorem map_mem_xiFacets44 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) : F.map (toX44 B) ∈ HXT44.xiFacets cs χ ω k := by
  unfold xiFacets at hF
  unfold HXT44.xiFacets
  simp only [Finset.mem_image] at hF ⊢
  obtain ⟨p, hp, rfl⟩ := hF
  refine ⟨p, ?_, ?_⟩
  · simp only [Finset.mem_filter] at hp ⊢
    exact hp
  · ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨x, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem decorationExists_glue : DecorationExists := by
  exact HXT41.decorationExists

theorem xiPointed_glue (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    XiPointed cs χ ω k := by
  intro F hF l hl h0 v hv hsin
  have hDEC := HXT41.eq_kDec_of_isDecoration cs hM χ hk
  have key := HXT44.xi_pointed_dep cs hM χ ω k hDEC (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
    (HXT42.form_xv_nonpos cs hM χ)
    (fun ha hb g g' hadj => HXT43.form_sheet cs χ hω k hDEC (HXT41.levIdx_spec cs hM χ)
      (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω) ha hb g g' hadj)
    (map_mem_xiFacets44 hF) (fun u => l ⟨u.half, u.vtx⟩)
    (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hu
      exact hl x hx)
    (by
      rw [Finset.sum_map]
      exact h0)
  exact key (toX44 B v) (Finset.mem_map_of_mem _ hv) hsin

end Glue

end F78.PointedGlue
