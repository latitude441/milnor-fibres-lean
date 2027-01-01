/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.Levels

@[expose] public section

/-!
# The list of a set of roots in the order of falling levels

HAND PROOF. `jvList` lists the elements of a finite set `f` of almost positive roots, level by level, from the level `h + 1` down to the level `0`.
The file proves the properties that the word arguments use: the product `jvProd` is the product of the reflections along the list; the levels do not
rise along the list; the list has exactly the elements of `f`, because each root has a level; no element comes twice, because the level is unique; so
the length of the list is the size of `f`. All steps follow from the definition of the list.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F48.JvList

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def jvList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    List (B →₀ ℝ) :=
  ((List.range (χ.order + 2)).reverse.map fun i => (f.filter fun a => a ∈ lev χ i).toList).flatten

theorem jvProd_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    jvProd χ f = ((jvList χ f).map (rootRefl cs)).prod := by
  unfold jvProd jvList
  rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  rfl

/-- Along `jvList`, levels never increase. -/
theorem jvList_pairwise [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    (jvList χ f).Pairwise
      (fun a b => ∃ p q : ℕ, p ≤ q ∧ q ≤ χ.order + 1 ∧ b ∈ lev χ p ∧ a ∈ lev χ q) := by
  classical
  unfold jvList
  rw [List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' : i < χ.order + 2 := List.mem_range.mp (List.mem_reverse.mp hi)
    refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
    intro a b ha hb _
    have ha' := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2
    exact ⟨i, i, le_refl i, by omega, hb', ha'⟩
  · rw [List.pairwise_map]
    have h0 : (List.range (χ.order + 2)).reverse.Pairwise (fun i j => j < i) := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    refine List.Pairwise.imp_of_mem ?_ h0
    intro i j hi hj hji a ha b hb
    have hi' : i < χ.order + 2 := List.mem_range.mp (List.mem_reverse.mp hi)
    have ha' := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2
    exact ⟨j, i, hji.le, by omega, hb', ha'⟩

theorem mem_jvList [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs) (a : B →₀ ℝ) : a ∈ jvList χ f ↔ a ∈ f := by
  classical
  unfold jvList
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hal⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hal)).1
  · intro haf
    obtain ⟨i, hi, hai⟩ := F48.Levels.exists_mem_lev cs χ hL (hf haf)
    refine ⟨_, List.mem_map.mpr ⟨i, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), rfl⟩, ?_⟩
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨haf, hai⟩)

theorem jvList_nodup [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (f : Finset (B →₀ ℝ)) : (jvList χ f).Nodup := by
  classical
  unfold jvList
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact Finset.nodup_toList _
  · rw [List.pairwise_map]
    have h0 : (List.range (χ.order + 2)).reverse.Nodup := List.nodup_reverse.mpr List.nodup_range
    refine List.Pairwise.imp_of_mem ?_ h0
    intro i j hi hj hij a hai haj
    have hi' : i < χ.order + 2 := List.mem_range.mp (List.mem_reverse.mp hi)
    have hj' : j < χ.order + 2 := List.mem_range.mp (List.mem_reverse.mp hj)
    have hai' := (Finset.mem_filter.mp (Finset.mem_toList.mp hai)).2
    have haj' := (Finset.mem_filter.mp (Finset.mem_toList.mp haj)).2
    exact hij (F48.Levels.lev_unique cs χ hL (by omega) (by omega) hai' haj')

theorem length_jvList [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {f : Finset (B →₀ ℝ)} (hf : f ⊆ aPos cs) : (jvList χ f).length = f.card := by
  classical
  have h1 := List.toFinset_card_of_nodup (jvList_nodup cs χ hL f)
  have h2 : (jvList χ f).toFinset = f := by
    ext a
    rw [List.mem_toFinset, mem_jvList cs χ hL hf a]
  rw [h2] at h1
  exact h1.symm

end F48.JvList
