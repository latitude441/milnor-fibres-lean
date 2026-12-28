/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Basic
public import Library.ThirdParty.AlgebraicTopology.Disk

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Compat437CW.lean). -/

@[expose] public section

noncomputable section

open Set Metric Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

lemma map_mem_skeletonLT_of_norm_eq_one {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ = 1) :
    map n j y ∈ (skeletonLT C (n : ℕ∞) : Set X) :=
  cellFrontier_subset_skeletonLT n j ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩

lemma mem_skeletonLT_succ_iff {n : ℕ} {x : X} :
    x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) ↔ x ∈ (skeletonLT C (n : ℕ∞) : Set X) ∨
      ∃ (j : cell C n) (y : Fin n → ℝ), ‖y‖ < 1 ∧ map n j y = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
    obtain hx | hx := hx
    · exact .inl hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hy | hy
    · exact .inr ⟨j, y, hy, rfl⟩
    · exact .inl (map_mem_skeletonLT_of_norm_eq_one j hy)
  · rintro (hx | ⟨j, y, hy, rfl⟩)
    · exact skeletonLT_mono (by exact_mod_cast n.le_succ) hx
    · exact map_mem_skeletonLT_succ j hy.le

variable (C) in
/-- The centre of a `0`-cell, as a point of the `0`-skeleton. -/
def zeroCellCenter (k : cell C 0) : skeletonObj C 1 :=
  ⟨map 0 k 0, map_mem_skeletonLT_succ k (norm_zero.trans_le zero_le_one)⟩

@[simp]
lemma coe_zeroCellCenter (k : cell C 0) : (zeroCellCenter C k : X) = map 0 k 0 :=
  (rfl)

end TauCeti
