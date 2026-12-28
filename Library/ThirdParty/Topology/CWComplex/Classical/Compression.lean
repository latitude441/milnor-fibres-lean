/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Homotopy

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/CWComplex/Classical/Compression.lean). -/

public section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {Y : Type*} [TopologicalSpace Y] {B : Set Y}

/-- **The compression lemma** (Hatcher, Lemma 4.6). Let `C` be a relative CW complex with base
`D` and let `B ⊆ Y`. Suppose that, for every `n` such that `C` has `n`-cells, every map from the
closed unit ball of `Fin n → ℝ` to `Y` sending the unit sphere into `B` is homotopic, relative to
the sphere, to a map into `B`. Then every map `f : C → Y` sending `D` into `B` is homotopic,
relative to `D`, to a map into `B`. -/
theorem exists_homotopicRel_range_subset
    (h : ∀ n, Nonempty (cell C n) → ∀ g : C(closedBall (0 : Fin n → ℝ) 1, Y),
      MapsTo g {y | (y : Fin n → ℝ) ∈ sphere 0 1} B →
        ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
          g.HomotopicRel g' {y | (y : Fin n → ℝ) ∈ sphere 0 1} ∧ range g' ⊆ B)
    (f : C(C, Y)) (hf : MapsTo f {x : C | (x : X) ∈ D} B) :
    ∃ g : C(C, Y), f.HomotopicRel g {x : C | (x : X) ∈ D} ∧ range g ⊆ B := by
  have step (n : ℕ) (g : C(C, Y)) (hg : MapsTo g {x : C | (x : X) ∈ skeletonLT C n} B) :
      ∃ g' : C(C, Y), g.HomotopicRel g' {x : C | (x : X) ∈ skeletonLT C n} ∧
        MapsTo g' {x : C | (x : X) ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞)} B := by
    have hcomp (j : cell C n) := h n ⟨j⟩ (g.comp (cellMap j)) fun y hy ↦
      hg (by simpa using cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩)
    choose ψ hψ hψB using hcomp
    obtain ⟨g', hgg', hg'⟩ := exists_homotopicRel_cellMap n g ψ hψ
    exact ⟨g', hgg', mapsTo_skeletonLT_succ_iff.2
      ⟨fun x hx ↦ hgg'.fst_eq_snd hx ▸ hg hx, fun j y ↦ hg' j y ▸ hψB j ⟨y, rfl⟩⟩⟩
  obtain ⟨g, hg, hfg⟩ := exists_homotopicRel_forall_mapsTo_skeletonLT (fun _ ↦ B) step f hf
  refine ⟨g, hfg, range_subset_iff.2 fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_skeletonLT_add 0 x.property
  exact hg (0 + n) hn

end TauCeti
