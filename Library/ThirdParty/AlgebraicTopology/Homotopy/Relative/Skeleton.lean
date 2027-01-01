/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Compat437Comp
public import Library.ThirdParty.Compat437
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Exact
public import Library.ThirdParty.Analysis.Normed.Module.BallParts.Homeomorph
public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Compression
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.LoopSpace

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Homotopy/Relative/Skeleton.lean). -/

public section

noncomputable section

universe u v

open Metric Set Topology Topology.RelCWComplex Module

open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {n : ℕ} {A : Set X}

/-- **The pair `(C, Xⁿ)` is `n`-connected** (Hatcher, Corollary 4.12). If `A` is the `n`-skeleton
`skeletonLT C (n + 1)` of a relative CW complex `C`, then the relative homotopy set
`π_{k+1}(C, A, a)` is trivial for every `a ∈ A`, where `k = Nat.card N < n`. -/
theorem subsingleton_relHomotopyGroup_skeletonLT {N : Type v} [Finite N] (hN : Nat.card N < n)
    (hA : (skeletonLT C (n + 1) : Set X) = A) (hAC : A ⊆ C) (a : A) :
    Subsingleton (RelHomotopyGroup N ⟨TopPair.ofInclusion (X := TopCat.of X) hAC, a⟩) := by
  have := Fintype.ofFinite N
  refine RelHomotopyGroup.subsingleton_iff.2 fun p ↦ ?_
  let e : I × (I^N) ≃ₜ closedBall (0 : Option N → ℝ) 1 :=
    (piOptionEquivProdHomeomorph fun _ ↦ I).symm.trans (cubeHomeomorphClosedBall (Option N))
  have hdim : finrank ℝ (Option N → ℝ) ≤ n := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    omega
  let f : C(closedBall (0 : Option N → ℝ) 1, C) :=
    (p.val : C(I × (I^N), C)).comp e.symm.toContinuousMap
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopicRel_skeletonLT_finrank (C := C)
    (isCompact_closedBall (0 : Option N → ℝ) 1) hdim f
  have hfe (y : I × (I^N)) : f (e y) = p.val y := congrArg p.val (e.symm_apply_apply y)
  have hbd {y : I × (I^N)} (hy : y ∈ Cube.prodBoundary N) :
      ((f (e y) : C) : X) ∈ skeletonLT C (n + 1) := by
    obtain ⟨b, hb⟩ := RelGenLoop.mapsTo_prodBoundary p.property hy
    rw [hfe, ← SetLike.mem_coe, hA, ← hb]
    exact b.property
  refine ⟨g.comp e.toContinuousMap,
    ⟨{ toHomotopy := (H.toHomotopy.compContinuousMap
          e.toContinuousMap).cast
          (ContinuousMap.ext fun y ↦ hfe y) rfl
       prop' t y hy := ?_ }⟩, fun y ↦ ⟨⟨_, hA ▸ hg (e y)⟩, rfl⟩⟩
  exact (H.prop t (e y) (hbd hy)).trans (hfe y)

/-- **The inclusion of the `n`-skeleton is surjective on `π_k` for `k ≤ n`** (Hatcher,
Corollary 4.12). If `A` is the `n`-skeleton `skeletonLT C (n + 1)` of a relative CW complex `C`,
then the inclusion `A ↪ C` induces a surjection `π_k(A, a) → π_k(C, a)`, where
`k = Nat.card N ≤ n`. -/
theorem surjective_homotopyGroupMap_skeletonLT {N : Type v} [Finite N] (hN : Nat.card N ≤ n)
    (hA : (skeletonLT C (n + 1) : Set X) = A) (hAC : A ⊆ C) (a : A) :
    Function.Surjective
      (HomotopyGroup.map (N := N) (x := a) (ContinuousMap.inclusion hAC) rfl) := by
  classical
  rcases isEmpty_or_nonempty N with hN₀ | ⟨⟨i⟩⟩
  ·
    exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined _ rfl
      (exists_joined_skeletonLT hA hAC)
  ·
    let e := Equiv.optionSubtypeNe i
    have hcard : Nat.card {j // j ≠ i} < n := by
      have := Nat.card_congr e
      rw [Finite.card_option] at this
      omega
    have := subsingleton_relHomotopyGroup_skeletonLT hcard hA hAC a
    intro c
    obtain ⟨b, hb⟩ := (RelHomotopyGroup.mem_range_homotopyGroupMap_iff
      (X := ⟨TopPair.ofInclusion (X := TopCat.of X) hAC, a⟩)
      (a := (HomotopyGroup.congrEquiv e).symm c)).2 (Subsingleton.elim _ _)
    exact ⟨HomotopyGroup.congrEquiv e b,
      (HomotopyGroup.map_congrEquiv _ _ e b).trans ((Equiv.eq_symm_apply _).1 hb)⟩

end TauCeti
