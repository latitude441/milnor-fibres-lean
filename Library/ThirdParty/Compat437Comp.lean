/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.Topology.CWComplex.Classical.Skeleton.Compression

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Compat437Comp.lean). -/

@[expose] public section

noncomputable section

open Set Metric Topology Topology.RelCWComplex Module

open scoped unitInterval

universe w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **Points of `C` are joined to the `n`-skeleton.** If `A` is the `n`-skeleton
`skeletonLT C (n + 1)` of a relative CW complex `C`, then every point of `C` is joined by a path in
`C` to a point of `A`. -/
theorem exists_joined_skeletonLT {n : ℕ} {A : Set X}
    (hA : (skeletonLT C (n + 1) : Set X) = A) (hAC : A ⊆ C)
    (x : C) : ∃ a : A, Joined (inclusion hAC a) x := by
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopicRel_skeletonLT_finrank (C := C) (K := univ)
    (isCompact_univ (X := Fin 0 → ℝ)) (by simp) (ContinuousMap.const _ x)
  let z : (univ : Set (Fin 0 → ℝ)) := ⟨0, mem_univ _⟩
  exact ⟨⟨_, hA ▸ hg z⟩, ⟨Path.mk ⟨fun t => H (unitInterval.symm t, z), by fun_prop⟩
    (by change H (unitInterval.symm 0, z) = _; rw [unitInterval.symm_zero]; exact (H.apply_one z).trans (Subtype.ext rfl))
    (by change H (unitInterval.symm 1, z) = _; rw [unitInterval.symm_one]; exact H.apply_zero z)⟩⟩

/-- **The zero-skeleton of a nonempty relative CW complex is nonempty**: every point of the complex
is joined to it by a path (`TauCeti.exists_joined_skeletonLT`). -/
theorem nonempty_skeletonLT_one (hC : C.Nonempty) : (skeletonLT C 1 : Set X).Nonempty := by
  obtain ⟨x, hx⟩ := hC
  obtain ⟨a, -⟩ := exists_joined_skeletonLT (C := C) (n := 0) (by simp)
    (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex ⟨x, hx⟩
  exact ⟨a.val, a.property⟩

/-- The zero-skeleton of a nonempty relative CW complex is a nonempty type. -/
instance zeroSkeletonNonempty [Nonempty C] : Nonempty (↑(skeletonLT C ((1 : ℕ) : ℕ∞))) :=
  let ⟨x⟩ := ‹Nonempty C›
  (nonempty_skeletonLT_one (C := C) ⟨x.val, x.property⟩).to_subtype

end TauCeti
