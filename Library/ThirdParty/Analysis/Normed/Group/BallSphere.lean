/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Analysis/Normed/Group/BallSphere.lean). -/

public section

open Metric Set Topology

namespace TauCeti

/-- The complements of two antipodal points cover any sphere of nonzero radius in a torsion-free
seminormed additive group. -/
lemma compl_singleton_union_compl_singleton_neg {E : Type*} [SeminormedAddCommGroup E]
    [IsAddTorsionFree E] {r : ℝ} (hr : r ≠ 0) (p : sphere (0 : E) r) :
    ({p}ᶜ ∪ {-p}ᶜ : Set (sphere (0 : E) r)) = Set.univ := by
  rw [← Set.compl_inter, Set.singleton_inter_of_notMem]
  · exact Set.compl_empty
  · intro h
    apply ne_zero_of_mem_sphere hr p
    apply self_eq_neg.mp
    simpa only [coe_neg_sphere] using congrArg Subtype.val h

section RestrictUnitSphere

variable {V : Type*} [SeminormedAddCommGroup V] (D : closedBall (0 : V) 1 ≃ closedBall (0 : V) 1)
  (hD : ∀ x, ‖(D x : V)‖ = 1 ↔ ‖(x : V)‖ = 1)

include hD

/-- If a bijection of the closed unit ball preserves the unit sphere, so does its inverse. -/
theorem _root_.Equiv.norm_symm_apply_eq_one_iff (x : closedBall (0 : V) 1) :
    ‖(D.symm x : V)‖ = 1 ↔ ‖(x : V)‖ = 1 := by
  rw [← hD, D.apply_symm_apply]

/-- A bijection of the closed unit ball which preserves the unit sphere restricts to a bijection of
the unit sphere. -/
def _root_.Equiv.restrictUnitSphere : sphere (0 : V) 1 ≃ sphere (0 : V) 1 where
  toFun z := ⟨D (inclusion sphere_subset_closedBall z),
    mem_sphere_zero_iff_norm.2 ((hD _).2 (norm_eq_of_mem_sphere z))⟩
  invFun z := ⟨D.symm (inclusion sphere_subset_closedBall z),
    mem_sphere_zero_iff_norm.2 ((D.norm_symm_apply_eq_one_iff hD _).2 (norm_eq_of_mem_sphere z))⟩
  left_inv z := Subtype.ext <| by simp
  right_inv z := Subtype.ext <| by simp

@[simp]
theorem _root_.Equiv.coe_restrictUnitSphere_apply (z : sphere (0 : V) 1) :
    (D.restrictUnitSphere hD z : V) = D (inclusion sphere_subset_closedBall z) :=
  (rfl)

@[simp]
theorem _root_.Equiv.coe_restrictUnitSphere_symm_apply (z : sphere (0 : V) 1) :
    ((D.restrictUnitSphere hD).symm z : V) = D.symm (inclusion sphere_subset_closedBall z) :=
  (rfl)

end RestrictUnitSphere

end TauCeti
