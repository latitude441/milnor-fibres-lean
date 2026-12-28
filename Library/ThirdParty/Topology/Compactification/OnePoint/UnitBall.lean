/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Compactification/OnePoint/UnitBall.lean). -/

public section

noncomputable section

open Filter Metric OnePoint Set Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed unit ball of a real seminormed space `E` with its boundary collapsed to `∞`, as a
partial equivalence `E → OnePoint E` with source the open unit ball and target the complement of
`∞`.  A point `x` of norm less than one goes to `univUnitBall.symm x`, and every other point goes
to `∞`. -/
def unitBallToOnePoint : PartialEquiv E (OnePoint E) where
  toFun x := if ‖x‖ < 1 then ↑(OpenPartialHomeomorph.univUnitBall.symm x) else ∞
  invFun y := y.elim 0 OpenPartialHomeomorph.univUnitBall
  source := ball 0 1
  target := {∞}ᶜ
  map_source' x hx := by simp [mem_ball_zero_iff.1 hx]
  map_target' y hy := by
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe y => exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y)
  left_inv' x hx := by
    simpa [mem_ball_zero_iff.1 hx] using OpenPartialHomeomorph.univUnitBall.right_inv hx
  right_inv' y hy := by
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe y =>
      simp [mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y)),
        OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ y)]

@[simp]
theorem unitBallToOnePoint_source : (unitBallToOnePoint (E := E)).source = ball 0 1 :=
  (rfl)

@[simp]
theorem unitBallToOnePoint_target : (unitBallToOnePoint (E := E)).target = {∞}ᶜ :=
  (rfl)

@[simp]
theorem unitBallToOnePoint_apply_of_norm_lt {x : E} (hx : ‖x‖ < 1) :
    unitBallToOnePoint x = ↑(OpenPartialHomeomorph.univUnitBall.symm x) :=
  ite_eq_left hx

@[simp]
theorem unitBallToOnePoint_apply_of_one_le_norm {x : E} (hx : 1 ≤ ‖x‖) :
    unitBallToOnePoint x = ∞ :=
  ite_eq_right hx.not_gt

@[simp]
theorem unitBallToOnePoint_apply_eq_infty_iff {x : E} : unitBallToOnePoint x = ∞ ↔ 1 ≤ ‖x‖ := by
  by_cases hx : ‖x‖ < 1 <;> simp_all

@[simp]
theorem unitBallToOnePoint_symm_apply_coe (y : E) :
    unitBallToOnePoint.symm (y : OnePoint E) = OpenPartialHomeomorph.univUnitBall y :=
  (rfl)

@[simp]
theorem unitBallToOnePoint_symm_apply_infty : unitBallToOnePoint.symm (∞ : OnePoint E) = 0 :=
  (rfl)

/-- The collapse is continuous: approaching the boundary sphere from inside,
`univUnitBall.symm` leaves every compact set, and outside the open ball the collapse is
constantly `∞`. -/
theorem continuous_unitBallToOnePoint : Continuous (unitBallToOnePoint (E := E)) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  ·
    refine ContinuousAt.congr ?_ (eventuallyEq_of_mem (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hx)) fun y hy ↦
        (unitBallToOnePoint_apply_of_norm_lt (mem_ball_zero_iff.1 hy)).symm)
    exact continuous_coe.continuousAt.comp
      (OpenPartialHomeomorph.univUnitBall.symm.continuousAt (mem_ball_zero_iff.2 hx))
  ·
    rw [ContinuousAt, unitBallToOnePoint_apply_of_one_le_norm hx, Tendsto, le_nhds_infty]
    intro s _ hs
    rw [mem_map]
    have hK : IsCompact ((‖OpenPartialHomeomorph.univUnitBall ·‖) '' s) :=
      hs.image (continuous_norm.comp
        (continuousOn_univ.1 OpenPartialHomeomorph.univUnitBall.continuousOn))
    have hxK : ‖x‖ ∉ (‖OpenPartialHomeomorph.univUnitBall ·‖) '' s := by
      rintro ⟨y, -, hy⟩
      exact hx.not_gt (hy ▸ mem_ball_zero_iff.1
        (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y)))
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds hxK)] with y hy
    by_cases hy1 : ‖y‖ < 1
    · rw [mem_preimage, unitBallToOnePoint_apply_of_norm_lt hy1]
      refine Or.inl ⟨_, fun hs ↦ hy ⟨_, hs, ?_⟩, rfl⟩
      exact congrArg norm (OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hy1))
    · exact Or.inr (unitBallToOnePoint_apply_of_one_le_norm (not_lt.1 hy1))

/-- The inverse of the collapse is continuous away from `∞`. -/
theorem continuousOn_unitBallToOnePoint_symm :
    ContinuousOn unitBallToOnePoint.symm (unitBallToOnePoint (E := E)).target := by
  rintro y hy
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe y =>
    refine (continuousAt_coe.2 ?_).continuousWithinAt
    exact OpenPartialHomeomorph.univUnitBall.continuousAt (mem_univ y)

end TauCeti
