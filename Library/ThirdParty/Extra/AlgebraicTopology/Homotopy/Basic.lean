/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc

/-! Changed copy of a file of github.com/google-deepmind/formal-papers (PaperLib/AlgebraicTopology/Homotopy/Basic.lean). -/

public section

noncomputable section

open scoped unitInterval

namespace unitInterval

/-- The continuous first-half rescaling map `I → I`, sending `t ↦ min 1 (2 * t)` by clamping
`2 * t` to `[0, 1]` via `Set.projIcc 0 1 zero_le_one`. -/
def firstHalf : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩

/-- Definitional formula for `unitInterval.firstHalf` in terms of `Set.projIcc`. -/
theorem firstHalf_def (t : I) :
    firstHalf t = Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) := by
  rfl

/-- Real coercion formula `(firstHalf t : ℝ) = min 1 (2 * t)` on `I`. -/
@[grind =]
theorem coe_firstHalf (t : I) : (firstHalf t : ℝ) = min 1 (2 * (t : ℝ)) := by
  rw [firstHalf_def, Set.coe_projIcc,
    max_eq_right (le_min zero_le_one (by linarith [t.property.1]))]

/-- Continuity of `unitInterval.firstHalf`. -/
@[fun_prop]
theorem continuous_firstHalf : Continuous firstHalf :=
  firstHalf.continuous

/-- `unitInterval.firstHalf` fixes the left endpoint `0`. -/
@[simp, grind =]
theorem firstHalf_zero : firstHalf 0 = 0 :=
  Subtype.ext (by simp [coe_firstHalf])

/-- `unitInterval.firstHalf` fixes the right endpoint `1`. -/
@[simp, grind =]
theorem firstHalf_one : firstHalf 1 = 1 :=
  Subtype.ext (by norm_num [coe_firstHalf])

/-- `unitInterval.firstHalf` is constantly `1` on the second half `[1 / 2, 1]`. -/
theorem firstHalf_of_ge_half {t : I} (h : 1 / 2 ≤ (t : ℝ)) : firstHalf t = 1 := by
  rw [firstHalf_def, projIcc_eq_one]
  linarith

/-- The continuous second-half rescaling map `I → I`, sending `t ↦ max 0 (2 * t - 1)` by
clamping `2 * t - 1` to `[0, 1]` via `Set.projIcc 0 1 zero_le_one`. -/
def secondHalf : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩

/-- Definitional formula for `unitInterval.secondHalf` in terms of `Set.projIcc`. -/
theorem secondHalf_def (t : I) :
    secondHalf t = Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) := by
  rfl

/-- Real coercion formula `(secondHalf t : ℝ) = max 0 (2 * t - 1)` on `I`. -/
@[grind =]
theorem coe_secondHalf (t : I) : (secondHalf t : ℝ) = max 0 (2 * (t : ℝ) - 1) := by
  rw [secondHalf_def, Set.coe_projIcc, min_eq_right (by linarith [t.property.2])]

/-- Continuity of `unitInterval.secondHalf`. -/
@[fun_prop]
theorem continuous_secondHalf : Continuous secondHalf :=
  secondHalf.continuous

/-- `unitInterval.secondHalf` fixes the left endpoint `0`. -/
@[simp, grind =]
theorem secondHalf_zero : secondHalf 0 = 0 :=
  Subtype.ext (by norm_num [coe_secondHalf])

/-- `unitInterval.secondHalf` fixes the right endpoint `1`. -/
@[simp, grind =]
theorem secondHalf_one : secondHalf 1 = 1 :=
  Subtype.ext (by norm_num [coe_secondHalf])

/-- `unitInterval.secondHalf` is constantly `0` on the first half `[0, 1 / 2]`. -/
theorem secondHalf_of_le_half {t : I} (h : (t : ℝ) ≤ 1 / 2) : secondHalf t = 0 := by
  rw [secondHalf_def, projIcc_eq_zero]
  linarith

end unitInterval
