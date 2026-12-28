/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/UnitInterval.lean). -/

public section

namespace unitInterval

/-- A partition `0 = t₀ ≤ ⋯ ≤ tₙ = 1` of the unit interval into `n` segments. -/
structure Partition (n : ℕ) where
  /-- The partition points. -/
  t : Fin (n + 1) → I
  /-- The partition points are monotone. -/
  mono : Monotone t
  /-- The first partition point is `0`. -/
  t_zero : t 0 = 0
  /-- The last partition point is `1`. -/
  t_last : t (Fin.last n) = 1

namespace Partition

attribute [simp] t_zero t_last

/-- There is no partition into zero segments, since `t 0` would be both `0` and `1`. -/
instance : IsEmpty (Partition 0) :=
  ⟨fun p ↦ zero_ne_one (p.t_zero.symm.trans p.t_last)⟩

end Partition

end unitInterval

open Filter Set Topology

namespace Set.Icc

/-- With a nonnegative step, the lower clipping in `addNSMul` is redundant. -/
@[simp]
theorem coe_addNSMul {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {a b δ : α} (h : a ≤ b) (hδ : 0 ≤ δ) (n : ℕ) :
    (addNSMul h δ n : α) = min b (a + n • δ) := by
  rw [addNSMul, coe_projIcc, max_eq_right]
  exact le_min h (le_add_of_nonneg_right (nsmul_nonneg hδ n))

/-- Each point of the clipped subdivision varies continuously with its step size. -/
@[fun_prop]
theorem continuous_addNSMul {α : Type*} [AddCommGroup α] [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [ContinuousAdd α]
    {a b : α} (h : a ≤ b) (n : ℕ) :
    Continuous fun δ : α ↦ addNSMul h δ n := by
  unfold addNSMul
  fun_prop

end Set.Icc

namespace unitInterval

/-- The point `(i + a) / r` of the unit interval: the point at parameter `a` of the `i`-th of the
`r` equal arcs `[i/r, (i+1)/r]`. -/
noncomputable def arcPoint (r i : ℕ) (a : I) : I :=
  projIcc 0 1 zero_le_one ((i + a) / r)

@[fun_prop]
theorem continuous_arcPoint (r i : ℕ) : Continuous (arcPoint r i) := by
  unfold arcPoint
  fun_prop

/-- With no arcs, every arc point is `0`. -/
@[simp]
theorem arcPoint_zero_left (i : ℕ) (a : I) : arcPoint 0 i a = 0 := by
  simp [arcPoint]

/-- The first arc starts at `0`. -/
@[simp]
theorem arcPoint_zero_zero (r : ℕ) : arcPoint r 0 0 = 0 := by
  simp [arcPoint]

/-- The index of the arc containing a point `s` of the unit interval, `⌊r s⌋`, except that the
end point `1` belongs to the last arc. -/
noncomputable def arcIndex (r : ℕ) (s : I) : ℕ :=
  min ⌊(r : ℝ) * s⌋₊ (r - 1)

/-- With no arcs, every point is counted in the arc of index `0`. -/
@[simp]
theorem arcIndex_zero_left (s : I) : arcIndex 0 s = 0 := by
  simp [arcIndex]

/-- The end point `1` lies in the last arc. -/
@[simp]
theorem arcIndex_one (r : ℕ) : arcIndex r 1 = r - 1 := by
  rw [arcIndex, Icc.coe_one, mul_one, Nat.floor_natCast]
  omega

end unitInterval
