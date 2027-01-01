/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FaceXSubInv
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Coordinates in the plane of two nodes joined by a bond of order 3

HAND PROOF. Let the diagram have exactly two nodes, a black node `a` and a white node `b`, with `M a b = 3` (`OrderedNodes`). `plane F x y` is the vector `x α_a + y α_b`, and `point F z` is the same vector for
integers `x, y`. The coefficients of `x α_a + y α_b` at `a` and `b` are `x` and `y`, because `a ≠ b` and `α_a`, `α_b` are the unit vectors of the two nodes (`plane_a`, `plane_b`). So `(1, 0)` and `(0, 1)` go to `α_a`
and `α_b`, and `-z` goes to `-point F z` (`point_a`, `point_b`, `point_neg`). Each statement is one calculation with the coordinates.

FIDELITY. This is a support file. It states no printed result. All its declarations are private.
-/

namespace HXP1EX22Aux

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

open F1 F16 FUSS P1OF

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- Coordinates are ordered black, then white. -/
private structure OrderedNodes (χ : Bicolouring cs) where
  a : B
  b : B
  ne : a ≠ b
  cover : ∀ t, t = a ∨ t = b
  black : χ.colour a = true
  white : χ.colour b = false
  three : M a b = 3

private noncomputable def plane (F : OrderedNodes χ) (x y : ℝ) : B →₀ ℝ :=
  x • simpleRoot F.a + y • simpleRoot F.b

@[simp] private theorem plane_a (F : OrderedNodes χ) (x y : ℝ) : plane F x y F.a = x := by
  simp [plane, simpleRoot, F.ne, F.ne.symm]

@[simp] private theorem plane_b (F : OrderedNodes χ) (x y : ℝ) : plane F x y F.b = y := by
  simp [plane, simpleRoot, F.ne, F.ne.symm]

private noncomputable def point (F : OrderedNodes χ) (z : ℤ × ℤ) := plane F z.1 z.2

@[simp] private theorem point_a (F : OrderedNodes χ) : point F (1, 0) = simpleRoot F.a := by
  simp [point, plane]

@[simp] private theorem point_b (F : OrderedNodes χ) : point F (0, 1) = simpleRoot F.b := by
  simp [point, plane]

@[simp] private theorem point_neg (F : OrderedNodes χ) (z : ℤ × ℤ) :
    point F (-z) = -point F z := by
  simp [point, plane, neg_add_rev, add_comm]

attribute [local instance] FussVtx.linearOrder

end HXP1EX22Aux
