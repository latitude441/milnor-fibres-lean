/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Mathlib

@[expose] public section

/-!
# Real rays of the doubled complex

HAND PROOF. A vertex of the doubled complex has the ray `(cos θ · y, sin θ · y)` with an angle `θ` and a point `y`. If `sin θ = 0`, then `cos θ` is
`1` or `-1`, so the ray is `(y, 0)` or `(-y, 0)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.RayDef

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiRay_of_real {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v : XiVtx B)
    (hv : Real.sin (xiAngle χ k v) = 0) :
    (xiRay χ k v).2 = 0 ∧ ((xiRay χ k v).1 = v.vtx.pt ∨ (xiRay χ k v).1 = -v.vtx.pt) := by
  refine ⟨by simp [xiRay, hv], ?_⟩
  rcases Real.sin_eq_zero_iff_cos_eq.mp hv with h | h
  · exact Or.inl (by simp [xiRay, h])
  · exact Or.inr (by simp [xiRay, h])

end Statements

end F76.RayDef
