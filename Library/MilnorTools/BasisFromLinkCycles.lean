/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.LptLinearIndependentOfFace

@[expose] public section

namespace P6LF

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

/-- The generating relation of the cluster order: `C` and `C'` share a ridge with wall root `r`, and `(r, l_x) > 0` for the label `x` of `C` off the ridge. -/
def flipLT {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : Prop :=
  ∃ r : B →₀ ℝ, P6V.IsWall χ C C' r ∧ ∀ x ∈ C \ C', 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ x)

end P6LF
