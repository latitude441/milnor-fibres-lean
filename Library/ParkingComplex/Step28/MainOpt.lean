/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step28.Glue
public import Library.ParkingComplex.Step28.GlueOpt
public import Library.ParkingComplex.Step28.SwapXOpt

@[expose] public section

/-!
# The vectors `x_a` for the inverse Coxeter element

HAND PROOF. If the two colours exchange their names, the Coxeter element `c = c_b c_w` becomes `c_w
c_b = c⁻¹`, and the vector `x_a` becomes `-c x_a`. Proof: `y = -c x_a` satisfies `y - c⁻¹ y = -c x_a
+ x_a = a`, and this equation has only one solution.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F28

section OPTF16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem swap_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ.swap a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  exact SwapXOpt.swap_xv cs χ a

end OPTF16

end F28
