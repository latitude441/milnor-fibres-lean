/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TwistOf
public import Library.MilnorTools.ClosedHomSum

@[expose] public section

/-!
# The spherical twists at the simple objects exist

HAND PROOF. The theorem `unit_of` gives the twists from one hypothesis: a quasi-inverse of `M ↦ M J_i` satisfies the triangle of a spherical twist in `S_i`. This hypothesis is the library theorem `TWIST.isTwist_So`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

namespace K8A

open CategoryTheory VIII10C.DG

/-- **THE SPHERICAL TWISTS EXIST**: `UNIT_TWIST` with no hypothesis -/
theorem unitProof_TWIST : UNIT_TWIST := unit_of fun Q _ _ _ i hl hB hP hF Φ hΦ => TWIST.isTwist_So i hl hB hP hF Φ hΦ

end K8A

end
