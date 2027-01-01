/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorLevels.WeightPositive

@[expose] public section

/-!
# The fundamental weights have positive pairings

HAND PROOF. This is the statement `PosW.geometricForm_fundamentalWeights_pos` of the file on the positivity of the weights, under a shorter name.

FIDELITY. This is a support file; it states no printed result.
-/

namespace F24

attribute [local instance high] Finset.decidableDforallFinset

open F1

section PosW

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_fundamentalWeights_pos [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    ∀ i j, 0 < CoxeterMatrix.geometricForm M (ω i) (ω j) := by
  exact PosW.geometricForm_fundamentalWeights_pos cs hirr hω

end PosW

end F24
