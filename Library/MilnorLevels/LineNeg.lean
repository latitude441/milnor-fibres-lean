/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RemovableFinite

@[expose] public section

/-!
# The complex vector of a real vector: change of sign

HAND PROOF. The map `cv` takes a real vector to the complex vector with the same coordinates, so `cv(-u) = -cv(u)` coordinate by coordinate.

FIDELITY. This is a support file; it states no printed result.
-/

set_option linter.unusedSectionVars false

open Topology Filter

namespace LINEZ

section Cox

set_option linter.unusedSectionVars false

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem cv_neg (u : B →₀ ℝ) : cv (-u) = -cv u := by funext i; simp [cv]

end Cox

end LINEZ
