/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RemovableFinite

@[expose] public section

/-!
# A simple reflection on the complex space

HAND PROOF. Write `z = x + iy` with real vectors `x` and `y`. The reflection acts on each by `v ↦ v - 2B(α_i, v) α_i`. Add the two parts, by linearity.

FIDELITY. This is a support file; it states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter MvPolynomial

namespace CLSTEIN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Chev

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "𝒫" => MvPolynomial B ℂ

/-- a simple reflection in coordinates -/
theorem gC_simple (i : B) (z : B → ℂ) : LINEZ.gC cs (cs.simple i) z = z - (2 * pr M (simpleRoot i) z) • cv (simpleRoot i) := by
  obtain ⟨y, rfl⟩ := LINEZ.vc_surj cs z
  rw [LINEZ.gC_vc', pr_vc]
  funext j
  show (((F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) y.1) j : ℝ) : ℂ) + (((F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) y.2) j : ℝ) : ℂ) * Complex.I
    = ((y.1 j : ℂ) + (y.2 j : ℂ) * Complex.I) - (2 * (_ + _ * Complex.I)) * (simpleRoot i j : ℂ)
  rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, F16.Glue.geometricReflection_apply]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring

end Chev

end CLSTEIN

end
