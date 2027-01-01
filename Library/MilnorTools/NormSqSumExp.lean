/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LocOfDeriv

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace CLINJFRAME1

open Matrix Complex Filter Topology

/-- `ζ = e^(iπ/(h+2))` -/
noncomputable def zeta (h : ℕ) : ℂ := exp ((Real.pi / (h + 2) : ℝ) * I)

/-- `ε = 2/(h+2)` -/
noncomputable def eps (h : ℕ) : ℝ := 2 / (h + 2)

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- `Φ_C(φ)_i = ∑_b G_ib ζ^(E_ib - 1) φ(b)`, the sum over all labels `b`, for the cluster `C` with the list `a`; `E_ib - 1 = t_b - t_(a i)`, with the lift of `a i` in the window of `b`. -/
noncomputable def Phi (a : B → B →₀ ℝ) (φ : Lbl cs → ℝ) : B → ℂ :=
  fun i => ∑ b : Lbl cs, (col cs χ a b.1 i : ℂ) * zeta χ.order ^ ((levIdx χ b.1 : ℤ) - time χ (a i) (num χ (a i) b.1)) * (φ b : ℂ)

end

end CLINJFRAME1
