/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.FinrankRangeSubEqFinrankMovSp

@[expose] public section

namespace CAP11CX

/-- `B = (1 - ρ(γ))⁻¹`, the ring inverse in the endomorphisms of `ℝ^B`. -/
noncomputable def Bres {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) : Module.End ℝ (B →₀ ℝ) :=
  Ring.inverse (LinearMap.id - F16.CoxeterSystem.geometricRepresentation cs γ)

/-- `E(x, y) = (B x, y)` for the canonical form. -/
noncomputable def Eform {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (x y : B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm M (Bres cs γ x) y

end CAP11CX
