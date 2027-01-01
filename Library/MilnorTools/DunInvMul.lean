/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.CharacteristicEqSignedFixedSpaces
public import Library.MilnorTools.TwoMulSumDegree

@[expose] public section

section PartDUN

open MvPolynomial Module

namespace T11

section Dunkl

variable {B : Type} [Fintype B] [DecidableEq B] {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Fintype W]

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "SS" => MvPolynomial B ℝ

/-- the reflections of `W` -/
abbrev Rf := {t : W // cs.IsReflection t}

noncomputable instance : Fintype (Rf cs) := by classical exact Subtype.fintype _

/-- `p ↦ p ∘ w` -/
noncomputable abbrev Ac (w : W) : SS →ₐ[ℝ] SS := aeval (lsub cs w)

end Dunkl

end T11

end PartDUN
