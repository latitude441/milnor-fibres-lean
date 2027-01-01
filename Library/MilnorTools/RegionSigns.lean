/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MonicDegreeOfUniqueTop

@[expose] public section

namespace P2FCS

open Finset F1 F16

/-- `Y_U`: the intersection of the fixed hyperplanes of the simple reflections `s_i`, `i ∉ U`. -/
noncomputable def YU {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (U : Finset B) :
    Submodule ℝ (B →₀ ℝ) :=
  ⨅ (i : B) (_ : i ∉ U), PRINTBR.fixSp cs (cs.simple i)

end P2FCS

namespace P2FSPL

/-- `β` is a root whose hyperplane `β^⊥` (the fixed hyperplane of its reflection) does not contain `Y`. -/
def CutsY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ))
    (β : B →₀ ℝ) : Prop :=
  β ∈ F16.roots cs ∧ ¬ ∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M β y = 0

end P2FSPL
