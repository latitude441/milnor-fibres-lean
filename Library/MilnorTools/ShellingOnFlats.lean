/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EGamGam

@[expose] public section

namespace CXA96

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FussVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `X` is a flat of the reflection arrangement: the common fixed space of a finite set of reflections. -/
def IsFlat (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Prop :=
  ∃ A : Finset W, (∀ t ∈ A, cs.IsReflection t) ∧
    X = ⨅ t ∈ A, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs t - LinearMap.id)

end CXA96
