/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.FacePointsNotOpposite

@[expose] public section

namespace P5FANO

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `ω` is a family of fundamental weights: `B(α_j, ω_i) = δ_ij`. -/
def IsFundW (M : CoxeterMatrix B) (ω : B → (B →₀ ℝ)) : Prop :=
  ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end P5FANO
