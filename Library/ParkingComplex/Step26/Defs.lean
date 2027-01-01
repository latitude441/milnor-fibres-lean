/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue

@[expose] public section

namespace F26

namespace Defs

section PlaneDefs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- **PLANE-POS**: `σ(c_e c_{!e} ⋯ (k factors)) α_i ∈ Φ⁺` for every `e`, every `k < χ.order` and every `i` of the
colour of the `(k+1)`-st factor (`e` for even `k`, `!e` for odd `k`). -/
def PlanePos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (e : Bool) (k : ℕ), k < χ.order → ∀ i : B, χ.colour i = (if Even k then e else !e) →
    CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k) (simpleRoot i) ∈
      positiveRoots cs

def SeqPos : Prop :=
  ∀ p k : ℕ, 3 ≤ p → k < p →
    0 < F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) k + F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) (k + 1)

/-- **PAIR-POS**: a root `β` with `B(β, x) > 0` for some `x` of the open chamber (`B(α_i, x) > 0` for every `i`) is
a positive root. -/
def PairPos (cs : CoxeterSystem M W) : Prop :=
  ∀ β ∈ roots cs, ∀ x : B →₀ ℝ, (∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x) →
    0 < CoxeterMatrix.geometricForm M β x → β ∈ positiveRoots cs

end PlaneDefs

end Defs

end F26
