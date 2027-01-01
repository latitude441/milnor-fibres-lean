/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step19.Basic

@[expose] public section

namespace F19.Defs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def SuppCFacts (cs : CoxeterSystem M W) : Prop :=
  ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
    ∃ k, β = simpleRoot k ∨ β = -simpleRoot k

def TProdFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  (∀ (e : Bool) (v : B →₀ ℝ) (j : B),
      CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
        if c j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j) ∧
    ∀ e : Bool, tElt cs c e * tElt cs c e = 1

def FZAFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  ∀ e : Bool, Set.BijOn (tau cs c e) (aprRoots cs) (aprRoots cs) ∧
    (∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α) ∧
    ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
      tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α

def FZBFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  ∀ (e : Bool) (u v : B →₀ ℝ),
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v

end F19.Defs
