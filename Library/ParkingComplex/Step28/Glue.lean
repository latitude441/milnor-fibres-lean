/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step28.Basic
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.Defs
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section

/-!
# Two short statements for the change of the colours

HAND PROOF. The representation is a left action of the group; the product `t_e` of a class of
commuting simple reflections is an involution; and if the two colours change their names, the class
`e` of the new colouring is the class `-e` of the old one.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F28

namespace Glue

section Geometry

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F19.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F19.Glue.geometricRepresentation_one_apply cs v

end Geometry

section TProd

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `t_e² = 1`. -/
theorem tElt_mul_self [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) : tElt cs c e * tElt cs c e = 1 :=
  F19.TProd.tElt_mul_self cs c hc e

end TProd

section FZ

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- COLOUR-SWAP on the colour classes: the class `e` of `fun i => !c i` is the class `!e` of `c`. -/
theorem filter_not_eq [Fintype B] (c : B → Bool) (e : Bool) :
    Finset.univ.filter (fun i => (!c i) = e) = Finset.univ.filter (fun i => c i = !e) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases c i <;> cases e <;> simp

end FZ

end Glue

end F28
