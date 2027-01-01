/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Defs
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step1.Sphere

@[expose] public section

/-!
# The homology of a homology sphere itself

HAND PROOF. The definition of a homology `e`-sphere gives the homology of the link of each face. The
link of the empty face is the complex itself, and the empty face has no vertex. So the complex has
`H~_e = ℤ` and `H~_i = 0` for `i ≠ e`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F10.SubHS

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- Internal: a homology sphere read at its empty face (the reduced homology of the complex itself). -/
theorem at_empty {L : Finset (Finset V)} {e : ℤ} (h : IsHomologySphere L e) (i : ℤ) :
    (i = e → Nonempty (homology L i ≃ₗ[ℤ] ℤ)) ∧ (i ≠ e → Subsingleton (homology L i)) := by
  have := h.2 ∅ h.1.1 i
  rw [F1.Sphere.link_empty] at this
  simpa using this

end F10.SubHS
