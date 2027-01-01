/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step2.Defs
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

/-!
# Different simple reflections are different elements

HAND PROOF. The map `i ↦ s_i` from the index set of a Coxeter system to the group is injective. If `s_i = s_j` with
`i ≠ j`, then `(s_i s_j)^1 = 1`. The order of `s_i s_j` is `m_ij`, so `m_ij` divides `1`, which is
not possible for `i ≠ j`. The proof is in the library file on the geometric representation.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F2.CoxGeom

open F2

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple := by
  exact F2.CoxGeom.CoxeterSystem.simple_injective cs

end F2.CoxGeom
