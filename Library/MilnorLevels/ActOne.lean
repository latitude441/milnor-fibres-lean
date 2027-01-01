/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step74.Def

@[expose] public section

/-!
# The identity acts trivially on the vertices

HAND PROOF. A vertex is a pair of a colour and a vector, and `w` acts on the vector by the geometric representation. The representation sends `1` to the identity map, so `1` fixes each vertex.

FIDELITY. This is a support file; it states no printed result.
-/

namespace F74.Def

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem act_one (cs : CoxeterSystem M W) (v : CPFVtx B) : act cs 1 v = v := by
  cases v
  simp only [act, map_one, Module.End.one_apply]

end Def

end F74.Def
