/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Basic
public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step74.Basic
public import Library.ParkingComplex.Step75.Basic
public import Library.ParkingComplex.Tool95.Main

@[expose] public section

/-!
# The flag lemma for the Coxeter complex

HAND PROOF. This file gives one theorem of an earlier file in the form that later files take as a hypothesis. Let `S` be a finite set of vectors such
that each two of them are positive multiples of `g ω_i` and `g ω_j` for one group element `g`, where the `ω_i` are the fundamental weights. Then one
`g` serves for all vectors of `S`. The proof here is only the reference.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt95

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx95 : F78.HX95 := by
  unfold F78.HX95
  exact HXT95.coxFlag

end F80.Opt95
