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
public import Library.ParkingComplex.Tool93.Main

@[expose] public section

/-!
# A statement on roots whose levels differ by four

HAND PROOF. This file gives one theorem of an earlier file in the form that later files take as a hypothesis. Let `e`, `f` be compatible roots of the
levels `q + 4` and `q`, and let `a` be a root of a cluster `C` of the level `q + 3` such that `B(x_a, f)` and `B(x_a, e)` are both not `0`. Then `e`
is in `C` or `c f` is in `C`. The proof here is only the reference.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt93

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx93 : F78.HX93 := by
  unfold F78.HX93
  exact @HXT93.leaf_link

end F80.Opt93
