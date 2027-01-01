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
public import Library.ParkingComplex.Tool91.Main

@[expose] public section

/-!
# Four cases of the statement on the products of labels

HAND PROOF. This file joins four theorems of an earlier file in the form that later files take as a hypothesis. Let `y_C(b)` be the label of a root
`b` over a cluster `C`. For compatible roots `e`, `f` the equality `B(y_C(e), y_C(f)) = B(x_e, x_f)` holds if the levels differ by at most `3`; if `e`
is in `C`; if `c f` is in `C`; and if the levels differ by `4`, neither `e` nor `c f` is in `C`, and for each `a ∈ C` of the third level above that of
`f` one of the products `B(x_a, f)`, `B(x_a, e)` is `0`. The proof here is only the reference.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt91

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx91 : F78.HX91 := by
  unfold F78.HX91
  exact ⟨@HXT91.gram_of_gap_le_three, @HXT91.gram_of_mem_left, @HXT91.gram_of_mem_right, @HXT91.gram_gap_four_core⟩

end F80.Opt91
