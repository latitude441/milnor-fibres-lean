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
public import Library.ParkingComplex.Tool94.Main

@[expose] public section

/-!
# The statement on the products of labels from its parts

HAND PROOF. This file gives one theorem of an earlier file in the form that later files take as a hypothesis. It says that the equality `B(y_C(e),
y_C(f)) = B(x_e, x_f)` holds for all compatible roots `e`, `f` and all clusters `C`, if the special cases (small differences of the levels, `e` or `c
f` in `C`, difference `4`), the invariance under the rotation and the middle range of differences are known. The proof here is only the reference.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt94

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx94 : F78.HX94 := by
  unfold F78.HX94
  exact @HXT94.gramLabel_of_middle

end F80.Opt94
