/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step84.Glue
public import Library.ParkingComplex.Step81.Main
public import Library.ParkingComplex.Step81.MainOpt

@[expose] public section

/-!
# The products of labels in the middle range

HAND PROOF. The theorem says that for each irreducible system the equality `B(y_C(e), y_C(f)) = B(x_e, x_f)` holds for compatible roots `e`, `f` in
the middle range of differences of the levels. It is the theorem `g2MiddleAll_rel` of an earlier file. That theorem has a list of hypotheses on words
and on the Bruhat order, and here each of them is supplied by its proof.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F84.Opt

open F1 F16

theorem g2MiddleAll : F78.G2MiddleAll :=
  F81.g2MiddleAll_rel F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx88 F81.hx89 F81.hx103 F81.hx104 F81.hx105 F81.hx106
    F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122 F81.hx123 F81.hx124

end F84.Opt
