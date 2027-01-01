/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step82.Proj
public import Library.ParkingComplex.Step82.Gram

@[expose] public section

/-!
# The change of sign at a flip, from its parts

HAND PROOF. The theorem says that the determinants of two clusters that differ in one element have opposite signs. It applies a theorem that is a
hypothesis here to its inputs: the relation between compatibility and `B(b, x_a) = 0`, the facts on levels and labels (`projAll_holds`), the facts on
frames and windows, the gap between the levels of the two exchanged roots, the sign of the dual root, and the theorem on the sign for one flip.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F82.Glue

open F1 F16 F82

open scoped Polynomial

theorem flipSignAll_rel (hT198 : HX198) (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT197 : HX197) :
    F79.FlipSignAll :=
  hT197.1 hT198 F82.Proj.projAll_holds hFRWF hT192.1 hT192.2.1 hT193.2.1

end F82.Glue
