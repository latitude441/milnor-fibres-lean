/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Basic
public import Library.ParkingComplex.Step82.Basic
public import Library.ParkingComplex.Step83.Basic
public import Library.ParkingComplex.Step84.Plugs
public import Library.ParkingComplex.Step84.Glue

@[expose] public section

/-!
# Compatibility by a product, and the change of sign at a flip: collected statements

HAND PROOF. This file collects two results; each proof is one reference. `ec_plug`: for almost positive roots `a`, `b` with the level of `b` lower
than that of `a`, they are compatible exactly when `B(b, x_a) = 0`. `flipSignAll_holds`: the determinants of two clusters that differ in one element
have opposite signs.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F84

open F1 F16

theorem ec_plug : F82.HX198 := by
  exact F84.Plugs.ec_plug

theorem flipSignAll_holds : F79.FlipSignAll := by
  exact F84.Glue.flipSignAll_holds

end F84
