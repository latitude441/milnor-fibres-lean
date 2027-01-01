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
public import Library.ParkingComplex.Tool77.Main

@[expose] public section

/-!
# The formula for windows

HAND PROOF. This file joins two theorems of an earlier file in the form that later files take as a hypothesis. For a cluster `C`, each vector is a
combination of the roots of `C`, where the roots above the window are replaced by their lifts `-c⁻¹ a`. And if a root `b` has the coefficients `g_a`
in this sense, and its label has the coefficients `Y_a` in the vectors `x_a`, then `sin(π(p + 1 - k_a)/(h+2)) Y_a = sin(π e_a/(h+2)) g_a`, with the
level `k_a` of `a` and the elapsed number `e_a` of levels. The proof here is only the reference.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt77

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx77 : F79.HX77 := by
  unfold F79.HX77
  exact ⟨@HXT77.window_coeffs_exist, @HXT77.window_form⟩

end F80.Opt77
