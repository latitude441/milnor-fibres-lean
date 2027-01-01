/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.RootSystem.FormABridge

@[expose] public section

/-!
# A vector with form zero against all simple roots is zero

HAND PROOF. Let `B(α_i, x) = 0` for each simple root. The simple roots are a basis, so `B(x, x) = 0`. For a finite Coxeter group the form `B` is positive definite, so `x = 0`.

FIDELITY. This is a support file; it states no printed result.
-/

namespace F9.EO

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem eq_zero_of_form_eq_zero [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) : x = 0 :=
  F8.CH.eq_zero_of_form_simpleRoot_eq_zero (fun u hu => Glue.geometricForm_pos cs u hu) hx

end F9.EO
