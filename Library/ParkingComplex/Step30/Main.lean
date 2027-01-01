/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step30.Basic
public import Library.ParkingComplex.Step30.Glue
public import Library.ParkingComplex.Step30.VocApi

@[expose] public section

/-!
# The vectors `x_v` and the two colour classes

HAND PROOF. For each vector `v`: `x_(c_b v) = -c_w x_v` and `x_(c_w v) = -c_w c_b c_w x_v`. Both
follow from the equation `x_v - c x_v = v`, which has only one solution; see the file `VocApi` of
this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F30

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem x_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) ∧
      xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ v) := by
  exact VocApi.x_comm cs χ v

end CORE

end F30
