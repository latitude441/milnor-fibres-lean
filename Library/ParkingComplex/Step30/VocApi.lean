/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step30.Glue

@[expose] public section

/-!
# The vectors `x_v` and the two colour classes: the proof

HAND PROOF. The first formula, `x_(c_b v) = -c_w x_v`, and the formula `x_(c_w v) = -c⁻¹ c_w x_v`
are from an earlier file. As `c_b` and `c_w` are involutions, `c⁻¹ = c_w c_b`, so the second right
side is `-c_w c_b c_w x_v`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F30

namespace VocApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem x_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) ∧
      xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ v) := by
  have hb : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_right (prod_mul_self cs χ true)
  have hw : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_right (prod_mul_self cs χ false)
  have hE : (χ.prod true * χ.prod false)⁻¹ * χ.prod false = χ.prod false * χ.prod true * χ.prod false := by
    rw [mul_inv_rev, hb, hw]
  refine ⟨xv_cb cs χ v, ?_⟩
  rw [xv_cw cs χ v, hE]

end Exports

end VocApi

end F30
