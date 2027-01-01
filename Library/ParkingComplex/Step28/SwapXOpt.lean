/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step28.GlueOpt

@[expose] public section

/-!
# The vectors `x_a` for the inverse Coxeter element: the proof

HAND PROOF. After the exchange of the colour names the class product of colour `e` is the old class
product of the other colour (`swap_prod`). As both products are involutions, the new Coxeter element
`c' = c_w c_b` satisfies `c' c = 1` (`swap_cox_mul_cox`). For `y = -c x_a` this gives `y - c' y =
x_a - c x_a = a` (`neg_cox_xv_sub_eq`). The equation has only one solution, so `y` is the new `x_a`
(`swap_xv`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F28

namespace SwapXOpt

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem swap_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.swap.prod b = χ.prod (!b) := by
  rw [GlueOpt.prod_eq_tElt, GlueOpt.prod_eq_tElt, GlueOpt.swap_colour]
  unfold tElt
  rw [Glue.filter_not_eq]

/-- The Coxeter element `c' = c_w c_b` of the other colouring is the inverse of `c = c_b c_w`: `c' c = 1`
(each class product is an involution, `GlueOpt.prod_mul_self`). -/
theorem swap_cox_mul_cox [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.swap.prod true * χ.swap.prod false * (χ.prod true * χ.prod false) = 1 := by
  rw [swap_prod, swap_prod, Bool.not_true, Bool.not_false, mul_assoc,
    ← mul_assoc (χ.prod true) (χ.prod true), GlueOpt.prod_mul_self, one_mul, GlueOpt.prod_mul_self]

/-- `y = -σ(c) x_a` solves the defining equation of the other colouring, `y - σ(c') y = a`: since `σ(c') σ(c) = 1`,
`y - σ(c') y = x_a - σ(c) x_a`, which is `a` (`GlueOpt.one_sub_cox_bijective`, its second half). -/
theorem neg_cox_xv_sub_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) -
        CoxeterSystem.geometricRepresentation cs (χ.swap.prod true * χ.swap.prod false)
          (-CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)) = a := by
  refine Eq.trans ?_ ((GlueOpt.one_sub_cox_bijective cs χ).2 a)
  rw [map_neg, ← Glue.geometricRepresentation_mul_apply, swap_cox_mul_cox,
    Glue.geometricRepresentation_one_apply]
  abel

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem swap_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ.swap a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  exact (GlueOpt.eq_xv_of_sub_eq cs χ.swap (neg_cox_xv_sub_eq cs χ a)).symm

end Exports

end SwapXOpt

end F28
