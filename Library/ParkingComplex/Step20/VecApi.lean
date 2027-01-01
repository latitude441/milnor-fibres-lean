/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step20.TauApi
public import Library.ParkingComplex.Step20.PathApi

@[expose] public section

/-!
# The vectors `x_a` and the two colour classes

HAND PROOF. Let `c = c_b c_w`, and let `x_a` be the only vector with `x_a - c x_a = a`. As `c_b` and
`c_w` are involutions, `c⁻¹ = c_w c_b`. Put `y = -c_w x_a`; then `y - c y = c_b a`, so `x_(c_b a) =
-c_w x_a` (`xv_cb`). In the same way `x_(c_w a) = -c⁻¹ c_w x_a` (`xv_cw`).

Let `ω_i` be the fundamental weights, `B(α_j, ω_i) = 1` for `i = j` and `0` for `i ≠ j`. The sum
formula for a class product gives `c_e ω_i = ω_i - 2 α_i` for `i` of colour `e` and `c_e ω_i = ω_i`
for `i` of the other colour. So for `i` white `x_(-α_i) = (1/2) c_w ω_i`, and for `k` black
`x_(-α_k) = -(1/2) ω_k`: put these vectors into the equation that defines `x_a`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F20

namespace VecApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(c_e)` is an involution. -/
theorem prod_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, Glue.prod_mul_self, Glue.geometricRepresentation_one_apply]

/-- `c⁻¹ = c_w c_b`. -/
theorem cox_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (χ.prod true * χ.prod false)⁻¹ = χ.prod false * χ.prod true := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ false),
    inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ true)]

/-- (V2) the class formula on a fundamental weight of the colour `e`: `σ(c_e) ω_i = ω_i - 2 α_i`. -/
theorem prod_omega_same [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
  rw [Glue.prod_apply, Finset.sum_eq_single i]
  · rw [hω i i, ite_eq_left rfl, mul_one]
  · intro j _ hji
    rw [hω i j, ite_eq_right hji, mul_zero, zero_smul]
  · intro hi'
    exact (hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim

/-- (V2) the class formula on a fundamental weight of the other colour: `σ(c_e) ω_i = ω_i`. -/
theorem prod_omega_other [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i := by
  rw [Glue.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact hi (Finset.mem_filter.mp hj).2
  rw [hω i j, ite_eq_right hji, mul_zero, zero_smul]

/-- CF 2.1 (i): `x c_b = -c_w x`. -/
theorem xv_cb' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) := by
  rw [Glue.xv_eq_iff]
  conv_rhs => rw [← Glue.xv_sub cs χ v]
  simp only [map_neg, map_sub, Glue.geometricRepresentation_mul_apply, prod_prod_apply]
  abel

/-- CF 2.1 (i): `x c_w = -c⁻¹ c_w x`. -/
theorem xv_cw' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹ * χ.prod false)
        (xv χ v) := by
  rw [Glue.xv_eq_iff, cox_inv]
  conv_rhs => rw [← Glue.xv_sub cs χ v]
  simp only [map_neg, map_sub, Glue.geometricRepresentation_mul_apply, prod_prod_apply]
  abel

/-- BASE-VEC, white node: `x_{-α_i} = (1/2) c_w ω_i`. -/
theorem xv_negSimple_white' [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B)
    (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := by
  rw [Glue.xv_eq_iff, map_smul, Glue.geometricRepresentation_mul_apply, prod_prod_apply,
    prod_omega_same cs χ ω hω i false hi, prod_omega_other cs χ ω hω i true (by rw [hi]; decide)]
  module

/-- BASE-VEC, black node: `x_{-α_k} = -(1/2) ω_k`. -/
theorem xv_negSimple_black' [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (hk : χ.colour k = true) :
    xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) := by
  rw [Glue.xv_eq_iff, map_neg, map_smul, Glue.geometricRepresentation_mul_apply,
    prod_omega_other cs χ ω hω k false (by rw [hk]; decide), prod_omega_same cs χ ω hω k true hk]
  module

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) := by
  exact xv_cb' cs χ v

theorem xv_cw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹ * χ.prod false) (xv χ v) := by
  exact xv_cw' cs χ v

theorem xv_negSimple_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B)
    (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := by
  exact xv_negSimple_white' cs χ ω hω i hi

theorem xv_negSimple_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (hk : χ.colour k = true) :
    xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) := by
  exact xv_negSimple_black' cs χ ω hω k hk

end Exports

end VecApi

end F20
