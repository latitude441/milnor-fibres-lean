/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Library.ThirdParty.Analysis.Complex.Circle

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Circle/AddCircle.lean). -/

public section

namespace AddCircle

/-- The inverse homeomorphism `AddCircle.homeomorphCircle.symm` carries `1 : Circle` to `0`. -/
@[simp]
theorem homeomorphCircle_symm_one {T : ℝ} (hT : T ≠ 0) :
    (AddCircle.homeomorphCircle hT).symm 1 = 0 := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

/-- The inverse homeomorphism `AddCircle.homeomorphCircle.symm` carries `exp (2πix / T)` to the
class of `x`. -/
@[simp]
theorem homeomorphCircle_symm_exp {T : ℝ} (hT : T ≠ 0) (x : ℝ) :
    (AddCircle.homeomorphCircle hT).symm (Circle.exp (2 * Real.pi / T * x)) = x := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

/-- The real part of `AddCircle.toCircle` at the class of `t` is `cos (2πt / T)`. -/
@[simp]
theorem re_toCircle_coe (T t : ℝ) :
    (toCircle (t : AddCircle T) : ℂ).re = Real.cos (2 * Real.pi / T * t) := by
  rw [toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `AddCircle.toCircle` at the class of `t` is `sin (2πt / T)`. -/
@[simp]
theorem im_toCircle_coe (T t : ℝ) :
    (toCircle (t : AddCircle T) : ℂ).im = Real.sin (2 * Real.pi / T * t) := by
  rw [toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The half period `T / 2` of `AddCircle T` is sent to `-1` by `AddCircle.toCircle`. -/
@[simp]
theorem toCircle_half_period {T : ℝ} (hT : T ≠ 0) : toCircle ((T / 2 : ℝ) : AddCircle T) = -1 := by
  have hangle : 2 * Real.pi / T * (T / 2) = Real.pi := by field_simp
  ext1
  rw [toCircle_apply_mk, Circle.coe_exp, Circle.coe_neg, Circle.coe_one, hangle]
  exact Complex.exp_pi_mul_I

end AddCircle

namespace TauCeti

/-- The torus `S¹ × S¹` is homeomorphic to the standard torus `UnitAddTorus (Fin 2) = ℝ² / ℤ²`,
each circle factor being identified with `ℝ / ℤ` by `AddCircle.homeomorphCircle`. -/
noncomputable def circleProdHomeomorphUnitAddTorus : Circle × Circle ≃ₜ UnitAddTorus (Fin 2) :=
  ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (AddCircle.homeomorphCircle one_ne_zero).symm).trans Homeomorph.finTwoArrow.symm

/-- The identification of `S¹ × S¹` with `ℝ² / ℤ²` reads each circle factor through
`AddCircle.homeomorphCircle.symm`. -/
@[simp]
theorem circleProdHomeomorphUnitAddTorus_apply (z : Circle × Circle) :
    circleProdHomeomorphUnitAddTorus z =
      ![(AddCircle.homeomorphCircle one_ne_zero).symm z.1,
        (AddCircle.homeomorphCircle one_ne_zero).symm z.2] := by
  ext i
  fin_cases i <;> simp [circleProdHomeomorphUnitAddTorus]

/-- The inverse identification of `ℝ² / ℤ²` with `S¹ × S¹` sends the coordinates of a point to the
circle by `AddCircle.toCircle`. -/
@[simp]
theorem circleProdHomeomorphUnitAddTorus_symm_apply (x : UnitAddTorus (Fin 2)) :
    circleProdHomeomorphUnitAddTorus.symm x =
      (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)) := by
  simp [circleProdHomeomorphUnitAddTorus, AddCircle.homeomorphCircle_apply]

/-- The standard torus `UnitAddTorus ι = (ℝ / ℤ)^ι` is isomorphic as a topological group to the
product `ι → Circle` of unit circles, each coordinate being identified with `Circle` by
`AddCircle.homeomorphCircle`. The group `ι → Circle` is multiplicative, so it appears as
`Additive (ι → Circle)`. -/
noncomputable def unitAddTorusEquivPiCircle {ι : Type*} : UnitAddTorus ι ≃ₜ+ Additive (ι → Circle)
    where
  toEquiv := (Homeomorph.piCongrRight fun _ : ι ↦
    AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toEquiv.trans Additive.ofMul
  map_add' x y := by
    ext i
    simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  continuous_toFun := continuous_ofMul.comp (Homeomorph.piCongrRight fun _ : ι ↦
    AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).continuous
  continuous_invFun := (Homeomorph.piCongrRight fun _ : ι ↦
    AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp continuous_toMul

/-- The torus isomorphism `TauCeti.unitAddTorusEquivPiCircle` sends each coordinate to the circle
by `AddCircle.toCircle`. -/
@[simp]
theorem toMul_unitAddTorusEquivPiCircle_apply {ι : Type*} (x : UnitAddTorus ι) (i : ι) :
    (unitAddTorusEquivPiCircle x).toMul i = AddCircle.toCircle (x i) := by
  simp [unitAddTorusEquivPiCircle, AddCircle.homeomorphCircle_apply]

/-- The inverse of the torus isomorphism `TauCeti.unitAddTorusEquivPiCircle` reads each coordinate
through `AddCircle.homeomorphCircle.symm`. -/
@[simp]
theorem unitAddTorusEquivPiCircle_symm_apply {ι : Type*} (z : ι → Circle) (i : ι) :
    unitAddTorusEquivPiCircle.symm (Additive.ofMul z) i =
      (AddCircle.homeomorphCircle one_ne_zero).symm (z i) := by
  rw [Homeomorph.eq_symm_apply, AddCircle.homeomorphCircle_apply,
    ← toMul_unitAddTorusEquivPiCircle_apply, ContinuousAddEquiv.apply_symm_apply, toMul_ofMul]

end TauCeti
