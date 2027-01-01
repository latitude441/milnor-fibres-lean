/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step59.Basic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step41.Main

@[expose] public section

/-!
# The rules for the vector `x_v`

HAND PROOF. Let `x_v` be the solution of `x - c x = v`. The theorem `xv_algebra` says that `x_v` is linear in `v`, that `B(x_v, w) + B(x_w, v) = B(v,
w)`, and that `B(x_v, v) = B(v, v)/2`. The linear rules hold because the solution is unique. For the third rule put `x = x_v`, `y = x_w`; as `B(c x, c
y) = B(x, y)`, one gets `B(x, y - c y) + B(y, x - c x) = B(x - c x, y - c y)`, by expansion of both sides. The last rule is the case `w = v`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F64.Xv

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_algebra [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ v w : B →₀ ℝ, F16.xv χ (v + w) = F16.xv χ v + F16.xv χ w) ∧
      (∀ (s : ℝ) (v : B →₀ ℝ), F16.xv χ (s • v) = s • F16.xv χ v) ∧
      (∀ v w : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) w +
          F16.CoxeterMatrix.geometricForm M (F16.xv χ w) v = F16.CoxeterMatrix.geometricForm M v w) ∧
      ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) v = F16.CoxeterMatrix.geometricForm M v v / 2 := by
  have hc := (F16.one_sub_cox_bijective cs χ).2
  have key : ∀ x y : B →₀ ℝ,
      F16.CoxeterMatrix.geometricForm M x
          (y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y) +
        F16.CoxeterMatrix.geometricForm M y
          (x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) =
      F16.CoxeterMatrix.geometricForm M
        (x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x)
        (y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y) := by
    intro x y
    simp only [map_sub, LinearMap.sub_apply, F16.Glue.geometricForm_geometricRepresentation]
    rw [F16.Glue.geometricForm_comm y x,
      F16.Glue.geometricForm_comm y (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x)]
    ring
  have hE1 : ∀ v w : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) w +
      F16.CoxeterMatrix.geometricForm M (F16.xv χ w) v = F16.CoxeterMatrix.geometricForm M v w := by
    intro v w
    have h := key (F16.xv χ v) (F16.xv χ w)
    rw [hc v, hc w] at h
    exact h
  refine ⟨F44.Orth.xv_add cs χ, F44.Orth.xv_smul cs χ, hE1, fun v => ?_⟩
  have h := hE1 v v
  linarith

end Exports

end F64.Xv
