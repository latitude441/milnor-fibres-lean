/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Prim
public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# Two values in the group of type A_2

HAND PROOF. A short computation for the Coxeter matrix of type `A_2`: for the two nodes the label is `3`, so `B(α_0, α_1) = -cos(π/3) = -1/2`, and
`s_0 α_1 = α_1 - 2 B(α_0, α_1) α_0 = α_0 + α_1`. The two statements are checked coordinate by coordinate.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.Wit

open F1 F16

/-- `B(α_i, α_j) = -1/2` for `i ≠ j` on `A₂`. -/
theorem formA2_ne {i j : Fin 2} (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 2) (simpleRoot i) (simpleRoot j) = -(1 / 2) := by
  have hM : (CoxeterMatrix.A 2) i j = 3 := by
    fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.A]
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
  norm_num [Real.cos_pi_div_three]

/-- `σ(s₀) α₁ = α₀ + α₁` on `A₂`. -/
theorem sA2_0_alpha1 :
    F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) (simpleRoot 1) = simpleRoot 0 + simpleRoot 1 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, formA2_ne (i := 0) (j := 1) (by decide)]
  ext k
  fin_cases k <;> simp [simpleRoot]

end F72.Wit
