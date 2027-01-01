/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ImageCones
public import Library.ParkingComplex.Step78.StarGlue
public import Library.ParkingComplex.Step80.Opt96

@[expose] public section

/-!
# A vector is the sum of the weights with its pairings as coefficients

HAND PROOF. Let `ω_i` be the fundamental weights, `B(α_j, ω_i) = 1` for `i = j` and `0` for `i ≠ j`.
So `B(α_j, ∑ c_i ω_i) = c_j` (`pairing`). For a vector `x` let `y = x - ∑ B(α_i, x) ω_i`. Then
`B(α_j, y) = 0` for all `j`, so `B(v, y) = 0` for all `v` by linearity. In particular `B(y, y) = 0`,
and as `B` is positive definite for a finite group, `y = 0` (`expand`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANREAL

open F1 F16 F74 F76 FANZETA

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem pairing {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (c : B → ℝ) (j : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, c i • ω i) = c j := by
  have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  rw [map_sum]
  simp only [map_smul, hω', smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

include cs in
/-- a vector is the sum of the weights with its pairings as coefficients -/
theorem expand {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (x : B →₀ ℝ) : x = ∑ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x • ω i := by
  rw [← sub_eq_zero]
  set y := x - ∑ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x • ω i with hy
  have h1 : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) y = 0 := fun j => by rw [hy, map_sub, pairing hω, sub_self]
  have h2 : ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M v y = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
    | single j r =>
      have : (Finsupp.single j r : B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
      rw [this, map_smul, LinearMap.smul_apply, h1, smul_zero]
  by_contra hne
  exact (F16.Glue.geometricForm_pos cs y hne).ne' (h2 y)

end

end FANREAL
