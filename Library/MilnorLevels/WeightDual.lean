/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorLevels.WeightForm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The Gram matrix and the fundamental weights

HAND PROOF. Write `u` and `v` in the basis of the simple roots; bilinearity gives `B(u, v) = ∑ u_i G_ij v_j` with the Gram matrix `G`. The fundamental weights have `B(α_j, ω_i) = δ_ij`. So `∑_k G_jk (ω_i)_k = δ_ij`, and `B(ω_i, ω_j)` is the coefficient of `ω_i`
at `α_j` (write `ω_i` in the simple roots and use the pairing with `ω_j`).

FIDELITY. This is a support file; it states no printed result.
-/

namespace F24

namespace Dual

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {B : Type}

private theorem sum_coeff_smul_simpleRoot [Fintype B] (v : B →₀ ℝ) :
    ∑ j, v j • simpleRoot j = v := by
  conv_rhs => rw [← Finsupp.univ_sum_single v]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finsupp.smul_single_one j (v j)

private theorem form_simpleRoot_apply [Fintype B] (M : CoxeterMatrix B) (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot i) v = ∑ j, gram M i j * v j := by
  conv_lhs => rw [← sum_coeff_smul_simpleRoot v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm (v j)]
  rfl

private theorem form_apply [Fintype B] (M : CoxeterMatrix B) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = ∑ i, ∑ j, u i * gram M i j * v j := by
  conv_lhs => rw [← sum_coeff_smul_simpleRoot u]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, form_simpleRoot_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

private theorem gram_mul_fw [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) :
    ∑ k, gram M j k * ω i k = if j = i then 1 else 0 := by
  rw [← form_simpleRoot_apply]
  exact hω i j

private theorem form_fw [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) :
    CoxeterMatrix.geometricForm M (ω i) (ω j) = ω i j := by
  have hω' : ∀ i k, CoxeterMatrix.geometricForm M (simpleRoot k) (ω i) = if k = i then 1 else 0 :=
    hω
  conv_lhs => rw [← sum_coeff_smul_simpleRoot (ω i)]
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hω', smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_simpleRoot_apply [Fintype B] (M : CoxeterMatrix B) (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot i) v = ∑ j, gram M i j * v j := by
  exact form_simpleRoot_apply M i v

theorem geometricForm_apply [Fintype B] (M : CoxeterMatrix B) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = ∑ i, ∑ j, u i * gram M i j * v j := by
  exact form_apply M u v

theorem gram_mul_fundamentalWeight [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) :
    ∑ k, gram M j k * ω i k = if j = i then 1 else 0 := by
  exact gram_mul_fw M hω i j

theorem geometricForm_fundamentalWeights [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i j : B) :
    CoxeterMatrix.geometricForm M (ω i) (ω j) = ω i j := by
  exact form_fw M hω i j

end Exports

end Dual

end F24
