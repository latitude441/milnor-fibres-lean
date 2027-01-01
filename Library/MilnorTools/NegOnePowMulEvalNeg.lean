/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts
public import Library.MilnorTools.PCEqInterHOfIsComp
public import Library.MilnorTools.MonicDegreeOfUniqueTop

@[expose] public section

/-!
# The characteristic polynomial of a flat is monic of degree `dim X`

HAND PROOF. Let `χ_X(t) = ∑ μ(X, Y) t^(dim Y)`, where the sum is over the finitely many flats `Y ⊆ X`. Each `Y ⊆ X` has `dim Y ≤ dim X`, so the degree is at most `dim X`. If `Y ≠ X`, then `Y` is a proper subspace and `dim Y < dim X`; so only `Y = X` gives the coefficient of `t^(dim X)`, and this coefficient is `μ(X, X) = 1`.
So the polynomial is monic, and its degree is `dim X`. `chiPoly_eval_int` compares the value at an integer with the integral sum, term by term.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXP2T1PFAux

open P2PF

variable {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M W)

variable (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)

variable (X : Submodule ℝ (B →₀ ℝ))

theorem flatsBelow_finite : {Y | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite :=
  (HXP2L1FAux.finite_flats cs).subset fun _ hY => hY.1

theorem chiPoly_eq_sum :
    chiPoly cs μ X = ∑ Y ∈ (flatsBelow_finite cs X).toFinset,
      Polynomial.C (μ X Y : ℂ) * Polynomial.X ^ Module.finrank ℝ Y := by
  apply finsum_cond_eq_sum_of_cond_iff
  intro Y _
  exact (flatsBelow_finite cs X).mem_toFinset.symm

theorem chiPoly_eval_int (t : ℤ) :
    (chiPoly cs μ X).eval (t : ℂ) = (P2T1.chiX cs μ X t : ℂ) := by
  have h : P2T1.chiX cs μ X t = ∑ Y ∈ (flatsBelow_finite cs X).toFinset,
      μ X Y * t ^ Module.finrank ℝ Y := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro Y _
    exact (flatsBelow_finite cs X).mem_toFinset.symm
  rw [chiPoly_eq_sum, h]
  simp [Polynomial.eval_finsetSum]

variable [Fintype B]

theorem chiPoly_natDegree_le :
    (chiPoly cs μ X).natDegree ≤ Module.finrank ℝ X := by
  rw [chiPoly_eq_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro Y hY
  have hle : Y ≤ X := ((flatsBelow_finite cs X).mem_toFinset.mp hY).2
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Submodule.finrank_mono hle)

variable (hμ : P2T1.IsMobius cs μ) (hX : P2T1.IsFlat cs X)

include hμ hX in
theorem chiPoly_coeff_finrank :
    (chiPoly cs μ X).coeff (Module.finrank ℝ X) = 1 := by
  classical
  have hxmem := (flatsBelow_finite cs X).mem_toFinset.mpr ⟨hX, le_rfl⟩
  rw [chiPoly_eq_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem X hxmem]
  · simp [hμ.1 X hX]
  · intro Y hY hne
    have hle : Y ≤ X := ((flatsBelow_finite cs X).mem_toFinset.mp hY).2
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    simp [hlt.ne']

include hμ hX in
theorem chiPoly_monic : (chiPoly cs μ X).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ (chiPoly_natDegree_le cs μ X)
    (chiPoly_coeff_finrank cs μ X hμ hX)

include hμ hX in
theorem chiPoly_natDegree : (chiPoly cs μ X).natDegree = Module.finrank ℝ X :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (chiPoly_natDegree_le cs μ X)
    (by rw [chiPoly_coeff_finrank cs μ X hμ hX]; exact one_ne_zero)

end HXP2T1PFAux
