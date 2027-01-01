/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.DunklAll

@[expose] public section

/-!
# The coefficients of the Euler operator

HAND PROOF. The coefficient of Σ x_l ∂_l q at the monomial m is |m| times the coefficient of q at m. For one monomial x^u, the operator x_l ∂_l multiplies x^u by u_l, so the sum over l multiplies it by |u|. Both sides are additive in q, so the claim holds for each polynomial q.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FLATMAP

namespace X2

variable {n : ℕ}

theorem coeff_eux {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) : (eux q).coeff m = ((∑ k, m k : ℕ) : ℂ) * q.coeff m := by
  classical
  refine MvPolynomial.induction_on' (P := fun q => (eux q).coeff m = ((∑ k, m k : ℕ) : ℂ) * q.coeff m) q
    (fun u a => ?_) (fun p q hp hq => ?_)
  · have h1 : eux (monomial u a) = C ((∑ k, u k : ℕ) : ℂ) * monomial u a := by
      rw [eux_apply]
      have h : ∀ l, X l * pderiv l (monomial u a) = C ((u l : ℕ) : ℂ) * monomial u a := fun l => by
        rw [X_mul_pderiv_monomial, nsmul_eq_mul, map_natCast]
      rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.sum_mul, ← map_sum, Nat.cast_sum]
    rw [h1, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  · have e : ∀ r r' : MvPolynomial (Fin n) ℂ, (r + r').coeff m = r.coeff m + r'.coeff m := fun r r' => by simp
    rw [map_add, e, e, hp, hq, mul_add]

end X2

end FLATMAP

end
