/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.BasicSetAll
public import Library.Universal.Imp

@[expose] public section

/-!
# One point with algebraic coordinates is a basic set

HAND PROOF. A basic set is the set of the solutions of finitely many polynomial equations and strict inequalities with rational coefficients. Each algebraic real number `a` has a rational polynomial `f` and rational numbers `lo < a < hi` such that
`a` is the only root of `f` in the interval (`PT4.G.isolate`). So the set `{y | y_n = x_n}` is basic: `f(y_n) = 0`, `lo < y_n`, `y_n < hi`. The point `x` is the intersection of these sets over the finitely many coordinates, and a finite
intersection of basic sets is basic (`PT4.Rfl.bas_all`).

FIDELITY. This is a support file; it states no printed result.
-/

set_option linter.deprecated false

set_option linter.unusedVariables false

open Module Polynomial Matrix

namespace PT4.Rgq

/-- one point with algebraic coordinates is a basic set -/
theorem alg_point {ν : Type} [Finite ν] (x : ν → ℝ) (hx : ∀ n, IsAlgebraic ℚ (x n)) : PT4.G.Basic ({x} : Set (ν → ℝ)) := by
  classical
  have h : ∀ n, PT4.G.Basic {y : ν → ℝ | y n = x n} := fun n => by
    obtain ⟨m, lo, hi, h1, h2, h3, h4⟩ := PT4.G.isolate (hx n)
    have e : ∀ (y : ν → ℝ) (f : Polynomial ℚ), MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X n : MvPolynomial ν ℚ) f) = Polynomial.aeval (y n) f := fun y f => by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    refine ⟨{Polynomial.aeval (MvPolynomial.X n) m}, {MvPolynomial.X n - MvPolynomial.C lo, MvPolynomial.C hi - MvPolynomial.X n}, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, Finset.mem_insert, forall_eq_or_imp, forall_eq, e, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_pos]
    constructor
    · intro q; rw [q]; exact ⟨h3, h1, h2⟩
    · rintro ⟨q1, q2, q3⟩; exact h4 _ q2 q3 q1
  have := PT4.Rfl.bas_all h
  convert this using 1
  ext y
  exact ⟨fun q n => congrFun q n, fun q => funext q⟩

end PT4.Rgq
