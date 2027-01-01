/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.AreaSteps

@[expose] public section

/-!
# Section 8.2: the coefficients `b_k` and `a_k` as polynomials

PRINTED TEXT (Section 8.2, after (8.2) and (8.3)): "The $b_k$ are symmetric polynomials in the $x_k^2$, and $b_k=0$ unless $k\equiv N$ modulo $2$." "For $k\le-1$ all exponents are at least $1$ and odd. So $a_k$ is then a polynomial that is divisible by $\prod x_l$ and invariant under $W(D_n)$."

HAND PROOF. The coefficients of the expansion of `g_x` at infinity are polynomials in `x`, homogeneous of a fixed degree, and do not change if the `x_l` are permuted or get signs, because `φ_x` contains only the `x_l²` symmetrically (`uc_sact`). A polynomial with this invariance is a symmetric polynomial in the squares (`symm_sq`). Above the top degree `b_k = 0`. For `a_k` with `k ≤ -1`: if `k < -m` or `k` is even, `a_k = 0`. Else `k = -m + 2j` with `2j < m`, and in the printed formula (8.3) each exponent `m - 2 j_l ≥ m - 2j ≥ 1`, so each monomial has the factor `∏ x_l`. A change of signs with the product `1` and a permutation leave the coefficients of the expansion at `0` unchanged (`vc_sact`: the change is by the factor `(∏ s_l)^m`), and these transformations are the elements of `W(D_n)`.

NO CITED THEOREM.

FIDELITY. `aa m x k` and `bb m x k` are the numbers `a_k(x)` and `b_k(x)` of the modules on Section 8.2 (AreaSteps states their formulas (8.2) and (8.3)); `n` is any natural number and `m` is odd, as in the section. `coefficient_forms`: for each integer `k` there is one symmetric polynomial `T` with `b_k(x) = T(x_1², …, x_n²)` for all `x`; for each `k ≤ -1` there is one polynomial `P` with `a_k(x) = P(x)` for all `x`, `∏ x_l` divides `P` in the polynomial ring, and `P(s_1 x_{τ1}, …, s_n x_{τn}) = P(x)` for each permutation `τ` and all signs with `∏ s_l = 1`. The clause `b_k = 0` unless `k ≡ N` is in the theorem `MilnorFibres.AreaSteps.coefficients`. The printed text puts `a_k = 0` for `k ≤ -1` in the case `a(x) > 0`; the theorem speaks of the coefficients before this convention.

AI reader verdicts:
- `MilnorFibres.CoefficientForms.coefficient_forms`: WEAKER than the text of Section 8.2 on the coefficients. Missing: formula (8.3); a_k = 0 for even k; b_k = 0 unless k = N modulo 2; the link of the formal coefficients with the branches of g_x at infinity and at 0. The first three parts are in `MilnorFibres.AreaSteps.coefficients`. The last one is in `MilnorFibres.BranchSeries.branch_infty` and `MilnorFibres.BranchSeries.branch_zero`: the full series (8.2) converge to the two branches.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.CoefficientForms
open DNPOS hiding phi
open PLZ1 Complex MvPolynomial
variable {n : ℕ}

theorem b_symmetric (m : ℕ) (k : ℤ) : ∃ T : MvPolynomial (Fin n) ℂ, T.IsSymmetric ∧ ∀ x : Fin n → ℂ, bb m x k = eval (fun l => x l ^ 2) T := by
  by_cases hk : ((m * (n - 1) : ℕ) : ℤ) < k
  · exact ⟨0, MvPolynomial.IsSymmetric.zero, fun x => by rw [bb_high m x hk, map_zero]⟩
  · have hi : (k + (((m * (n - 1) : ℕ) : ℤ) - k).toNat : ℤ) = (m * (n - 1) : ℕ) := by omega
    obtain ⟨P, -, hP⟩ := isF_uc (n := n) m (((m * (n - 1) : ℕ) : ℤ) - k).toNat
    obtain ⟨T, hT, h2⟩ := symm_sq P fun τ s hs x => by
      rw [← hP, ← hP]; exact uc_sact m _ τ hs x
    exact ⟨T, hT, fun x => by rw [bb_uc m x k _ hi, hP, h2]⟩

theorem a_divisible {m : ℕ} (hm : Odd m) {k : ℤ} (hk : k ≤ -1) : ∃ Q : MvPolynomial (Fin n) ℂ, ∀ x : Fin n → ℂ, aa m x k = (∏ l, x l) * eval x Q := by
  classical
  by_cases h1 : k < -m
  · exact ⟨0, fun x => by rw [aa_low m x h1, map_zero, mul_zero]⟩
  by_cases h2 : Even k
  · exact ⟨0, fun x => by rw [AreaSteps.a_parity hm x k h2, map_zero, mul_zero]⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = -(m : ℤ) + 2 * j := by
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := Int.not_even_iff_odd.1 h2
    exact ⟨((k + m) / 2).toNat, by omega⟩
  have hjm : 2 * j < m := by omega
  refine ⟨C (I ^ (n * m)) * ∑ l ∈ (Finset.univ : Finset (Fin n)).piAntidiag j, ∏ i, C (((Ring.choose ((m : ℚ) / 2) (l i) : ℚ) : ℂ) * (-1) ^ (l i)) * X i ^ (m - 2 * l i - 1), fun x => ?_⟩
  rw [hj, AreaSteps.a_formula m x j (Or.inr hjm), map_mul, eval_C, map_sum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h3 : l i ≤ j := by
    rw [← (Finset.mem_piAntidiag.1 hl).1]; exact Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [map_mul, eval_C, map_pow, eval_X, show ((m : ℤ) - 2 * (l i : ℤ)) = ((m - 2 * l i - 1 + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ]
  ring

theorem a_invariant {m : ℕ} {k : ℤ} (hk : k ≤ -1) (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (hs : ∀ l, s l = 1 ∨ s l = -1) (h1 : ∏ l, s l = 1) (x : Fin n → ℂ) :
    aa m (fun l => s l * x (τ l)) k = aa m x k := by
  by_cases h : k < -m
  · rw [aa_low m _ h, aa_low m _ h]
  · have hi : (((k + m).toNat : ℕ) : ℤ) = k + m := by omega
    rw [aa_vc m _ k _ hi (by omega), aa_vc m x k _ hi (by omega)]
    have := vc_sact m (k + m).toNat (by omega) τ hs x
    rw [h1, one_pow, one_mul] at this
    exact congrArg _ this

/-- **Section 8.2, the text before Lemma 8.7: the `b_k` are symmetric polynomials in the `x_l²`; for `k ≤ -1` the number `a_k` is a polynomial that is divisible by `∏ x_l` and invariant under `W(D_n)`.** -/
theorem coefficient_forms (n m : ℕ) (hm : Odd m) :
    (∀ k : ℤ, ∃ T : MvPolynomial (Fin n) ℂ, T.IsSymmetric ∧ ∀ x : Fin n → ℂ, bb m x k = eval (fun l => x l ^ 2) T) ∧
    ∀ k : ℤ, k ≤ -1 → ∃ P : MvPolynomial (Fin n) ℂ, (∀ x : Fin n → ℂ, aa m x k = eval x P) ∧ (∏ l, X l) ∣ P ∧
      ∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ l, s l = 1 ∨ s l = -1) → ∏ l, s l = 1 → ∀ x : Fin n → ℂ, eval (fun l => s l * x (τ l)) P = eval x P := by
  refine ⟨b_symmetric m, fun k hk => ?_⟩
  obtain ⟨Q, hQ⟩ := a_divisible (n := n) hm hk
  have h : ∀ x : Fin n → ℂ, aa m x k = eval x ((∏ l, X l) * Q) := fun x => by rw [hQ, map_mul, map_prod]; simp only [eval_X]
  exact ⟨_, h, dvd_mul_right _ _, fun τ s hs h1 x => by rw [← h, ← h]; exact a_invariant hk τ s hs h1 x⟩
end MilnorFibres.CoefficientForms
end
