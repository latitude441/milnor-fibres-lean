/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RealOfHasHeight
public import Library.MilnorSteps.MemPiSetOfPiA
public import Library.MilnorTools.RealPeriodsOfPoint

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Proposition 8.11.

HAND PROOF

Proposition 8.11. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $R_\nu=\pi\ii r_\nu$, $\nu=1,2$, homogeneous of degree $\kappa$ and real on $\Pi_{n,m}$ by (8.5), and let $X=\{x\in\Pi_{n,m}:|x|=1\}$. By Lemma 8.5 $X$ is compact. We show that
\begin{equation}
P_{n,m}=A_0+\eps A_1+\beta(R_1^2+R_2^2)
\end{equation}
has positive real part on $X$ for suitable $\eps,\beta>0$. On the compact set $X_0=X\cap\{R_1=R_2=0\}$ we have $\Re A_0\ge0$ by Proposition 8.9, and $\Re A_1>0$ where $\Re A_0=0$ by Lemma 8.10. On the compact set $X_0\cap\{\Re A_1\le0\}$ the function $\Re A_0$ has a positive minimum, if this set is not empty. So $\Re(A_0+\eps A_1)>0$ on $X_0$ for small $\eps$, and then also on a neighbourhood of $X_0$ in $X$. On the rest of $X$, if it is not empty, $R_1^2+R_2^2$ has a positive minimum, and we choose $\beta$ large. By homogeneity $\Re P_{n,m}>0$ on $\Pi_{n,m}\setminus\{0\}$. The invariance follows from Lemma 8.7. For $m=1$ the square of $r_1=\ii^n\prod x_k$ and the other terms are symmetric polynomials in the $x_k^2$.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLZ1.core` (Proposition 8.11). The polynomial is invariant under all signed permutations and symmetric in the `x_k²` for each `m ≥ 1`.
  AI reader verdict: STRONGER, Proposition 8.11: Each m >= 1 (printed: m odd), invariant under all sign changes, and symmetric in the x_k^2 for every m (printed: m = 1). The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

/-- a polynomial that is invariant under the signed permutations is a symmetric polynomial in the squares -/
theorem symm_sq {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (h : ∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ k, s k = 1 ∨ s k = -1) → ∀ x : Fin n → ℂ,
      MvPolynomial.eval (fun k => s k * x (τ k)) P = MvPolynomial.eval x P) :
    ∃ T : MvPolynomial (Fin n) ℂ, T.IsSymmetric ∧ ∀ x, MvPolynomial.eval x P = MvPolynomial.eval (fun k => x k ^ 2) T := by
  classical
  have hodd : ∀ d ∈ P.support, ∀ k, Even (d k) := by
    intro d hd k
    by_contra hk
    rw [Nat.not_even_iff_odd] at hk
    let s : Fin n → ℂ := fun j => if j = k then -1 else 1
    have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j => by by_cases hj : j = k <;> simp [s, hj]
    let Q : MvPolynomial (Fin n) ℂ := ∑ e ∈ P.support, MvPolynomial.monomial e ((∏ j, s j ^ e j) * P.coeff e)
    have hQ : Q = P := by
      apply MvPolynomial.funext
      intro x
      rw [← h (Equiv.refl _) s hs x, map_sum, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp only [Equiv.refl_apply, mul_pow, Finset.prod_mul_distrib]; ring
    have h1 : Q.coeff d = (∏ j, s j ^ d j) * P.coeff d := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' P.support d]; simp [hd]
    have h2 : ∏ j, s j ^ d j = -1 := by
      rw [Finset.prod_eq_single k (fun j _ hj => by simp [s, hj]) (by simp)]
      simp [s, hk.neg_one_pow]
    rw [hQ, h2] at h1
    have h3 : P.coeff d = 0 := by linear_combination h1 / 2
    exact MvPolynomial.mem_support_iff.1 hd h3
  let T : MvPolynomial (Fin n) ℂ := ∑ e ∈ P.support, MvPolynomial.monomial (e.mapRange (· / 2) (by simp)) (P.coeff e)
  have hT : ∀ x, MvPolynomial.eval x P = MvPolynomial.eval (fun k => x k ^ 2) T := by
    intro x
    rw [map_sum, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finsupp.mapRange_apply, ← pow_mul, Nat.two_mul_div_two_of_even (hodd e he k)]
  refine ⟨T, fun τ => MvPolynomial.funext fun y => ?_, hT⟩
  choose r hr using fun k => IsAlgClosed.exists_pow_nat_eq (y k) (n := 2) two_pos
  have hy : y = fun k => r k ^ 2 := funext fun k => (hr k).symm
  rw [MvPolynomial.eval_rename, hy, ← hT r, ← h τ (fun _ => 1) (fun _ => Or.inl rfl) r, hT]
  congr 1
  congr 1
  funext k; simp

def UNIT_CORE : Prop := ∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
  ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (2 * m * (n - 1) + 2) ∧
    (∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ k, s k = 1 ∨ s k = -1) → ∀ x : Fin n → ℂ,
      MvPolynomial.eval (fun k => s k * x (τ k)) P = MvPolynomial.eval x P) ∧
    (∀ x ∈ PiSet n m, x ≠ 0 → 0 < (MvPolynomial.eval x P).re) ∧
    ∃ T : MvPolynomial (Fin n) ℂ, T.IsSymmetric ∧ ∀ x, MvPolynomial.eval x P = MvPolynomial.eval (fun k => x k ^ 2) T

/-- positive scaling keeps `Π_{n,m}` -/
theorem PiSet_smul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) {t : ℝ} (ht : 0 < t) : t • x ∈ PiSet n m := by
  by_cases hx0 : x = 0
  · subst hx0; rw [smul_zero]; exact hx
  have H := DNPOS.hasHeight_smul hn hm (hasHeight_of_mem hn hm hx hx0) ht
  intro δ g a b P h1 h2
  have := real_of_hasHeight one_ne_zero H P h1 h2
  rwa [one_mul] at this

theorem core : UNIT_CORE := by
  intro n m hn hm
  obtain ⟨g, ⟨P, hP, hg⟩, h2, h3⟩ := DNPOS.core (e := 1) hn hm one_ne_zero (PiSet n m) (PiSet_isClosed n m hm)
    (fun x hx t ht => PiSet_smul (by omega) hm hx ht) (fun x hx h0 => hasHeight_of_mem (by omega) hm hx h0)
  have hinv : ∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ k, s k = 1 ∨ s k = -1) → ∀ x : Fin n → ℂ,
      MvPolynomial.eval (fun k => s k * x (τ k)) P = MvPolynomial.eval x P := by
    intro τ s hs x
    rw [← hg, ← hg]; exact h2 τ s hs x
  refine ⟨P, ?_, hinv, fun x hx h0 => by rw [← hg]; exact h3 x hx h0, symm_sq P hinv⟩
  rwa [show 2 * m * (n - 1) + 2 = 2 * DNPOS.kap n m by unfold DNPOS.kap; ring]

end PLZ1
