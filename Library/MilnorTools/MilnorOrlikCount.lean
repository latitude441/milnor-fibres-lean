/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.PaperLib.AlgebraicGeometry.SingularityTheory.WeightedNullstellensatz

@[expose] public section

/-!
# The Milnor number of a weighted homogeneous polynomial (Milnor and Orlik 1970, Theorem 1)

SOURCE. J. Milnor, P. Orlik, Isolated singularities defined by weighted homogeneous polynomials, Topology 9 (1970), 385-393, Theorem 1. The formula itself, `MvPolynomial.finrank_milnorAlgebra_eq_prod_div_sub_one`, and the finiteness theorem, `MvPolynomial.hasFiniteMilnorNumber_of_zeroLocus_subset_zero`, come from PaperLib (github.com/google-deepmind/formal-papers, commit 91adefe6, Apache-2.0), which uses Tau Ceti (github.com/TauCetiProject/TauCeti, v4.36.0, Apache-2.0). The folder `Library/ThirdParty/MilnorOrlik/` has the parts that are needed. This file adds the bridge.

HAND PROOF. Let `g` in `ℂ[x]` be weighted homogeneous of degree `N` with the positive weights `w i`, and let 0 be the only common zero of the partial derivatives `g_i`.
1. `weight_lt`: `w i < N` for each `i`. If `N ≤ w i`, let `x^v` be a monomial of `g_j`. Then `x^v x_j` is a monomial of `g`, so the weight of `v` is `N - w j < w i`, and `x_i` is not in `x^v`. So no `g_j` contains `x_i`, and `g_j` has the same value at the unit vector `e_i` and at 0 (`eval_single`), which is 0. So `e_i` is a common zero that is not 0, a contradiction.
2. By the Nullstellensatz a power of each `x_i` is in the ideal `J` of the `g_i`. So `ℂ[x]/J` has a finite dimension.
3. The `g_i` are as many as the variables and `ℂ[x]/J` is finite, so they are a regular sequence, first in the ring of the power series, which is Cohen-Macaulay, and then in `ℂ[x]`, by the weighted grading. `g_i` has the degree `N - w i`. So the Hilbert series of `ℂ[x]/J` is the product of `(1 - q^(N - w i))/(1 - q^(w i))`. At `q = 1` this is the product of `(N - w i)/w i = N/w i - 1`.

FIDELITY. `count` has any finite index set. The dimension is that of the polynomial ring modulo the partial derivatives; the paper has the ring of the convergent power series at 0. The two are equal because 0 is the only common zero; this comparison is not a part of the statement. The quotients `N / w i` are rational numbers. The inequality `w i ≤ N` of the PaperLib theorem is not a hypothesis here: it is `weight_lt`.
-/

section

open MvPolynomial Module

namespace MilnorOrlikCount

variable {σ : Type*} {w : σ → ℕ} {N : ℕ} {g : MvPolynomial σ ℂ}

/-- A weighted homogeneous polynomial of degree less than `w i` does not contain the variable `x_i`. -/
theorem not_dvd {f : MvPolynomial σ ℂ} {d : ℕ} (hf : IsWeightedHomogeneous w f d) {i : σ} (hd : d < w i)
    {v : σ →₀ ℕ} (hv : f.coeff v ≠ 0) : v i = 0 := by
  by_contra h
  have h1 := hf hv
  have h2 : w i ≤ Finsupp.weight w v := Finsupp.le_weight_of_ne_zero' w h
  omega

/-- `f(e_i) = f(0)` if `f` does not contain the variable `x_i`. -/
theorem eval_single [DecidableEq σ] {f : MvPolynomial σ ℂ} {i : σ} (hf : ∀ v, f.coeff v ≠ 0 → v i = 0) :
    eval (Pi.single i 1) f = eval 0 f := by
  rw [eval_eq, eval_eq]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : j ≠ i := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hj) (hf v (mem_support_iff.mp hv))
  rw [Pi.single_eq_of_ne hj', Pi.zero_apply]

/-- If 0 is the only critical point, then each weight is less than the degree. -/
theorem weight_lt (hw : ∀ i, 0 < w i) (hg : IsWeightedHomogeneous w g N)
    (h0 : ∀ x : σ → ℂ, (∀ i, eval x (pderiv i g) = 0) ↔ x = 0) (i : σ) : w i < N := by
  classical
  by_contra hi
  have hi : N ≤ w i := not_lt.mp hi
  have hz := (h0 0).mpr rfl
  have key : ∀ j, eval (Pi.single i (1 : ℂ)) (pderiv j g) = 0 := by
    intro j
    rw [eval_single (i := i) (f := pderiv j g) ?_]
    · exact hz j
    intro v hv
    rw [coeff_pderiv] at hv
    have h1 : g.coeff (v + Finsupp.single j 1) ≠ 0 := left_ne_zero_of_mul hv
    have h2 : Finsupp.weight w (v + Finsupp.single j 1) = N := hg h1
    rw [map_add, Finsupp.weight_single, one_smul] at h2
    by_contra h
    have h3 : w i ≤ Finsupp.weight w v := Finsupp.le_weight_of_ne_zero' w h
    have := hw j
    omega
  have h1 := congrFun ((h0 _).mp key) i
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- **Milnor and Orlik 1970, Theorem 1**, for the polynomial ring. -/
theorem count [Fintype σ] (hw : ∀ i, 0 < w i) (hg : IsWeightedHomogeneous w g N)
    (h0 : ∀ x : σ → ℂ, (∀ i, eval x (pderiv i g) = 0) ↔ x = 0) :
    (finrank ℂ (MvPolynomial σ ℂ ⧸ Ideal.span (Set.range fun i => pderiv i g)) : ℚ) = ∏ i, ((N : ℚ) / w i - 1) := by
  have hfin : HasFiniteMilnorNumber g := by
    refine hasFiniteMilnorNumber_of_zeroLocus_subset_zero (K := ℂ) fun x hx => ?_
    refine (h0 x).mp fun i => ?_
    have h1 := hx (pderiv i g) (RingTheory.derivation_mem_jacobianIdeal _ g i)
    simpa [aeval_eq_eval] using h1
  have h := finrank_milnorAlgebra_eq_prod_div_sub_one ℂ hw (fun i => (weight_lt hw hg h0 i).le) hg hfin
  rw [Int.cast_natCast] at h
  exact h

end MilnorOrlikCount

end
