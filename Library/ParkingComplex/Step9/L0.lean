/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Bic

@[expose] public section

/-!
# The Coxeter element fixes only zero

HAND PROOF. Let `c = c_b c_w` be the bipartite Coxeter element of a finite group and `c v = v`. As `c_b` is an involution, `c_w v = c_b v`. By the
formula for the two products, `∑ 2 B(α_i, v) α_i` over the white nodes is equal to the same sum over the black nodes. The simple roots are
independent, so all coefficients are `0`. So `v` is orthogonal to all simple roots, and `v = 0`, because the form is positive definite.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.L0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Internal: the `k`-th coordinate of `Σ_{i ∈ S} c_i α_i` is `c_k` if `k ∈ S` and `0` otherwise. -/
theorem sum_smul_simpleRoot_apply [DecidableEq B] (S : Finset B) (c : B → ℝ) (k : B) :
    (∑ i ∈ S, c i • simpleRoot i) k = if k ∈ S then c k else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

theorem lemma0_fix' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) :
    v = 0 := by
  classical
  have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod false) v =
      CoxeterSystem.geometricRepresentation cs (χ.prod true) v := by
    have h := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod true)) hv
    rw [← Glue.geometricRepresentation_mul_apply, ← mul_assoc, Bic.prod_mul_self', one_mul] at h
    exact h
  rw [Bic.prod_apply', Bic.prod_apply', sub_right_inj] at h1
  have hk : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) v = 0 := by
    intro k
    have h2 := congrArg (fun f : B →₀ ℝ => f k) h1
    rw [sum_smul_simpleRoot_apply, sum_smul_simpleRoot_apply] at h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    cases hc : χ.colour k
    · have hn : ¬ χ.colour k = true := by simp [hc]
      rw [ite_eq_left hc, ite_eq_right hn] at h2
      linarith
    · have hn : ¬ χ.colour k = false := by simp [hc]
      rw [ite_eq_right hn, ite_eq_left hc] at h2
      linarith
  exact F8.CH.eq_zero_of_form_simpleRoot_eq_zero (fun u hu => Glue.geometricForm_pos cs u hu) hk

end F9.L0
