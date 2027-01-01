/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Homogeneous polynomials: factors, a general point, and proportional forms

HAND PROOF. (1) `gr P x` is the vector of the partial derivatives; the usual rules hold, and Euler's identity is `⟨gr P(x), x⟩ = n P(x)`. (2) `scl` replaces `X_i` by `X_i T`. The coefficient of `T^n` in `scl P` is the homogeneous part of degree `n` (`scl_coeff`). (3) `fac_hom`: a factor of a homogeneous polynomial `P ≠ 0` is homogeneous: `scl A · scl B = P T^n`, so the degree and the lowest degree in `T` add up to `n` for both factors, and they are equal for each factor. (4) `gen`: for finitely many polynomials there is a point at which none of the nonzero ones is 0, because their product is not 0. (5) `prop_of`: let `P`,
`Q ≠ 0` be homogeneous of the same degree with `Q ∂_l P = P ∂_l Q` for all `l`. Remove the common factor; then `P'` and `Q'` have no common factor and satisfy the same equations. So `Q'` divides each `∂_l Q'`. The degree is smaller, so all `∂_l Q'` are 0 and `Q'` is a constant. `P'` has the same degree 0, so `P` is a multiple of `Q`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

/-- polynomials on `ℂ^s` -/
abbrev PS (s : ℕ) : Type := MvPolynomial (Fin s) ℂ

variable {s : ℕ}

/-- the differential of `P` at `x`, as the vector of the partial derivatives -/
def gr (P : PS s) (x : Fin s → ℂ) : Fin s → ℂ := fun l => eval x (pderiv l P)

/-- Euler -/
theorem euler {P : PS s} {n : ℕ} (hP : P.IsHomogeneous n) (x : Fin s → ℂ) : gr P x ⬝ᵥ x = n * eval x P := by
  have h := congrArg (eval x) hP.sum_X_mul_pderiv
  rw [map_sum] at h
  simp only [map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gr_mul (P Q : PS s) (x : Fin s → ℂ) : gr (P * Q) x = eval x P • gr Q x + eval x Q • gr P x := by
  funext l; simp [gr, Derivation.leibniz]

theorem gr_add (P Q : PS s) (x : Fin s → ℂ) : gr (P + Q) x = gr P x + gr Q x := by funext l; simp [gr]

theorem gr_sub (P Q : PS s) (x : Fin s → ℂ) : gr (P - Q) x = gr P x - gr Q x := by funext l; simp [gr]

theorem gr_Cmul (c : ℂ) (P : PS s) (x : Fin s → ℂ) : gr (C c * P) x = c • gr P x := by funext l; simp [gr, pderiv_C_mul]

theorem gr_pow (P : PS s) (n : ℕ) (x : Fin s → ℂ) : gr (P ^ n) x = ((n : ℂ) * eval x P ^ (n - 1)) • gr P x := by
  funext l; simp [gr, Derivation.leibniz_pow]; try ring

def scl : PS s →ₐ[ℂ] Polynomial (PS s) := aeval fun i => Polynomial.C (X i) * Polynomial.X

theorem scl_mon (μ : Fin s →₀ ℕ) (a : ℂ) : scl (monomial μ a : PS s) = Polynomial.C (monomial μ a) * Polynomial.X ^ μ.degree := by
  rw [scl, aeval_monomial, monomial_eq, Finsupp.prod, Finsupp.prod, map_mul, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
  rw [mul_assoc]; rfl

theorem scl_hom {P : PS s} {n : ℕ} (hP : P.IsHomogeneous n) : scl P = Polynomial.C P * Polynomial.X ^ n := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [scl_mon]
  congr 2
  by_contra h
  exact (mem_support_iff.1 hμ) (hP.coeff_eq_zero h)

theorem scl_coeff (P : PS s) (n : ℕ) : (scl P).coeff n = homogeneousComponent n P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have : ∀ i ∈ Finset.range (P.totalDegree + 1), (scl (homogeneousComponent i P)).coeff n = if n = i then homogeneousComponent i P else 0 := by
    intro i _
    rw [scl_hom (homogeneousComponent_isHomogeneous i P), Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero]; rw [Finset.mem_range] at h; omega

theorem scl_ne {P : PS s} (h : P ≠ 0) : scl P ≠ 0 := by
  intro h0
  apply h
  rw [← sum_homogeneousComponent P]
  exact Finset.sum_eq_zero fun i _ => by rw [← scl_coeff, h0, Polynomial.coeff_zero]

theorem fac_hom {P A B : PS s} {n : ℕ} (hP : P.IsHomogeneous n) (h0 : P ≠ 0) (h : P = A * B) : ∃ a b, a + b = n ∧ A.IsHomogeneous a ∧ B.IsHomogeneous b := by
  have hA : A ≠ 0 := fun e => h0 (by rw [h, e, zero_mul])
  have hB : B ≠ 0 := fun e => h0 (by rw [h, e, mul_zero])
  have h1 : scl A * scl B = Polynomial.C P * Polynomial.X ^ n := by rw [← map_mul, ← h, scl_hom hP]
  have hC : (Polynomial.C P : Polynomial (PS s)) ≠ 0 := by simpa using h0
  have h2 : (scl A).natDegree + (scl B).natDegree = n := by
    rw [← Polynomial.natDegree_mul (scl_ne hA) (scl_ne hB), h1, Polynomial.natDegree_C_mul_X_pow n P h0]
  have h3 : (scl A).natTrailingDegree + (scl B).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul (scl_ne hA) (scl_ne hB), h1, Polynomial.natTrailingDegree_mul_X_pow hC, Polynomial.natTrailingDegree_C, zero_add]
  have key : ∀ Q : PS s, Q ≠ 0 → (scl Q).natTrailingDegree = (scl Q).natDegree → Q.IsHomogeneous (scl Q).natDegree := by
    intro Q hQ e
    have : Q = homogeneousComponent (scl Q).natDegree Q := by
      conv_lhs => rw [← sum_homogeneousComponent Q]
      by_cases hm : (scl Q).natDegree ∈ Finset.range (Q.totalDegree + 1)
      · refine Finset.sum_eq_single_of_mem _ hm fun i _ hi => ?_
        rw [← scl_coeff]
        rcases lt_or_gt_of_ne hi with hi | hi
        · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hi
      · exfalso
        have h5 : (scl Q).coeff (scl Q).natDegree ≠ 0 := by
          rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 (scl_ne hQ)
        rw [scl_coeff] at h5
        rw [Finset.mem_range, not_lt] at hm
        exact h5 (homogeneousComponent_eq_zero _ _ (by omega))
    have h6 := homogeneousComponent_isHomogeneous (scl Q).natDegree Q
    rwa [← this] at h6
  have h4 := Polynomial.natTrailingDegree_le_natDegree (scl A)
  have h5 := Polynomial.natTrailingDegree_le_natDegree (scl B)
  exact ⟨_, _, h2, key A hA (by omega), key B hB (by omega)⟩

theorem gen (T : Finset (PS s)) : ∃ x : Fin s → ℂ, ∀ G ∈ T, G ≠ 0 → eval x G ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have : (∏ G ∈ T.filter (fun G : PS s => G ≠ 0), G : PS s) = 0 := by
    refine MvPolynomial.funext fun x => ?_
    obtain ⟨G, hG, h1, h2⟩ := h x
    have h3 : ∏ G ∈ T.filter (fun G : PS s => G ≠ 0), eval x G = 0 := Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hG, h1⟩) h2
    rw [map_prod, h3, map_zero]
  rw [Finset.prod_eq_zero_iff] at this
  obtain ⟨G, hG, h0⟩ := this
  exact (Finset.mem_filter.1 hG).2 h0

theorem hom_zero {P : PS s} (hP : P.IsHomogeneous 0) : ∃ c, P = C c := by
  have := ((totalDegree_zero_iff_isHomogeneous _).2 hP)
  exact ⟨_, totalDegree_eq_zero_iff_eq_C.1 this⟩

theorem prop_of {P Q : PS s} {n : ℕ} (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n) (h0 : Q ≠ 0) (h : ∀ l, Q * pderiv l P = P * pderiv l Q) : ∃ c, P = C c * Q := by
  classical
  by_cases hP0 : P = 0
  · exact ⟨0, by rw [hP0]; simp⟩
  obtain ⟨P', Q', c, hr, hc1, hc2⟩ := UniqueFactorizationMonoid.exists_reduced_factors' P Q h0
  have hc : c ≠ 0 := fun e => h0 (by rw [← hc2, e, zero_mul])
  have h1 : ∀ l, Q' * pderiv l P' = P' * pderiv l Q' := by
    intro l
    have h2 := h l
    rw [← hc1, ← hc2, Derivation.leibniz, Derivation.leibniz] at h2
    simp only [smul_eq_mul] at h2
    have h3 : (c * c) * (Q' * pderiv l P') = (c * c) * (P' * pderiv l Q') := by linear_combination h2
    exact mul_left_cancel₀ (mul_ne_zero hc hc) h3
  obtain ⟨a, b, hab, ha, hb⟩ := fac_hom hQ h0 hc2.symm
  obtain ⟨a', b', hab', ha', hb'⟩ := fac_hom hP hP0 hc1.symm
  have haa : a = a' := ha.inj_right ha' hc
  have hQ' : Q' ≠ 0 := fun e => h0 (by rw [← hc2, e, mul_zero])
  have h4 : ∀ l, pderiv l Q' = 0 := by
    intro l
    by_contra h5
    have h6 : Q' ∣ pderiv l Q' := hr.symm.dvd_of_dvd_mul_left ⟨_, (h1 l).symm⟩
    obtain ⟨R, hR⟩ := h6
    have h7 : (pderiv l Q').IsHomogeneous (b - 1) := hb.pderiv
    have h8 := h7.totalDegree h5
    have hR0 : R ≠ 0 := fun e => h5 (by rw [hR, e, mul_zero])
    rw [hR, totalDegree_mul_of_isDomain hQ' hR0, hb.totalDegree hQ'] at h8
    have hb0 : b = 0 := by omega
    subst hb0
    obtain ⟨e, he⟩ := hom_zero hb
    exact h5 (by rw [he, pderiv_C])
  have hb0 : b = 0 := by
    have := hb.sum_X_mul_pderiv
    simp only [h4, mul_zero, Finset.sum_const_zero] at this
    have h9 := this.symm
    rw [nsmul_eq_mul] at h9
    rcases mul_eq_zero.1 h9 with h9 | h9
    · exact_mod_cast h9
    · exact absurd h9 hQ'
  subst hb0
  have hb'0 : b' = 0 := by omega
  subst hb'0
  obtain ⟨u, hu⟩ := hom_zero hb
  obtain ⟨v, hv⟩ := hom_zero hb'
  have hu0 : u ≠ 0 := fun e => hQ' (by rw [hu, e, map_zero])
  refine ⟨v / u, ?_⟩
  rw [← hc1, ← hc2, hu, hv]
  have : (C v : PS s) = C (v / u) * C u := by rw [← map_mul, div_mul_cancel₀ _ hu0]
  rw [this]; ring

end PLUF

end
