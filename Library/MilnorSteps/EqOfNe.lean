/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SerOdd

@[expose] public section

/-!
# A perfect square `φ = S²`: consequences for the coefficients

HAND PROOF. `S` is the Laurent polynomial with the coefficients `scx`, and `p^m S(p)` is a polynomial (`Sp_eval`, `Sp_coeff`). Two polynomials that agree at all `p ≠ 0` are equal (`eq_of_ne`). (1) `E_val`: let `φ = S²` and `m` be odd. In the variable `1/p` the polynomial of `S` is the expansion of `√φ` at `∞`, because both
have the same square and the constant term `1`. This expansion is the power `m` of the one for `m = 1`, so the even power of the Euler product divides the polynomial, and the quotient is the expansion for `m = 1`, which is thus a polynomial. The top coefficients give the relation. (2) `vc_odd`: the coefficient `vc m i` is homogeneous of degree `nm - i` and is invariant under the change of all signs up to `(-1)^(nm)`. For odd `i` this gives `2 vc = 0`. (3) `Pr_range`: the primitive of `S` as a sum over the exponents, with the terms at `0` and the terms at `∞` apart. (4) `Bq_eq`: at the points
`± x_i` the function `Bq` is this primitive: compare the coefficients; the odd ones are `0` by (2).

FIDELITY. This is a support file; it states no printed result.
-/

namespace PLZ1

open Complex Set Filter Topology DNPOS

variable {n : ℕ}

theorem nm_eq (hn : 2 ≤ n) (m : ℕ) : m * (n - 1) + m = n * m := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  simp; ring

theorem sum_split (hn : 2 ≤ n) (m : ℕ) (f : ℤ → ℂ) (h : ∀ i, i < 1 - (m:ℤ) ∨ ((m * (n - 1) : ℕ) : ℤ) + 1 < i → f i = 0) :
    ∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), f i = ∑ j ∈ Finset.range (n * m + 1), f ((j:ℤ) - m + 1) := by
  have hN := nm_eq hn m
  have : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  symm
  refine Finset.sum_of_injOn (fun j : ℕ => (j : ℤ) - m + 1) (fun a _ b _ h => by simp only at h; omega) (fun j hj => ?_) (fun i hi hi' => ?_) (fun j hj => rfl)
  · simp only [Finset.coe_range, mem_Iio, Finset.coe_Icc, mem_Icc, MM] at hj ⊢
    omega
  · refine h i ?_
    by_contra hcon
    push Not at hcon
    apply hi'
    refine ⟨(i - 1 + m).toNat, ?_, ?_⟩
    · simp only [Finset.coe_range, mem_Iio]; omega
    · simp only; omega

theorem scx_hi (m : ℕ) (x : Fin n → ℂ) {k : ℤ} (h : ((m * (n - 1) : ℕ) : ℤ) < k) : scx m x k = 0 := by
  unfold scx; rw [if_pos (by omega), bb_high m x h]

theorem scx_lo (m : ℕ) (x : Fin n → ℂ) {k : ℤ} (h : k < -(m:ℤ)) : scx m x k = 0 := by
  unfold scx; rw [if_neg (by omega), aa_low m x h]

/-- the polynomial `p^m S(p)` -/
noncomputable def Sp (m : ℕ) (x : Fin n → ℂ) : Polynomial ℂ := ∑ j ∈ Finset.range (n * m + 1), Polynomial.C (scx m x ((j:ℤ) - m)) * Polynomial.X ^ j

theorem Sp_eval (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) : (Sp m x).eval p = p ^ m * De (MM n m) (scx m x) p := by
  unfold De
  rw [sum_split hn m (fun i => scx m x (i - 1) * p ^ (i - 1)) (fun i hi => by
    rcases hi with h | h
    · rw [scx_lo m x (by omega), zero_mul]
    · rw [scx_hi m x (by omega), zero_mul])]
  unfold Sp
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_cancel_right, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zpow_sub₀ hp, zpow_natCast, zpow_natCast]
  field_simp

theorem Sp_coeff (m : ℕ) (x : Fin n → ℂ) (j : ℕ) : (Sp m x).coeff j = if j ≤ n * m then scx m x ((j:ℤ) - m) else 0 := by
  unfold Sp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- `x` is a point with `φ_x = S²` -/
def Sq (m : ℕ) (x : Fin n → ℂ) : Prop := ∀ p, p ∉ pole x → phi m x p = De (MM n m) (scx m x) p ^ 2

theorem eq_of_ne {P Q : Polynomial ℂ} (h : ∀ p : ℂ, p ≠ 0 → P.eval p = Q.eval p) : P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q ((finite_singleton (0:ℂ)).infinite_compl.mono fun p hp => h p hp)

theorem E_val (hn : 2 ≤ n) {m : ℕ} (hm : Odd m) {x : Fin n → ℂ} (hS : Sq m x) :
    I ^ (n * (m - 1)) * uc 1 n x = I ^ (n * m) * ∏ k, x k := by
  have hm1 : 1 ≤ m := hm.pos
  have hN := nm_eq hn m
  obtain ⟨h, hh⟩ := hm
  let U : Polynomial ℂ := ∑ i ∈ Finset.range (n * m + 1), Polynomial.C (scx m x (((m * (n - 1) : ℕ) : ℤ) - i)) * Polynomial.X ^ i
  have hUe : ∀ q : ℂ, q ≠ 0 → U.eval q = q ^ (m * (n - 1)) * De (MM n m) (scx m x) q⁻¹ := by
    intro q hq
    have h1 := Sp_eval hn m x (inv_ne_zero hq)
    have h2 : U.eval q = q ^ (n * m) * (Sp m x).eval q⁻¹ := by
      unfold Sp
      simp only [U, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← Finset.sum_range_reflect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n * m + 1 := Finset.mem_range.1 hj
      have e1 : ((m * (n - 1) : ℕ) : ℤ) - ((n * m + 1 - 1 - j : ℕ) : ℤ) = (j:ℤ) - m := by omega
      have e2 : q ^ (n * m) = q ^ (n * m + 1 - 1 - j) * q ^ j := by rw [← pow_add]; congr 1; omega
      rw [e1, e2, inv_pow]; field_simp
    rw [h2, h1, ← hN, pow_add, inv_pow]; field_simp
  have hU2 : U ^ 2 = Eu m x := by
    refine eq_of_ne fun q hq => ?_
    have hq' := inv_ne_zero hq
    have h1 := phi_inf (by omega : 1 ≤ n) m x hq'
    rw [hS q⁻¹ fun h => hq' h.1, inv_inv] at h1
    rw [Polynomial.eval_pow, hUe q hq, mul_pow, h1, inv_pow]; field_simp
  have hU0 : (U : PowerSeries ℂ) = useries m x := by
    have h1 : (U : PowerSeries ℂ) ^ 2 = useries m x ^ 2 := by rw [useries_sq, ← hU2]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact h2
    · exfalso
      have h3 := congrArg PowerSeries.constantCoeff h2
      rw [map_neg, useries_const, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] at h3
      have h4 : U.coeff 0 = 1 := by
        simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, if_pos (by simp)]
        have e0 : ((m * (n - 1) : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = (m * (n - 1) : ℕ) := by omega
        rw [e0]; unfold scx; rw [if_pos (by omega)]; exact bb_top hn m x
      rw [h4] at h3; norm_num at h3
  have hEu : Eu m x = Eu 1 x ^ m := by
    unfold Eu; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun k _ => by rw [pow_one]
  have hus : useries m x = useries 1 x ^ m := by
    unfold useries; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← map_pow]; congr 1; unfold ser; rw [pow_one]
  have hEu0 : Eu 1 x ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; rw [eval_Eu] at this; simp at this
  obtain ⟨T, hT⟩ : Eu 1 x ^ h ∣ U := by
    have : (Eu 1 x ^ h) ^ 2 ∣ U ^ 2 := by
      rw [hU2, hEu, ← pow_mul]; exact pow_dvd_pow _ (by omega)
    exact (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 this
  have hTs : (T : PowerSeries ℂ) = useries 1 x := by
    have h1 : ((Eu 1 x : Polynomial ℂ) : PowerSeries ℂ) ^ h * (T : PowerSeries ℂ) = ((Eu 1 x : Polynomial ℂ) : PowerSeries ℂ) ^ h * useries 1 x := by
      have h2 : (U : PowerSeries ℂ) = ((Eu 1 x : Polynomial ℂ) : PowerSeries ℂ) ^ h * (T : PowerSeries ℂ) := by rw [hT]; simp
      rw [← h2, hU0, hus, hh, pow_add, pow_mul, useries_sq, pow_one]
    refine mul_left_cancel₀ (pow_ne_zero _ fun h0 => hEu0 ?_) h1
    exact Polynomial.coe_eq_zero_iff.1 h0
  have hT2 : T ^ 2 = Eu 1 x := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_pow, hTs, useries_sq]
  have hE : uc 1 n x = T.coeff n := by unfold uc; rw [← hTs, Polynomial.coeff_coe]
  have hdf : ∀ k : Fin n, ((1 - Polynomial.C (x k ^ 2) * Polynomial.X ^ 2) ^ 1 : Polynomial ℂ).natDegree ≤ 2 := fun k => by
    rw [pow_one]; compute_degree
  have hdE : (Eu 1 x).natDegree ≤ 2 * n := by
    unfold Eu
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hdf k).trans ?_
    simp; omega
  have hcE : (Eu 1 x).coeff (2 * n) = (-1) ^ n * (∏ k, x k) ^ 2 := by
    unfold Eu
    have := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ) (f := fun k : Fin n => (1 - Polynomial.C (x k ^ 2) * Polynomial.X ^ 2) ^ 1) (n := 2) fun k _ => hdf k
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [mul_comm 2 n, this, ← Finset.prod_pow]
    have h1 : ((-1 : ℂ)) ^ n = ∏ _k : Fin n, (-1 : ℂ) := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pow_one, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    simp [Polynomial.coeff_one]
  have hdT : T.natDegree ≤ n := by
    have : (T ^ 2).natDegree = 2 * T.natDegree := Polynomial.natDegree_pow _ _
    rw [hT2] at this; omega
  have hTc : T.coeff n ^ 2 = (-1) ^ n * (∏ k, x k) ^ 2 := by
    rw [← hcE, ← hT2, Polynomial.coeff_pow_of_natDegree_le hdT]
  have hUc : U.coeff (n * m) = ((-1) ^ n * (∏ k, x k) ^ 2) ^ h * T.coeff n := by
    rw [hT, show n * m = h * (2 * n) + n by rw [hh]; ring, Polynomial.coeff_mul_add_eq_of_natDegree_le ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hdE)) hdT,
      Polynomial.coeff_pow_of_natDegree_le hdE, hcE]
  have hUc2 : U.coeff (n * m) = I ^ (n * m) * (∏ k, x k) ^ m := by
    simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (by simp), show ((m * (n - 1) : ℕ) : ℤ) - ((n * m : ℕ) : ℤ) = -(m:ℤ) by omega]
    unfold scx; rw [if_neg (by omega), aa_vc m x (-(m:ℤ)) 0 (by simp) (by omega)]
    congr 1
    unfold vc
    simp [ser_const, Finset.prod_pow]
  rw [hE]
  by_cases hP : ∏ k, x k = 0
  · rw [hP] at hTc ⊢
    have : T.coeff n = 0 := by
      rw [zero_pow two_ne_zero, mul_zero] at hTc; exact pow_eq_zero_iff two_ne_zero |>.1 hTc
    rw [this, mul_zero, mul_zero]
  · rw [hUc] at hUc2
    have e1 : I ^ (n * (m - 1)) = ((-1:ℂ) ^ n) ^ h := by
      rw [show n * (m - 1) = 2 * (n * h) by rw [hh]; simp; ring, pow_mul, I_sq, pow_mul]
    refine mul_left_cancel₀ (pow_ne_zero (2 * h) hP) ?_
    rw [e1]
    rw [hh, pow_add, pow_mul (∏ k, x k) 2 h] at hUc2
    rw [hh, pow_mul (∏ k, x k) 2 h]
    rw [mul_pow] at hUc2
    linear_combination hUc2

theorem vc_odd {m i : ℕ} (hi : Odd i) (h : i ≤ m) (hn : 1 ≤ n) (x : Fin n → ℂ) : vc m i x = 0 := by
  have h1 := vc_sact m i h (Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl) x
  have h2 := (isF_vc (n := n) m i h).smul_apply (-1) x
  have h3 : sact (Equiv.refl _) (fun _ => -1) x = fun k => -1 * x k := rfl
  rw [h3, h2] at h1
  have h4 : i ≤ n * m := h.trans (Nat.le_mul_of_pos_left _ hn)
  have h5 : ((-1:ℂ)) ^ (n * m) = (-1) ^ (n * m - i) * (-1) ^ i := by rw [← pow_add, Nat.sub_add_cancel h4]
  have h6 : (∏ _k : Fin n, (-1:ℂ)) ^ m = (-1) ^ (n * m) := by simp [pow_mul]
  rw [h6, h5, hi.neg_one_pow] at h1
  have h7 : ((-1:ℂ)) ^ (n * m - i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h8 : (-1:ℂ) ^ (n * m - i) * (2 * vc m i x) = 0 := by linear_combination h1
  have := (mul_eq_zero.1 h8).resolve_left h7
  simpa using this

/-- `B` as a sum over the exponents -/
theorem Pr_range (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) (p : ℂ) : Pr (MM n m) (scx m x) p =
    ∑ i₀ ∈ Finset.range (m - 1), aa m x ((i₀:ℤ) - m) / ((i₀:ℂ) - m + 1) * p ^ ((i₀:ℤ) - m + 1) +
      ∑ k ∈ Finset.range (m * (n - 1) + 1), bb m x k / (k + 1) * p ^ (k + 1) := by
  have hN := nm_eq hn m
  unfold Pr Lp
  rw [sum_split hn m (fun i => scx m x (i - 1) / i * p ^ i) (fun i hi => by
    rcases hi with h | h
    · rw [scx_lo m x (by omega)]; simp
    · rw [scx_hi m x (by omega)]; simp)]
  rw [show n * m + 1 = (m - 1) + 1 + (m * (n - 1) + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have h0 : (((m - 1 : ℕ) : ℤ) - m + 1) = 0 := by omega
  rw [h0]
  simp only [Int.cast_zero, div_zero, zero_mul, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m - 1 := Finset.mem_range.1 hi
    rw [add_sub_cancel_right]; unfold scx; rw [if_neg (by omega)]; push_cast; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : (((m - 1 + 1 + k : ℕ) : ℤ) - m + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [e, zpow_natCast]; unfold scx; rw [if_pos (by omega)]; push_cast; ring_nf

theorem Bq_eq (hn : 2 ≤ n) {m : ℕ} (hm : Odd m) {x : Fin n → ℂ} (hS : Sq m x) (i : Fin n) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    Bq m i s x = Pr (MM n m) (scx m x) (s * x i) := by
  have hm1 : 1 ≤ m := hm.pos
  rw [Pr_range hn hm1, add_comm]
  unfold Bq
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m * (n - 1) + 1 := Finset.mem_range.1 hk
    rw [bb_uc m x k (m * (n - 1) - k) (by omega), mul_pow]; ring
  · refine Finset.sum_congr rfl fun i₀ hi => ?_
    have hi' : i₀ < m - 1 := Finset.mem_range.1 hi
    have ha : aa m x ((i₀:ℤ) - m) = I ^ (n * m) * vc m i₀ x := aa_vc m x _ i₀ (by omega) (by omega)
    rw [ha]
    split_ifs with he
    swap
    · rw [vc_odd (Nat.not_even_iff_odd.1 he) (by omega) (by omega)]; simp
    have hE := E_val hn hm hS
    by_cases hz : zc x = 0
    · have hx : x i ≠ 0 := fun h => (zc_pos_iff x).2 ⟨i, h⟩ hz
      have hW := Wq_vc hm1 (by omega : i₀ ≤ m - 1) i x
      have hp : (s * x i) ^ ((i₀:ℤ) - m + 1) = x i ^ i₀ / x i ^ (m - 1) := by
        obtain ⟨a, ha⟩ := he
        obtain ⟨b, hb⟩ := hm
        have e : ((i₀:ℤ) - m + 1) = 2 * ((a:ℤ) - b) := by omega
        rw [e, zpow_mul]
        have : (s * x i) ^ (2:ℤ) = x i ^ (2:ℤ) := by
          rcases hs with h | h <;> rw [h]
          · rw [one_mul]
          · rw [neg_one_mul]; exact even_two.neg_zpow _
        rw [this, ← zpow_mul, ← e, show ((i₀:ℤ) - m + 1) = (i₀:ℤ) - ((m - 1 : ℕ) : ℤ) by omega, zpow_sub₀ hx, zpow_natCast, zpow_natCast]
      rw [hp]
      have hxp : x i ^ (m - 1) ≠ 0 := pow_ne_zero _ hx
      rw [show I ^ (n * (m - 1)) / ((i₀:ℂ) - m + 1) * (uc 1 n x * Wq m i₀ i x) = (I ^ (n * (m - 1)) * uc 1 n x) * Wq m i₀ i x / ((i₀:ℂ) - m + 1) by ring, hE]
      rw [show I ^ (n * m) * vc m i₀ x / ((i₀:ℂ) - m + 1) * (x i ^ i₀ / x i ^ (m - 1)) = I ^ (n * m) * ((vc m i₀ x * x i ^ i₀) / x i ^ (m - 1)) / ((i₀:ℂ) - m + 1) by ring, ← hW]
      field_simp
    · obtain ⟨k, hk⟩ := (zc_pos_iff x).1 hz
      have hP : ∏ k, x k = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
      rw [hP, mul_zero] at hE
      have h0 : uc 1 n x = 0 := (mul_eq_zero.1 hE).resolve_left (pow_ne_zero _ I_ne_zero)
      rw [h0, vc_zero m i₀ (by omega) x ⟨k, hk⟩]; simp

end PLZ1
