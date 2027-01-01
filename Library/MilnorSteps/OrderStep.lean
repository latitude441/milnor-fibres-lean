/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EqOfNe

@[expose] public section

/-!
# Orders of the zeros of `X T' - (m-1) T`, and values of a primitive

HAND PROOF. (1) `Sp_sq`: the polynomial `S` with `S² = ∏ (X² - x_k²)^m`: both sides agree at each `p ≠ 0`, so they are equal. (2) `order_step`: let `ζ ≠ 0` be a zero of `T` of order `μ`, `T = (X - ζ)^μ U`, `U(ζ) ≠ 0`. Then `X T' - (m-1) T = (X - ζ)^(μ-1) (μ X U + (X - ζ) ⋯)`, and the second factor is `μ ζ U(ζ) ≠ 0` at `ζ`. So the order is `μ - 1`. (3) `order_zero`: at 0, if `X^m` divides `T` and `μ ≥ m` is the order, the factor is `μ - m + 1 ≠ 0`, so the order stays `μ`.
(4) `not_const`: suppose that the primitive `B` of the square root has the same value `c` at all the points `± x_i`. Then `T = p^(m-1) (B - c)` is a polynomial with `X T' - (m-1) T = S`. By (1) each `± x_i ≠ 0` is a zero of `S`, and by (2), (3) the order of `T` there is one more than that of `S`. The sum of the orders is larger than the degree of `T`, a contradiction.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set Filter Topology DNPOS Polynomial

variable {n : ℕ}

theorem Sp_sq (hn : 2 ≤ n) {m : ℕ} {x : Fin n → ℂ} (hS : Sq m x) : Sp m x ^ 2 = ∏ k, (X ^ 2 - C (x k ^ 2)) ^ m := by
  refine eq_of_ne fun p hp => ?_
  rw [Polynomial.eval_pow, Sp_eval hn m x hp, mul_pow, ← hS p fun h => hp h.1, phi_eq m x hp, zpow_neg, eval_prod]
  have : (p ^ m) ^ 2 = p ^ (2 * (m:ℤ)) := by rw [← pow_mul, mul_comm m 2]; exact_mod_cast (zpow_natCast p (2 * m)).symm
  rw [this, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hp), one_mul]
  refine Finset.prod_congr rfl fun k _ => by simp

theorem Pr_zero (M : ℤ) (a : ℤ → ℂ) : Pr M a 0 = 0 := by
  unfold Pr Lp
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i = 0
  · subst h; simp
  · rw [zero_zpow i h, mul_zero]

theorem mult_eq {P V : ℂ[X]} {ζ : ℂ} {ν : ℕ} (h : P = (X - C ζ) ^ ν * V) (hV : V.eval ζ ≠ 0) : rootMultiplicity ζ P = ν := by
  have hV0 : V ≠ 0 := fun h0 => hV (by rw [h0, eval_zero])
  rw [h, mul_comm, rootMultiplicity_mul_X_sub_C_pow hV0, rootMultiplicity_eq_zero hV, zero_add]

/-- the order of a zero of `X T' - (m-1) T` -/
theorem order_step {T : ℂ[X]} {m : ℕ} (hT : T ≠ 0) (hS : X * derivative T - C ((m:ℂ) - 1) * T ≠ 0) {ζ : ℂ} (hz : ζ ≠ 0) (h : T.eval ζ = 0) :
    rootMultiplicity ζ (X * derivative T - C ((m:ℂ) - 1) * T) + 1 = rootMultiplicity ζ T := by
  obtain ⟨U, hU, hU2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd T hT ζ
  set μ := rootMultiplicity ζ T with hμ
  have hμ1 : 1 ≤ μ := (rootMultiplicity_pos hT).2 h
  obtain ⟨ν, hν⟩ : ∃ ν, μ = ν + 1 := ⟨μ - 1, by omega⟩
  have hU0 : U.eval ζ ≠ 0 := fun h0 => hU2 (dvd_iff_isRoot.2 h0)
  rw [hν]
  congr 1
  have e : X * derivative T - C ((m:ℂ) - 1) * T = (X - C ζ) ^ ν * (C ((ν:ℂ) + 1) * X * U + (X - C ζ) * (X * derivative U - C ((m:ℂ) - 1) * U)) := by
    rw [hU, hν, derivative_mul, derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
    push_cast; ring
  refine mult_eq e ?_
  simp [hU0, hz, Nat.cast_add_one_ne_zero]

theorem order_zero {T : ℂ[X]} {m : ℕ} (hm : 1 ≤ m) (hT : T ≠ 0) (hd : X ^ m ∣ T) :
    rootMultiplicity 0 (X * derivative T - C ((m:ℂ) - 1) * T) = rootMultiplicity 0 T := by
  obtain ⟨U, hU, hU2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd T hT 0
  set μ := rootMultiplicity 0 T with hμ
  have hμm : m ≤ μ := by
    rw [hμ, le_rootMultiplicity_iff hT]; simpa using hd
  obtain ⟨ν, hν⟩ : ∃ ν, μ = m + ν := ⟨μ - m, by omega⟩
  have hU0 : U.eval 0 ≠ 0 := fun h0 => hU2 (dvd_iff_isRoot.2 h0)
  obtain ⟨a, ha⟩ : ∃ a, μ = a + 1 := ⟨μ - 1, by omega⟩
  have e : X * derivative T - C ((m:ℂ) - 1) * T = (X - C 0) ^ μ * (C ((ν:ℂ) + 1) * U + X * derivative U) := by
    rw [hU, derivative_mul, derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, C_0]
    have h1 : (X : ℂ[X]) * X ^ (μ - 1) = X ^ μ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2 : (C ((μ:ℕ) : ℂ) : ℂ[X]) = C ((m:ℂ) - 1) + C ((ν:ℂ) + 1) := by rw [← C_add, hν]; congr 1; push_cast; ring
    calc X * (C ((μ:ℕ) : ℂ) * X ^ (μ - 1) * U + X ^ μ * derivative U) - C ((m:ℂ) - 1) * (X ^ μ * U)
        = C ((μ:ℕ) : ℂ) * (X * X ^ (μ - 1)) * U + X ^ μ * (X * derivative U) - C ((m:ℂ) - 1) * (X ^ μ * U) := by ring
      _ = _ := by rw [h1, h2]; ring
  refine mult_eq e ?_
  simp only [eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero]
  exact mul_ne_zero (Nat.cast_add_one_ne_zero ν) hU0

/-- the values `B(± x_i)` are not all equal -/
theorem not_const (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} (hS : Sq m x) (hx0 : x ≠ 0) (h1 : aa m x (-1) = 0) (c : ℂ)
    (h : ∀ i, Pr (MM n m) (scx m x) (1 * x i) = c ∧ Pr (MM n m) (scx m x) (-1 * x i) = c) : False := by
  classical
  have hN := nm_eq hn m
  have hmN : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsc1 : scx m x (-1) = 0 := by unfold scx; rw [if_neg (by norm_num), h1]
  let T : ℂ[X] := ∑ j ∈ Finset.range (n * m + 1), C (scx m x ((j:ℤ) - m) / ((j:ℂ) - m + 1)) * X ^ j - C c * X ^ (m - 1)
  have hTe : ∀ p : ℂ, p ≠ 0 → T.eval p = p ^ (m - 1) * (Pr (MM n m) (scx m x) p - c) := by
    intro p hp
    unfold Pr Lp
    rw [sum_split hn m (fun i => scx m x (i - 1) / i * p ^ i) (fun i hi => by
      rcases hi with h | h
      · rw [scx_lo m x (by omega)]; simp
      · rw [scx_hi m x (by omega)]; simp)]
    simp only [T, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [mul_sub, Finset.mul_sum, mul_comm c]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : p ^ j = p ^ (m - 1) * p ^ ((j:ℤ) - m + 1) := by
      rw [show ((j:ℤ) - m + 1) = (j:ℤ) - ((m - 1 : ℕ) : ℤ) by omega, zpow_sub₀ hp, zpow_natCast, zpow_natCast]; field_simp
    rw [this, add_sub_cancel_right]; push_cast; ring
  have hTS : X * derivative T - C ((m:ℂ) - 1) * T = Sp m x := by
    have mon : ∀ (a : ℂ) (j : ℕ), X * derivative (C a * X ^ j) - C ((m:ℂ) - 1) * (C a * X ^ j) = C (a * ((j:ℂ) - m + 1)) * X ^ j := by
      intro a j
      rw [derivative_C_mul_X_pow]
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp only [Nat.cast_zero, mul_zero, C_0, zero_mul, pow_zero, mul_one, zero_sub]; rw [← C_mul, ← C_neg]; congr 1; ring
      · have : (X:ℂ[X]) ^ j = X ^ (j - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel h0]
        rw [this]; simp only [C_mul, C_add, C_sub, C_1]; ring
    simp only [T, derivative_sub, derivative_sum, mul_sub, Finset.mul_sum]
    have e : ∀ A B A' B' : ℂ[X], A - B - (A' - B') = (A - A') - (B - B') := fun _ _ _ _ => by ring
    rw [e, ← Finset.sum_sub_distrib, mon, Finset.sum_congr rfl fun j _ => mon _ j]
    have h0 : ((m - 1 : ℕ) : ℂ) - m + 1 = 0 := by push_cast [Nat.cast_sub hm]; ring
    rw [h0, mul_zero, C_0, zero_mul, sub_zero]
    unfold Sp
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j + 1 = m
    · have : (j:ℤ) - m = -1 := by omega
      rw [this, hsc1]; simp
    · have : ((j:ℂ) - m + 1) ≠ 0 := fun h0 => hj (by have : ((j + 1 : ℕ) : ℂ) = (m : ℕ) := by push_cast; linear_combination h0
                                                     exact_mod_cast this)
      rw [div_mul_cancel₀ _ this]
  have hSpc : (Sp m x).coeff (n * m) = 1 := by
    rw [Sp_coeff, if_pos le_rfl, show ((n * m : ℕ) : ℤ) - m = (m * (n - 1) : ℕ) by omega]
    unfold scx; rw [if_pos (by omega), bb_top hn]
  have hSp0 : Sp m x ≠ 0 := fun h0 => by rw [h0] at hSpc; simp at hSpc
  have hT0 : T ≠ 0 := fun h0 => hSp0 (by rw [← hTS, h0]; simp)
  have hTd : T.natDegree ≤ n * m := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_) ?_)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hj; omega)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hSpd : n * m ≤ (Sp m x).natDegree := le_natDegree_of_ne_zero (by rw [hSpc]; exact one_ne_zero)
  have hSpr : Multiset.card (Sp m x).roots = (Sp m x).natDegree := (IsAlgClosed.splits (Sp m x)).natDegree_eq_card_roots.symm
  have hsq := Sp_sq hn hS
  have hroot : ∀ ζ, (Sp m x).eval ζ = 0 → ∃ k, ζ ^ 2 = x k ^ 2 := by
    intro ζ hζ
    have h2 := congrArg (eval ζ) hsq
    rw [eval_pow, hζ, eval_prod, zero_pow two_ne_zero] at h2
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h2.symm
    refine ⟨k, ?_⟩
    have := pow_eq_zero_iff (by omega) |>.1 (by simpa using hk : (ζ ^ 2 - x k ^ 2) ^ m = 0)
    exact sub_eq_zero.1 this
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra hc; push Not at hc; exact hx0 (funext hc)
  have hle : (Sp m x).roots + {x l} ≤ T.roots := by
    rw [Multiset.le_iff_count]
    intro ζ
    rw [Multiset.count_add, count_roots, count_roots, Multiset.count_singleton]
    by_cases hζ : (Sp m x).eval ζ = 0
    · obtain ⟨k, hk⟩ := hroot ζ hζ
      by_cases h0 : ζ = 0
      · subst h0
        have hxk : x k = 0 := by
          rw [zero_pow two_ne_zero] at hk; exact pow_eq_zero_iff two_ne_zero |>.1 hk.symm
        have hc : c = 0 := by rw [← (h k).1, hxk, mul_zero, Pr_zero]
        have hz : ∀ j, j < m → scx m x ((j:ℤ) - m) = 0 := fun j hj => by
          unfold scx; rw [if_neg (by omega), aa_zero m x _ ⟨k, hxk⟩]
        have hd : X ^ m ∣ T := by
          simp only [T, hc, C_0, zero_mul, sub_zero]
          refine Finset.dvd_sum fun j _ => ?_
          by_cases hj : j < m
          · rw [hz j hj]; simp
          · exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
        rw [if_neg (fun h => hl h.symm), add_zero, ← hTS, order_zero hm hT0 hd]
      · have hTz : T.eval ζ = 0 := by
          rw [hTe ζ h0]
          have : Pr (MM n m) (scx m x) ζ = c := by
            rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h2 | h2
            · rw [h2, ← (h k).1, one_mul]
            · rw [h2, ← (h k).2, neg_one_mul]
          rw [this, sub_self, mul_zero]
        rw [← order_step hT0 (by rw [hTS]; exact hSp0) h0 hTz, hTS]
        split_ifs <;> omega
    · have hne : ζ ≠ x l := by
        rintro rfl
        apply hζ
        have h2 := congrArg (eval (x l)) hsq
        rw [eval_pow, eval_prod, Finset.prod_eq_zero (Finset.mem_univ l) (by simp; omega)] at h2
        exact pow_eq_zero_iff two_ne_zero |>.1 h2
      rw [if_neg hne, rootMultiplicity_eq_zero hζ]; omega
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add, Multiset.card_singleton, hSpr] at hcard
  have := card_roots' T
  omega

end PLZ1
