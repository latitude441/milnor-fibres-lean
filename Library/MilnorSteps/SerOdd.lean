/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.UpComplNull

@[expose] public section

/-!
# The form `A_1`, from the differences of the values of the primitive at the zeros

HAND PROOF. (1) The power series `ser m` is even, so its odd coefficients are 0 (`ser_odd`). (2) `Wq` is a coefficient of a product of such series with powers of the `x_k`. So it is a polynomial in `x`, homogeneous of degree `(n-1)(m-1)`: count the powers in each term (`isF_Wq`). It replaces the quotient in the formula for the negative powers of `p`, by the identity `Wq_vc` for the products. (3) For odd `m` and an even index a signed permutation only permutes the `Wq` (`Wq_sact`): all the exponents that occur are even. (4) `Bq` is the value of the primitive at `± x_i`; it is homogeneous of degree
`m(n-1) + 1` (`isF_Bq`), and a signed permutation permutes the values with the signs (`Bq_sact`). (5) `A1` is the sum of the squares of all differences of these values. By (4) it is homogeneous of degree `2m(n-1) + 2` and invariant under the signed permutations (`A1_sact`).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set Filter Topology DNPOS

variable {n : ℕ}

/-- the coefficients of `x_i^(k+1) a_k / (i^(nm) ∏ x_l)`, `k = i₀ - m ≤ -2`, a polynomial in `x` -/
noncomputable def Wq (m i₀ : ℕ) (i : Fin n) (x : Fin n → ℂ) : ℂ :=
  PowerSeries.coeff i₀ (∏ k, PowerSeries.mk fun l => x k ^ ((if k = i then i₀ else m - 1) - l) * PowerSeries.coeff l (ser m))

theorem ser_odd (m : ℕ) {l : ℕ} (hl : Odd l) : PowerSeries.coeff l (ser m) = 0 := by
  have h := congrArg (PowerSeries.coeff l) (ser_even m)
  rw [PowerSeries.coeff_rescale, hl.neg_one_pow] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem Wq_eq (m i₀ : ℕ) (i : Fin n) (x : Fin n → ℂ) : Wq m i₀ i x =
    ∑ l ∈ Finset.univ.finsuppAntidiag i₀, ∏ k, x k ^ ((if k = i then i₀ else m - 1) - l k) * PowerSeries.coeff (l k) (ser m) := by
  unfold Wq
  rw [PowerSeries.coeff_prod]
  exact Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun k _ => by rw [PowerSeries.coeff_mk]

theorem isF_Wq {m i₀ : ℕ} (h : i₀ ≤ m - 1) (i : Fin n) : IsF ((n - 1) * (m - 1)) (Wq (n := n) m i₀ i) := by
  have h2 : Wq (n := n) m i₀ i = fun x => ∑ l ∈ Finset.univ.finsuppAntidiag i₀, ∏ k, x k ^ ((if k = i then i₀ else m - 1) - l k) * PowerSeries.coeff (l k) (ser m) := funext (Wq_eq m i₀ i)
  rw [h2]
  refine IsF.sum _ _ fun l hl => ?_
  refine (IsF.prod Finset.univ (fun k => 1 * ((if k = i then i₀ else m - 1) - l k) + 0) _ fun k _ => ((IsF.var k).pow _).mul (IsF.const _)).congr_deg ?_
  have h1 : ∑ k, l k = i₀ := (Finset.mem_finsuppAntidiag.1 hl).1
  have h3 : ∑ k, ((if k = i then i₀ else m - 1) - l k) + ∑ k, l k = i₀ + (n - 1) * (m - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (by
      have := le_of_antidiag hl k; split_ifs <;> omega)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, Finset.sum_congr rfl (g := fun _ => m - 1) fun k hk => if_neg (Finset.ne_of_mem_erase hk)]
    simp
  simp only [one_mul, add_zero]
  omega

theorem Wq_sact {m i₀ : ℕ} (hm : Odd m) (hi : Even i₀) (i : Fin n) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    Wq m i₀ i (sact τ s x) = Wq m i₀ (τ i) x := by
  unfold Wq
  congr 1
  rw [← Equiv.prod_comp τ fun k => PowerSeries.mk fun l => x k ^ ((if k = τ i then i₀ else m - 1) - l) * PowerSeries.coeff l (ser m)]
  refine Finset.prod_congr rfl fun k _ => ?_
  ext l
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rcases Nat.even_or_odd l with hl | hl
  · congr 1
    unfold sact
    have he : Even ((if k = i then i₀ else m - 1) - l) := by
      have h1 : Even (m - 1) := by obtain ⟨a, ha⟩ := hm; exact ⟨a, by omega⟩
      obtain ⟨a, ha⟩ := hi; obtain ⟨b, hb⟩ := h1; obtain ⟨c, hc⟩ := hl
      split_ifs
      · exact ⟨a - c, by omega⟩
      · exact ⟨b - c, by omega⟩
    rw [mul_pow]
    rcases hs k with h | h <;> rw [h] <;> simp [he.neg_one_pow]
  · rw [ser_odd m hl, mul_zero, mul_zero]

theorem Wq_vc {m i₀ : ℕ} (hm : 1 ≤ m) (h : i₀ ≤ m - 1) (i : Fin n) (x : Fin n → ℂ) :
    (∏ k, x k) * Wq m i₀ i x * x i ^ (m - 1) = vc m i₀ x * x i ^ i₀ := by
  rw [Wq_eq, vc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : ∀ j : ℕ, x i ^ j = ∏ k, if k = i then x k ^ j else 1 := fun j => by
    rw [Finset.prod_ite_eq' Finset.univ i]; simp
  rw [e, e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 := le_of_antidiag hl k
  by_cases hk : k = i
  · simp only [if_pos hk]
    have : x k * x k ^ (i₀ - l k) * x k ^ (m - 1) = x k ^ (m - l k) * x k ^ i₀ := by
      rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
    linear_combination (PowerSeries.coeff (l k) (ser m)) * this
  · simp only [if_neg hk, mul_one]
    have : x k * x k ^ (m - 1 - l k) = x k ^ (m - l k) := by
      rw [← pow_succ']; congr 1; omega
    linear_combination (PowerSeries.coeff (l k) (ser m)) * this

/-- the value `B(± x_i)`, with `∏ x_l` replaced by the symmetric polynomial `i^(-n) [q^n] ∏ (1 - x_l² q²)^(1/2)` of the squares -/
noncomputable def Bq (m : ℕ) (i : Fin n) (s : ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m * (n - 1) + 1), (s ^ (k + 1) / (k + 1)) * (uc m (m * (n - 1) - k) x * x i ^ (k + 1)) +
  ∑ i₀ ∈ Finset.range (m - 1), (if Even i₀ then I ^ (n * (m - 1)) / ((i₀:ℂ) - m + 1) else 0) * (uc 1 n x * Wq m i₀ i x)

/-- the form `A_1` -/
noncomputable def A1 (m : ℕ) (x : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ l, (((Bq m i 1 x - Bq m l 1 x) ^ 2 + (Bq m i 1 x - Bq m l (-1) x) ^ 2) + ((Bq m i (-1) x - Bq m l 1 x) ^ 2 + (Bq m i (-1) x - Bq m l (-1) x) ^ 2))

theorem isF_Bq (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) (i : Fin n) (s : ℂ) : IsF (m * (n - 1) + 1) (Bq (n := n) m i s) := by
  unfold Bq
  refine (IsF.sum _ _ fun k hk => ?_).add (IsF.sum _ _ fun i₀ hi => ?_)
  · have hk' : k < m * (n - 1) + 1 := Finset.mem_range.1 hk
    exact (IsF.smul _ ((isF_uc m _).mul ((IsF.var i).pow (k + 1)))).congr_deg (by omega)
  · have hi' : i₀ < m - 1 := Finset.mem_range.1 hi
    refine (IsF.smul _ ((isF_uc 1 n).mul (isF_Wq (by omega) i))).congr_deg ?_
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    simp; ring

theorem isF_A1 (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) : IsF (2 * (m * (n - 1)) + 2) (A1 (n := n) m) := by
  have hneg : ∀ {D : ℕ} {f g : (Fin n → ℂ) → ℂ}, IsF D f → IsF D g → IsF D fun x => f x - g x := by
    intro D f g hf hg
    have := hf.add (IsF.smul (-1) hg)
    convert this using 2; ring
  have h2 : ∀ i l s t, IsF (2 * (m * (n - 1)) + 2) fun x : Fin n → ℂ => (Bq m i s x - Bq m l t x) ^ 2 := fun i l s t =>
    ((hneg (isF_Bq hn hm i s) (isF_Bq hn hm l t)).pow 2).congr_deg (by ring)
  unfold A1
  exact IsF.sum _ _ fun i _ => IsF.sum _ _ fun l _ => ((h2 _ _ _ _).add (h2 _ _ _ _)).add ((h2 _ _ _ _).add (h2 _ _ _ _))

/-- a signed permutation exchanges the values `B(± x_i)` -/
theorem Bq_sact {m : ℕ} (hm : Odd m) (i : Fin n) (t : ℂ) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    Bq m i t (sact τ s x) = Bq m (τ i) (t * s i) x := by
  unfold Bq
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [uc_sact m _ τ hs]; unfold sact; rw [mul_pow, mul_pow]; ring
  · refine Finset.sum_congr rfl fun i₀ _ => ?_
    split_ifs with h
    · rw [uc_sact 1 _ τ hs, Wq_sact hm h i τ hs]
    · simp

theorem A1_sact {m : ℕ} (hm : Odd m) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    A1 m (sact τ s x) = A1 m x := by
  unfold A1
  simp only [Bq_sact hm _ _ τ hs]
  rw [← Equiv.sum_comp τ fun i => ∑ l, (((Bq m i 1 x - Bq m l 1 x) ^ 2 + (Bq m i 1 x - Bq m l (-1) x) ^ 2) + ((Bq m i (-1) x - Bq m l 1 x) ^ 2 + (Bq m i (-1) x - Bq m l (-1) x) ^ 2))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ fun l => (((Bq m (τ i) 1 x - Bq m l 1 x) ^ 2 + (Bq m (τ i) 1 x - Bq m l (-1) x) ^ 2) + ((Bq m (τ i) (-1) x - Bq m l 1 x) ^ 2 + (Bq m (τ i) (-1) x - Bq m l (-1) x) ^ 2))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases hs i with h | h <;> rcases hs l with h' | h' <;> rw [h, h'] <;> norm_num <;> ring

end PLZ1
