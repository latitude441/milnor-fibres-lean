/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootSqOfAbs

@[expose] public section

/-!
# The coefficients of the square root of `∏ (p² - x_k²)^m`

HAND PROOF.
1. (`sq1_sq`, `ser_sq`, `ser_even`) `(1 + X)^(1/2)` is the binomial series, and its square is `1 + X`. So `ser m = ((1 + X)^(1/2) (1 - X)^(1/2))^m` has the square `(1 - X²)^m`, the constant term 1, and it is even.
2. (`useries_sq`, `vseries_sq`) So `∏_k ser(x_k q)` has the square `∏ (1 - x_k² q²)^m`, and, if all `x_k ≠ 0`, `∏_k x_k^m ser(q/x_k)` has the square `∏ (x_k² - q²)^m`. These are the expansions at infinity and at zero.
3. (`trunc_sq`) If a series `u` has a square that is a polynomial `E`, the square of the truncation of `u` before the degree `M + 1` is `E` plus a multiple of `X^(M+1)`.
4. (`isF_uc`, `isF_vc`, `isF_vv`) The coefficient number `i` of the first series is a form of degree `i` in `x`. The coefficient number `i ≤ m` of the second series is a form of degree `nm - i`, and the product of two coefficients with `i + j ≤ 2m` is a form of degree `2nm - i - j`: in each monomial the powers of `1/x_k` are at most the powers of `x_k` (`coeff_v`).
5. (`vc_zero`, `vv_zero`) If some `x_k = 0` and `i < m` (or `i + j < 2m`), each monomial contains `x_k`, so the value is `0`.
6. (`uc_sact`, `vv_sact`, `vc_sact_sq`) A permutation of the `x_k` permutes the factors. A change of signs does not change the first series, because `ser` is even, and it multiplies the second one by `±1`. So the first coefficients, the products of two second coefficients, and the squares of the second coefficients are invariant. For points with some `x_k = 0` this follows by continuity.
7. (`uc_odd`) With all signs changed, step 4 gives `(-1)^i u_i = u_i`. So the odd coefficients are `0`.

FIDELITY. This is a support file. It states no printed result.
-/

open Set Filter Topology

namespace DNPOS

/-- `(1 + X)^(1/2)`. -/
noncomputable def sq1 : PowerSeries ℂ := PowerSeries.binomialSeries ℂ (1 / 2 : ℚ)

theorem sq1_sq : sq1 ^ 2 = 1 + PowerSeries.X := by
  unfold sq1
  rw [sq, ← PowerSeries.binomialSeries_add]
  have := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℂ) 1
  norm_num at this ⊢
  exact this

/-- `(1 - X^2)^(m/2)`. -/
noncomputable def ser (m : ℕ) : PowerSeries ℂ := (sq1 * PowerSeries.rescale (-1) sq1) ^ m

theorem ser_sq (m : ℕ) : ser m ^ 2 = (1 - PowerSeries.X ^ 2) ^ m := by
  unfold ser
  rw [← pow_mul, mul_comm m 2, pow_mul, mul_pow, ← map_pow, sq1_sq]
  congr 1
  simp [PowerSeries.rescale_X]; ring

theorem ser_const (m : ℕ) : PowerSeries.constantCoeff (ser m) = 1 := by
  have h : PowerSeries.constantCoeff sq1 = 1 := by unfold sq1; simp
  unfold ser
  rw [map_pow, map_mul, h, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  simp

theorem ser_even (m : ℕ) : PowerSeries.rescale (-1) (ser m) = ser m := by
  unfold ser
  rw [map_pow, map_mul, PowerSeries.rescale_rescale]
  norm_num
  rw [mul_comm]

theorem rescale_ser (m : ℕ) (x s : ℂ) (hs : s = 1 ∨ s = -1) : PowerSeries.rescale (s * x) (ser m) = PowerSeries.rescale x (ser m) := by
  rcases hs with rfl | rfl
  · rw [one_mul]
  · conv_rhs => rw [← ser_even, PowerSeries.rescale_rescale]
    try rw [mul_comm]

variable {n : ℕ}

/-- The series at infinity: `∏ (1 - x_k² q²)^(m/2)`. -/
noncomputable def useries (m : ℕ) (x : Fin n → ℂ) : PowerSeries ℂ := ∏ k, PowerSeries.rescale (x k) (ser m)

/-- The series at zero: `∏ x_k^m (1 - q²/x_k²)^(m/2)`. -/
noncomputable def vseries (m : ℕ) (x : Fin n → ℂ) : PowerSeries ℂ := ∏ k, PowerSeries.C (x k ^ m) * PowerSeries.rescale (x k)⁻¹ (ser m)

open Polynomial in
noncomputable def Eu (m : ℕ) (x : Fin n → ℂ) : ℂ[X] := ∏ k, (1 - C (x k ^ 2) * X ^ 2) ^ m

open Polynomial in
noncomputable def Ev (m : ℕ) (x : Fin n → ℂ) : ℂ[X] := ∏ k, (C (x k ^ 2) - X ^ 2) ^ m

theorem rescale_ser_sq (m : ℕ) (a : ℂ) : PowerSeries.rescale a (ser m) ^ 2 = (1 - PowerSeries.C (a ^ 2) * PowerSeries.X ^ 2) ^ m := by
  rw [← map_pow, ser_sq, map_pow, map_sub, map_one, map_pow, PowerSeries.rescale_X, mul_pow, map_pow]

theorem useries_sq (m : ℕ) (x : Fin n → ℂ) : useries m x ^ 2 = (Eu m x : PowerSeries ℂ) := by
  unfold useries Eu
  rw [← Finset.prod_pow]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [rescale_ser_sq]
  simp

theorem vseries_sq (m : ℕ) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) : vseries m x ^ 2 = (Ev m x : PowerSeries ℂ) := by
  unfold vseries Ev
  rw [← Finset.prod_pow]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [mul_pow, rescale_ser_sq, ← map_pow, ← pow_mul, mul_comm m 2, pow_mul, map_pow, ← mul_pow]
  have h1 : PowerSeries.C (x k ^ 2) * PowerSeries.C ((x k)⁻¹ ^ 2) = (1 : PowerSeries ℂ) := by
    rw [← map_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (hx k)), map_one]
  have h2 : PowerSeries.C (x k ^ 2) * (1 - PowerSeries.C ((x k)⁻¹ ^ 2) * PowerSeries.X ^ 2) = PowerSeries.C (x k ^ 2) - PowerSeries.X ^ 2 := by
    rw [mul_sub, ← mul_assoc, h1]; ring
  rw [h2]
  simp

theorem useries_const (m : ℕ) (x : Fin n → ℂ) : PowerSeries.constantCoeff (useries m x) = 1 := by
  unfold useries
  rw [map_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, ser_const]

theorem vseries_const (m : ℕ) (x : Fin n → ℂ) : PowerSeries.constantCoeff (vseries m x) = ∏ k, x k ^ m := by
  unfold vseries
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_mul, PowerSeries.constantCoeff_C]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.rescale _ _), PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, ser_const, mul_one]

theorem trunc_sq (u : PowerSeries ℂ) (E : Polynomial ℂ) (h : u ^ 2 = (E : PowerSeries ℂ)) (M : ℕ) :
    ∃ R : Polynomial ℂ, PowerSeries.trunc (M + 1) u ^ 2 = E + Polynomial.X ^ (M + 1) * R := by
  have h1 : Polynomial.X ^ (M + 1) ∣ PowerSeries.trunc (M + 1) u ^ 2 - E := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, sub_eq_zero, ← Polynomial.coeff_coe E, ← h, sq, sq, Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega), ite_eq_left (by omega)]
  obtain ⟨R, hR⟩ := h1
  exact ⟨R, by rw [← hR]; ring⟩

/-- `f` is a form of degree `D` on `ℂⁿ`. -/
def IsF (D : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous D ∧ ∀ x, f x = MvPolynomial.eval x P

theorem IsF.add {D : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : IsF D f) (hg : IsF D g) : IsF D fun x => f x + g x := by
  obtain ⟨P, h1, h2⟩ := hf; obtain ⟨Q, h3, h4⟩ := hg
  exact ⟨P + Q, h1.add h3, fun x => by simp only [map_add, h2, h4]⟩

theorem IsF.mul {D D' : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : IsF D f) (hg : IsF D' g) : IsF (D + D') fun x => f x * g x := by
  obtain ⟨P, h1, h2⟩ := hf; obtain ⟨Q, h3, h4⟩ := hg
  exact ⟨P * Q, h1.mul h3, fun x => by simp only [map_mul, h2, h4]⟩

theorem IsF.zero (D : ℕ) : IsF D fun _ : Fin n → ℂ => 0 := ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun x => by simp⟩

theorem IsF.const (a : ℂ) : IsF 0 fun _ : Fin n → ℂ => a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _, fun x => by simp⟩

theorem IsF.smul {D : ℕ} (a : ℂ) {f : (Fin n → ℂ) → ℂ} (hf : IsF D f) : IsF D fun x => a * f x := by
  have := (IsF.const (n := n) a).mul hf; rwa [zero_add] at this

theorem IsF.var (k : Fin n) : IsF 1 fun x : Fin n → ℂ => x k := ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X _ _, fun x => by simp⟩

theorem IsF.pow {D : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsF D f) (j : ℕ) : IsF (D * j) fun x => f x ^ j := by
  obtain ⟨P, h1, h2⟩ := hf
  exact ⟨P ^ j, h1.pow j, fun x => by simp only [map_pow, h2]⟩

theorem IsF.sum {D : ℕ} {α : Type*} (s : Finset α) (f : α → (Fin n → ℂ) → ℂ) (hf : ∀ i ∈ s, IsF D (f i)) : IsF D fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsF.zero D
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsF.prod {α : Type*} (s : Finset α) (D : α → ℕ) (f : α → (Fin n → ℂ) → ℂ) (hf : ∀ i ∈ s, IsF (D i) (f i)) :
    IsF (∑ i ∈ s, D i) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsF.const (n := n) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsF.congr_deg {D D' : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsF D f) (h : D = D') : IsF D' f := h ▸ hf

theorem IsF.continuous {D : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsF D f) : Continuous f := by
  obtain ⟨P, _, h2⟩ := hf
  have : f = fun x => MvPolynomial.eval x P := funext h2
  rw [this]; exact MvPolynomial.continuous_eval P

theorem IsF.smul_apply {D : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsF D f) (t : ℂ) (x : Fin n → ℂ) : f (fun k => t * x k) = t ^ D * f x := by
  obtain ⟨P, h1, h2⟩ := hf
  rw [h2, h2, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h3 : ∑ k, d k = D := by
    have := h1 (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h3]
  ring

/-- The coefficients of `useries`. -/
noncomputable def uc (m i : ℕ) (x : Fin n → ℂ) : ℂ := PowerSeries.coeff i (useries m x)

theorem isF_uc (m i : ℕ) : IsF i (uc (n := n) m i) := by
  have h : ∀ x : Fin n → ℂ, uc m i x = ∑ l ∈ Finset.univ.finsuppAntidiag i, ∏ k, x k ^ l k * PowerSeries.coeff (l k) (ser m) := by
    intro x
    unfold uc useries
    rw [PowerSeries.coeff_prod]
    refine Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_rescale]
  have h2 : uc (n := n) m i = fun x => ∑ l ∈ Finset.univ.finsuppAntidiag i, ∏ k, x k ^ l k * PowerSeries.coeff (l k) (ser m) := funext h
  rw [h2]
  refine IsF.sum _ _ fun l hl => ?_
  refine (IsF.prod Finset.univ (fun k => 1 * l k + 0) _ fun k _ => ((IsF.var k).pow (l k)).mul (IsF.const _)).congr_deg ?_
  simpa using (Finset.mem_finsuppAntidiag.1 hl).1

/-- The coefficients of `vseries`, in the range where they are polynomials. -/
noncomputable def vc (m i : ℕ) (x : Fin n → ℂ) : ℂ :=
  ∑ l ∈ Finset.univ.finsuppAntidiag i, ∏ k, x k ^ (m - l k) * PowerSeries.coeff (l k) (ser m)

/-- The product of two coefficients of `vseries`, in the range where it is a polynomial. -/
noncomputable def vv (m i j : ℕ) (x : Fin n → ℂ) : ℂ :=
  ∑ l ∈ Finset.univ.finsuppAntidiag i, ∑ l' ∈ Finset.univ.finsuppAntidiag j,
    ∏ k, x k ^ (2 * m - (l k + l' k)) * (PowerSeries.coeff (l k) (ser m) * PowerSeries.coeff (l' k) (ser m))

theorem le_of_antidiag {i : ℕ} {l : Fin n →₀ ℕ} (hl : l ∈ Finset.univ.finsuppAntidiag i) (k : Fin n) : l k ≤ i := by
  have := (Finset.mem_finsuppAntidiag.1 hl).1
  rw [← this]; exact Finset.single_le_sum (f := fun k => l k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem coeff_v (m : ℕ) {x : ℂ} (hx : x ≠ 0) {l : ℕ} (hl : l ≤ m) :
    PowerSeries.coeff l (PowerSeries.C (x ^ m) * PowerSeries.rescale x⁻¹ (ser m)) = x ^ (m - l) * PowerSeries.coeff l (ser m) := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, ← mul_assoc, inv_pow]
  congr 1
  rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx), ← pow_add]; congr 1; omega

theorem vc_eq (m i : ℕ) (hi : i ≤ m) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) : vc m i x = PowerSeries.coeff i (vseries m x) := by
  unfold vc vseries
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_congr rfl fun l hl => Finset.prod_congr rfl fun k _ => ?_
  rw [coeff_v m (hx k) ((le_of_antidiag hl k).trans hi)]

theorem vv_eq (m i j : ℕ) (hi : i + j ≤ 2 * m) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) :
    vv m i j x = PowerSeries.coeff i (vseries m x) * PowerSeries.coeff j (vseries m x) := by
  unfold vv vseries
  rw [PowerSeries.coeff_prod, PowerSeries.coeff_prod, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l' hl' => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 := le_of_antidiag hl k
  have h2 := le_of_antidiag hl' k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  have h3 : x k ^ (2 * m - (l k + l' k)) = x k ^ m * (x k)⁻¹ ^ l k * (x k ^ m * (x k)⁻¹ ^ l' k) := by
    rw [inv_pow, inv_pow, show x k ^ m * (x k ^ l k)⁻¹ * (x k ^ m * (x k ^ l' k)⁻¹) = x k ^ (2 * m) / x k ^ (l k + l' k) by
      rw [pow_add, two_mul, pow_add]; field_simp]
    rw [eq_div_iff (pow_ne_zero _ (hx k)), ← pow_add]; congr 1; omega
  rw [h3]; ring

theorem vc_zero (m i : ℕ) (hi : i < m) (x : Fin n → ℂ) (hx : ∃ k, x k = 0) : vc m i x = 0 := by
  obtain ⟨k, hk⟩ := hx
  refine Finset.sum_eq_zero fun l hl => Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have := le_of_antidiag hl k
  rw [hk, zero_pow (by omega), zero_mul]

theorem vv_zero (m i j : ℕ) (hi : i + j < 2 * m) (x : Fin n → ℂ) (hx : ∃ k, x k = 0) : vv m i j x = 0 := by
  obtain ⟨k, hk⟩ := hx
  refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun l' hl' => Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have := le_of_antidiag hl k
  have := le_of_antidiag hl' k
  rw [hk, zero_pow (by omega), zero_mul]

theorem isF_vc (m i : ℕ) (hi : i ≤ m) : IsF (n * m - i) (vc (n := n) m i) := by
  unfold vc
  refine IsF.sum _ _ fun l hl => ?_
  refine (IsF.prod Finset.univ (fun k => 1 * (m - l k) + 0) _ fun k _ => ((IsF.var k).pow (m - l k)).mul (IsF.const _)).congr_deg ?_
  have h1 := (Finset.mem_finsuppAntidiag.1 hl).1
  have h2 : ∑ k, (m - l k) + ∑ k, l k = n * m := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel ((le_of_antidiag hl k).trans hi)]; simp
  simp only [one_mul, add_zero]
  change ∑ k, l k = i at h1
  omega

theorem isF_vv (m i j : ℕ) (hi : i + j ≤ 2 * m) : IsF (n * (2 * m) - (i + j)) (vv (n := n) m i j) := by
  unfold vv
  refine IsF.sum _ _ fun l hl => IsF.sum _ _ fun l' hl' => ?_
  refine (IsF.prod Finset.univ (fun k => 1 * (2 * m - (l k + l' k)) + 0) _ fun k _ => ((IsF.var k).pow (2 * m - (l k + l' k))).mul (IsF.const _)).congr_deg ?_
  have h1 := (Finset.mem_finsuppAntidiag.1 hl).1
  have h1' := (Finset.mem_finsuppAntidiag.1 hl').1
  change ∑ k, l k = i at h1
  change ∑ k, l' k = j at h1'
  have h2 : ∑ k, (2 * m - (l k + l' k)) + ∑ k, (l k + l' k) = n * (2 * m) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (by
      have := le_of_antidiag hl k; have := le_of_antidiag hl' k; omega)]; simp
  rw [Finset.sum_add_distrib] at h2
  simp only [one_mul, add_zero]
  omega

/-- The action of a signed permutation. -/
def sact (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun k => s k * x (τ k)

theorem useries_sact (m : ℕ) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    useries m (sact τ s x) = useries m x := by
  unfold useries sact
  simp only [rescale_ser m _ _ (hs _)]
  exact Equiv.prod_comp τ fun k => PowerSeries.rescale (x k) (ser m)

theorem vseries_sact (m : ℕ) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    vseries m (sact τ s x) = PowerSeries.C (∏ k, s k ^ m) * vseries m x := by
  unfold vseries sact
  rw [map_prod, ← Equiv.prod_comp τ fun k => PowerSeries.C (x k ^ m) * PowerSeries.rescale (x k)⁻¹ (ser m), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 : (s k * x (τ k))⁻¹ = s k * (x (τ k))⁻¹ := by
    rw [mul_inv]; rcases hs k with h | h <;> rw [h] <;> norm_num
  rw [h1, rescale_ser m _ _ (hs k), mul_pow, map_mul, mul_assoc]

theorem uc_sact (m i : ℕ) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    uc m i (sact τ s x) = uc m i x := by unfold uc; rw [useries_sact m τ hs]

theorem dense_ne : Dense {x : Fin n → ℂ | ∀ k, x k ≠ 0} := by
  have := dense_pi (univ : Set (Fin n)) (s := fun _ => ({0}ᶜ : Set ℂ)) fun _ _ => dense_compl_singleton 0
  convert this using 1
  ext x; simp

theorem continuous_sact (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ) : Continuous (sact τ s) := by unfold sact; fun_prop

theorem sign_sq (m : ℕ) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) : (∏ k, s k ^ m) ^ 2 = 1 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun k _ => ?_
  rcases hs k with h | h <;> rw [h]
  · simp
  · rw [← pow_mul, mul_comm, pow_mul]; simp

theorem sact_ne {τ : Equiv.Perm (Fin n)} {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) {x : Fin n → ℂ} (hx : ∀ k, x k ≠ 0) (k : Fin n) :
    sact τ s x k ≠ 0 := mul_ne_zero (by rcases hs k with h | h <;> rw [h] <;> norm_num) (hx _)

theorem vv_sact (m i j : ℕ) (hi : i + j ≤ 2 * m) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    vv m i j (sact τ s x) = vv m i j x := by
  have hc := (isF_vv (n := n) m i j hi).continuous
  refine congrFun (Continuous.ext_on dense_ne (hc.comp (continuous_sact τ s)) hc fun x hx => ?_) x
  show vv m i j (sact τ s x) = vv m i j x
  rw [vv_eq m i j hi _ (sact_ne hs hx), vv_eq m i j hi _ hx, vseries_sact m τ hs, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  linear_combination (PowerSeries.coeff i (vseries m x) * PowerSeries.coeff j (vseries m x)) * sign_sq m hs

theorem vc_sact_sq (m i : ℕ) (hi : i ≤ m) (τ : Equiv.Perm (Fin n)) {s : Fin n → ℂ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
    vc m i (sact τ s x) ^ 2 = vc m i x ^ 2 := by
  have hc := (isF_vc (n := n) m i hi).continuous
  refine congrFun (Continuous.ext_on dense_ne ((hc.comp (continuous_sact τ s)).pow 2) (hc.pow 2) fun x hx => ?_) x
  show vc m i (sact τ s x) ^ 2 = vc m i x ^ 2
  rw [vc_eq m i hi _ (sact_ne hs hx), vc_eq m i hi _ hx, vseries_sact m τ hs, PowerSeries.coeff_C_mul]
  linear_combination (PowerSeries.coeff i (vseries m x)) ^ 2 * sign_sq m hs

theorem uc_odd (m : ℕ) {i : ℕ} (hi : Odd i) (x : Fin n → ℂ) : uc m i x = 0 := by
  have h1 := uc_sact m i (Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl) x
  have h2 := (isF_uc (n := n) m i).smul_apply (-1) x
  have h3 : sact (Equiv.refl _) (fun _ => -1) x = fun k => -1 * x k := rfl
  rw [h3, h2, hi.neg_one_pow] at h1
  linear_combination (-1 / 2 : ℂ) * h1

end DNPOS
