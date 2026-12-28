/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Example 5.3: good forms of the classical types

From the paper on parking complexes and Milnor fibres of reflection groups. The claims, for each level `m`, with `D = mh + 2`:

(1) Let `W` be the symmetric group `S_N` on the vectors with sum `0` (`h = N`). The coefficient of `T^(mN+2)` in `∏_i (1 - x_i T)^((mN+1)/N)` is a good form.
(2) In the types `B_n` (`h = 2n`) and `D_n` (`h = 2(n-1)`) the number `D` is even, and `Σ x_i^D` is a good form.
(3) In the type `I_2(k)` (`h = k`), with the reflections `(u, v) ↦ (ξ v, ξ⁻¹ u)`, `ξ^k = 1`, the form `uv(u^(mk) + v^(mk))` is good. Its partial derivatives are `v((mk+1) u^(mk) + v^(mk))` and `u(u^(mk) + (mk+1) v^(mk))`, and they have only the common zero `u = v = 0`.

HAND PROOF.
(1) Put `a = (mN+1)/N`, `F = ∏ (1 - x_i T)^a`, `P = [T^D] F`, `D = mN + 2`, and `G_i = F/(1 - x_i T)`. The coefficient of `T^D` in `F` is homogeneous of degree `D` and symmetric. As `∂_i F = -a T G_i`, we have `∂_i P = -a [T^(D-1)] G_i`. From `T F' = -a Σ_i x_i T G_i` and
`Σ_i G_i = N F + Σ_i x_i T G_i` follows `a Σ_i G_i = aN F - T F'`. The coefficient of `T^(D-1)` on the right side is `0`, as `aN = D - 1`. Let `x` have sum `0`, and let `dP_x` vanish on the vectors with sum `0`. Then all `[T^(D-1)] G_i` have one value `c`, and `Nc = 0`; so `c = 0`. The formula
`G_i = F + x_i T G_i` and the sum formula give by induction `[T^n] F = 0` and `[T^n] G_i = 0` for `n ≥ D`, `n ≥ D - 1`. So `F` is a polynomial, and `F^N = ∏ (1 - x_i T)^(mN+1)`. Let `x_j ≠ 0`. The multiplicity of the root `1/x_j` on the left side is a multiple of `N`, and on the right side it is
`(mN+1) · #{i : x_i = x_j}`. As `N` and `mN + 1` are coprime, all `x_i` are equal to `x_j`, and their sum is `N x_j ≠ 0`, a contradiction. So `x = 0`.
(2) `D = 2(mn + 1)` or `D = 2(m(n-1) + 1)`; signs and permutations do not change `Σ x_i^D`; the partial derivatives are `D x_i^(D-1)`.
(3) `ξv · ξ⁻¹u = uv` and `ξ^(mk) = 1`. Let both derivatives vanish, and put `N = mk ≥ 1`. If `v = 0`, the second is `u^(N+1) = 0`; if `u = 0`, the first is `v^(N+1) = 0`. If `uv ≠ 0`, then `(N+1) u^N + v^N = 0` and `u^N + (N+1) v^N = 0`, so `((N+1)² - 1) u^N = 0`, which is false.

FIDELITY. `IsGoodOn E S D P` says that `P` is a good form of degree `D` on the space `E` for the set `S` of linear maps: `P` is homogeneous of degree `D`, each map of `S` carries `E` to `E` and does not change `P` on `E`, and the differential of the restriction of `P` to `E` vanishes at `x` if and only if `x = 0`. In (1) `E`
is the space of the vectors with sum `0` in `ℂ^N`; in (2) and (3) it is the whole space. In (1), (2) `S` is the whole group; in (3) it is the set of the reflections, which generate the group. The power `(1 - xT)^a` with a rational `a` is the binomial series `Σ_k binom(a, k) (-x)^k T^k` (`bin`); `bin_pow` shows that its
`N`-th power is `(1 - xT)^(mN+1)`. The paper gives no proof of (1) and (2); the proofs are here. The statements are for each `m ≥ 0` in (1), (2) and each `m ≥ 1` in (3), and for each `N`, also `N ≤ 1`, `n ≥ 1` for `B_n`, `n ≥ 2` for `D_n`, `k ≥ 1`; the paper has the ranges of the finite irreducible types. The Coxeter numbers are written as
numbers. No other difference from the paper.

READER VERDICTS

* `classical_forms`: SAME as the printed statement 5.3: All three examples, with even D in types B and D and the two printed derivatives in type I_2(k); invariance in I_2(k) is stated for the reflections, which generate the group. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
noncomputable section
namespace MilnorFibres.ClassicalForms
open MvPolynomial (eval pderiv)
open Finset

/-! ### (1) the symmetric group -/
section Sym
variable {N : ℕ}

/-- the exponent `(mN+1)/N` -/
def ex (N m : ℕ) : ℚ := ((m * N + 1 : ℕ) : ℚ) / N

/-- the binomial series of `(1 - x T)^a` in `T`, for a number `a` and an element `x` of a ring `A`: the coefficient of `T^k` is `binom(a, k) (-x)^k` -/
def bin {A : Type} [CommRing A] [Algebra ℚ A] (a : ℚ) (x : A) : PowerSeries A := PowerSeries.mk fun k => algebraMap ℚ A (Ring.choose a k) * (-x) ^ k

/-- the form of (1): the coefficient of `T^(mN+2)` in the product of the `(1 - x_i T)^((mN+1)/N)` -/
def symForm (N m : ℕ) : MvPolynomial (Fin N) ℂ := PowerSeries.coeff (m * N + 2) (∏ i, bin (ex N m) (MvPolynomial.X i : MvPolynomial (Fin N) ℂ))

theorem bin_map {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A'] (f : A →+* A') (a : ℚ) (x : A) :
    PowerSeries.map f (bin a x) = bin a (f x) := by
  ext k; simp [bin, PowerSeries.coeff_map]

theorem bin_eq {A : Type} [CommRing A] [Algebra ℚ A] (a : ℚ) (x : A) : bin a x = PowerSeries.rescale (-x) (PowerSeries.binomialSeries A a) := by
  ext k; simp [bin, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_comm]

/-- `(1 - xT)^a` to the power `n` is `(1 - xT)^d` if `n a = d` -/
theorem bin_pow {A : Type} [CommRing A] [Algebra ℚ A] {a : ℚ} (x : A) {n d : ℕ} (h : (n : ℚ) * a = d) : bin a x ^ n = (1 - PowerSeries.C x * PowerSeries.X) ^ d := by
  have h1 : ∀ n : ℕ, PowerSeries.binomialSeries A a ^ n = PowerSeries.binomialSeries A ((n : ℚ) * a) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring
  have h2 : PowerSeries.binomialSeries A (d : ℚ) = (1 + PowerSeries.X) ^ d := by
    have := PowerSeries.binomialSeries_nat (R := ℚ) (A := A) d
    exact this
  rw [bin_eq, ← map_pow, h1, h, h2, map_pow, map_add, map_one, PowerSeries.rescale_X]
  congr 1; simp [sub_eq_add_neg]

/-- the coefficients: `(k+1) c_(k+1) = -x (a - k) c_k` -/
theorem bin_rec {A : Type} [CommRing A] [Algebra ℚ A] (a : ℚ) (x : A) (k : ℕ) :
    ((k : A) + 1) * PowerSeries.coeff (k + 1) (bin a x) = -x * ((algebraMap ℚ A a - k) * PowerSeries.coeff k (bin a x)) := by
  have h : ((k : ℚ) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose a (k + 1)
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose a k
    rw [descPochhammer_succ_right] at h1
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, nsmul_eq_mul, pow_zero, mul_one, Nat.factorial_succ] at h1 h2
    rw [h2] at h1
    have h3 : (k.factorial : ℚ) ≠ 0 := by positivity
    push_cast at h1
    refine mul_left_cancel₀ h3 ?_
    linear_combination -h1
  have h' := congrArg (algebraMap ℚ A) h
  simp only [map_mul, map_add, map_sub, map_one, map_natCast] at h'
  simp only [bin, PowerSeries.coeff_mk, pow_succ]
  linear_combination (-x) ^ k * (-x) * h'

/-- the derivative in `T`: `(1 - xT) b' = -a x b` -/
theorem bin_der (a : ℚ) (x : ℂ) : (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.derivative (bin a x) = PowerSeries.C (-(a : ℂ) * x) * bin a x := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
  have h := bin_rec (A := ℂ) a x k
  rw [eq_ratCast] at h
  rcases k with _ | k
  · simp at h ⊢; linear_combination h
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast at h ⊢; linear_combination h

/-- the coefficients of `∂b/∂x` -/
def bdx (a : ℚ) (x : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => ((Ring.choose a k : ℚ) : ℂ) * (-(k : ℂ) * (-x) ^ (k - 1))

/-- the derivative in `x`: `(1 - xT) ∂b/∂x = -a T b` -/
theorem bin_dx (a : ℚ) (x : ℂ) : (1 - PowerSeries.C x * PowerSeries.X) * bdx a x = PowerSeries.C (-(a : ℂ)) * (PowerSeries.X * bin a x) := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases k with _ | k
  · simp [bdx]
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have h := bin_rec (A := ℂ) a 1 k
  simp only [bin, bdx, PowerSeries.coeff_mk, eq_ratCast] at h ⊢
  generalize ((Ring.choose a (k + 1) : ℚ) : ℂ) = c1 at h ⊢
  generalize ((Ring.choose a k : ℚ) : ℂ) = c0 at h ⊢
  have h0 : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : ((k : ℂ) + 1) * c1 = ((a : ℂ) - k) * c0 := by
    refine mul_left_cancel₀ h0 ?_
    rw [pow_succ] at h; linear_combination -h
  rcases k with _ | k
  · simp at h1 ⊢; linear_combination h1
  · push_cast at h1 ⊢
    rw [pow_succ]
    linear_combination -((-x) ^ k * (-x)) * h1

theorem lin_ne (x : ℂ) : (1 - PowerSeries.C x * PowerSeries.X : PowerSeries ℂ) ≠ 0 := fun h => by
  have := congrArg PowerSeries.constantCoeff h
  simp at this

/-- `(1 - xT)^a = (1 - xT) (1 - xT)^(a-1)` -/
theorem bin_step (a : ℚ) (x : ℂ) : bin a x = (1 - PowerSeries.C x * PowerSeries.X) * bin (a - 1) x := by
  have h1 : bin a x = bin 1 x * bin (a - 1) x := by
    rw [bin_eq, bin_eq, bin_eq, ← map_mul, ← PowerSeries.binomialSeries_add]; congr 2; ring
  have h2 : bin (1 : ℚ) x = (1 - PowerSeries.C x * PowerSeries.X) := by
    have := bin_pow (a := 1) x (n := 1) (d := 1) (by norm_num)
    rwa [pow_one, pow_one] at this
  rw [h1, h2]

theorem der_eq (a : ℚ) (x : ℂ) : PowerSeries.derivative (bin a x) = PowerSeries.C (-(a : ℂ) * x) * bin (a - 1) x :=
  mul_left_cancel₀ (lin_ne x) (by rw [bin_der]; nth_rw 1 [bin_step]; ring)

theorem dx_eq (a : ℚ) (x : ℂ) : bdx a x = PowerSeries.C (-(a : ℂ)) * (PowerSeries.X * bin (a - 1) x) :=
  mul_left_cancel₀ (lin_ne x) (by rw [bin_dx]; nth_rw 1 [bin_step]; ring)

/-- the product `F` of the `(1 - x_i T)^a` -/
def FF (a : ℚ) (x : Fin N → ℂ) : PowerSeries ℂ := ∏ i, bin a (x i)
/-- `F / (1 - x_i T)` -/
def GG (a : ℚ) (x : Fin N → ℂ) (i : Fin N) : PowerSeries ℂ := bin (a - 1) (x i) * ∏ j ∈ univ.erase i, bin a (x j)

theorem GG_step (a : ℚ) (x : Fin N → ℂ) (i : Fin N) : FF a x = (1 - PowerSeries.C (x i) * PowerSeries.X) * GG a x i := by
  unfold FF GG
  rw [← mul_prod_erase univ _ (mem_univ i), bin_step, mul_assoc]

theorem der_prod (s : Finset (Fin N)) (b : Fin N → PowerSeries ℂ) : PowerSeries.derivative (∏ i ∈ s, b i) = ∑ i ∈ s, PowerSeries.derivative (b i) * ∏ j ∈ s.erase i, b j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, Derivation.leibniz, sum_insert hi, erase_insert hi, ih, smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    rw [erase_insert_of_ne hij, prod_insert (fun h => hi (mem_of_mem_erase h))]; ring

/-- `a Σ G_i = a N F - T F'` -/
theorem sum_GG (a : ℚ) (x : Fin N → ℂ) : PowerSeries.C (a : ℂ) * ∑ i, GG a x i = PowerSeries.C ((a : ℂ) * N) * FF a x - PowerSeries.X * PowerSeries.derivative (FF a x) := by
  have h1 : PowerSeries.X * PowerSeries.derivative (FF a x) = ∑ i, PowerSeries.C (-(a : ℂ)) * (GG a x i - FF a x) := by
    unfold FF; rw [der_prod, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 := GG_step a x i
    unfold FF at h2
    rw [h2, der_eq]; unfold GG; rw [map_mul]; ring
  rw [h1, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, map_mul, map_neg, nsmul_eq_mul, map_natCast]; ring

theorem coeff_X_der (f : PowerSeries ℂ) (n : ℕ) : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative f) = n * PowerSeries.coeff n f := by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

theorem sum_coeff (a : ℚ) (x : Fin N → ℂ) (n : ℕ) : (a : ℂ) * ∑ i, PowerSeries.coeff n (GG a x i) = ((a : ℂ) * N - n) * PowerSeries.coeff n (FF a x) := by
  have := congrArg (PowerSeries.coeff n) (sum_GG a x)
  rw [PowerSeries.coeff_C_mul, map_sum, map_sub, PowerSeries.coeff_C_mul, coeff_X_der] at this
  rw [this]; ring

theorem step_coeff (a : ℚ) (x : Fin N → ℂ) (i : Fin N) (n : ℕ) : PowerSeries.coeff (n + 1) (GG a x i) = PowerSeries.coeff (n + 1) (FF a x) + x i * PowerSeries.coeff n (GG a x i) := by
  rw [GG_step a x i, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; ring

/-- if the coefficients of `T^(D-1)` in the `G_i` are equal, then `F` has no terms of degree `≥ D`; here `D - 1 = aN` -/
theorem no_tail {a : ℚ} {n₀ : ℕ} (hn : 0 < n₀) (ha : a * N = n₀) (x : Fin N → ℂ) {c : ℂ} (h : ∀ i, PowerSeries.coeff n₀ (GG a x i) = c) :
    ∀ n, n₀ < n → PowerSeries.coeff n (FF a x) = 0 := by
  have ha' : (a : ℂ) * N = n₀ := by exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) ha
  have hn' : (n₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hc : c = 0 := by
    have h1 := sum_coeff a x n₀
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ha', sub_self, zero_mul] at h1
    rw [← mul_assoc, ha'] at h1
    exact (mul_eq_zero.1 h1).resolve_left hn'
  have key : ∀ k, (∀ i, PowerSeries.coeff (n₀ + k) (GG a x i) = 0) ∧ (0 < k → PowerSeries.coeff (n₀ + k) (FF a x) = 0) := fun k => by
    induction k with
    | zero => exact ⟨fun i => by rw [add_zero, h, hc], fun h => absurd h (lt_irrefl _)⟩
    | succ k ih =>
      have h1 : ∀ i, PowerSeries.coeff (n₀ + k + 1) (GG a x i) = PowerSeries.coeff (n₀ + k + 1) (FF a x) := fun i => by rw [step_coeff, ih.1 i, mul_zero, add_zero]
      have h2 := sum_coeff a x (n₀ + k + 1)
      simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 : ((n₀ + k + 1 : ℕ) : ℂ) * PowerSeries.coeff (n₀ + k + 1) (FF a x) = 0 := by linear_combination h2
      have h4 := (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 (by omega))
      exact ⟨fun i => by rw [← add_assoc, h1, h4], fun _ => by rw [← add_assoc, h4]⟩
  intro n hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  exact (key (k + 1)).2 (Nat.succ_pos k)

open Polynomial in
theorem roots_lin (c : ℂ) : (1 - Polynomial.C c * Polynomial.X : ℂ[X]).roots = if c = 0 then 0 else {c⁻¹} := by
  split_ifs with h
  · simp [h]
  · have : (1 - Polynomial.C c * Polynomial.X : ℂ[X]) = Polynomial.C (-c) * (Polynomial.X - Polynomial.C c⁻¹) := by
      rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ h]; simp; ring
    rw [this, Polynomial.roots_C_mul _ (neg_ne_zero.2 h), Polynomial.roots_X_sub_C]

/-- if `F` is a polynomial, then the `x_i` are equal, or all are zero -/
theorem all_eq {m : ℕ} (hN : 0 < N) (x : Fin N → ℂ) {n₀ : ℕ} (h : ∀ n, n₀ < n → PowerSeries.coeff n (FF (ex N m) x) = 0) {j : Fin N} (hj : x j ≠ 0) : ∀ i, x i = x j := by
  classical
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let p : Polynomial ℂ := PowerSeries.trunc (n₀ + 1) (FF (ex N m) x)
  have hp : (p : PowerSeries ℂ) = FF (ex N m) x := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h1
    · rfl
    · exact (h n (by omega)).symm
  have hpow : p ^ N = ∏ i, (1 - Polynomial.C (x i) * Polynomial.X) ^ (m * N + 1) := by
    refine Polynomial.coe_injective ℂ ?_
    have e : ((∏ i, (1 - Polynomial.C (x i) * Polynomial.X) ^ (m * N + 1) : Polynomial ℂ) : PowerSeries ℂ) = ∏ i, (1 - PowerSeries.C (x i) * PowerSeries.X) ^ (m * N + 1) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine prod_congr rfl fun i _ => ?_
      rw [map_pow, map_sub, map_one, map_mul]; simp
    rw [Polynomial.coe_pow, hp, e, FF, ← prod_pow]
    refine prod_congr rfl fun i _ => bin_pow _ ?_
    unfold ex; field_simp
  have hr := congrArg (fun q : Polynomial ℂ => q.roots.count (x j)⁻¹) hpow
  have hne : ∀ c : ℂ, (1 - Polynomial.C c * Polynomial.X : Polynomial ℂ) ≠ 0 := fun c h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp at this
  rw [Polynomial.roots_pow, Polynomial.roots_prod _ _ (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne _)), Multiset.count_nsmul, Multiset.count_bind] at hr
  have h3 : ∀ i, Multiset.count (x j)⁻¹ ((1 - Polynomial.C (x i) * Polynomial.X : Polynomial ℂ) ^ (m * N + 1)).roots = if x i = x j then m * N + 1 else 0 := fun i => by
    rw [Polynomial.roots_pow, Multiset.count_nsmul, roots_lin]
    by_cases h0 : x i = 0
    · rw [ite_eq_left h0, ite_eq_right (fun h : x i = x j => hj (h.symm.trans h0))]; simp
    · rw [ite_eq_right h0, Multiset.count_singleton]
      by_cases h1 : x i = x j
      · rw [ite_eq_left h1, ite_eq_left (by rw [h1])]; simp
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (inv_injective h).symm)]; simp
  have h4 : (univ.val.map fun i => Multiset.count (x j)⁻¹ ((1 - Polynomial.C (x i) * Polynomial.X : Polynomial ℂ) ^ (m * N + 1)).roots).sum = (univ.filter fun i => x i = x j).card * (m * N + 1) := by
    change ∑ i, Multiset.count (x j)⁻¹ ((1 - Polynomial.C (x i) * Polynomial.X : Polynomial ℂ) ^ (m * N + 1)).roots = _
    rw [sum_congr rfl fun i _ => h3 i, ← sum_filter, sum_const, smul_eq_mul]
  rw [h4] at hr
  have h5 : N ∣ (univ.filter fun i => x i = x j).card := by
    have h6 : N ∣ (univ.filter fun i => x i = x j).card * (m * N + 1) := ⟨_, hr.symm⟩
    refine (Nat.Coprime.dvd_mul_right ?_).1 h6
    have : Nat.Coprime N (1 + m * N) := by simp
    rwa [add_comm] at this
  have h7 : 0 < (univ.filter fun i => x i = x j).card := card_pos.2 ⟨j, by simp⟩
  have h8 : (univ.filter fun i => x i = x j).card = (univ : Finset (Fin N)).card := le_antisymm (card_le_card (filter_subset _ _)) (by rw [card_univ, Fintype.card_fin]; exact Nat.le_of_dvd h7 h5)
  intro i
  have h9 := eq_of_subset_of_card_le (filter_subset (fun i => x i = x j) univ) h8.ge
  have h10 : i ∈ univ.filter fun i => x i = x j := by rw [h9]; exact mem_univ i
  exact (mem_filter.1 h10).2

/-! the partial derivatives -/
theorem eval_sym (m : ℕ) (x : Fin N → ℂ) : eval x (symForm N m) = PowerSeries.coeff (m * N + 2) (FF (ex N m) x) := by
  unfold symForm FF
  rw [← PowerSeries.coeff_map, map_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [bin_map, MvPolynomial.eval_X]

/-- `∂_i` on the coefficients of a power series -/
def del (i : Fin N) (f : PowerSeries (MvPolynomial (Fin N) ℂ)) : PowerSeries (MvPolynomial (Fin N) ℂ) := PowerSeries.mk fun k => pderiv i (PowerSeries.coeff k f)

theorem del_mul (i : Fin N) (f g : PowerSeries (MvPolynomial (Fin N) ℂ)) : del i (f * g) = del i f * g + f * del i g := by
  ext1 k
  simp only [del, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem del_bin (i j : Fin N) (a : ℚ) (hij : j ≠ i) : del i (bin a (MvPolynomial.X j : MvPolynomial (Fin N) ℂ)) = 0 := by
  ext1 k
  simp only [del, bin, PowerSeries.coeff_mk, map_zero]
  rw [Derivation.leibniz, Derivation.leibniz_pow, map_neg, MvPolynomial.pderiv_X_of_ne hij, IsScalarTower.algebraMap_apply ℚ ℂ, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]; simp

theorem del_prod (i : Fin N) (a : ℚ) (s : Finset (Fin N)) (hi : i ∉ s) : del i (∏ j ∈ s, bin a (MvPolynomial.X j : MvPolynomial (Fin N) ℂ)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => ext1 k; simp only [del, prod_empty, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]; split_ifs <;> simp
  | insert j s hj ih => rw [prod_insert hj, del_mul, del_bin i j a (fun h => hi (h ▸ mem_insert_self _ _)), ih (fun h => hi (mem_insert_of_mem h))]; simp

theorem eval_del (i : Fin N) (a : ℚ) (x : Fin N → ℂ) : PowerSeries.map (eval x) (del i (bin a (MvPolynomial.X i : MvPolynomial (Fin N) ℂ))) = bdx a (x i) := by
  ext1 k
  simp only [del, bin, bdx, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  rw [Derivation.leibniz, Derivation.leibniz_pow, map_neg, MvPolynomial.pderiv_X_self, IsScalarTower.algebraMap_apply ℚ ℂ, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]
  simp

/-- `∂_i P (x) = - a [T^(D-1)] G_i` -/
theorem eval_pd (m : ℕ) (x : Fin N → ℂ) (i : Fin N) : eval x (pderiv i (symForm N m)) = -((ex N m : ℚ) : ℂ) * PowerSeries.coeff (m * N + 1) (GG (ex N m) x i) := by
  have h1 : pderiv i (symForm N m) = PowerSeries.coeff (m * N + 2) (del i (∏ j, bin (ex N m) (MvPolynomial.X j : MvPolynomial (Fin N) ℂ))) := by
    simp only [del, PowerSeries.coeff_mk]; rfl
  rw [h1, ← mul_prod_erase univ _ (mem_univ i), del_mul, del_prod i _ _ (notMem_erase i univ), mul_zero, add_zero, ← PowerSeries.coeff_map, map_mul, eval_del, map_prod, dx_eq]
  simp only [bin_map, MvPolynomial.eval_X]
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  rfl

theorem sym_hom (N m : ℕ) : (symForm N m).IsHomogeneous (m * N + 2) := by
  classical
  have h : ∀ (s : Finset (Fin N)) k, (PowerSeries.coeff k (∏ i ∈ s, bin (ex N m) (MvPolynomial.X i : MvPolynomial (Fin N) ℂ))).IsHomogeneous k := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro k; rw [prod_empty, PowerSeries.coeff_one]; split_ifs with h
      · rw [h]; exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | insert j s hj ih =>
      intro k; rw [prod_insert hj, PowerSeries.coeff_mul]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => ?_
      rw [← mem_antidiagonal.1 hp]
      refine MvPolynomial.IsHomogeneous.mul ?_ (ih _)
      simp only [bin, PowerSeries.coeff_mk]
      rw [IsScalarTower.algebraMap_apply ℚ ℂ, MvPolynomial.algebraMap_eq]
      have h1 : (-(MvPolynomial.X j : MvPolynomial (Fin N) ℂ)).IsHomogeneous 1 := (MvPolynomial.isHomogeneous_X ℂ j).neg
      have h2 := (MvPolynomial.isHomogeneous_C (Fin N) (algebraMap ℚ ℂ (Ring.choose (ex N m) p.1))).mul (h1.pow p.1)
      rwa [zero_add, one_mul] at h2
  exact h univ _

theorem sym_inv (N m : ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) : eval (x ∘ σ) (symForm N m) = eval x (symForm N m) := by
  rw [eval_sym, eval_sym]; congr 1
  exact Equiv.prod_comp σ fun i => bin (ex N m) (x i)

/-- the only critical point on the space of the vectors with sum `0` is `0` -/
theorem sym_crit (N m : ℕ) (x : Fin N → ℂ) (hx : ∑ i, x i = 0) (h : ∀ v : Fin N → ℂ, ∑ i, v i = 0 → ∑ i, v i * eval x (pderiv i (symForm N m)) = 0) : x = 0 := by
  classical
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  rw [Pi.zero_apply] at hj
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have ha : ex N m * N = ((m * N + 1 : ℕ) : ℚ) := by unfold ex; field_simp
  have ha0 : ((ex N m : ℚ) : ℂ) ≠ 0 := by
    refine Rat.cast_ne_zero.2 fun h0 => ?_
    rw [h0, zero_mul] at ha
    exact absurd ha.symm (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  -- the partial derivatives are equal
  have h1 : ∀ i, PowerSeries.coeff (m * N + 1) (GG (ex N m) x i) = PowerSeries.coeff (m * N + 1) (GG (ex N m) x j) := fun i => by
    have h2 := h (Pi.single i 1 - Pi.single j 1) (by simp [sum_sub_distrib])
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h2
    rw [eval_pd, eval_pd] at h2
    refine mul_left_cancel₀ (neg_ne_zero.2 ha0) (sub_eq_zero.1 h2)
  have h3 := no_tail (Nat.succ_pos _) ha x h1
  have h4 := all_eq hN x h3 hj
  rw [sum_congr rfl fun i _ => h4 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hx
  exact (mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') hj) hx
end Sym

/-! ### (2) the types `B_n` and `D_n` -/
section BD
variable {n : ℕ}

def powerForm (n D : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, MvPolynomial.X i ^ D

theorem power_hom (n D : ℕ) : (powerForm n D).IsHomogeneous D := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow D

theorem power_inv {D : ℕ} (hD : Even D) (σ : Equiv.Perm (Fin n)) (e : Fin n → ℂ) (he : ∀ i, e i = 1 ∨ e i = -1) (x : Fin n → ℂ) :
    eval (fun i => e i * x (σ i)) (powerForm n D) = eval x (powerForm n D) := by
  simp only [powerForm, map_sum, map_pow, MvPolynomial.eval_X, mul_pow]
  have h : ∀ i, e i ^ D = 1 := fun i => by rcases he i with h | h <;> rw [h]; exacts [one_pow _, hD.neg_one_pow]
  simp only [h, one_mul]
  exact Equiv.sum_comp σ fun i => x i ^ D

theorem power_crit {D : ℕ} (hD : 2 ≤ D) (x : Fin n → ℂ) (h : ∀ i, eval x (pderiv i (powerForm n D)) = 0) : x = 0 := by
  classical
  funext j
  have h1 := h j
  simp only [powerForm, map_sum, Derivation.leibniz_pow] at h1
  rw [sum_eq_single j (fun i _ hij => by simp [MvPolynomial.pderiv_X_of_ne hij]) (fun h => absurd (mem_univ _) h)] at h1
  simp only [MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul, map_mul, map_natCast, map_pow, MvPolynomial.eval_X] at h1
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (by omega)))
end BD

/-! ### (3) the type `I_2(k)` -/
section I2

def dihForm (N : ℕ) : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ N + MvPolynomial.X 1 ^ N)

theorem dih_hom (N : ℕ) : (dihForm N).IsHomogeneous (N + 2) := by
  have h := ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X ℂ 1)).mul
    (((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow N).add ((MvPolynomial.isHomogeneous_X ℂ 1).pow N))
  have e : 1 + 1 + 1 * N = N + 2 := by ring
  rw [e] at h; exact h

/-- the reflection `(u, v) ↦ (ξ v, ξ⁻¹ u)` -/
theorem dih_inv {k m : ℕ} {ξ : ℂ} (hξ : ξ ^ k = 1) (hk : k ≠ 0) (x : Fin 2 → ℂ) : eval ![ξ * x 1, ξ⁻¹ * x 0] (dihForm (m * k)) = eval x (dihForm (m * k)) := by
  have h0 : ξ ≠ 0 := fun h => by rw [h, zero_pow hk] at hξ; exact zero_ne_one hξ
  have h1 : ξ ^ (m * k) = 1 := by rw [mul_comm, pow_mul, hξ, one_pow]
  simp only [dihForm, map_mul, map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, inv_pow, h1]
  field_simp; ring

/-- the two partial derivatives -/
theorem dih_pd (N : ℕ) (hN : N ≠ 0) (x : Fin 2 → ℂ) : eval x (pderiv 0 (dihForm N)) = x 1 * ((N + 1) * x 0 ^ N + x 1 ^ N) ∧ eval x (pderiv 1 (dihForm N)) = x 0 * (x 0 ^ N + (N + 1) * x 1 ^ N) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  constructor <;> (simp [dihForm, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X]; ring)

theorem dih_crit {N : ℕ} (hN : N ≠ 0) (x : Fin 2 → ℂ) (h : ∀ i, eval x (pderiv i (dihForm N)) = 0) : x = 0 := by
  have h0 := h 0
  have h1 := h 1
  rw [(dih_pd N hN x).1] at h0
  rw [(dih_pd N hN x).2] at h1
  have hc : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hc2 : ((N : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
  have key : x 0 = 0 ∧ x 1 = 0 := by
    rcases mul_eq_zero.1 h0 with h2 | h2
    · rw [h2, zero_pow hN, mul_zero, add_zero] at h1
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact ⟨h3, h2⟩
      · exact ⟨eq_zero_of_pow_eq_zero h3, h2⟩
    · rcases mul_eq_zero.1 h1 with h3 | h3
      · rw [h3, zero_pow hN, mul_zero, zero_add] at h2
        exact ⟨h3, eq_zero_of_pow_eq_zero h2⟩
      · have h4 : (N : ℂ) * ((N : ℂ) + 2) * x 0 ^ N = 0 := by linear_combination ((N : ℂ) + 1) * h2 - h3
        have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hN' hc2)
        rw [h5, mul_zero, zero_add] at h2
        exact ⟨eq_zero_of_pow_eq_zero h5, eq_zero_of_pow_eq_zero h2⟩
  ext i; fin_cases i
  · exact key.1
  · exact key.2
end I2

/-! ### The statement -/

/-- `P` is a good form for the group `S` of linear maps of the space `E ⊆ ℂⁿ`: homogeneous of degree `D`, invariant, and `0` is the only critical point of the restriction of `P` to `E` -/
structure IsGoodOn {n : ℕ} (E : Submodule ℂ (Fin n → ℂ)) (S : Set ((Fin n → ℂ) → (Fin n → ℂ))) (D : ℕ) (P : MvPolynomial (Fin n) ℂ) : Prop where
  hom : P.IsHomogeneous D
  inv : ∀ g ∈ S, ∀ x ∈ E, g x ∈ E ∧ eval (g x) P = eval x P
  crit : ∀ x : E, fderiv ℂ (fun y : E => eval (y : Fin n → ℂ) P) x = 0 ↔ x = 0

theorem fd_restrict {n : ℕ} (E : Submodule ℂ (Fin n → ℂ)) (P : MvPolynomial (Fin n) ℂ) (x v : E) :
    fderiv ℂ (fun y : E => eval (y : Fin n → ℂ) P) x v = ∑ i, (v : Fin n → ℂ) i * eval (x : Fin n → ℂ) (pderiv i P) := by
  let l : Fin n → E →L[ℂ] ℂ := fun i => (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp E.subtypeL
  have h : ∀ P : MvPolynomial (Fin n) ℂ, HasFDerivAt (fun y : E => eval (y : Fin n → ℂ) P) (∑ i, eval (x : Fin n → ℂ) (pderiv i P) • l i) x := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval_C]
      refine (hasFDerivAt_const (𝕜 := ℂ) a x).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      rw [ContinuousLinearMap.sum_apply]
      refine (sum_eq_zero fun i _ => ?_).symm
      rw [ContinuousLinearMap.smul_apply, MvPolynomial.pderiv_C, map_zero, smul_eq_mul, zero_mul]
    | add p q hp hq =>
      have h1 := hp.add hq
      have e : (fun y : E => eval (y : Fin n → ℂ) (p + q)) = (fun y : E => eval (y : Fin n → ℂ) p) + fun y : E => eval (y : Fin n → ℂ) q := funext fun y => map_add _ _ _
      rw [e]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_add, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, add_mul]
    | mul_X p j hp =>
      have h1 : HasFDerivAt (fun y : E => (y : Fin n → ℂ) j) (l j) x := (l j).hasFDerivAt
      have h2 := hp.mul h1
      have e : (fun y : E => eval (y : Fin n → ℂ) (p * MvPolynomial.X j)) = (fun y : E => eval (y : Fin n → ℂ) p) * fun y : E => (y : Fin n → ℂ) j := funext fun y => by rw [map_mul, MvPolynomial.eval_X]; rfl
      rw [e]
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
      have e2 : ∀ i, eval (x : Fin n → ℂ) (pderiv i (p * MvPolynomial.X j)) = (if i = j then eval (x : Fin n → ℂ) p else 0) + (x : Fin n → ℂ) j * eval (x : Fin n → ℂ) (pderiv i p) := fun i => by
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hij : i = j
        · rw [ite_eq_left hij, ite_eq_left hij.symm, map_one, mul_one]
        · rw [ite_eq_right hij, ite_eq_right (fun h => hij h.symm), map_zero, mul_zero]
      simp only [ContinuousLinearMap.smul_apply, e2, smul_eq_mul, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]
  rw [(h P).fderiv, ContinuousLinearMap.sum_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem fd_zero {n D : ℕ} (hD : 2 ≤ D) {P : MvPolynomial (Fin n) ℂ} (h : P.IsHomogeneous D) (i : Fin n) : eval 0 (pderiv i P) = 0 := by
  have h1 : (pderiv i P).IsHomogeneous (D - 1) := h.pderiv
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact h1.coeff_eq_zero (by simp; omega)

theorem good_top {n D : ℕ} (hD : 2 ≤ D) {S : Set ((Fin n → ℂ) → (Fin n → ℂ))} {P : MvPolynomial (Fin n) ℂ} (h : P.IsHomogeneous D) (hi : ∀ g ∈ S, ∀ x, eval (g x) P = eval x P)
    (hc : ∀ x, (∀ i, eval x (pderiv i P) = 0) → x = 0) : IsGoodOn ⊤ S D P where
  hom := h
  inv g hg x _ := ⟨trivial, hi g hg x⟩
  crit x := by
    refine ⟨fun h1 => Subtype.ext (hc x fun i => ?_), fun h1 => ?_⟩
    · have h2 := fd_restrict ⊤ P x ⟨Pi.single i 1, trivial⟩
      rw [h1] at h2
      simpa [Pi.single_apply] using h2.symm
    · refine ContinuousLinearMap.ext fun v => ?_
      rw [fd_restrict, h1]
      exact sum_eq_zero fun i _ => by rw [Submodule.coe_zero, fd_zero hD h, mul_zero]

/-- the vectors with sum `0` -/
def sumZero (N : ℕ) : Submodule ℂ (Fin N → ℂ) := LinearMap.ker (∑ i, LinearMap.proj i : (Fin N → ℂ) →ₗ[ℂ] ℂ)

theorem mem_sumZero {N : ℕ} {x : Fin N → ℂ} : x ∈ sumZero N ↔ ∑ i, x i = 0 := by simp [sumZero, LinearMap.mem_ker, LinearMap.sum_apply]

/-- **Example 5.3.** -/
theorem classical_forms :
    -- (1) type `A_(N-1)`, `h = N`
    (∀ N m : ℕ, IsGoodOn (sumZero N) {g | ∃ σ : Equiv.Perm (Fin N), g = fun x => x ∘ σ} (m * N + 2) (symForm N m)) ∧
    -- (2) type `B_n`, `h = 2n`, and type `D_n`, `h = 2(n-1)`
    (∀ n m : ℕ, 1 ≤ n → Even (m * (2 * n) + 2) ∧ IsGoodOn ⊤ {g | ∃ (σ : Equiv.Perm (Fin n)) (e : Fin n → ℂ), (∀ i, e i = 1 ∨ e i = -1) ∧ g = fun x i => e i * x (σ i)} (m * (2 * n) + 2) (powerForm n (m * (2 * n) + 2))) ∧
    (∀ n m : ℕ, 2 ≤ n → Even (m * (2 * (n - 1)) + 2) ∧ IsGoodOn ⊤ {g | ∃ (σ : Equiv.Perm (Fin n)) (e : Fin n → ℂ), (∀ i, e i = 1 ∨ e i = -1) ∧ ∏ i, e i = 1 ∧ g = fun x i => e i * x (σ i)}
      (m * (2 * (n - 1)) + 2) (powerForm n (m * (2 * (n - 1)) + 2))) ∧
    -- (3) type `I_2(k)`, `h = k`
    (∀ k m : ℕ, 1 ≤ k → 1 ≤ m → IsGoodOn ⊤ {g | ∃ ξ : ℂ, ξ ^ k = 1 ∧ g = fun x => ![ξ * x 1, ξ⁻¹ * x 0]} (m * k + 2) (dihForm (m * k)) ∧
      ∀ x : Fin 2 → ℂ, eval x (pderiv 0 (dihForm (m * k))) = x 1 * (((m * k : ℕ) + 1) * x 0 ^ (m * k) + x 1 ^ (m * k)) ∧ eval x (pderiv 1 (dihForm (m * k))) = x 0 * (x 0 ^ (m * k) + ((m * k : ℕ) + 1) * x 1 ^ (m * k))) := by
  refine ⟨fun N m => ?_, fun n m _ => ?_, fun n m _ => ?_, fun k m hk hm => ⟨?_, fun x => dih_pd _ (Nat.mul_ne_zero (by omega) (by omega)) x⟩⟩
  · refine ⟨sym_hom N m, ?_, fun x => ⟨fun h => Subtype.ext (sym_crit N m x (mem_sumZero.1 x.2) fun v hv => ?_), fun h => ContinuousLinearMap.ext fun v => ?_⟩⟩
    · rintro _ ⟨σ, rfl⟩ x hx
      exact ⟨mem_sumZero.2 ((Equiv.sum_comp σ x).trans (mem_sumZero.1 hx)), sym_inv N m σ x⟩
    · rw [← fd_restrict (sumZero N) _ x ⟨v, mem_sumZero.2 hv⟩, h]; rfl
    · rw [fd_restrict, h]
      exact sum_eq_zero fun i _ => by rw [Submodule.coe_zero, fd_zero (by omega) (sym_hom N m), mul_zero]
  · have he : Even (m * (2 * n) + 2) := ⟨m * n + 1, by ring⟩
    refine ⟨he, good_top (by omega) (power_hom _ _) ?_ (power_crit (by omega))⟩
    rintro _ ⟨σ, e, h, rfl⟩ x
    exact power_inv he σ e h x
  · have he : Even (m * (2 * (n - 1)) + 2) := ⟨m * (n - 1) + 1, by ring⟩
    refine ⟨he, good_top (by omega) (power_hom _ _) ?_ (power_crit (by omega))⟩
    rintro _ ⟨σ, e, h, -, rfl⟩ x
    exact power_inv he σ e h x
  · refine good_top (by omega) (dih_hom _) ?_ (dih_crit (Nat.mul_ne_zero (by omega) (by omega)))
    rintro _ ⟨ξ, h, rfl⟩ x
    exact dih_inv h (by omega) x
end MilnorFibres.ClassicalForms
#print axioms MilnorFibres.ClassicalForms.classical_forms
