/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RescaleSerSq
public import Library.MilnorTools.RootUniqueOfDerivRoots

@[expose] public section

/-!
# Real periods give a positive invariant form (type `D_n`)

Setting. `x ∈ ℂⁿ`, `κ = m(n - 1) + 1`, and `F(p) = e² p^(-2m) ∏ (p² - x_k²)^m`. `HasHeight` says that all periods of `√F dp` are real: the two residues `ρ₁`, `ρ₂` are real, and there is a height function for `F`.

HAND PROOF.
1. (`right_form`, `left_form`) In `q = 1/p`, `F p² = (e p^κ)² ∏ (1 - x_k² q²)^m`. At `p = 0`, `F p² = (c q^(m-1))² ∏ (x_k² - p²)^m` with `c = e i^(nm)`. So the square root of `F` has the coefficients `u_i` and `v_i` of the two binomial series at the two ends.
2. (`gE_eq`, `gE_pos`) Let `ρ₁ = ρ₂ = 0`. The energy theorem for two ends says that the sum of the two energies is positive if all `x_k ≠ 0`. This sum is the real part of `g_E(x)`, a polynomial in the `u_i` and the products `v_i v_j`.
3. (`gE_nonneg`) If some `x_k = 0`, `F` is a polynomial and the products `v_i v_j` are `0`. The theorem for one end gives `Re g_E(x) ≥ 0`. In the case of equality `F = W'²` for the polynomial `W = W_x` with `W(0) = 0`. Then the height is `|Im W + c|` with a constant `c`, and `c = 0`: `W` is an even or an odd function (`Wx_parity`), and the height is `0` at the zeros of `F`. So `Im W(x_l) = 0` for all `l`, and `W(x_l)` is real. Not all `W(x_l)` are `0`, so `g₃(x) = ∑ W(x_l)²` is positive.
4. (`isF_gE`, `isF_g3`, `isF_rho`) `g_E` and `g₃` are forms of degree `2κ`, and `ρ₁`, `ρ₂` are forms of degree `κ`. They are invariant under signed permutations (`ρ₁` up to its sign).
5. (`core`) Let `S` be a closed cone such that all periods are real at each `x ≠ 0` of `S`. On `S` the function `ρ₁² + ρ₂²` is `≥ 0`; where it is `0`, `Re g_E ≥ 0`; where this is `0` too, `Re g₃ > 0`. The set of the unit vectors of `S` is compact. So there are constants `a, b > 0` such that `g = g_E + a g₃ + b(ρ₁² + ρ₂²)` has a positive real part on `S` without `0` (`good_form_on_cone`). By step 4 `g` is an invariant form of degree `2κ`.
In step 3, the proof that `c = 0` and that some `W(x_l) ≠ 0` is a distinction of cases on the parity of `κ`.

FIDELITY. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

/-- `κ = m (n - 1) + 1`, half of the degree. -/
def kap (n m : ℕ) : ℕ := m * (n - 1) + 1

/-- The plane, without the point `0` if no `x_k` is `0`. -/
def dom (x : Fin n → ℂ) : Set ℂ := {p | p ≠ 0 ∨ ∃ k, x k = 0}

/-- The residue at infinity. -/
noncomputable def rho2 (m : ℕ) (e : ℂ) (x : Fin n → ℂ) : ℂ := e * Complex.I * uc m (kap n m) x

/-- The residue at zero. -/
noncomputable def rho1 (m : ℕ) (e : ℂ) (x : Fin n → ℂ) : ℂ := e * Complex.I * Complex.I ^ (n * m) * vc m (m - 1) x

/-- **All periods of `e √φ_x dp` at `x` are real**, in the form of a height function. `F = e² φ_x`. -/
structure HasHeight (m : ℕ) (e : ℂ) (x : Fin n → ℂ) : Prop where
  r1 : (rho1 m e x).im = 0
  r2 : (rho2 m e x).im = 0
  ht : ∃ (F : ℂ → ℂ) (h : ℂ → ℝ), ContinuousOn F (dom x) ∧ (∀ p, p ≠ 0 → F p * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m) ∧
    HeightOn (dom x) F h

noncomputable def gE (m : ℕ) (e : ℂ) (x : Fin n → ℂ) : ℂ :=
  -e ^ 2 * (∑ i ∈ Finset.range (kap n m), (1 / (i + 1) : ℂ) * (uc m (kap n m - (i + 1)) x * uc m (kap n m + (i + 1)) x)) +
  -(e * Complex.I ^ (n * m)) ^ 2 * (∑ i ∈ Finset.range (m - 1), (1 / (i + 1) : ℂ) * vv m (m - 1 - (i + 1)) (m - 1 + (i + 1)) x)

open Polynomial in
/-- The primitive `W_x`, times `e`. -/
noncomputable def Wx (m : ℕ) (e : ℂ) (x : Fin n → ℂ) : ℂ[X] := endA e (kap n m) (PowerSeries.trunc (kap n m + kap n m + 1) (useries m x))

noncomputable def g3 (m : ℕ) (e : ℂ) (x : Fin n → ℂ) : ℂ := ∑ l, (Wx m e x).eval (x l) ^ 2

open Polynomial in
theorem esum_end (c : ℂ) {κ K : ℕ} (hK : κ ≤ K) (P : ℂ[X]) : esum K (endA c κ P) (endB c κ K P) =
    (-c ^ 2 * ∑ i ∈ Finset.range κ, (1 / (i + 1) : ℂ) * (P.coeff (κ - (i + 1)) * P.coeff (κ + (i + 1)))).re := by
  unfold esum
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Complex.zero_re, add_zero]
  rw [← Complex.re_sum, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hK)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < κ := by simpa using hi
    unfold endA endB
    rw [sum_coeff (fun i => c * P.coeff (κ - (i + 1)) / (i + 1)), sum_coeff (fun i => -(c * P.coeff (κ + (i + 1)) / (i + 1))),
      ite_eq_left hi', ite_eq_left (hi'.trans_le hK)]
    have h2 : (i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    push_cast; field_simp
  · intro i _ hi
    have hi' : ¬ i < κ := by simpa using hi
    unfold endA
    rw [sum_coeff (fun i => c * P.coeff (κ - (i + 1)) / (i + 1)), ite_eq_right hi']; ring

theorem eval_Eu (m : ℕ) (x : Fin n → ℂ) (q : ℂ) : (Eu m x).eval q = ∏ k, (1 - x k ^ 2 * q ^ 2) ^ m := by
  unfold Eu; rw [Polynomial.eval_prod]; simp

theorem eval_Ev (m : ℕ) (x : Fin n → ℂ) (q : ℂ) : (Ev m x).eval q = ∏ k, (x k ^ 2 - q ^ 2) ^ m := by
  unfold Ev; rw [Polynomial.eval_prod]; simp

theorem right_form (hn : 1 ≤ n) (m : ℕ) (e : ℂ) (x : Fin n → ℂ) {p q Fp : ℂ} (hpq : p * q = 1)
    (hF : Fp * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m) : Fp * p ^ 2 = (e * p ^ kap n m) ^ 2 * (Eu m x).eval q := by
  have hp : p ≠ 0 := left_ne_zero_of_mul_eq_one hpq
  refine mul_right_cancel₀ (pow_ne_zero (2 * m) hp) ?_
  rw [eval_Eu]
  have h1 : ∏ k, (p ^ 2 - x k ^ 2) ^ m = p ^ (2 * m * n) * ∏ k, (1 - x k ^ 2 * q ^ 2) ^ m := by
    rw [show p ^ (2 * m * n) = ∏ _k : Fin n, (p ^ 2) ^ m by simp [← pow_mul], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_pow]; congr 1
    linear_combination (x k ^ 2 * (1 + p * q)) * hpq
  have h2 : (p ^ kap n m) ^ 2 * p ^ (2 * m) = p ^ (2 * m * n) * p ^ 2 := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [kap, Nat.add_sub_cancel]; ring
  calc Fp * p ^ 2 * p ^ (2 * m) = (Fp * p ^ (2 * m)) * p ^ 2 := by ring
    _ = e ^ 2 * (p ^ (2 * m * n) * p ^ 2) * ∏ k, (1 - x k ^ 2 * q ^ 2) ^ m := by rw [hF, h1]; ring
    _ = _ := by rw [← h2]; ring

theorem left_form {m : ℕ} (hm : 1 ≤ m) (e : ℂ) (x : Fin n → ℂ) {p q Fp : ℂ} (hpq : p * q = 1)
    (hF : Fp * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m) :
    Fp * p ^ 2 = (e * Complex.I ^ (n * m) * q ^ (m - 1)) ^ 2 * (Ev m x).eval p := by
  have hp : p ≠ 0 := left_ne_zero_of_mul_eq_one hpq
  refine mul_right_cancel₀ (pow_ne_zero (2 * m) hp) ?_
  rw [eval_Ev]
  have h1 : ∏ k, (p ^ 2 - x k ^ 2) ^ m = (Complex.I ^ (n * m)) ^ 2 * ∏ k, (x k ^ 2 - p ^ 2) ^ m := by
    rw [show (Complex.I ^ (n * m)) ^ 2 = ∏ _k : Fin n, (-1 : ℂ) ^ m by
      rw [← pow_mul, mul_comm (n * m) 2, pow_mul, Complex.I_sq]; simp [← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_pow]; congr 1; ring
  have h2 : (q ^ (m - 1)) ^ 2 * p ^ (2 * m) = p ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (q ^ j) ^ 2 * p ^ (2 * (j + 1)) = ((p * q) ^ j) ^ 2 * p ^ 2 := by ring
      _ = p ^ 2 := by rw [hpq]; ring
  calc Fp * p ^ 2 * p ^ (2 * m) = (Fp * p ^ (2 * m)) * p ^ 2 := by ring
    _ = e ^ 2 * (Complex.I ^ (n * m)) ^ 2 * p ^ 2 * ∏ k, (x k ^ 2 - p ^ 2) ^ m := by rw [hF, h1]; ring
    _ = _ := by rw [← h2]; ring

theorem trunc_u (m : ℕ) (x : Fin n → ℂ) (K i : ℕ) (hi : i ≤ K) : (PowerSeries.trunc (K + 1) (useries m x)).coeff i = uc m i x := by
  rw [PowerSeries.coeff_trunc, ite_eq_left (by omega)]; rfl

theorem gE_eq (m : ℕ) (e : ℂ) (x : Fin n → ℂ) :
    (gE m e x).re = esum (kap n m) (endA e (kap n m) (PowerSeries.trunc (kap n m + kap n m + 1) (useries m x)))
        (endB e (kap n m) (kap n m) (PowerSeries.trunc (kap n m + kap n m + 1) (useries m x))) +
      (-(e * Complex.I ^ (n * m)) ^ 2 * (∑ i ∈ Finset.range (m - 1), (1 / (i + 1) : ℂ) * vv m (m - 1 - (i + 1)) (m - 1 + (i + 1)) x)).re := by
  unfold gE
  rw [esum_end e le_rfl, Complex.add_re]
  congr 3
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < kap n m := by simpa using hi
  rw [trunc_u _ _ _ _ (by omega), trunc_u _ _ _ _ (by omega)]

/-- **The energy inequality at a point with all `x_k ≠ 0`.** -/
theorem gE_pos (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e ≠ 0) {x : Fin n → ℂ} (H : HasHeight m e x) (hx : ∀ k, x k ≠ 0)
    (h1 : rho1 m e x = 0) (h2 : rho2 m e x = 0) : 0 < (gE m e x).re := by
  have hu : uc m (kap n m) x = 0 := by
    unfold rho2 at h2; exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero he Complex.I_ne_zero)
  have hv : vc m (m - 1) x = 0 := by
    unfold rho1 at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (mul_ne_zero he Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero))
  rw [vc_eq m _ (by omega) x hx] at hv
  have hm2 : 2 ≤ m := by
    by_contra hcon
    have : m = 1 := by omega
    subst this
    simp only [Nat.sub_self] at hv
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, vseries_const] at hv
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 hv
    exact hx k (by simpa using hk)
  have hκ : m - 1 ≤ kap n m := by
    unfold kap
    have : m * 1 ≤ m * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨F, h, hFc, hF, Hh⟩ := H.ht
  have hdom : ∀ p : ℂ, p ≠ 0 → p ∈ dom x := fun p hp => Or.inl hp
  have hpq : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by rw [← Complex.exp_add]; simp
  obtain ⟨R, hR⟩ := trunc_sq (useries m x) (Eu m x) (useries_sq m x) (kap n m + kap n m)
  obtain ⟨R', hR'⟩ := trunc_sq (vseries m x) (Ev m x) (vseries_sq m x hx) (m - 1 + kap n m)
  have key := two_ends (K := kap n m) (Hh.exp hdom) (by
      refine Continuous.mul ?_ (by fun_prop)
      exact hFc.comp_continuous Complex.continuous_exp fun z => hdom _ (Complex.exp_ne_zero z))
    (fun z => by rw [Complex.exp_periodic z]) (fun z => by rw [Complex.exp_periodic z]) (κ := kap n m) (κ' := m - 1) (by unfold kap; omega)
    (by omega) le_rfl hκ he (c' := e * Complex.I ^ (n * m)) (mul_ne_zero he (pow_ne_zero _ Complex.I_ne_zero)) hR hR'
    (by rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, useries_const]; exact one_ne_zero)
    (by rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, vseries_const]
        exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hx k))
    (by have := PowerSeries.natDegree_trunc_lt (useries m x) (kap n m + kap n m); omega)
    (by have := PowerSeries.natDegree_trunc_lt (vseries m x) (m - 1 + kap n m); omega)
    (by rw [trunc_u _ _ _ _ (by omega)]; exact hu) (by rw [PowerSeries.coeff_trunc, ite_eq_left (by omega)]; exact hv)
    (fun z => right_form (by omega) m e x (hpq z) (hF _ (Complex.exp_ne_zero z)))
    (fun z => left_form hm e x (hpq z) (hF _ (Complex.exp_ne_zero z)))
  rw [gE_eq]
  convert key using 2
  rw [esum_end _ hκ]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < m - 1 := by simpa using hi
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega), ite_eq_left (by omega), vv_eq m _ _ (by omega) x hx]

open Polynomial in
theorem Wx_parity (m : ℕ) (e : ℂ) (x : Fin n → ℂ) (p : ℂ) : (Wx m e x).eval (-p) = (-1) ^ kap n m * (Wx m e x).eval p := by
  unfold Wx endA
  rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < kap n m := by simpa using hi
  rw [trunc_u _ _ _ _ (by omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rcases Nat.even_or_odd (kap n m - (i + 1)) with h1 | h1
  · have : (-1 : ℂ) ^ kap n m = (-1) ^ (i + 1) := by
      have h2 : kap n m = (kap n m - (i + 1)) + (i + 1) := by omega
      rw [h2, pow_add, h1.neg_one_pow, one_mul]
    rw [this, neg_pow p]; ring
  · rw [uc_odd m h1]; ring

theorem Wx_zero (m : ℕ) (e : ℂ) (x : Fin n → ℂ) : (Wx m e x).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; exact endA_coeff0 _ _ _

open Polynomial in
/-- **The energy inequality at a point with some `x_k = 0`, and the case of equality.** -/
theorem gE_nonneg (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e ≠ 0) {x : Fin n → ℂ} (H : HasHeight m e x) (hx : ∃ k, x k = 0)
    (hx0 : x ≠ 0) (h2 : rho2 m e x = 0) : 0 ≤ (gE m e x).re ∧ ((gE m e x).re = 0 → 0 < (g3 m e x).re) := by
  have hu : uc m (kap n m) x = 0 := by
    unfold rho2 at h2; exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero he Complex.I_ne_zero)
  obtain ⟨F, h, hFc, hF, Hh⟩ := H.ht
  obtain ⟨k₀, hk₀⟩ := hx
  have hdom : dom x = univ := eq_univ_of_forall fun p => Or.inr ⟨k₀, hk₀⟩
  rw [hdom] at hFc Hh
  have hκ2 : 2 ≤ kap n m := by
    unfold kap
    have : 1 * 1 ≤ m * (n - 1) := Nat.mul_le_mul hm (by omega)
    omega
  let Q : ℂ[X] := C (e ^ 2) * ∏ k ∈ Finset.univ.erase k₀, (X ^ 2 - C (x k ^ 2)) ^ m
  have hQe : ∀ p, Q.eval p = e ^ 2 * ∏ k ∈ Finset.univ.erase k₀, (p ^ 2 - x k ^ 2) ^ m := by
    intro p; simp only [Q]; rw [eval_mul, eval_prod]; simp
  have hQF : ∀ p, F p = Q.eval p := by
    have h3 : ∀ p : ℂ, p ≠ 0 → F p = Q.eval p := by
      intro p hp
      refine mul_right_cancel₀ (pow_ne_zero (2 * m) hp) ?_
      rw [hF p hp, hQe, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hk₀]
      rw [show (p ^ 2 - 0 ^ 2 : ℂ) = p ^ 2 by ring, ← pow_mul]; ring
    exact fun p => congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (continuousOn_univ.1 hFc) Q.continuous fun p hp => h3 p hp) p
  obtain rfl : F = fun p => Q.eval p := funext hQF
  have hpq : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by rw [← Complex.exp_add]; simp
  obtain ⟨R, hR⟩ := trunc_sq (useries m x) (Eu m x) (useries_sq m x) (kap n m + kap n m)
  obtain ⟨p1, p2⟩ := one_end Hh hκ2 le_rfl he hR
    (by rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, useries_const]; exact one_ne_zero)
    (by have := PowerSeries.natDegree_trunc_lt (useries m x) (kap n m + kap n m); omega)
    (by rw [trunc_u _ _ _ _ (by omega)]; exact hu)
    (fun z => right_form (by omega) m e x (hpq z) (hF _ (Complex.exp_ne_zero z)))
  have hgE : (gE m e x).re = esum (kap n m) (endA e (kap n m) (PowerSeries.trunc (kap n m + kap n m + 1) (useries m x)))
        (endB e (kap n m) (kap n m) (PowerSeries.trunc (kap n m + kap n m + 1) (useries m x))) := by
    rw [gE_eq, Finset.sum_eq_zero, mul_zero, Complex.zero_re, add_zero]
    intro i hi
    have : i < m - 1 := by simpa using hi
    rw [vv_zero m _ _ (by omega) x ⟨k₀, hk₀⟩, mul_zero]
  rw [hgE]
  refine ⟨p1, fun h3 => ?_⟩
  have hW : derivative (Wx m e x) ^ 2 = Q := p2 h3
  set W := Wx m e x with hWd
  have hQ0 : Q ≠ 0 := mul_ne_zero (C_ne_zero.2 (pow_ne_zero 2 he)) (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (X_pow_sub_C_ne_zero two_pos _))
  have hW0 : derivative W ≠ 0 := fun h0 => hQ0 (by rw [← hW, h0]; simp)
  have hWe : ∀ p, (derivative W).eval p ^ 2 = Q.eval p := fun p => by rw [← hW, eval_pow]
  have hWc : Continuous fun p => W.eval p := W.continuous
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p, h p = |(W.eval p).im + c| := by
    let D : Set ℂ := {p | (derivative W).IsRoot p}ᶜ
    have hfin : {p | (derivative W).IsRoot p}.Finite := Polynomial.finite_setOf_isRoot hW0
    have hD : IsConnected D := hfin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    have hDo : IsOpen D := hfin.isClosed.isOpen_compl
    have hDn : ∀ p ∈ D, Q.eval p ≠ 0 := fun p hp h0 => hp (by
      have := hWe p; rw [h0] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this)
    obtain ⟨c, hc⟩ := height_const hDo hD.isPreconnected hD.nonempty (fun p hp => Hh.loc p (mem_univ _) (hDn p hp)) (S := fun p => W.eval p)
      W.differentiable.differentiableOn (fun p _ => by rw [Polynomial.deriv]; exact hWe p) hDn
    refine ⟨c, fun p => ?_⟩
    have hDd : Dense D := hfin.countable.dense_compl ℝ
    exact congrFun (Continuous.ext_on hDd (continuousOn_univ.1 Hh.cont) (by fun_prop) fun p hp => hc p hp) p
  have hQx : ∀ l, x l ≠ 0 → Q.eval (x l) = 0 ∧ Q.eval (-(x l)) = 0 := by
    intro l hl
    have hlk : l ∈ Finset.univ.erase k₀ := Finset.mem_erase.2 ⟨fun h0 => hl (by rw [h0, hk₀]), Finset.mem_univ _⟩
    constructor <;> rw [hQe, Finset.prod_eq_zero hlk, mul_zero] <;> simp <;> omega
  have hz : ∀ p, Q.eval p = 0 → (W.eval p).im + c = 0 := fun p hp => by
    have := Hh.zero p (mem_univ _) hp
    rw [hc] at this; exact abs_eq_zero.1 this
  have hW00 : W.eval 0 = 0 := Wx_zero m e x
  obtain ⟨l₀, hl₀⟩ : ∃ l, x l ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hx0 (funext hcon)
  have hc0 : c = 0 := by
    rcases Nat.even_or_odd (kap n m) with h4 | h4
    · have h5 : (derivative W).eval 0 = 0 := by
        rw [← coeff_zero_eq_eval_zero, coeff_derivative]
        have : W.coeff (0 + 1) = 0 := by
          rw [hWd]; unfold Wx endA
          rw [sum_coeff (fun i => e * (PowerSeries.trunc (kap n m + kap n m + 1) (useries m x)).coeff (kap n m - (i + 1)) / (i + 1)),
            ite_eq_left (by omega), trunc_u _ _ _ _ (by omega), uc_odd m (by
              obtain ⟨j, hj⟩ := h4; exact ⟨j - 1, by omega⟩)]
          simp
        rw [this, zero_mul]
      have h6 := hz 0 (by rw [← hWe, h5]; simp)
      rw [hW00, Complex.zero_im, zero_add] at h6; exact h6
    · have h5 := hz _ (hQx l₀ hl₀).1
      have h6 := hz _ (hQx l₀ hl₀).2
      rw [Wx_parity, h4.neg_one_pow, neg_one_mul, Complex.neg_im] at h6
      linarith
  have hWr : ∀ l, (W.eval (x l)).im = 0 := by
    intro l
    by_cases hl : x l = 0
    · rw [hl, hW00, Complex.zero_im]
    · have := hz _ (hQx l hl).1; rw [hc0, add_zero] at this; exact this
  have hsq : ∀ l, (W.eval (x l) ^ 2).re = (W.eval (x l)).re ^ 2 := fun l => by rw [sq, Complex.mul_re, hWr l]; ring
  have hg3 : (g3 m e x).re = ∑ l, (W.eval (x l)).re ^ 2 := by unfold g3; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun l _ => hsq l
  rw [hg3]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h4 => ?_
  have h5 : ∀ l, W.eval (x l) = 0 := fun l => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h4.symm l (Finset.mem_univ l)
    exact Complex.ext (by simpa using this) (hWr l)
  have h6 := root_unique_of_deriv_roots W hW0 (fun a ha => by
    have h7 : Q.eval a = 0 := by rw [← hWe, show (derivative W).eval a = 0 from ha]; simp
    rw [hQe] at h7
    have h8 := (mul_eq_zero.1 h7).resolve_left (pow_ne_zero 2 he)
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 h8
    have h9 : a ^ 2 = x k ^ 2 := sub_eq_zero.1 (pow_eq_zero_iff (by omega) |>.1 hk)
    show W.eval a = 0
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h9 with rfl | rfl
    · exact h5 k
    · rw [Wx_parity, h5 k, mul_zero]) (x l₀) (-(x l₀))
    (by show (derivative W).eval _ = 0; have := hWe (x l₀); rw [(hQx l₀ hl₀).1] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this)
    (by show (derivative W).eval _ = 0; have := hWe (-(x l₀)); rw [(hQx l₀ hl₀).2] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this)
  exact hl₀ (by linear_combination (1 / 2 : ℂ) * h6)

theorem isF_gE (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) (e : ℂ) : IsF (2 * kap n m) (gE (n := n) m e) := by
  unfold gE
  refine IsF.add (IsF.smul _ (IsF.sum _ _ fun i hi => ?_)) (IsF.smul _ (IsF.sum _ _ fun i hi => ?_))
  · have : i < kap n m := by simpa using hi
    exact (IsF.smul _ ((isF_uc m _).mul (isF_uc m _))).congr_deg (by omega)
  · have : i < m - 1 := by simpa using hi
    refine (IsF.smul _ (isF_vv m _ _ (by omega))).congr_deg ?_
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [kap, Nat.add_sub_cancel]
    have : (j + 1) * (2 * m) = 2 * (m * j) + 2 * m := by ring
    omega

theorem Wx_eval (m : ℕ) (e : ℂ) (x : Fin n → ℂ) (p : ℂ) :
    (Wx m e x).eval p = ∑ i ∈ Finset.range (kap n m), e * uc m (kap n m - (i + 1)) x / (i + 1) * p ^ (i + 1) := by
  unfold Wx endA
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < kap n m := by simpa using hi
  rw [trunc_u _ _ _ _ (by omega)]
  simp

theorem isF_g3 (m : ℕ) (e : ℂ) : IsF (2 * kap n m) (g3 (n := n) m e) := by
  unfold g3
  refine IsF.sum _ _ fun l _ => ?_
  have h1 : IsF (kap n m) fun x : Fin n → ℂ => (Wx m e x).eval (x l) := by
    simp only [Wx_eval]
    refine IsF.sum _ _ fun i hi => ?_
    have hi' : i < kap n m := by simpa using hi
    have h2 := (IsF.smul (e / (i + 1)) (isF_uc (n := n) m (kap n m - (i + 1)))).mul ((IsF.var l).pow (i + 1))
    refine IsF.congr_deg (D := kap n m - (i + 1) + 1 * (i + 1)) ?_ (by omega)
    convert h2 using 2
    ring
  exact (h1.pow 2).congr_deg (by ring)

theorem isF_rho (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) (e : ℂ) : IsF (kap n m) (rho1 (n := n) m e) ∧ IsF (kap n m) (rho2 (n := n) m e) := by
  refine ⟨(IsF.smul _ (isF_vc m _ (by omega))).congr_deg ?_, IsF.smul _ (isF_uc m _)⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [kap, Nat.add_sub_cancel]
  have : (j + 1) * m = m * j + m := by ring
  omega

set_option maxHeartbeats 3200000 in
/-- **DNPOS, the form.** Let `S` be a closed cone in `ℂⁿ` such that all periods are real at each point `x ≠ 0` of `S`. Then there is a
form `g` of degree `2 m (n-1) + 2`, invariant under all signed permutations, with `Re g > 0` on `S - 0`. -/
theorem core (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e ≠ 0) (S : Set (Fin n → ℂ)) (hS : IsClosed S)
    (hcone : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S) (H : ∀ x ∈ S, x ≠ 0 → HasHeight m e x) :
    ∃ g : (Fin n → ℂ) → ℂ, IsF (2 * kap n m) g ∧ (∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ k, s k = 1 ∨ s k = -1) → ∀ x, g (sact τ s x) = g x) ∧
      ∀ x ∈ S, x ≠ 0 → 0 < (g x).re := by
  have hn1 : 1 ≤ n := by omega
  have hom : ∀ {D : ℕ} {f : (Fin n → ℂ) → ℂ}, IsF D f → ∀ x, ∀ t : ℝ, 0 < t → f (t • x) = ((t ^ D : ℝ) : ℂ) * f x := by
    intro D f hf x t _
    have := hf.smul_apply (t : ℂ) x
    push_cast; rw [← this]; congr 1
  have homr : ∀ {D : ℕ} {f : (Fin n → ℂ) → ℂ}, IsF D f → ∀ x, ∀ t : ℝ, 0 < t → (f (t • x)).re = t ^ D * (f x).re := by
    intro D f hf x t ht; rw [hom hf x t ht, Complex.re_ofReal_mul]
  have f1 := (isF_rho hn1 hm e).1
  have f2 := (isF_rho hn1 hm e).2
  have fE := isF_gE hn1 hm e
  have f3 := isF_g3 (n := n) m e
  have res : ∀ x ∈ S, x ≠ 0 → (rho1 m e x).re ^ 2 + (rho2 m e x).re ^ 2 = 0 → rho1 m e x = 0 ∧ rho2 m e x = 0 := by
    intro x hx h0 hr
    have h2 := H x hx h0
    have h3 : (rho1 m e x).re = 0 := by nlinarith [sq_nonneg (rho1 m e x).re, sq_nonneg (rho2 m e x).re]
    have h4 : (rho2 m e x).re = 0 := by nlinarith [sq_nonneg (rho1 m e x).re, sq_nonneg (rho2 m e x).re]
    exact ⟨Complex.ext h3 h2.r1, Complex.ext h4 h2.r2⟩
  have A0 : ∀ x ∈ S, x ≠ 0 → (rho1 m e x).re ^ 2 + (rho2 m e x).re ^ 2 = 0 → 0 ≤ (gE m e x).re := by
    intro x hx h0 hr
    obtain ⟨h5, h6⟩ := res x hx h0 hr
    by_cases hx' : ∃ k, x k = 0
    · exact (gE_nonneg hn hm he (H x hx h0) hx' h0 h6).1
    · push Not at hx'
      exact (gE_pos hn hm he (H x hx h0) hx' h5 h6).le
  have A1 : ∀ x ∈ S, x ≠ 0 → (rho1 m e x).re ^ 2 + (rho2 m e x).re ^ 2 = 0 → (gE m e x).re = 0 → 0 < (g3 m e x).re := by
    intro x hx h0 hr hE
    obtain ⟨h5, h6⟩ := res x hx h0 hr
    by_cases hx' : ∃ k, x k = 0
    · exact (gE_nonneg hn hm he (H x hx h0) hx' h0 h6).2 hE
    · push Not at hx'
      exact ((gE_pos hn hm he (H x hx h0) hx' h5 h6).ne' hE).elim
  obtain ⟨a, b, ha, hb, hab⟩ := good_form_on_cone S hS hcone (2 * kap n m) (fun x => (gE m e x).re) (fun x => (g3 m e x).re)
    (fun x => (rho1 m e x).re ^ 2 + (rho2 m e x).re ^ 2) (Complex.continuous_re.comp fE.continuous) (Complex.continuous_re.comp f3.continuous)
    (((Complex.continuous_re.comp f1.continuous).pow 2).add ((Complex.continuous_re.comp f2.continuous).pow 2))
    (homr fE) (homr f3) (fun x t ht => by rw [homr f1 x t ht, homr f2 x t ht]; ring) (fun x => by positivity)
    A0 A1
  · refine ⟨fun x => gE m e x + a * g3 m e x + b * (rho1 m e x ^ 2 + rho2 m e x ^ 2), ?_, fun τ s hs x => ?_, fun x hx h0 => ?_⟩
    · exact (fE.add (IsF.smul _ f3)).add (IsF.smul _ (((f1.pow 2).congr_deg (by ring)).add ((f2.pow 2).congr_deg (by ring))))
    · have e1 : gE m e (sact τ s x) = gE m e x := by
        unfold gE
        simp only [uc_sact m _ τ hs]
        congr 2
        refine Finset.sum_congr rfl fun i hi => ?_
        have : i < m - 1 := by simpa using hi
        rw [vv_sact m _ _ (by omega) τ hs]
      have e2 : rho1 m e (sact τ s x) ^ 2 = rho1 m e x ^ 2 := by unfold rho1; rw [mul_pow, vc_sact_sq m _ (by omega) τ hs, ← mul_pow]
      have e3 : rho2 m e (sact τ s x) = rho2 m e x := by unfold rho2; rw [uc_sact m _ τ hs]
      have e4 : g3 m e (sact τ s x) = g3 m e x := by
        unfold g3
        rw [← Equiv.sum_comp τ fun l => (Wx m e x).eval (x l) ^ 2]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : Wx m e (sact τ s x) = Wx m e x := by unfold Wx; rw [useries_sact m τ hs]
        rw [h1]
        show (Wx m e x).eval (s l * x (τ l)) ^ 2 = _
        rcases hs l with h2 | h2
        · rw [h2, one_mul]
        · rw [h2, neg_one_mul, Wx_parity, mul_pow, ← pow_mul, mul_comm (kap n m) 2, pow_mul]; simp
      simp only [e1, e2, e3, e4]
    · have h1 := hab x hx h0
      have h2 := H x hx h0
      have h3 : (rho1 m e x ^ 2).re = (rho1 m e x).re ^ 2 := by rw [sq, Complex.mul_re, h2.r1]; ring
      have h4 : (rho2 m e x ^ 2).re = (rho2 m e x).re ^ 2 := by rw [sq, Complex.mul_re, h2.r2]; ring
      simp only [Complex.add_re, Complex.re_ofReal_mul, h3, h4]
      exact h1

end DNPOS
