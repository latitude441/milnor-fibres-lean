/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PrHasDerivAt
public import Library.MilnorSteps.ResSingle

@[expose] public section

/-!
# The expansions of the branches of the root at infinity and at 0 (Section 8.2)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Section 8.2, equation (8.2). `φ_x(p)` is the rational function of the paper, `N = m(n-1)`, `b_k` are the coefficients of the branch of `φ_x^(1/2)` at infinity and `a_k` those of the branch at the pole `0`.

HAND PROOF.
1. (`root_gen`) Let `T`, `Q`, `R` be polynomials with `T² = Q + q^(K+1) R` and `T(0) ≠ 0`. Near `q = 0` the function `1 - q^(K+1) R/T²` is near `1`; let `ρ` be its square root with `ρ(0) = 1`. Then `(Tρ)² = Q`, and `Tρ = T + q^(K+1) W` with `W = -(R/T)/(1 + ρ)`, which is holomorphic near `0`.
2. (`prim_gen`) For a holomorphic `W` near `0` the function `q^e W(q)` has a primitive near `0` of the size `|q|^(e+1)`.
3. (`ends_infty`) Put `q = 1/p`. Then `φ_x(p) = p^(2N) Q(q)` with a polynomial `Q`, `Q(0) = 1`. Let `T` be the part of the formal square root of `Q` up to the degree `2N + 2`. Then `T² = Q + q^(2N+3) R`. By step 1 the function `p^N (T(q) + q^(2N+3) W(q))` has the square `φ_x(p)` for large `|p|`. Its first part is the sum of the `b_k p^k`, `-N-2 ≤ k ≤ N`. The rest is `q^(N+3) W(q)`, of the size `|p|^(-N-3)`. In the variable `p` its primitive is by step 2 of the size `|p|^(-N-2)`.
4. (`ends_zero`) If no `x_k` is `0`, then `φ_x(p) = (-1)^(nm) p^(-2m) Q(p)` with a polynomial `Q`, `Q(0) ≠ 0`. Take the part `T` of the formal square root up to the degree `m + N` and use steps 1 and 2 again. The function `i^(nm) p^(-m) (T(p) + p^(m+N+1) W(p))` has the square `φ_x(p)`. The rest is of the size `|p|^(N+1)`, its primitive of the size `|p|^(N+2)`.

FIDELITY STATEMENT. `phi m x` is `φ_x`; `DNPOS.useries m x` and `DNPOS.vseries m x` are the formal series of the two products whose coefficients are the `b_k` and, up to `i^(nm)`, the `a_k`. In `ends_zero` the number `N` is any cut.
Differences: the statements give the sums up to a finite order with a bound for the rest: at infinity one fixed order, at `0` each order. They name the sum with the rest by its square only. The full convergent series, and the branches themselves, are in `MilnorFibres.BranchSeries.branch_infty` and `branch_zero`; that some coefficients are `0` is in `MilnorFibres.CoefficientForms.coefficient_forms`.
The readers' verdicts are in CORRESPONDENCE.md at Section 8.2.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric Polynomial

/-- a holomorphic root of a polynomial with the given beginning -/
theorem root_gen {T Q R : ℂ[X]} {K : ℕ} (hR : T ^ 2 = Q + X ^ (K + 1) * R) (hT0 : T.eval 0 ≠ 0) :
    ∃ r > 0, ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (ball 0 r) ∧
      ∀ q ∈ ball (0:ℂ) r, (T.eval q + q ^ (K + 1) * W q) ^ 2 = Q.eval q := by
  set f : ℂ → ℂ := fun q => 1 - q ^ (K + 1) * R.eval q / T.eval q ^ 2 with hf
  have hf0 : f 0 = 1 := by simp [hf]
  have hTd : ∀ q, DifferentiableAt ℂ (fun q => T.eval q) q := fun q => T.differentiable q
  have hRd : ∀ q, DifferentiableAt ℂ (fun q => R.eval q) q := fun q => R.differentiable q
  have hfd : ∀ q, T.eval q ≠ 0 → DifferentiableAt ℂ f q := fun q h =>
    (differentiableAt_const _).sub ((((differentiableAt_id).pow _).mul (hRd q)).div ((hTd q).pow 2) (pow_ne_zero 2 h))
  have e1 : ∀ᶠ q in 𝓝 (0:ℂ), T.eval q ≠ 0 := (hTd 0).continuousAt.eventually_ne hT0
  have e2 : ∀ᶠ q in 𝓝 (0:ℂ), f q ∈ slitPlane :=
    (hfd 0 hT0).continuousAt.eventually (isOpen_slitPlane.mem_nhds (by rw [hf0]; simp))
  have e3 : ∀ᶠ q in 𝓝 (0:ℂ), 1 + f q ^ (1/2 : ℂ) ≠ 0 := by
    have : ContinuousAt (fun q => 1 + f q ^ (1/2 : ℂ)) 0 := continuousAt_const.add
      ((hfd 0 hT0).continuousAt.cpow continuousAt_const (by rw [hf0]; simp))
    exact this.eventually_ne (by rw [hf0]; norm_num)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  refine ⟨r, hr, fun q => - (R.eval q / T.eval q) / (1 + f q ^ (1/2 : ℂ)), fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hb q hq
    exact (((hRd q).div (hTd q) h1).neg.div ((differentiableAt_const _).add ((hfd q h1).cpow_const h2)) h3).differentiableWithinAt
  · obtain ⟨h1, h2, h3⟩ := hb q hq
    set ρ := f q ^ (1/2 : ℂ) with hρ
    have hρ2 : ρ ^ 2 = f q := by rw [hρ, ← Complex.cpow_nat_mul]; norm_num
    have h4 : T.eval q + q ^ (K + 1) * (- (R.eval q / T.eval q) / (1 + ρ)) = T.eval q * ρ := by
      have h5 : ρ ^ 2 * T.eval q ^ 2 = T.eval q ^ 2 - q ^ (K + 1) * R.eval q := by
        rw [hρ2, hf]; field_simp
      field_simp
      linear_combination -h5
    rw [h4, mul_pow, hρ2]
    have h6 := congrArg (Polynomial.eval q) hR
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at h6
    rw [hf]; field_simp
    linear_combination h6

/-- a primitive of `s^e W(s)` near `0` -/
theorem prim_gen {W : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hW : DifferentiableOn ℂ W (ball 0 r)) (e : ℕ) :
    ∃ r' > 0, r' ≤ r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ Φ : ℂ → ℂ, ∀ s ∈ ball (0:ℂ) r',
      HasDerivAt Φ (s ^ e * W s) s ∧ ‖Φ s‖ ≤ C * ‖s‖ ^ (e + 1) ∧ ‖W s‖ ≤ C ∧ ContinuousAt W s := by
  have hWc : ContinuousAt W 0 := (hW.differentiableAt (ball_mem_nhds 0 hr)).continuousAt
  have e1 : ∀ᶠ q in 𝓝 (0:ℂ), ‖W q‖ < ‖W 0‖ + 1 := hWc.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r₁, hr₁, hb⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set r' := min r r₁ with hr'
  have hr'0 : 0 < r' := by positivity
  have hs1 : ball (0:ℂ) r' ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hs2 : ball (0:ℂ) r' ⊆ ball 0 r₁ := ball_subset_ball (min_le_right _ _)
  have hd : DifferentiableOn ℂ (fun s => s ^ e * W s) (ball 0 r') :=
    DifferentiableOn.mul (by fun_prop) (hW.mono hs1)
  obtain ⟨Φ, hΦ⟩ := hd.isExactOn_ball
  have hbd : ∀ s ∈ ball (0:ℂ) r', ‖s ^ e * W s‖ ≤ (‖W 0‖ + 1) * ‖s‖ ^ e := by
    intro s hs
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ (hs2 hs)).le (by positivity)
  refine ⟨r', hr'0, min_le_left _ _, ‖W 0‖ + 1, by positivity, fun s => Φ s - Φ 0, fun s hs => ⟨(hΦ s hs).sub_const _, ?_, (hb _ (hs2 hs)).le,
    (hW.differentiableAt (isOpen_ball.mem_nhds (hs1 hs))).continuousAt⟩⟩
  have hs' : ‖s‖ < r' := mem_ball_zero_iff.1 hs
  have hsub : closedBall (0:ℂ) ‖s‖ ⊆ ball 0 r' := closedBall_subset_ball hs'
  have := (convex_closedBall (0:ℂ) ‖s‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ) (f' := fun s => s ^ e * W s) (C := (‖W 0‖ + 1) * ‖s‖ ^ e)
    (fun z hz => (hΦ z (hsub hz)).hasDerivWithinAt) (fun z hz => (hbd z (hsub hz)).trans (by
      rw [mem_closedBall_zero_iff] at hz; gcongr)) (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
  rw [sub_zero] at this
  rw [pow_succ, ← mul_assoc]; exact this

variable {n : ℕ}

theorem trunc_eval (F : PowerSeries ℂ) (K : ℕ) (q : ℂ) : (PowerSeries.trunc (K + 1) F).eval q = ∑ i ∈ Finset.range (K + 1), PowerSeries.coeff i F * q ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := K + 1) (PowerSeries.natDegree_trunc_lt F K)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- `φ` near infinity -/
theorem phi_inf (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) :
    phi m x p = (p ^ (m * (n - 1))) ^ 2 * (DNPOS.Eu m x).eval p⁻¹ := by
  rw [phi_eq m x hp, DNPOS.eval_Eu]
  have h1 : ∏ k, (p ^ 2 - x k ^ 2) ^ m = p ^ (2 * m * n) * ∏ k, (1 - x k ^ 2 * p⁻¹ ^ 2) ^ m := by
    rw [show p ^ (2 * m * n) = ∏ _k : Fin n, (p ^ 2) ^ m by simp [← pow_mul], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_pow]; congr 1; field_simp
  rw [h1, ← mul_assoc]; congr 1
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [zpow_neg, show p ^ (2 * (m:ℤ)) = p ^ (2 * m) by norm_cast, Nat.add_sub_cancel]
  field_simp; ring

/-- `φ` near zero -/
theorem phi_zer (m : ℕ) (x : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) :
    phi m x p = ((I ^ (n * m)) * p⁻¹ ^ m) ^ 2 * (DNPOS.Ev m x).eval p := by
  rw [phi_eq m x hp, DNPOS.eval_Ev]
  have h1 : ∏ k, (p ^ 2 - x k ^ 2) ^ m = (Complex.I ^ (n * m)) ^ 2 * ∏ k, (x k ^ 2 - p ^ 2) ^ m := by
    rw [show (Complex.I ^ (n * m)) ^ 2 = ∏ _k : Fin n, (-1 : ℂ) ^ m by
      rw [← pow_mul, mul_comm (n * m) 2, pow_mul, Complex.I_sq]; simp [← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_pow]; congr 1; ring
  rw [h1, zpow_neg, show p ^ (2 * (m:ℤ)) = p ^ (2 * m) by norm_cast]
  rw [mul_pow, ← pow_mul p⁻¹ m 2, inv_pow, mul_comm m 2]; ring

/-- the expansion at infinity: `g_∞ = ∑_{k = -N-2}^{N} b_k p^k + er'`, and `er` is a primitive of `er'` -/
theorem ends_infty (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) :
    ∃ R₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ er er' : ℂ → ℂ, ∀ p : ℂ, R₀ < ‖p‖ →
      HasDerivAt er (er' p) p ∧ ‖er p‖ ≤ C * ‖p‖⁻¹ ^ (m * (n - 1) + 2) ∧ ‖er' p‖ ≤ C * ‖p‖⁻¹ ^ (m * (n - 1) + 3) ∧ ContinuousAt er' p ∧
      ((∑ i ∈ Finset.range (2 * (m * (n - 1)) + 3), PowerSeries.coeff i (DNPOS.useries m x) * p ^ (((m * (n - 1) : ℕ) : ℤ) - i)) + er' p) ^ 2 = phi m x p := by
  set N := m * (n - 1) with hN
  obtain ⟨R, hR⟩ := DNPOS.trunc_sq (DNPOS.useries m x) (DNPOS.Eu m x) (DNPOS.useries_sq m x) (2 * N + 2)
  obtain ⟨r, hr, W, hW, hW2⟩ := root_gen hR (by
    rw [trunc_eval, Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, DNPOS.useries_const]; simp)
  obtain ⟨r', hr', hrr, C, hC, Φ, hΦ⟩ := prim_gen hr hW (N + 1)
  refine ⟨r'⁻¹, by positivity, C, hC, fun p => -Φ p⁻¹, fun p => p⁻¹ ^ (N + 3) * W p⁻¹, fun p hp => ?_⟩
  have hp0 : p ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hp)
  have hb : p⁻¹ ∈ ball (0:ℂ) r' := by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hr' hp
  obtain ⟨h1, h2, h3, h4⟩ := hΦ _ hb
  refine ⟨?_, ?_, ?_, ((continuousAt_inv₀ hp0).pow _).mul (ContinuousAt.comp (f := fun p : ℂ => p⁻¹) h4 (continuousAt_inv₀ hp0)), ?_⟩
  · have := (h1.comp p (hasDerivAt_inv hp0)).neg
    refine this.congr_deriv ?_
    rw [← inv_pow]; ring
  · rw [norm_neg, ← norm_inv]; exact h2
  · rw [norm_mul, norm_pow, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  · rw [phi_inf hn m x hp0, ← hW2 _ (ball_subset_ball hrr hb), ← mul_pow, trunc_eval]
    congr 1
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, inv_pow]; field_simp; rfl
    · rw [← mul_assoc]; congr 1
      rw [show 2 * N + 2 + 1 = N + (N + 3) by ring, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0, one_pow, one_mul]

/-- the expansion at a pole `0`: `g_0 = ∑_{k = -m}^{N} a_k p^k + er'` -/
theorem ends_zero (m N : ℕ) (x : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) :
    ∃ r₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ er er' : ℂ → ℂ, ∀ p : ℂ, p ≠ 0 → ‖p‖ < r₀ →
      HasDerivAt er (er' p) p ∧ ‖er p‖ ≤ C * ‖p‖ ^ (N + 2) ∧ ‖er' p‖ ≤ C * ‖p‖ ^ (N + 1) ∧ ContinuousAt er' p ∧
      ((∑ i ∈ Finset.range (m + N + 1), I ^ (n * m) * PowerSeries.coeff i (DNPOS.vseries m x) * p ^ (-(m : ℤ) + i)) + er' p) ^ 2 = phi m x p := by
  obtain ⟨R, hR⟩ := DNPOS.trunc_sq (DNPOS.vseries m x) (DNPOS.Ev m x) (DNPOS.vseries_sq m x hx) (m + N)
  obtain ⟨r, hr, W, hW, hW2⟩ := root_gen hR (by
    rw [trunc_eval, Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, DNPOS.vseries_const, pow_zero, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hx k))
  obtain ⟨r', hr', hrr, C, hC, Φ, hΦ⟩ := prim_gen hr hW (N + 1)
  have hκ : ‖(I:ℂ) ^ (n * m)‖ = 1 := by rw [norm_pow, norm_I, one_pow]
  refine ⟨r', hr', C, hC, fun p => I ^ (n * m) * Φ p, fun p => I ^ (n * m) * (p ^ (N + 1) * W p), fun p hp0 hp => ?_⟩
  have hb : p ∈ ball (0:ℂ) r' := mem_ball_zero_iff.2 hp
  obtain ⟨h1, h2, h3, h4⟩ := hΦ _ hb
  refine ⟨h1.const_mul _, ?_, ?_, continuousAt_const.mul ((continuousAt_id.pow _).mul h4), ?_⟩
  · rw [norm_mul, hκ, one_mul]; exact h2
  · rw [norm_mul, hκ, one_mul, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  · rw [phi_zer m x hp0, ← hW2 _ (ball_subset_ball hrr hb), ← mul_pow, trunc_eval]
    congr 1
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_add₀ hp0, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]; ring
    · rw [show m + N + 1 = m + (N + 1) by ring, pow_add]
      have : p⁻¹ ^ m * p ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp0, one_pow]
      linear_combination (-(I ^ (n * m) * p ^ (N + 1) * W p)) * this

end PLZ1
