/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ContTruncRoot

@[expose] public section

/-!
# The flux of a height field through a circle far to the right

HAND PROOF. Write `z = x + it` and integrate over `0 ≤ t ≤ 2π`.
1. `integral_exp_int`, `integral_modes`: the integral of `e^(int)` is `0` for an integer `n ≠ 0`. So, for `k ≥ 1`, the integral of `Im(a e^(kz)) Im(b e^(-lz))` is `-π Re(ab)` if `k = l`, and `0` if not.
2. `integral_poly`: for polynomials `A`, `P`, with `A(0) = 0`, the integral of `Im A(e^z) Im P(e^(-z))` is the finite sum of the terms `-π Re(A_k P_k)`.
3. `flux_right`: for large `x` let `s = Im(A(e^z) + B(e^(-z)) + e^(-(K+1)z) G(e^(-z)))`, with `G` analytic at `0`, and let `Y = A(e^z) + C(e^(-z))` be the comparison function. `root_eq` gives the complex derivative of `s`. In the integrand of the flux replace the truncations `θ(s)`, `Ξ(s)` by `s`; the error is at most `2δ` times a bound that depends on `x`.
4. In the rest, the terms without `P = B - C` cancel. The main part is `-Im A · Im(XP') - Im(XA') · Im P`, and each other term has a factor `e^(-z)` that is left over. By the bounds of polynomials on the unit disc (`poly_bound`, `poly_bound0`, `poly_bound_top`) these terms are at most `M e^(-x)`.
5. By step 2 the integral of the main part is `2π ∑ k Re(A_k (B_k - C_k))`. First take `x` so large that `2π M e^(-x) ≤ ε/2`, then `δ` so small that the error of step 3 is at most `ε/2`.

FIDELITY. This is a support file and states no printed result.
-/

open Metric Set Filter Topology MeasureTheory Polynomial

namespace DNPOS

theorem integral_exp_int {n : ℤ} (hn : n ≠ 0) : ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (n * Complex.I * t) = 0 := by
  have hc : (n * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have : (n * Complex.I : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]; simp

theorem integral_re_exp (c : ℂ) (n : ℤ) : ∫ t in (0 : ℝ)..(2 * Real.pi), (c * Complex.exp (n * Complex.I * t)).re
    = if n = 0 then 2 * Real.pi * c.re else 0 := by
  have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), (c * Complex.exp (n * Complex.I * t)).re
      = (∫ t in (0 : ℝ)..(2 * Real.pi), c * Complex.exp (n * Complex.I * t)).re := by
    have h2 : Continuous fun t : ℝ => c * Complex.exp (n * Complex.I * t) := by fun_prop
    exact Complex.reCLM.intervalIntegral_comp_comm (h2.intervalIntegrable _ _)
  rw [h1, intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst h; simp [mul_comm]
  · rw [integral_exp_int h]; simp

theorem im_mul_im (u v : ℂ) : u.im * v.im = ((u * (starRingEnd ℂ) v).re - (u * v).re) / 2 := by
  simp [Complex.mul_re]

/-- Orthogonality of `Im (a e^{kz})` and `Im (b e^{-lz})` on a circle, `k ≥ 1`. -/
theorem integral_modes (a b : ℂ) (x : ℝ) {k l : ℕ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (a * Complex.exp (pt x t) ^ k).im * (b * Complex.exp (-(pt x t)) ^ l).im
      = if k = l then -(Real.pi * (a * b).re) else 0 := by
  have e1 : ∀ t : ℝ, (a * Complex.exp (pt x t) ^ k) * (b * Complex.exp (-(pt x t)) ^ l)
      = (a * b * Complex.exp (((k : ℝ) - l) * x)) * Complex.exp (((k : ℤ) - l : ℤ) * Complex.I * t) := by
    intro t
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have : (a * b * Complex.exp (((k : ℝ) - l) * x)) * Complex.exp (((k : ℤ) - l : ℤ) * Complex.I * t)
      = a * b * Complex.exp (((k : ℝ) - l) * x + ((k : ℤ) - l : ℤ) * Complex.I * t) := by rw [Complex.exp_add]; ring
    rw [this, show a * Complex.exp (k * pt x t) * (b * Complex.exp (l * -pt x t)) = a * b * Complex.exp (k * pt x t + l * -pt x t) by
      rw [Complex.exp_add]; ring]
    congr 2; unfold pt; push_cast; ring
  have e2 : ∀ t : ℝ, (a * Complex.exp (pt x t) ^ k) * (starRingEnd ℂ) (b * Complex.exp (-(pt x t)) ^ l)
      = (a * (starRingEnd ℂ) b * Complex.exp (((k : ℝ) - l) * x)) * Complex.exp (((k : ℤ) + l : ℤ) * Complex.I * t) := by
    intro t
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, map_mul, ← Complex.exp_conj]
    have : (a * (starRingEnd ℂ) b * Complex.exp (((k : ℝ) - l) * x)) * Complex.exp (((k : ℤ) + l : ℤ) * Complex.I * t)
      = a * (starRingEnd ℂ) b * Complex.exp (((k : ℝ) - l) * x + ((k : ℤ) + l : ℤ) * Complex.I * t) := by rw [Complex.exp_add]; ring
    rw [this, show a * Complex.exp (k * pt x t) * ((starRingEnd ℂ) b * Complex.exp ((starRingEnd ℂ) (l * -pt x t)))
      = a * (starRingEnd ℂ) b * Complex.exp (k * pt x t + (starRingEnd ℂ) (l * -pt x t)) by rw [Complex.exp_add]; ring]
    congr 2; unfold pt; simp; ring
  simp_rw [im_mul_im, e1, e2]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_re_exp, integral_re_exp]
  have h3 : (k : ℤ) + l ≠ 0 := by omega
  rw [if_neg h3]
  split_ifs with h4 h5 h5
  · subst h5; simp; ring
  · omega
  · omega
  · simp

/-- `X P'`. -/
noncomputable def eul (P : ℂ[X]) : ℂ[X] := X * derivative P

theorem eul_coeff (P : ℂ[X]) (k : ℕ) : (eul P).coeff k = k * P.coeff k := by
  unfold eul
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem hasDerivAt_eval_exp (P : ℂ[X]) (z : ℂ) : HasDerivAt (fun z => P.eval (Complex.exp z)) ((eul P).eval (Complex.exp z)) z := by
  have := (P.hasDerivAt (Complex.exp z)).comp z (Complex.hasDerivAt_exp z)
  exact this.congr_deriv (by simp [eul, mul_comm])

theorem hasDerivAt_eval_exp_neg (P : ℂ[X]) (z : ℂ) :
    HasDerivAt (fun z => P.eval (Complex.exp (-z))) (-(eul P).eval (Complex.exp (-z))) z := by
  have := (hasDerivAt_eval_exp P (-z)).comp z (hasDerivAt_neg z)
  exact this.congr_deriv (by ring)

theorem eval_sum {P : ℂ[X]} {K : ℕ} (h : P.natDegree ≤ K) (p : ℂ) : P.eval p = ∑ k ∈ Finset.range (K + 1), P.coeff k * p ^ k :=
  eval_eq_sum_range' (by omega) p

/-- The product of two finite sums of modes on a circle. -/
theorem integral_poly {A P : ℂ[X]} {K : ℕ} (hA : A.natDegree ≤ K) (hA0 : A.coeff 0 = 0) (hP : P.natDegree ≤ K) (x : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (A.eval (Complex.exp (pt x t))).im * (P.eval (Complex.exp (-(pt x t)))).im
      = ∑ k ∈ Finset.range (K + 1), -(Real.pi * (A.coeff k * P.coeff k).re) := by
  simp_rw [eval_sum hA, eval_sum hP, Complex.im_sum, Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by unfold pt; fun_prop) _ _]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by unfold pt; fun_prop) _ _]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [hA0]
  · simp_rw [integral_modes _ _ x hk0.ne']
    rw [Finset.sum_ite_eq, if_pos hk]

theorem poly_bound (P : ℂ[X]) : ∃ M, 0 ≤ M ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖P.eval q‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn P.continuous.continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 (by simp)), fun q hq => hM q (by simpa using hq)⟩

theorem poly_bound0 {P : ℂ[X]} (h : P.coeff 0 = 0) : ∃ M, 0 ≤ M ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖P.eval q‖ ≤ M * ‖q‖ := by
  obtain ⟨M, hM, h1⟩ := poly_bound P.divX
  refine ⟨M, hM, fun q hq => ?_⟩
  conv_lhs => rw [← divX_mul_X_add P, h]
  simp only [map_zero, add_zero, eval_mul, eval_X, norm_mul]
  exact mul_le_mul_of_nonneg_right (h1 q hq) (norm_nonneg _)

theorem poly_bound_top {A : ℂ[X]} {K : ℕ} (hA : A.natDegree ≤ K) :
    ∃ M, 0 ≤ M ∧ ∀ p q : ℂ, p * q = 1 → ‖q‖ ≤ 1 → ‖q ^ K * A.eval p‖ ≤ M := by
  refine ⟨∑ k ∈ Finset.range (K + 1), ‖A.coeff k‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun p q hpq hq => ?_⟩
  rw [eval_sum hA, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ K := by simpa [Nat.lt_succ_iff] using hk
  have : q ^ K * (A.coeff k * p ^ k) = A.coeff k * q ^ (K - k) := by
    have h1 : q ^ K = q ^ (K - k) * q ^ k := by rw [← pow_add]; congr 1; omega
    have h2 : p ^ k * q ^ k = 1 := by rw [← mul_pow, hpq, one_pow]
    rw [h1]; linear_combination A.coeff k * q ^ (K - k) * h2
  rw [this, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)

/-- The comparison function `A(e^z) + C(e^{-z})`. -/
noncomputable def Yf (A C : ℂ[X]) (z : ℂ) : ℂ := A.eval (Complex.exp z) + C.eval (Complex.exp (-z))

theorem hasDerivAt_Yf (A C : ℂ[X]) (z : ℂ) :
    HasDerivAt (Yf A C) ((eul A).eval (Complex.exp z) - (eul C).eval (Complex.exp (-z))) z := by
  have := (hasDerivAt_eval_exp A z).add (hasDerivAt_eval_exp_neg C z)
  rw [sub_eq_add_neg]; exact this

theorem Yf_periodic (A C : ℂ[X]) (z : ℂ) : Yf A C (z + 2 * Real.pi * Complex.I) = Yf A C z := by
  unfold Yf
  rw [Complex.exp_periodic, neg_add, ← sub_eq_add_neg, Complex.exp_periodic.sub_eq]

theorem norm_exp_neg_pt (x t : ℝ) : ‖Complex.exp (-(pt x t))‖ = Real.exp (-x) := by
  rw [Complex.norm_exp]; congr 1; simp [pt]

theorem root_eq {s : ℂ → ℝ} {w : ℂ → ℂ} {w' z : ℂ} (hw : HasDerivAt w w' z) (h : s =ᶠ[𝓝 z] fun z => (w z).im) : root s z = w' := by
  unfold root
  rw [((fderiv_im_comp hw.differentiableAt).congr_of_eventuallyEq h).fderiv, hw.deriv]
  apply Complex.ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply]

theorem continuous_fieldX {s : ℂ → ℝ} {Y : ℂ → ℂ} {δ : ℝ} {κ θ Ξ : ℝ → ℝ} (H : IsSigned s) (hY : Differentiable ℂ Y) (hδ : 0 < δ)
    (T : IsTrunc δ κ θ Ξ) : Continuous (fieldX s Y θ Ξ) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨P', _, h, _⟩ := field_div H hY hδ T z
  exact h.continuousAt

theorem differentiable_Yf (A C : ℂ[X]) : Differentiable ℂ (Yf A C) := fun z => (hasDerivAt_Yf A C z).differentiableAt

theorem continuous_pt (x : ℝ) : Continuous (pt x) := by unfold pt; fun_prop

set_option maxHeartbeats 3200000 in
/-- **The flux at the right end.** -/
theorem flux_right {s : ℂ → ℝ} (HS : IsSigned s) (A B C : ℂ[X]) (G : ℂ → ℂ) (K : ℕ) (hA : A.natDegree ≤ K) (hB : B.natDegree ≤ K) (hC : C.natDegree ≤ K)
    (hA0 : A.coeff 0 = 0) (hC0 : C.coeff 0 = 0) (hG : AnalyticAt ℂ G 0) (X₀ : ℝ)
    (hs : ∀ z : ℂ, X₀ < z.re → s z = (A.eval (Complex.exp z) + B.eval (Complex.exp (-z)) + Complex.exp (-z) ^ (K + 1) * G (Complex.exp (-z))).im)
    {ε : ℝ} (hε : 0 < ε) : ∃ X₁, ∀ x ≥ X₁, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ κ θ Ξ, IsTrunc δ κ θ Ξ →
      |flux s (Yf A C) θ Ξ x - 2 * Real.pi * ∑ k ∈ Finset.range (K + 1), k * (A.coeff k * (B.coeff k - C.coeff k)).re| ≤ ε := by
  obtain ⟨r, hr, hGr⟩ := Metric.eventually_nhds_iff_ball.1 (hG.eventually_analyticAt.and
    ((hG.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one ‖G 0‖)).and
      (hG.deriv.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one ‖deriv G 0‖))))
  set N := ‖G 0‖ + 1 + (‖deriv G 0‖ + 1) with hN
  have hN0 : 0 ≤ N := by positivity
  let P := B - C
  have hP : P.natDegree ≤ K := (natDegree_sub_le _ _).trans (max_le hB hC)
  obtain ⟨m1, m10, hm1⟩ := poly_bound_top hA
  have hA' : (eul A).natDegree ≤ K := by
    rw [natDegree_le_iff_coeff_eq_zero] at hA ⊢
    intro k hk; rw [eul_coeff, hA k hk, mul_zero]
  have hP' : (eul P).natDegree ≤ K := by
    have h1 := hP
    rw [natDegree_le_iff_coeff_eq_zero] at h1 ⊢
    intro k hk; rw [eul_coeff, h1 k hk, mul_zero]
  have heul0 : ∀ P : ℂ[X], (eul P).coeff 0 = 0 := fun P => by rw [eul_coeff]; simp
  obtain ⟨m2, m20, hm2⟩ := poly_bound_top hA'
  obtain ⟨m3, m30, hm3⟩ := poly_bound0 hC0
  obtain ⟨m4, m40, hm4⟩ := poly_bound0 (heul0 C)
  obtain ⟨m5, m50, hm5⟩ := poly_bound P
  obtain ⟨m6, m60, hm6⟩ := poly_bound0 (heul0 P)
  let H : ℂ → ℂ := fun q => (K + 1 : ℕ) * G q + q * deriv G q
  have hH : ∀ q ∈ ball (0 : ℂ) r, ‖q‖ ≤ 1 → ‖H q‖ ≤ (K + 2) * N := by
    intro q hq hq1
    have h1 := (hGr q hq).2.1.le
    have h2 := (hGr q hq).2.2.le
    calc ‖H q‖ ≤ (K + 1) * ‖G q‖ + ‖q‖ * ‖deriv G q‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]; push_cast; rfl
      _ ≤ (K + 1) * N + 1 * N := by
          have h3 : ‖G q‖ ≤ N := by rw [hN]; linarith [norm_nonneg (deriv G 0)]
          have h4 : ‖deriv G q‖ ≤ N := by rw [hN]; linarith [norm_nonneg (G 0)]
          gcongr
      _ = (K + 2) * N := by ring
  set M := m1 * ((K + 2) * N) + m2 * N + m3 * (m6 + (K + 2) * N) + (m5 + N) * m4 + (m5 + N) * (m6 + (K + 2) * N) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max (max (X₀ + 1) 1) (max (-Real.log (r / 2)) (Real.log ((2 * Real.pi * M + 1) * (2 / ε)))), fun x hx => ?_⟩
  have hx0 : X₀ + 1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : -Real.log (r / 2) ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx3 : Real.log ((2 * Real.pi * M + 1) * (2 / ε)) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hpi := Real.pi_pos
  have hex : Real.exp (-x) * (2 * Real.pi * M + 1) ≤ ε / 2 := by
    have h1 : (2 * Real.pi * M + 1) * (2 / ε) ≤ Real.exp x := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact hx3
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x)]
    calc 2 * Real.pi * M + 1 = (2 * Real.pi * M + 1) * (2 / ε) * (ε / 2) := by field_simp
      _ ≤ Real.exp x * (ε / 2) := by gcongr
  have hqr : Real.exp (-x) < r := by
    have h1 : Real.exp (-x) ≤ r / 2 := by
      rw [← Real.le_log_iff_exp_le (by positivity)]; linarith
    linarith
  have hq1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  let S' : ℂ → ℂ := fun z => (eul A).eval (Complex.exp z) - (eul B).eval (Complex.exp (-z)) - Complex.exp (-z) ^ (K + 1) * H (Complex.exp (-z))
  have hroot : ∀ t, root s (pt x t) = S' (pt x t) := by
    intro t
    have hq : Complex.exp (-(pt x t)) ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, norm_exp_neg_pt]; exact hqr
    have h1 : HasDerivAt (fun z => A.eval (Complex.exp z) + B.eval (Complex.exp (-z)) + Complex.exp (-z) ^ (K + 1) * G (Complex.exp (-z)))
        (S' (pt x t)) (pt x t) := by
      have e0 : HasDerivAt (fun z => Complex.exp (-z)) (-Complex.exp (-(pt x t))) (pt x t) :=
        ((Complex.hasDerivAt_exp _).comp _ (hasDerivAt_neg _)).congr_deriv (by ring)
      have e1 := ((hGr _ hq).1.differentiableAt.hasDerivAt).comp (pt x t) e0
      have e2 := (e0.pow (K + 1)).mul e1
      refine (((hasDerivAt_eval_exp A _).add (hasDerivAt_eval_exp_neg B _)).add e2).congr_deriv ?_
      simp only [S', H, Function.comp_apply, Nat.add_sub_cancel, Pi.pow_apply]
      ring
    refine root_eq h1 ?_
    have h2 : ∀ᶠ z : ℂ in 𝓝 (pt x t), X₀ < z.re := by
      refine Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ?_)
      simp [pt]; linarith
    exact h2.mono fun z hz => hs z hz
  obtain ⟨m7, m70, hm7⟩ := poly_bound (eul B)
  set M₂ : ℝ := m2 * Real.exp x ^ K + m7 + (K + 2) * N + 2 * (m2 * Real.exp x ^ K + m4) with hM₂
  have hM₂0 : 0 ≤ M₂ := by positivity
  refine ⟨ε / (8 * Real.pi * (M₂ + 1)), by positivity, fun δ hδ hδ' κ θ Ξ T => ?_⟩
  let main : ℝ → ℝ := fun t => -((A.eval (Complex.exp (pt x t))).im * ((eul P).eval (Complex.exp (-(pt x t)))).im)
    - ((eul A).eval (Complex.exp (pt x t))).im * (P.eval (Complex.exp (-(pt x t)))).im
  have hmain : ∫ t in (0 : ℝ)..(2 * Real.pi), main t = 2 * Real.pi * ∑ k ∈ Finset.range (K + 1), k * (A.coeff k * (B.coeff k - C.coeff k)).re := by
    have c1 : Continuous fun t => (A.eval (Complex.exp (pt x t))).im * ((eul P).eval (Complex.exp (-(pt x t)))).im := by
      have := continuous_pt x; fun_prop
    have c2 : Continuous fun t => ((eul A).eval (Complex.exp (pt x t))).im * (P.eval (Complex.exp (-(pt x t)))).im := by
      have := continuous_pt x; fun_prop
    have c3 : Continuous fun t => -((A.eval (Complex.exp (pt x t))).im * ((eul P).eval (Complex.exp (-(pt x t)))).im) := c1.neg
    simp only [main]
    rw [intervalIntegral.integral_sub (c3.intervalIntegrable _ _) (c2.intervalIntegrable _ _), intervalIntegral.integral_neg,
      integral_poly hA hA0 hP', integral_poly hA' (heul0 A) hP, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eul_coeff, eul_coeff, show A.coeff k * (k * P.coeff k) = ((k : ℝ) : ℂ) * (A.coeff k * P.coeff k) by push_cast; ring,
      show k * A.coeff k * P.coeff k = ((k : ℝ) : ℂ) * (A.coeff k * P.coeff k) by push_cast; ring, Complex.re_ofReal_mul]
    simp only [P, coeff_sub]
    ring
  have hpoint : ∀ t, |fieldX s (Yf A C) θ Ξ (pt x t) - main t| ≤ 2 * δ * M₂ + M * Real.exp (-x) := by
    intro t
    set p := Complex.exp (pt x t) with hp
    set q := Complex.exp (-(pt x t)) with hq
    have hpq : p * q = 1 := by rw [hp, hq, ← Complex.exp_add]; simp
    have nq : ‖q‖ = Real.exp (-x) := norm_exp_neg_pt x t
    have nq1 : ‖q‖ ≤ 1 := by rw [nq]; exact hq1
    have hqb : q ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, nq]; exact hqr
    have np : ‖p‖ = Real.exp x := by rw [hp, Complex.norm_exp]; congr 1; simp [pt]
    have b1 := hm1 p q hpq nq1
    have b2 := hm2 p q hpq nq1
    have b3 := hm3 q nq1
    have b4 := hm4 q nq1
    have b5 := hm5 q nq1
    have b6 := hm6 q nq1
    have b7 := hm7 q nq1
    have b8 := hH q hqb nq1
    have b9 : ‖G q‖ ≤ N := by
      have := (hGr q hqb).2.1.le; rw [hN]; linarith [norm_nonneg (deriv G 0)]
    have b2' : ‖(eul A).eval p‖ ≤ m2 * Real.exp x ^ K := by
      have : (eul A).eval p = p ^ K * (q ^ K * (eul A).eval p) := by
        rw [← mul_assoc, ← mul_pow, hpq, one_pow, one_mul]
      rw [this, norm_mul, norm_pow, np, mul_comm]
      gcongr
    have hY : deriv (Yf A C) (pt x t) = (eul A).eval p - (eul C).eval q := (hasDerivAt_Yf A C _).deriv
    have hSv : s (pt x t) = (A.eval p + B.eval q + q ^ (K + 1) * G q).im := hs _ (by simp [pt]; linarith)
    have qk : ‖q ^ (K + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) nq1
    have qk1 : ‖q ^ (K + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow, pow_succ]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nq1)
    set σ := s (pt x t) with hσ
    set f0 := σ * (S' (pt x t)).im - 2 * σ * (deriv (Yf A C) (pt x t)).im + (Yf A C (pt x t)).im * (deriv (Yf A C) (pt x t)).im with hf0
    have g1 : |fieldX s (Yf A C) θ Ξ (pt x t) - f0| ≤ 2 * δ * M₂ := by
      have h1 : fieldX s (Yf A C) θ Ξ (pt x t) - f0 = (Ξ σ - σ) * (S' (pt x t)).im - 2 * (θ σ - σ) * (deriv (Yf A C) (pt x t)).im := by
        simp only [fieldX, hroot, hf0]; ring
      have h2 : |(S' (pt x t)).im| ≤ m2 * Real.exp x ^ K + m7 + (K + 2) * N := by
        refine (Complex.abs_im_le_norm _).trans ?_
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b2' b7)) ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) qk).trans b8
      have h3 : |(deriv (Yf A C) (pt x t)).im| ≤ m2 * Real.exp x ^ K + m4 := by
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [hY]
        refine (norm_sub_le _ _).trans (add_le_add b2' (b4.trans ?_))
        exact mul_le_of_le_one_right m40 nq1
      rw [h1]
      calc _ ≤ |(Ξ σ - σ) * (S' (pt x t)).im| + |2 * (θ σ - σ) * (deriv (Yf A C) (pt x t)).im| := abs_sub _ _
        _ = |Ξ σ - σ| * |(S' (pt x t)).im| + 2 * |θ σ - σ| * |(deriv (Yf A C) (pt x t)).im| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two]
        _ ≤ (2 * δ) * (m2 * Real.exp x ^ K + m7 + (K + 2) * N) + 2 * (2 * δ) * (m2 * Real.exp x ^ K + m4) := by
            gcongr
            · exact T.Ξ_sub _
            · exact T.θ_sub _
        _ = 2 * δ * M₂ := by rw [hM₂]; ring
    have g2 : |f0 - main t| ≤ M * Real.exp (-x) := by
      set a := A.eval p
      set a' := (eul A).eval p
      set c := C.eval q
      set c' := (eul C).eval q
      set e := P.eval q
      set e' := (eul P).eval q
      set g := q ^ (K + 1) * G q
      set g' := q ^ (K + 1) * H q
      have hBe : B.eval q = e + c := by simp [e, c, P]
      have hBe' : (eul B).eval q = e' + c' := by simp only [e', c', P, eul, derivative_sub, eval_mul, eval_sub, eval_X]; ring
      have hSS : S' (pt x t) = a' - (e' + c') - g' := by simp only [S', ← hq, ← hp, hBe']; rfl
      have hYY : Yf A C (pt x t) = a + c := rfl
      have ng : ‖g‖ ≤ N := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) qk).trans b9
      have ng' : ‖g'‖ ≤ (K + 2) * N * ‖q‖ := by
        rw [norm_mul, mul_comm]; gcongr
      have nag : ‖a * g'‖ ≤ m1 * ((K + 2) * N) * ‖q‖ := by
        have : a * g' = (q ^ K * a) * H q * q := by simp only [g']; ring
        rw [this, norm_mul, norm_mul]; gcongr
      have nga : ‖g * a'‖ ≤ m2 * N * ‖q‖ := by
        have : g * a' = (q ^ K * a') * G q * q := by simp only [g]; ring
        rw [this, norm_mul, norm_mul]; gcongr
      have key : f0 - main t = -(a.im * g'.im) - g.im * a'.im - c.im * (e' + g').im + (e + g).im * c'.im - (e + g).im * (e' + g').im := by
        have hm : main t = -(a.im * e'.im) - a'.im * e.im := rfl
        rw [hf0, hm, hSv, hBe, hSS, hY, hYY]
        simp only [Complex.add_im, Complex.sub_im]
        ring
      have hE : ‖e + g‖ ≤ m5 + N := (norm_add_le _ _).trans (add_le_add b5 ng)
      have hE' : ‖e' + g'‖ ≤ (m6 + (K + 2) * N) * ‖q‖ := by
        rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add b6 ng')
      have imb : ∀ u v : ℂ, |u.im * v.im| ≤ ‖u‖ * ‖v‖ := fun u v => by
        rw [abs_mul]; exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _)
      rw [key]
      have k1 : |a.im * g'.im| ≤ m1 * ((K + 2) * N) * ‖q‖ := (imb _ _).trans (by rw [← norm_mul]; exact nag)
      have k2 : |g.im * a'.im| ≤ m2 * N * ‖q‖ := (imb _ _).trans (by rw [← norm_mul]; exact nga)
      have k3 : |c.im * (e' + g').im| ≤ m3 * (m6 + (K + 2) * N) * ‖q‖ := by
        refine (imb _ _).trans ?_
        calc ‖c‖ * ‖e' + g'‖ ≤ (m3 * ‖q‖) * ((m6 + (K + 2) * N) * ‖q‖) := by gcongr
          _ = m3 * (m6 + (K + 2) * N) * ‖q‖ * ‖q‖ := by ring
          _ ≤ m3 * (m6 + (K + 2) * N) * ‖q‖ := mul_le_of_le_one_right (by positivity) nq1
      have k4 : |(e + g).im * c'.im| ≤ (m5 + N) * m4 * ‖q‖ := by
        refine (imb _ _).trans ?_
        calc ‖e + g‖ * ‖c'‖ ≤ (m5 + N) * (m4 * ‖q‖) := by gcongr
          _ = _ := by ring
      have k5 : |(e + g).im * (e' + g').im| ≤ (m5 + N) * (m6 + (K + 2) * N) * ‖q‖ := by
        refine (imb _ _).trans ?_
        calc ‖e + g‖ * ‖e' + g'‖ ≤ (m5 + N) * ((m6 + (K + 2) * N) * ‖q‖) := by gcongr
          _ = _ := by ring
      rw [← nq, hM]
      rw [abs_le] at k1 k2 k3 k4 k5 ⊢
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]
    calc |fieldX s (Yf A C) θ Ξ (pt x t) - main t| = |(fieldX s (Yf A C) θ Ξ (pt x t) - f0) + (f0 - main t)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add g1 g2)
  rw [← hmain]
  unfold flux
  have cF : Continuous fun t => fieldX s (Yf A C) θ Ξ (pt x t) := (continuous_fieldX HS (differentiable_Yf A C) hδ T).comp (continuous_pt x)
  have cm : Continuous main := by have := continuous_pt x; fun_prop
  rw [← intervalIntegral.integral_sub (cF.intervalIntegrable _ _) (cm.intervalIntegrable _ _)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := 2 * δ * M₂ + M * Real.exp (-x))
    (f := fun t => fieldX s (Yf A C) θ Ξ (pt x t) - main t) (fun t _ => by rw [Real.norm_eq_abs]; exact hpoint t)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
  refine h1.trans ?_
  have h2 : δ * (8 * Real.pi * (M₂ + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hδ'
  have h3 : 0 < δ * Real.pi := by positivity
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  have h5 : δ * (8 * Real.pi * (M₂ + 1)) = 8 * (δ * Real.pi * M₂) + 8 * (δ * Real.pi) := by ring
  have h6 : Real.exp (-x) * (2 * Real.pi * M + 1) = (2 * Real.pi) * (M * Real.exp (-x)) + Real.exp (-x) := by ring
  have h7 : (2 * δ * M₂ + M * Real.exp (-x)) * (2 * Real.pi) = 4 * (δ * Real.pi * M₂) + (2 * Real.pi) * (M * Real.exp (-x)) := by ring
  have h8 : 0 ≤ δ * Real.pi * M₂ := by positivity
  rw [h7]; rw [h5] at h2; rw [h6] at hex
  linarith

end DNPOS
