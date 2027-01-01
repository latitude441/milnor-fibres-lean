/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LeftOfRight

@[expose] public section

/-!
# The primitive of an exponential expression near an end, and heights with a primitive

HAND PROOF. (1) `endA`, `endB` are the polynomials with the coefficients of `P` divided by the exponents that the integration gives. If the coefficient `P_κ` is
0 there is no resonance, and a comparison of coefficients with the Euler operator shows that they give a primitive of the polynomial part (`eul_ends`).

(2) `exists_tail`: for `v` analytic at 0, the primitive of `q^K v` that vanishes at 0 has order at least `K + 1`, so it is `q^(K+1)` times an analytic function.

(3) `end_expansion`: put `q = e^(-z)` with `Re z` large. The chain rule and (1), (2) give a primitive of `c e^(κ z) u(e^(-z))`: the polynomial part and a small
tail.

(4) `sign_const`: if `w'² = S'²` and `S' ≠ 0`, then near each point `w = ± S + c`.

(5) `height_const`: so a height `h` that is locally `|Im w|` is locally `|Im S + c|` with `c` real. The constant is locally constant, else `Im S` would be
constant on an open set and `S' = 0`. The domain is connected, so one constant serves for all of it.

FIDELITY. Support file: it states no printed result of a paper.
-/

open Metric Set Filter Topology Polynomial

namespace DNPOS

/-- The growing part of the primitive of `c e^{κz} u(e^{-z})`. -/
noncomputable def endA (c : ℂ) (κ : ℕ) (P : ℂ[X]) : ℂ[X] := ∑ i ∈ Finset.range κ, C (c * P.coeff (κ - (i + 1)) / (i + 1)) * X ^ (i + 1)

/-- The decaying part, up to the order `K`. -/
noncomputable def endB (c : ℂ) (κ K : ℕ) (P : ℂ[X]) : ℂ[X] := ∑ i ∈ Finset.range K, C (-(c * P.coeff (κ + (i + 1)) / (i + 1))) * X ^ (i + 1)

theorem sum_coeff (g : ℕ → ℂ) (n k : ℕ) : (∑ i ∈ Finset.range n, C (g i) * X ^ (i + 1) : ℂ[X]).coeff (k + 1) = if k < n then g k else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

theorem sum_coeff0 (g : ℕ → ℂ) (n : ℕ) : (∑ i ∈ Finset.range n, C (g i) * X ^ (i + 1) : ℂ[X]).coeff 0 = 0 := by
  rw [finsetSum_coeff]; simp [coeff_X_pow]

theorem sum_natDegree (g : ℕ → ℂ) (n : ℕ) : (∑ i ∈ Finset.range n, C (g i) * X ^ (i + 1) : ℂ[X]).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [sum_coeff, ite_eq_right (by omega)]

theorem eul_sum (g : ℕ → ℂ) (n : ℕ) (p : ℂ) :
    (eul (∑ i ∈ Finset.range n, C (g i) * X ^ (i + 1))).eval p = ∑ i ∈ Finset.range n, (i + 1) * g i * p ^ (i + 1) := by
  unfold eul
  rw [derivative_sum, Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [derivative_X_pow]; ring

theorem eul_ends (c : ℂ) {κ K : ℕ} (P : ℂ[X]) (hPd : P.natDegree ≤ κ + K) (h0 : P.coeff κ = 0) {p q : ℂ} (hpq : p * q = 1) :
    (eul (endA c κ P)).eval p - (eul (endB c κ K P)).eval q = c * p ^ κ * P.eval q := by
  unfold endA endB
  rw [eul_sum (fun i => c * P.coeff (κ - (i + 1)) / (i + 1)), eul_sum (fun i => -(c * P.coeff (κ + (i + 1)) / (i + 1)))]
  rw [eval_eq_sum_range' (n := κ + (K + 1)) (by omega), Finset.sum_range_add, Finset.sum_range_succ' _ K]
  simp only [add_zero, h0, zero_mul]
  rw [← Finset.sum_range_reflect (fun j => P.coeff j * q ^ j) κ, mul_add, Finset.mul_sum, Finset.mul_sum, ← sub_neg_eq_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < κ := by simpa using hi
    have h1 : p ^ κ * q ^ (κ - 1 - i) = p ^ (i + 1) := by
      have : κ = (i + 1) + (κ - 1 - i) := by omega
      conv_lhs => rw [show p ^ κ = p ^ (i + 1) * p ^ (κ - 1 - i) by rw [← pow_add, ← this]]
      rw [mul_assoc, ← mul_pow, hpq, one_pow, mul_one]
    have h2 : (i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    rw [show κ - (i + 1) = κ - 1 - i by omega]
    rw [← h1]; field_simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : p ^ κ * q ^ (κ + (i + 1)) = q ^ (i + 1) := by
      rw [pow_add, ← mul_assoc, ← mul_pow, hpq, one_pow, one_mul]
    have h2 : (i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    rw [← h1]; field_simp

/-- A solution of `(K+1) G + q G' = -c v` near `0`, in the form of a primitive. -/
theorem exists_tail (c : ℂ) (K : ℕ) {v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ q in 𝓝 0, HasDerivAt (fun q => q ^ (K + 1) * G q) (-c * (q ^ K * v q)) q := by
  obtain ⟨r, hr, hvr⟩ := Metric.eventually_nhds_iff_ball.1 hv.eventually_analyticAt
  have h1 : DifferentiableOn ℂ (fun q => q ^ K * v q) (ball 0 r) := fun q hq =>
    ((differentiableAt_id.pow K).mul (hvr q hq).differentiableAt).differentiableWithinAt
  obtain ⟨Φ, hΦ0, hΦ⟩ := h1.isExactOn_ball.with_val_at 0 0
  have hΦa : AnalyticAt ℂ Φ 0 := by
    have : DifferentiableOn ℂ Φ (ball 0 r) := fun q hq => (hΦ q hq).differentiableAt.differentiableWithinAt
    exact this.analyticAt (ball_mem_nhds _ hr)
  have h2 : deriv Φ =ᶠ[𝓝 0] fun q => q ^ K * v q := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with q hq using (hΦ q hq).deriv
  have h3 : (K : ℕ∞) ≤ analyticOrderAt (deriv Φ) 0 := by
    have h30 : AnalyticAt ℂ (fun q : ℂ => q ^ K * v q) 0 := ((analyticAt_id).pow K).mul hv
    rw [analyticOrderAt_congr h2, natCast_le_analyticOrderAt h30]
    exact ⟨v, hv, Eventually.of_forall fun q => by simp⟩
  have h4 : ((K + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt Φ 0 := by
    have h5 := hΦa.analyticOrderAt_deriv_add_one
    have h6 : (fun q => Φ q - Φ 0) = Φ := by funext q; rw [hΦ0, sub_zero]
    rw [h6] at h5
    rw [← h5]; push_cast; gcongr
  obtain ⟨g, hg, h5⟩ := (natCast_le_analyticOrderAt hΦa).1 h4
  refine ⟨fun q => -c * g q, analyticAt_const.mul hg, ?_⟩
  filter_upwards [h5.eventually_nhds, ball_mem_nhds (0 : ℂ) hr] with q h6 h7
  have h8 : (fun q => q ^ (K + 1) * (-c * g q)) =ᶠ[𝓝 q] fun q => -c * Φ q := h6.mono fun z hz => by
    simp only [hz, sub_zero, smul_eq_mul]; ring
  exact ((hΦ q h7).const_mul (-c)).congr_of_eventuallyEq h8

theorem eventually_exp_neg {p : ℂ → Prop} (h : ∀ᶠ q in 𝓝 (0 : ℂ), p q) : ∃ X₀ : ℝ, ∀ z : ℂ, X₀ < z.re → p (Complex.exp (-z)) := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨-Real.log r, fun z hz => h1 _ ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_exp, Complex.neg_re, ← Real.lt_log_iff_exp_lt hr]
  linarith

/-- **The primitive of `c e^{κz} u(e^{-z})` near the right end.** -/
theorem end_expansion (c : ℂ) {κ K : ℕ} {u : ℂ → ℂ} (P : ℂ[X]) (hPd : P.natDegree ≤ κ + K) (h0 : P.coeff κ = 0) {v : ℂ → ℂ}
    (hv : AnalyticAt ℂ v 0) (hu : ∀ᶠ q in 𝓝 0, u q = P.eval q + q ^ (κ + K + 1) * v q) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∃ X₀ : ℝ, ∀ z : ℂ, X₀ < z.re →
      HasDerivAt (fun z => (endA c κ P).eval (Complex.exp z) + (endB c κ K P).eval (Complex.exp (-z)) + Complex.exp (-z) ^ (K + 1) * G (Complex.exp (-z)))
        (c * Complex.exp z ^ κ * u (Complex.exp (-z))) z := by
  obtain ⟨G, hG, h1⟩ := exists_tail c K hv
  obtain ⟨X₀, h2⟩ := eventually_exp_neg (h1.and hu)
  refine ⟨G, hG, X₀, fun z hz => ?_⟩
  obtain ⟨h3, h4⟩ := h2 z hz
  have hpq : Complex.exp z * Complex.exp (-z) = 1 := by rw [← Complex.exp_add]; simp
  have e0 : HasDerivAt (fun z => Complex.exp (-z)) (-Complex.exp (-z)) z :=
    ((Complex.hasDerivAt_exp _).comp _ (hasDerivAt_neg _)).congr_deriv (by ring)
  refine (((hasDerivAt_eval_exp _ _).add (hasDerivAt_eval_exp_neg _ _)).add (h3.comp z e0)).congr_deriv ?_
  have h5 := eul_ends c P hPd h0 hpq
  rw [h4]
  have h6 : Complex.exp z ^ κ * Complex.exp (-z) ^ (κ + K + 1) = Complex.exp (-z) ^ (K + 1) := by
    rw [add_assoc, pow_add, ← mul_assoc, ← mul_pow, hpq, one_pow, one_mul]
  linear_combination h5 - c * v (Complex.exp (-z)) * h6

/-- `h` is a height function on the open set `U`: continuous, `≥ 0`, `0` at the zeros of `f`, and elsewhere locally `|Im w|` with `w'² = f`. -/
structure HeightOn (U : Set ℂ) (f : ℂ → ℂ) (h : ℂ → ℝ) : Prop where
  cont : ContinuousOn h U
  nonneg : ∀ p ∈ U, 0 ≤ h p
  zero : ∀ p ∈ U, f p = 0 → h p = 0
  loc : ∀ p ∈ U, f p ≠ 0 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w p ∧ ∀ᶠ q in 𝓝 p, h q = |(w q).im| ∧ deriv w q ^ 2 = f q

/-- Two functions with the same squared derivative near `z` differ by a sign and a constant. -/
theorem sign_const {w S : ℂ → ℂ} {z : ℂ} (hw : AnalyticAt ℂ w z) (hS : AnalyticAt ℂ S z) (h : ∀ᶠ q in 𝓝 z, deriv w q ^ 2 = deriv S q ^ 2)
    (h0 : deriv S z ≠ 0) : ∃ c : ℂ, ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ᶠ q in 𝓝 z, w q = e * S q + c := by
  have h1 := h.self_of_nhds
  have hcw := hw.deriv.continuousAt
  have hcS := hS.deriv.continuousAt
  obtain ⟨e, he, h2⟩ : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ᶠ q in 𝓝 z, deriv w q = e * deriv S q := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · refine ⟨1, Or.inl rfl, ?_⟩
      have h3 : ∀ᶠ q in 𝓝 z, deriv w q + deriv S q ≠ 0 := (hcw.add hcS).eventually_ne (by
        rw [Pi.add_apply, h2, ← two_mul]; exact mul_ne_zero two_ne_zero h0)
      filter_upwards [h, h3] with q h4 h5
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h6 | h6
      · rw [h6, one_mul]
      · exact (h5 (by rw [h6]; ring)).elim
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h3 : ∀ᶠ q in 𝓝 z, deriv w q - deriv S q ≠ 0 := (hcw.sub hcS).eventually_ne (by
        rw [Pi.sub_apply, h2, show -deriv S z - deriv S z = -(2 * deriv S z) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h0))
      filter_upwards [h, h3] with q h4 h5
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h6 | h6
      · exact (h5 (by rw [h6]; ring)).elim
      · rw [h6]; ring
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (hw.eventually_analyticAt.and hS.eventually_analyticAt))
  refine ⟨w z - e * S z, e, he, ?_⟩
  have h4 : EqOn w (fun q => e * S q + (w z - e * S z)) (ball z r) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball z r).isPreconnected (fun q hq => (h3 q hq).2.1.differentiableAt.differentiableWithinAt)
      (fun q hq => (((h3 q hq).2.2.differentiableAt.const_mul e).add_const _).differentiableWithinAt) (fun q hq => ?_) (mem_ball_self hr) (by ring)
    rw [deriv_add_const, deriv_const_mul _ (h3 q hq).2.2.differentiableAt]; exact (h3 q hq).1
  filter_upwards [ball_mem_nhds z hr] with q hq using h4 hq

/-- On a connected open set where a primitive `S` of a square root of `f` exists, the height is `|Im S + c|` with one real constant. -/
theorem height_const {f : ℂ → ℂ} {h : ℂ → ℝ} {S : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) (hne : D.Nonempty)
    (hloc : ∀ p ∈ D, ∃ w : ℂ → ℂ, AnalyticAt ℂ w p ∧ ∀ᶠ q in 𝓝 p, h q = |(w q).im| ∧ deriv w q ^ 2 = f q)
    (hS : DifferentiableOn ℂ S D) (hS2 : ∀ p ∈ D, deriv S p ^ 2 = f p) (hf : ∀ p ∈ D, f p ≠ 0) : ∃ c : ℝ, ∀ p ∈ D, h p = |(S p).im + c| := by
  have hSa : ∀ p ∈ D, AnalyticAt ℂ S p := fun p hp => hS.analyticAt (hD.mem_nhds hp)
  have hS0 : ∀ p ∈ D, deriv S p ≠ 0 := fun p hp h0 => hf p hp (by rw [← hS2 p hp, h0]; simp)
  have h1 : ∀ p ∈ D, ∃ c : ℝ, ∀ᶠ q in 𝓝 p, h q = |(S q).im + c| := by
    intro p hp
    obtain ⟨w, hw, h2⟩ := hloc p hp
    obtain ⟨c, e, he, h3⟩ := sign_const hw (hSa p hp) (by
      filter_upwards [h2, hD.mem_nhds hp] with q h4 h5; rw [h4.2, hS2 q h5]) (hS0 p hp)
    rcases he with rfl | rfl
    · exact ⟨c.im, by filter_upwards [h2, h3] with q h4 h5; rw [h4.1, h5]; simp⟩
    · refine ⟨-c.im, ?_⟩
      filter_upwards [h2, h3] with q h4 h5
      rw [h4.1, h5, ← abs_neg]; congr 1; simp; ring
  choose! c hc using h1
  have h2 : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, c q = c p := by
    intro p hp
    filter_upwards [(hc p hp).eventually_nhds, hD.mem_nhds hp] with q h3 h4
    by_contra hcon
    have h5 := h3.and ((hc q h4).and (hD.mem_nhds h4))
    have h6 : ∀ᶠ z in 𝓝 q, (S z).im = -(c q + c p) / 2 := by
      filter_upwards [h5] with z ⟨h7, h8, _⟩
      rw [h7] at h8
      rcases abs_eq_abs.1 h8 with h9 | h9
      · exact (hcon (by linarith)).elim
      · linarith
    have h7 := (fderiv_im_comp (hSa q h4).differentiableAt).congr_of_eventuallyEq (f₁ := fun _ => -(c q + c p) / 2) (h6.mono fun z hz => hz.symm)
    have h8 := h7.unique (hasFDerivAt_const _ q)
    apply hS0 q h4
    have h9 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h8
    have h10 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h8
    simp [ContinuousLinearMap.toSpanSingleton_apply] at h9 h10
    exact Complex.ext h10 h9
  obtain ⟨p₀, hp₀⟩ := hne
  refine ⟨c p₀, fun p hp => ?_⟩
  have h3 : c p = c p₀ := by
    have hl : IsLocallyConstant fun p : D => c p := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro p
      exact (continuous_subtype_val.continuousAt (x := p)).eventually (h2 p p.2)
    have : PreconnectedSpace D := Subtype.preconnectedSpace hDc
    exact hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨p, hp⟩ : D)) (mem_univ ⟨p₀, hp₀⟩)
  rw [← h3]; exact (hc p hp).self_of_nhds

end DNPOS
