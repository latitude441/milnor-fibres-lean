/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EventuallyExpNeg

@[expose] public section

/-!
# Height functions near an end, and the signed height

HAND PROOF. (1) `exists_signed`: let `h ≥ 0` be a continuous height that is locally `|Im w|` for a primitive `w` of `±f`, with the given growth at the ends.
Where `h ≥ η > 0` the function `|f|` is bounded below, by compactness modulo the symmetries and by the growth at the ends. Near the ends take the sign from the
given function `T`. The library lemma `exists_sign` extends it to a locally constant sign `σ` on `{h > 0}`. The function `s = σ h` is continuous, because it
tends to 0 at the zeros of `h`; locally it is the imaginary part of `± w`; it is `T` near the ends and has the common periods.

(2) `exists_sqrt`: with `a = P(0) ≠ 0`, an analytic `E` near 0 with `E(0) = a²` has the root `u = a (E/a²)^(1/2)`, and `E = P² - q^(M+1) R` gives `u - P = -
q^(M+1) R / (u + P)`.

(3) `end_growth`: `|E(e^(-z))| > |E(0)|/2` when `Re z` is large, and the exponential factor grows.

(4) `end_data`: the root of (2) and the primitive of `end_expansion` give, by `height_const` on a half plane, `h = |Im (primitive) + r|` with a real constant
`r`.

FIDELITY. Support file: it states no printed result of a paper.
-/

open Metric Set Filter Topology Polynomial

namespace DNPOS

theorem HeightOn.isHeight {f : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn univ f h) : IsHeight f h where
  cont := continuousOn_univ.1 H.cont
  nonneg := fun p => H.nonneg p (mem_univ p)
  zero := fun p => H.zero p (mem_univ p)
  loc := by
    intro p hp
    have hf : f p ≠ 0 := fun h0 => hp.ne' (H.zero p (mem_univ p) h0)
    obtain ⟨w, hw, hq⟩ := H.loc p (mem_univ p) hf
    have h1 : 0 < |(w p).im| := by rw [← hq.self_of_nhds.1]; exact hp
    have hc : ContinuousAt (fun q => (w q).im) p := Complex.continuous_im.continuousAt.comp hw.continuousAt
    rcases lt_or_gt_of_ne (abs_pos.1 h1) with h2 | h2
    · refine ⟨fun q => -w q, hw.neg, ?_⟩
      filter_upwards [hq, hc.eventually (gt_mem_nhds h2)] with q h3 h4
      refine ⟨by rw [h3.1, abs_of_neg h4, Complex.neg_im], ?_⟩
      rw [← h3.2, show (fun q => -w q) = -w from rfl, deriv.neg, neg_sq]
    · refine ⟨w, hw, ?_⟩
      filter_upwards [hq, hc.eventually (lt_mem_nhds h2)] with q h3 h4
      exact ⟨by rw [h3.1, abs_of_pos h4], h3.2⟩

/-- **The signed height.** `N` measures the distance to the ends, `T` is a signed height near the ends. -/
theorem exists_signed {f : ℂ → ℂ} {h : ℂ → ℝ} (H : IsHeight f h) (hf : Continuous f) {N : ℂ → ℝ} (hN : ∀ p q, N q ≤ N p + dist q p)
    {T : ℂ → ℝ} {X : ℝ} (hT : ∀ p, X < N p → ContinuousAt T p ∧ h p = |T p|) (hinf : ∀ M : ℝ, ∃ R, ∀ p, R < N p → M < ‖f p‖)
    (hcpt : ∀ R, ∃ Q : Set ℂ, IsCompact Q ∧ ∀ p, N p ≤ R → ∃ q ∈ Q, h q = h p ∧ f q = f p) :
    ∃ s : ℂ → ℝ, IsSigned s ∧ (∀ p, |s p| = h p) ∧ (∃ X₁, ∀ p, X₁ < N p → s p = T p) ∧
      ∀ c, (∀ p, h (p + c) = h p) → (∀ p, T (p + c) = T p) → ∀ p, s (p + c) = s p := by
  have hB : ∀ η > 0, ∃ c > 0, ∀ p, η ≤ h p → 1 ≤ c ^ 2 * ‖f p‖ := by
    intro η hη
    obtain ⟨R, hR⟩ := hinf 1
    obtain ⟨Q, hQ, hQ'⟩ := hcpt R
    have hQc : IsCompact (Q ∩ {p | η ≤ h p}) := hQ.inter_right (isClosed_le continuous_const H.cont)
    obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ p ∈ Q ∩ {p | η ≤ h p}, m ≤ ‖f p‖ := by
      rcases (Q ∩ {p | η ≤ h p}).eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, fun p hp => by rw [h0] at hp; exact hp.elim⟩
      · obtain ⟨p, hp, hp'⟩ := hQc.exists_isMinOn h0 hf.norm.continuousOn
        refine ⟨‖f p‖, norm_pos_iff.2 fun h1 => ?_, fun q hq => hp' hq⟩
        have h2 := H.zero p h1
        have h3 : η ≤ h p := hp.2
        linarith
    refine ⟨1 + 1 / m, by positivity, fun p hp => ?_⟩
    have h4 : 0 ≤ 1 / m := by positivity
    have h5 : 1 ≤ (1 + 1 / m) ^ 2 := one_le_pow₀ (by linarith)
    by_cases h1 : R < N p
    · have := hR p h1
      nlinarith
    · obtain ⟨q, hq, h2, h3⟩ := hQ' p (not_lt.1 h1)
      have h6 := hm' q ⟨hq, by show η ≤ h q; rw [h2]; exact hp⟩
      rw [h3] at h6
      have h7 : 1 / m * m = 1 := by field_simp
      nlinarith [mul_nonneg h4 h4, mul_nonneg (mul_nonneg h4 h4) hm.le]
  obtain ⟨Q, hQ, hQ'⟩ := hcpt X
  obtain ⟨M, hM, hM'⟩ : ∃ M > 0, ∀ p ∈ Q, h p ≤ M := by
    obtain ⟨M, hM⟩ := (hQ.image H.cont).bddAbove
    exact ⟨max M 1, by positivity, fun p hp => (hM (mem_image_of_mem h hp)).trans (le_max_left _ _)⟩
  let σ₀ : ℂ → ℝ := fun p => if 0 ≤ T p then 1 else -1
  have hσ0 : ∀ p, σ₀ p * |T p| = T p := by
    intro p; simp only [σ₀]
    split_ifs with h1
    · rw [abs_of_nonneg h1, one_mul]
    · rw [abs_of_neg (not_le.1 h1)]; ring
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_sign H hB hM {p | X < N p} σ₀ (fun p => by simp only [σ₀]; split_ifs <;> simp)
    (fun p hp => by
      by_contra hcon
      obtain ⟨q, hq, h5, _⟩ := hQ' p (not_lt.1 hcon)
      have := hM' q hq
      linarith)
    (fun p hp hp' => by
      obtain ⟨h5, h6⟩ := hT p hp
      have h7 : T p ≠ 0 := fun h0 => by rw [h6, h0, abs_zero] at hp'; exact lt_irrefl _ hp'
      rcases lt_or_gt_of_ne h7 with h8 | h8
      · filter_upwards [h5.eventually (gt_mem_nhds h8)] with q hq
        simp [σ₀, not_le.2 hq, not_le.2 h8]
      · filter_upwards [h5.eventually (lt_mem_nhds h8)] with q hq
        simp [σ₀, hq.le, h8.le])
  have hσa : ∀ p, |σ p| = 1 := fun p => by rcases h1 p with h | h <;> rw [h] <;> simp
  refine ⟨fun p => σ p * h p, ⟨?_, ?_⟩, fun p => ?_, ?_, fun c h5 h6 p => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    rcases (H.nonneg z).eq_or_lt with h5 | h5
    · have h6 : Tendsto (fun p => σ p * h p) (𝓝 z) (𝓝 0) := by
        refine squeeze_zero_norm (a := h) (fun p => ?_) (by have := H.cont.tendsto z; rwa [← h5] at this)
        rw [norm_mul, Real.norm_eq_abs, hσa, one_mul, Real.norm_eq_abs, abs_of_nonneg (H.nonneg p)]
      unfold ContinuousAt; simp only [← h5, mul_zero]; exact h6
    · have h6 : ContinuousAt (fun p => σ z * h p) z := continuousAt_const.mul H.cont.continuousAt
      exact h6.congr ((h2 z h5).mono fun q hq => by simp only [hq])
  · intro z hz
    have h5 : 0 < h z := (H.nonneg z).lt_of_ne' (right_ne_zero_of_mul hz)
    obtain ⟨w, hw, hq⟩ := H.loc z h5
    refine ⟨fun q => (σ z : ℂ) * w q, analyticAt_const.mul hw, ?_⟩
    filter_upwards [hq, h2 z h5] with q h6 h7
    rw [h7, h6.1, Complex.im_ofReal_mul]
  · rw [abs_mul, hσa, one_mul, abs_of_nonneg (H.nonneg p)]
  · obtain ⟨R, hR⟩ := hinf (M ^ 2)
    refine ⟨max X R + 1, fun p hp => ?_⟩
    have h6 := (hT p (by linarith [le_max_left X R])).2
    show σ p * h p = T p
    rcases (H.nonneg p).eq_or_lt with h5 | h5
    · rw [← h5] at h6 ⊢; rw [mul_zero, abs_eq_zero.1 h6.symm]
    · rw [h3 p h5 ⟨1 / M, by positivity, fun q hq _ => ?_⟩, h6, hσ0]
      rw [mem_closedBall, one_div, inv_mul_cancel₀ hM.ne'] at hq
      have h7 := hN q p
      rw [dist_comm] at h7
      refine ⟨by show X < N q; linarith [le_max_left X R], ?_⟩
      have h8 := hR q (by linarith [le_max_right X R])
      rw [one_div, inv_pow, ← div_eq_inv_mul, one_lt_div (by positivity)]
      exact h8
  · simp only [h5]; rw [h4 c h5 (fun p => by simp only [σ₀, h6])]

/-- A square root of `E` near `0`, with its polynomial part. -/
theorem exists_sqrt {E P R : ℂ[X]} {M : ℕ} (hP : P ^ 2 = E + X ^ (M + 1) * R) (h0 : P.coeff 0 ≠ 0) :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ ∀ᶠ q in 𝓝 0, u q ^ 2 = E.eval q ∧ u q = P.eval q + q ^ (M + 1) * v q := by
  set a := P.coeff 0 with ha
  have hPa : P.eval 0 = a := (coeff_zero_eq_eval_zero P).symm
  have hEa : E.eval 0 = a ^ 2 := by
    have := congrArg (fun Q : ℂ[X] => Q.eval 0) hP
    simp [hPa] at this; exact this.symm
  let e : ℂ → ℂ := fun q => E.eval q / a ^ 2
  have pa : ∀ Q : ℂ[X], AnalyticAt ℂ (fun q => Q.eval q) 0 := fun Q => by
    have : Differentiable ℂ fun q => Q.eval q := Q.differentiable
    exact this.analyticAt 0
  have he : AnalyticAt ℂ e 0 := (pa E).div analyticAt_const (pow_ne_zero 2 h0)
  have he0 : e 0 = 1 := by simp only [e, hEa]; exact div_self (pow_ne_zero 2 h0)
  let u : ℂ → ℂ := fun q => a * (e q) ^ (1 / 2 : ℂ)
  have hu : AnalyticAt ℂ u 0 := analyticAt_const.mul (he.cpow analyticAt_const (by rw [he0]; exact Complex.one_mem_slitPlane))
  have hu0 : u 0 = a := by simp only [u, he0]; simp
  have hs : AnalyticAt ℂ (fun q => u q + P.eval q) 0 := hu.add (pa P)
  have hs0 : u 0 + P.eval 0 ≠ 0 := by rw [hu0, hPa, ← two_mul]; exact mul_ne_zero two_ne_zero h0
  refine ⟨u, fun q => -(R.eval q) / (u q + P.eval q), (pa R).neg.div hs hs0, ?_⟩
  filter_upwards [hs.continuousAt.eventually_ne hs0] with q h1
  have h2 : u q ^ 2 = E.eval q := by
    simp only [u]
    rw [mul_pow, ← Complex.cpow_natCast, ← Complex.cpow_mul_nat]
    simp only [e]
    norm_num
    field_simp
  refine ⟨h2, ?_⟩
  have h3 := congrArg (fun Q : ℂ[X] => Q.eval q) hP
  simp only [eval_pow, eval_add, eval_mul, eval_X] at h3
  have h4 : (u q - P.eval q) * (u q + P.eval q) = -(q ^ (M + 1) * R.eval q) := by linear_combination h2 - h3
  field_simp
  linear_combination h4

theorem eval_exp_ne {E : ℂ[X]} (h0 : E.eval 0 ≠ 0) : ∃ X₀ : ℝ, ∀ z : ℂ, X₀ < z.re → ‖E.eval 0‖ / 2 < ‖E.eval (Complex.exp (-z))‖ := by
  refine eventually_exp_neg (p := fun q => ‖E.eval 0‖ / 2 < ‖E.eval q‖) ?_
  have := norm_pos_iff.2 h0
  exact E.continuous.norm.continuousAt.eventually (lt_mem_nhds (by linarith : ‖E.eval 0‖ / 2 < ‖E.eval 0‖))

/-- The growth of `f` at an end. -/
theorem end_growth {c : ℂ} (hc : c ≠ 0) {κ : ℕ} (hκ : 0 < κ) {E : ℂ[X]} (h0 : E.eval 0 ≠ 0) (M : ℝ) :
    ∃ X₀ : ℝ, ∀ z : ℂ, X₀ < z.re → M < ‖(c * Complex.exp z ^ κ) ^ 2 * E.eval (Complex.exp (-z))‖ := by
  obtain ⟨X₀, h1⟩ := eval_exp_ne h0
  have h2 := norm_pos_iff.2 h0
  have h3 := norm_pos_iff.2 hc
  set b := ‖c‖ ^ 2 * (‖E.eval 0‖ / 2) with hb
  have hb0 : 0 < b := by positivity
  refine ⟨max X₀ (max 0 (M / b)), fun z hz => ?_⟩
  have h4 := h1 z ((le_max_left _ _).trans_lt hz)
  have h5 : 0 < z.re := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hz)
  have h6 : M / b < z.re := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hz)
  rw [div_lt_iff₀ hb0] at h6
  have h7 : z.re ≤ (‖Complex.exp z‖ ^ κ) ^ 2 := by
    rw [Complex.norm_exp, ← pow_mul]
    have h8 : 1 ≤ Real.exp z.re := Real.one_le_exp h5.le
    calc z.re ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
      _ ≤ Real.exp z.re ^ (κ * 2) := le_self_pow₀ h8 (by omega)
  rw [norm_mul, norm_pow, norm_mul, norm_pow, mul_pow]
  calc M < z.re * b := h6
    _ ≤ (‖Complex.exp z‖ ^ κ) ^ 2 * b := by gcongr
    _ = ‖c‖ ^ 2 * (‖Complex.exp z‖ ^ κ) ^ 2 * (‖E.eval 0‖ / 2) := by rw [hb]; ring
    _ ≤ _ := by gcongr

/-- **The height near an end.** -/
theorem end_data {c : ℂ} (hc : c ≠ 0) {κ K : ℕ} {E P R : ℂ[X]} (hP : P ^ 2 = E + X ^ (κ + K + 1) * R) (h0 : P.coeff 0 ≠ 0)
    (hd : P.natDegree ≤ κ + K) (hres : P.coeff κ = 0) {f : ℂ → ℂ} {h : ℂ → ℝ}
    (hf : ∀ z, f z = (c * Complex.exp z ^ κ) ^ 2 * E.eval (Complex.exp (-z)))
    (hloc : ∀ z, f z ≠ 0 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w z ∧ ∀ᶠ q in 𝓝 z, h q = |(w q).im| ∧ deriv w q ^ 2 = f q) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∃ r X₀ : ℝ, ∀ z : ℂ, X₀ < z.re →
      h z = |((endA c κ P).eval (Complex.exp z) + (endB c κ K P + C (r * Complex.I)).eval (Complex.exp (-z)) + Complex.exp (-z) ^ (K + 1) * G (Complex.exp (-z))).im| := by
  obtain ⟨u, v, hv, huv⟩ := exists_sqrt hP h0
  obtain ⟨G, hG, X₁, h1⟩ := end_expansion c P hd hres hv (huv.mono fun q hq => hq.2)
  obtain ⟨X₂, h2⟩ := eventually_exp_neg (huv.mono fun q hq => hq.1)
  have hE0 : E.eval 0 ≠ 0 := by
    have := congrArg (fun Q : ℂ[X] => Q.eval 0) hP
    simp only [eval_pow, eval_add, eval_mul, eval_X] at this
    rw [← coeff_zero_eq_eval_zero] at this
    rw [show E.eval 0 = P.coeff 0 ^ 2 by rw [this]; ring]
    exact pow_ne_zero 2 h0
  obtain ⟨X₃, h3⟩ := eval_exp_ne hE0
  set X₀ := max X₁ (max X₂ X₃) with hX₀
  have hfne : ∀ z : ℂ, X₀ < z.re → f z ≠ 0 := by
    intro z hz
    rw [hf]
    refine mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hc (pow_ne_zero _ (Complex.exp_ne_zero _)))) fun h4 => ?_
    have h5 := h3 z ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hz))
    rw [h4, norm_zero] at h5
    linarith [norm_nonneg (E.eval 0)]
  let D : Set ℂ := {z | X₀ < z.re}
  have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hDc : IsPreconnected D := (convex_halfSpace_re_gt X₀).isPreconnected
  obtain ⟨r, hr⟩ := height_const hDo hDc ⟨((X₀ + 1 : ℝ) : ℂ), by show X₀ < _; simp⟩ (fun z hz => hloc z (hfne z hz))
    (fun z hz => (h1 z ((le_max_left _ _).trans_lt hz)).differentiableAt.differentiableWithinAt) (fun z hz => by
      rw [(h1 z ((le_max_left _ _).trans_lt hz)).deriv, hf, ← h2 z ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hz))]; ring) hfne
  refine ⟨G, hG, r, X₀, fun z hz => ?_⟩
  rw [hr z hz]
  congr 1
  simp only [eval_add, eval_C, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  ring

end DNPOS
