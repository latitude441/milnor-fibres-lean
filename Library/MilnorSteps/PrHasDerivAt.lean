/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RhoMulIntegrable

@[expose] public section

/-!
# A potential on a connected region, and Laurent polynomials at 0 and at infinity

HAND PROOF. (1) `const_local`: let `H' = h` with `h² = φ ≠ 0` on an open set. Near a point the potential is `u = |Im G|` with `G'² = φ`; so `G' = ± H'` near the point, `H = ± G + const`, and `u = |Im(H + c)|`. (2) `const_global`: on a connected region one constant is enough: at a limit point of the set where `c` works, a second constant `c'` works nearby. If `Im c ≠ Im c'`, the equation `|Im(H + c)| = |Im(H + c')|` on an open set makes `Im H` constant there, so `h = 0`, a contradiction. (3) `{|p| > R}` and `{0 < |p| < r}` are images of half planes under the exponential map, so they are
connected. (4) A Laurent polynomial without the term `p⁻¹` has the primitive term by term (`Pr_hasDerivAt`). Its quotient by `p^K` tends to the coefficient of `p^K` at infinity if no higher term occurs, and at 0 if no lower term occurs (`Lp_top`, `Lp_bot`).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

theorem const_local (hP : Pot φ Pole u) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hsub : ∀ p ∈ Ω, p ∉ Pole ∧ φ p ≠ 0)
    {H h : ℂ → ℂ} (hH : ∀ p ∈ Ω, HasDerivAt H (h p) p ∧ h p ^ 2 = φ p) {p₀ : ℂ} (hp : p₀ ∈ Ω) :
    ∃ c : ℂ, ∀ᶠ q in 𝓝 p₀, u q = |(H q + c).im| := by
  obtain ⟨r, hr, G, γ, hG⟩ := hP.loc p₀ (hsub p₀ hp).1 (hsub p₀ hp).2
  have hhd : DifferentiableOn ℂ h Ω := by
    have h1 : DifferentiableOn ℂ H Ω := fun p hp => (hH p hp).1.differentiableAt.differentiableWithinAt
    exact (h1.deriv hΩ).congr fun p hp => (hH p hp).1.deriv.symm
  have g0 := hG p₀ (mem_ball_self hr)
  have hγ0 : γ p₀ ≠ 0 := fun hh => g0.2.1 (by rw [← g0.2.2.2.1, hh]; simp)
  obtain ⟨e, he, heq⟩ : ∃ e : ℂ, e ^ 2 = 1 ∧ h p₀ = e * γ p₀ := by
    have : h p₀ ^ 2 = γ p₀ ^ 2 := by rw [(hH p₀ hp).2, g0.2.2.2.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h1 | h1
    · exact ⟨1, by norm_num, by rw [h1]; ring⟩
    · exact ⟨-1, by norm_num, by rw [h1]; ring⟩
  have he0 : e ≠ 0 := fun hh => by rw [hh] at he; norm_num at he
  have hc : ContinuousAt (fun q => h q + e * γ q) p₀ :=
    (hhd.differentiableAt (hΩ.mem_nhds hp)).continuousAt.add (continuousAt_const.mul g0.2.2.2.2.1.continuousAt)
  have hne : h p₀ + e * γ p₀ ≠ 0 := by
    rw [heq, ← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero he0 hγ0)
  have e1 : ∀ᶠ q in 𝓝 p₀, q ∈ Ω := hΩ.mem_nhds hp
  have e2 : ∀ᶠ q in 𝓝 p₀, q ∈ ball p₀ r := ball_mem_nhds p₀ hr
  obtain ⟨r', hr', hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (hc.eventually_ne hne)))
  have hsame : ∀ q ∈ ball p₀ r', h q = e * γ q := by
    intro q hq
    obtain ⟨b1, b2, b3⟩ := hb q hq
    have h1 : (h q - e * γ q) * (h q + e * γ q) = 0 := by
      have h2 := (hH q b1).2
      have h3 := (hG q b2).2.2.2.1
      linear_combination h2 - e ^ 2 * h3 - φ q * he
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right b3)
  have hd : ∀ q ∈ ball p₀ r', HasDerivAt (fun q => H q - e * G q) 0 q := by
    intro q hq
    obtain ⟨b1, b2, b3⟩ := hb q hq
    have := (hH q b1).1.sub ((hG q b2).2.2.1.const_mul e)
    rw [hsame q hq, sub_self] at this; exact this
  have hconst : ∀ q ∈ ball p₀ r', H q - e * G q = H p₀ - e * G p₀ := by
    intro q hq
    have := (convex_ball p₀ r').norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun q => H q - e * G q)
      (f' := fun _ => 0) (C := 0) (fun z hz => (hd z hz).hasDerivWithinAt) (fun z _ => by simp) (mem_ball_self hr') hq
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨-(H p₀ - e * G p₀), ?_⟩
  filter_upwards [ball_mem_nhds p₀ hr'] with q hq
  rw [(hG q (hb q hq).2.1).2.2.2.2.2, ← hconst q hq]
  have h5 : H q + -(H q - e * G q) = e * G q := by ring
  rw [h5]
  rcases aux he with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, neg_im, abs_neg]
where
  aux {e : ℂ} (h : e ^ 2 = 1) : e = 1 ∨ e = -1 := by
    have : (e - 1) * (e + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1

theorem const_global (hP : Pot φ Pole u) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (hsub : ∀ p ∈ Ω, p ∉ Pole ∧ φ p ≠ 0)
    {H h : ℂ → ℂ} (hH : ∀ p ∈ Ω, HasDerivAt H (h p) p ∧ h p ^ 2 = φ p) :
    ∃ c : ℂ, ∀ p ∈ Ω, u p = |(H p + c).im| := by
  obtain ⟨p₁, hp₁⟩ := hne
  obtain ⟨c, hc⟩ := const_local hP hΩ hsub hH hp₁
  refine ⟨c, ?_⟩
  set A : Set ℂ := {p | ∀ᶠ q in 𝓝 p, u q = |(H q + c).im|} with hA
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun p hp => eventually_eventually_nhds.2 hp
  have : Ω ⊆ A := by
    refine hconn.subset_of_closure_inter_subset hAo ⟨p₁, hp₁, hc⟩ ?_
    rintro p₀ ⟨hcl, hp₀⟩
    obtain ⟨c', hc'⟩ := const_local hP hΩ hsub hH hp₀
    by_cases hcc : c.im = c'.im
    · show ∀ᶠ q in 𝓝 p₀, _
      filter_upwards [hc'] with q hq
      rw [hq, add_im, add_im, hcc]
    exfalso
    obtain ⟨V, hV1, hV2, hV3⟩ := _root_.eventually_nhds_iff.1 (hc'.and (hΩ.mem_nhds hp₀ : ∀ᶠ q in 𝓝 p₀, q ∈ Ω))
    obtain ⟨p₂, hp₂V, hp₂A⟩ := mem_closure_iff.1 hcl V hV2 hV3
    have e1 : ∀ᶠ q in 𝓝 p₂, u q = |(H q + c).im| := hp₂A
    have e2 : ∀ᶠ q in 𝓝 p₂, q ∈ V := hV2.mem_nhds hp₂V
    have e3 : (fun q => (H q).im) =ᶠ[𝓝 p₂] fun _ => -(c.im + c'.im) / 2 := by
      filter_upwards [e1, e2] with q hq1 hq2
      have h1 := (hV1 q hq2).1
      rw [hq1, add_im, add_im, abs_eq_abs] at h1
      rcases h1 with h1 | h1
      · exact absurd (by linarith) hcc
      · linarith
    have hpΩ : p₂ ∈ Ω := (hV1 p₂ hp₂V).2
    have h1 := (hasFDerivAt_im (hH p₂ hpΩ).1).unique ((hasFDerivAt_const _ p₂).congr_of_eventuallyEq e3)
    have h2 : h p₂ = 0 := by
      have a1 := congrArg (fun L => L 1) h1
      have a2 := congrArg (fun L => L I) h1
      simp at a1 a2
      exact Complex.ext a2 a1
    exact (hsub p₂ hpΩ).2 (by rw [← (hH p₂ hpΩ).2, h2]; simp)
  exact fun p hp => (this hp).self_of_nhds

theorem conn_outer {R : ℝ} (hR : 0 < R) : IsPreconnected {p : ℂ | R < ‖p‖} := by
  have : {p : ℂ | R < ‖p‖} = Complex.exp '' {z : ℂ | Real.log R < z.re} := by
    ext p
    simp only [mem_setOf_eq, mem_image]
    constructor
    · intro h
      have h0 : p ≠ 0 := norm_pos_iff.1 (hR.trans h)
      exact ⟨Complex.log p, by rw [Complex.log_re]; exact Real.log_lt_log hR h, Complex.exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hR).1 hz
  rw [this]
  exact ((convex_halfSpace_re_gt _).isPreconnected).image _ Complex.continuous_exp.continuousOn

theorem conn_inner {r : ℝ} (hr : 0 < r) : IsPreconnected {p : ℂ | p ≠ 0 ∧ ‖p‖ < r} := by
  have : {p : ℂ | p ≠ 0 ∧ ‖p‖ < r} = Complex.exp '' {z : ℂ | z.re < Real.log r} := by
    ext p
    simp only [mem_setOf_eq, mem_image]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨Complex.log p, by rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.2 h0) h, Complex.exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Complex.exp_ne_zero _, by rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hr).1 hz⟩
  rw [this]
  exact ((convex_halfSpace_re_lt _).isPreconnected).image _ Complex.continuous_exp.continuousOn

/-- Laurent polynomial, its formal primitive and derivative over the common index set -/
noncomputable def Pr (M : ℤ) (a : ℤ → ℂ) (p : ℂ) : ℂ := Lp (Finset.Icc (-M) M) (fun i => a (i - 1) / i) p

noncomputable def De (M : ℤ) (a : ℤ → ℂ) (p : ℂ) : ℂ := ∑ i ∈ Finset.Icc (-M) M, a (i - 1) * p ^ (i - 1)

theorem Pr_hasDerivAt (M : ℤ) {a : ℤ → ℂ} (h1 : a (-1) = 0) {p : ℂ} (hp : p ≠ 0 ∨ ∀ k, a k ≠ 0 → 0 ≤ k) :
    HasDerivAt (Pr M a) (De M a p) p := by
  unfold Pr De Lp
  refine HasDerivAt.fun_sum fun i _ => ?_
  by_cases hi : i = 0
  · subst hi; simp [h1]
    exact hasDerivAt_const _ _
  by_cases ha : a (i - 1) = 0
  · simp [ha]; exact hasDerivAt_const _ _
  have h2 : p ≠ 0 ∨ 0 ≤ i := hp.imp id fun h => by have := h _ ha; omega
  refine ((hasDerivAt_zpow i p h2).const_mul _).congr_deriv ?_
  have : (i : ℂ) ≠ 0 := by exact_mod_cast hi
  field_simp

theorem mul_De (M : ℤ) (a : ℤ → ℂ) {p : ℂ} (hp : p ≠ 0) :
    p * De M a p = Lp (Finset.Icc (-M) M) (fun i => a (i - 1)) p := by
  unfold De Lp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_sub_one₀ hp]; field_simp

theorem De_add (M : ℤ) (a b : ℤ → ℂ) (p : ℂ) : De M a p + De M b p = De M (fun k => a k + b k) p := by
  unfold De; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

/-- growth at infinity from the top coefficient -/
theorem Lp_top (s : Finset ℤ) (a : ℤ → ℂ) {K : ℤ} (hK : K ∈ s) (h0 : ∀ i ∈ s, K < i → a i = 0) :
    Tendsto (fun p : ℂ => Lp s a p / p ^ K) (Bornology.cobounded ℂ) (𝓝 (a K)) := by
  have h1 : Tendsto (fun p : ℂ => ∑ i ∈ s, a i * p ^ (i - K)) (Bornology.cobounded ℂ) (𝓝 (∑ i ∈ s, if i = K then a K else 0)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    rcases lt_trichotomy i K with h | h | h
    · rw [if_neg h.ne]
      obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (by omega : i - K ≤ 0)
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
      have := ((tendsto_inv₀_cobounded (α := ℂ)).pow k).const_mul (a i)
      rw [zero_pow hk0, mul_zero] at this
      refine this.congr fun p => ?_
      rw [hk, zpow_neg, zpow_natCast, inv_pow]
    · subst h; simp
    · rw [h0 i hi h, if_neg h.ne']; simp
  rw [Finset.sum_ite_eq', if_pos hK] at h1
  refine h1.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0:ℂ)] with p hp
  unfold Lp
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [zpow_sub₀ hp, mul_div_assoc]

/-- growth at `0` from the lowest coefficient -/
theorem Lp_bot (s : Finset ℤ) (a : ℤ → ℂ) {K : ℤ} (hK : K ∈ s) (h0 : ∀ i ∈ s, i < K → a i = 0) :
    Tendsto (fun p : ℂ => Lp s a p / p ^ K) (𝓝[≠] 0) (𝓝 (a K)) := by
  have h1 : Tendsto (fun p : ℂ => ∑ i ∈ s, a i * p ^ (i - K)) (𝓝[≠] 0) (𝓝 (∑ i ∈ s, if i = K then a K else 0)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    rcases lt_trichotomy i K with h | h | h
    · rw [h0 i hi h, if_neg h.ne]; simp
    · subst h; simp
    · rw [if_neg h.ne']
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i - K)
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
      have h2 : Continuous fun p : ℂ => a i * p ^ k := by fun_prop
      have := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rw [zero_pow hk0, mul_zero] at this
      refine this.congr fun p => ?_
      rw [hk, zpow_natCast]
  rw [Finset.sum_ite_eq', if_pos hK] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  unfold Lp
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [zpow_sub₀ hp, mul_div_assoc]

end PLZ1
