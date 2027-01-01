/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.TruncEval

@[expose] public section

/-!
# The limit of a ring integral at one end

HAND PROOF. `|Im a · Im b| ≤ |ab|`, because `|Im a| ≤ |a|`. For `ring_part`, near the end (0 or `∞`) the function `H` is a Laurent polynomial with the coefficients `sc + e`, plus a constant `c` and an error `er`, and its derivative `g` has the same form with an error `er'`. The integrand is replaced by `Im(H - P_sc) · Im(p P'_sc) - Im H · Im(p (g - P'_sc))`, by the hypothesis on `w`. Without the errors its ring integral has the limit
`2π Re ∑ sc_(i-1)/i · e_(-i-1)` by `ring_limit`. The terms with errors are products of imaginary parts, so they are at most `|er · p P'_sc|`, `|er · p P'_e|` and `|H · p er'|`. These tend to 0 by hypothesis, and the ring weight has a bounded integral, so they do not change the limit.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric Asymptotics

theorem mul_im_le (a b : ℂ) : |a.im * b.im| ≤ ‖a * b‖ := by
  rw [abs_mul, norm_mul]
  exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _)

/-- the ring integral at one end: `l` is the filter of the radii, `L` the filter of the points -/
theorem ring_part {l : Filter ℝ} {L : Filter ℂ} (hl : ∀ᶠ R in l, 0 < R)
    (hlL : ∀ s ∈ L, ∀ᶠ R in l, ∀ p : ℂ, R ≤ ‖p‖ → ‖p‖ ≤ 2 * R → p ∈ s)
    (M : ℤ) (sc e : ℤ → ℂ) (c : ℂ) (h1 : sc (-1) = 0) (h2 : e (-1) = 0)
    (hP : ∀ i : ℤ, e (i - 1) ≠ 0 → Tendsto (fun R => mu R i) l (𝓝 0))
    (hee : ∀ i : ℤ, e (i - 1) ≠ 0 → e (-i - 1) = 0)
    {H g er er' : ℂ → ℂ} {w : ℂ → ℝ} {s : ℂ → ℂ}
    (hne : ∀ᶠ p in L, p ≠ 0)
    (hH : ∀ᶠ p in L, H p = Pr M (fun k => sc k + e k) p + er p + c)
    (hg : ∀ᶠ p in L, g p = De M (fun k => sc k + e k) p + er' p)
    (hw : ∀ᶠ p in L, w p = (H p).im ∧ (H p).im * (p * s p).im = (H p).im * (p * g p).im)
    (hc1 : ∀ᶠ p in L, ContinuousAt er p ∧ ContinuousAt er' p)
    (t1 : Tendsto (fun p => er p * Lp (Finset.Icc (-M) M) (fun i => sc (i - 1)) p) L (𝓝 0))
    (t2 : Tendsto (fun p => er p * Lp (Finset.Icc (-M) M) (fun i => e (i - 1)) p) L (𝓝 0))
    (t3 : Tendsto (fun p => H p * (p * er' p)) L (𝓝 0)) :
    Tendsto (fun R => ∫ p, rho R p * ((w p - (Pr M sc p).im) * (p * De M sc p).im - w p * (p * (s p - De M sc p)).im)) l
      (𝓝 (2 * Real.pi * (∑ i ∈ Finset.Icc (-M) M, sc (i - 1) / i * e (-i - 1)).re)) := by
  let Z : ℂ → ℝ := fun p => ((Pr M (fun k => sc k + e k) p + er p + c).im - (Pr M sc p).im) * (p * De M sc p).im
    - (Pr M (fun k => sc k + e k) p + er p + c).im * (p * (De M e p + er' p)).im
  have hev : ∀ᶠ p in L, p ≠ 0 ∧ (w p - (Pr M sc p).im) * (p * De M sc p).im - w p * (p * (s p - De M sc p)).im = Z p := by
    filter_upwards [hne, hH, hg, hw] with p a0 a1 a2 a3
    refine ⟨a0, ?_⟩
    have e1 : w p * (p * (s p - De M sc p)).im = (H p).im * (p * (g p - De M sc p)).im := by
      rw [a3.1, mul_sub, mul_sub, Complex.sub_im, Complex.sub_im, mul_sub, mul_sub, a3.2]
    have e2 : g p - De M sc p = De M e p + er' p := by rw [a2, ← De_add]; ring
    rw [e1, e2, a3.1, a1]
  have key := ring_limit hl M sc e c h1 h2 hP hee (Z := Z) ?_ ?_
  · refine key.congr' ?_
    filter_upwards [hlL _ hev, hl] with R hR hR0
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases h : rho R p = 0
    · simp [h]
    · obtain ⟨x1, x2⟩ := rho_supp hR0 h
      simp only; rw [(hR p x1 x2).2]
  · filter_upwards [hlL _ hc1, hl] with R hR hR0 p hp
    have hp0 : p ≠ 0 := norm_pos_iff.1 (hR0.trans_le hp.1)
    obtain ⟨x1, x2⟩ := hR p hp.1 hp.2
    have cL : ∀ a : ℤ → ℂ, ContinuousAt (Lp (Finset.Icc (-M) M) a) p := fun a => by
      unfold Lp; exact tendsto_finsetSum _ fun i _ => (continuousAt_const.mul (continuousAt_zpow₀ p i (Or.inl hp0)))
    have cD : ∀ a : ℤ → ℂ, ContinuousAt (De M a) p := fun a => by
      unfold De; exact tendsto_finsetSum _ fun i _ => (continuousAt_const.mul (continuousAt_zpow₀ p _ (Or.inl hp0)))
    have cP : ∀ a : ℤ → ℂ, ContinuousAt (Pr M a) p := fun a => cL _
    refine ContinuousAt.continuousWithinAt ?_
    have im := fun {f : ℂ → ℂ} (h : ContinuousAt f p) => Complex.continuous_im.continuousAt.comp h
    exact (((im (((cP _).add x1).add continuousAt_const)).sub (im (cP _))).mul (im (continuousAt_id.mul (cD _)))).sub
      ((im (((cP _).add x1).add continuousAt_const)).mul (im (continuousAt_id.mul ((cD _).add x2))))
  · intro ε hε
    have T : Tendsto (fun p => ‖er p * Lp (Finset.Icc (-M) M) (fun i => sc (i - 1)) p‖ +
        ‖er p * Lp (Finset.Icc (-M) M) (fun i => e (i - 1)) p‖ + ‖H p * (p * er' p)‖) L (𝓝 0) := by
      simpa using (t1.norm.add t2.norm).add t3.norm
    have hs := (T.eventually (gt_mem_nhds hε)).and (hne.and hH)
    filter_upwards [hlL _ hs] with R hR p hp1 hp2
    obtain ⟨x1, x2, x3⟩ := hR p hp1 hp2
    set A := er p; set a := Lp (Finset.Icc (-M) M) (fun i => sc (i - 1)) p with ha
    set b := Lp (Finset.Icc (-M) M) (fun i => e (i - 1)) p with hb
    have d1 : p * De M sc p = a := mul_De M sc x2
    have d2 : p * De M e p = b := mul_De M e x2
    have hs0 : ∀ i ∈ Finset.Icc (-M) M, (if i = 0 then c else 0) * p ^ i = if i = 0 then c else 0 := by
      intro i _; split_ifs with h
      · subst h; simp
      · simp
    have c0 : c = 0 ∨ (0:ℤ) ∈ Finset.Icc (-M) M ∨ True := Or.inr (Or.inr trivial)
    have d3 : ∀ f : ℤ → ℂ, 0 ≤ M → Lp (Finset.Icc (-M) M) (fun i => f i + if i = 0 then c else 0) p = Lp (Finset.Icc (-M) M) f p + c := by
      intro f hM
      unfold Lp
      simp only [add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hs0, Finset.sum_ite_eq', if_pos (by simp [hM])]
    have hZ0 : Pr M (fun k => sc k + e k) p = Pr M sc p + Pr M e p := by
      unfold Pr Lp; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    by_cases hM : 0 ≤ M
    swap
    · have hem : Finset.Icc (-M) M = ∅ := Finset.Icc_eq_empty (by omega)
      have hz : ∀ f, Lp (Finset.Icc (-M) M) f p = 0 := fun f => by unfold Lp; rw [hem]; simp
      have hzP : ∀ f, Pr M f p = 0 := fun f => hz _
      simp only [Z, hzP, hz, d1, d2, mul_add, zero_add, ha, hb]
      have : |(H p).im * (p * er' p).im| ≤ ε := (mul_im_le _ _).trans (by
        have := norm_nonneg (A * a); have := norm_nonneg (A * b); linarith)
      rw [x3, hzP, zero_add] at this
      simpa [abs_neg] using this
    have e1 : Lp (Finset.Icc (-M) M) (fun i => e (i - 1) / i + if i = 0 then c else 0) p = Pr M e p + c := d3 _ hM
    have e2 : Lp (Finset.Icc (-M) M) (fun i => sc (i - 1) / i + e (i - 1) / i + if i = 0 then c else 0) p = Pr M sc p + Pr M e p + c := by
      rw [d3 (fun i => sc (i - 1) / i + e (i - 1) / i) hM]
      congr 1
      unfold Pr Lp; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    simp only [Z]
    rw [hZ0, d1, mul_add p, d2]
    have x3' : H p = Pr M sc p + Pr M e p + er p + c := by rw [x3, hZ0]
    have i1 := mul_im_le A a
    have i2 := mul_im_le A b
    have i3 := mul_im_le (H p) (p * er' p)
    rw [x3'] at i3
    have : ((Pr M sc p + Pr M e p + er p + c).im - (Pr M sc p).im) * a.im - (Pr M sc p + Pr M e p + er p + c).im * (b + p * er' p).im
        - ((Pr M e p + c).im * a.im - (Pr M sc p + Pr M e p + c).im * b.im) =
        A.im * a.im - A.im * b.im - (Pr M sc p + Pr M e p + er p + c).im * (p * er' p).im := by
      simp only [Complex.add_im, A]; ring
    rw [this]
    rw [x3'] at x1
    refine (abs_sub _ _).trans ?_
    have := abs_sub (A.im * a.im) (A.im * b.im)
    linarith

end PLZ1
