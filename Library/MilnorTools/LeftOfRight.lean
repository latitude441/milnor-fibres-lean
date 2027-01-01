/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HasDerivAtEvalExpNeg

@[expose] public section

/-!
# The energy inequality on the cylinder

HAND PROOF. `s` is a function on the plane with the period `2πi`, `root s` its holomorphic root and `Y` an entire function with the same period. The flux of the truncated field through the circle at `x` has a limit at each end, uniformly in the truncation.
`left_of_right`: the map `z ↦ -z` exchanges the two ends. It changes the sign of the root of `s` and of the derivative of `Y`, so it changes the sign of the field, and the integral over a full period does not depend on its start. So a limit at the right end for the
reflected data is a limit at the left end for the data.
`energy_nonneg`: (1) by the energy identity (`energy_eq`), the integral of `‖κ(s) root s - Y'‖²` over the rectangle from `-x` to `x` is the flux at `x` minus the flux at `-x`. For large `x` and a small truncation this is within `ε` of `L + L'`. So each number `e ≥ 0` that is a
lower bound of these integrals, for all large `x` and small truncations, has `e ≤ L + L'`. (2) With `e = 0` this gives `0 ≤ L + L'`. (3) Suppose that `root s ≠ Y'` at a point where `s ≠ 0`. The set of these points is open and has the period `2πi`, so it has a point `z₁` with
`0 < Im z₁ < 2π`. Near `z₁` the square of the difference is more than a number `a > 0`, and `|s|` is more than half of `|s(z₁)|`, so for a small truncation the cut-off is `1` there. A square of side `2r` around `z₁` gives the lower bound `4 r² a > 0`. By (1), `L + L' > 0`. So
`L + L' = 0` forces `root s = Y'` at each point where `s ≠ 0`.

FIDELITY. A support file. It states no printed result. The existence of the two limits is a hypothesis.
-/

open Metric Set Filter Topology MeasureTheory Polynomial

namespace DNPOS

/-- `L` is the limit of the outward flux at the right end, uniformly in the truncation. -/
def RightLimit (s : ℂ → ℝ) (Y : ℂ → ℂ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ X₁, ∀ x ≥ X₁, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ κ θ Ξ, IsTrunc δ κ θ Ξ → |flux s Y θ Ξ x - L| ≤ ε

def LeftLimit (s : ℂ → ℝ) (Y : ℂ → ℂ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ X₁, ∀ x ≥ X₁, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ κ θ Ξ, IsTrunc δ κ θ Ξ → |-flux s Y θ Ξ (-x) - L| ≤ ε

theorem pt_neg (x t : ℝ) : -(pt x t) = pt (-x) (-t) := by simp [pt]; ring

/-- Reflection `z ↦ -z` exchanges the ends. -/
theorem left_of_right {s : ℂ → ℝ} {A C : ℂ[X]} {L : ℝ} (hs : ∀ z, s (z + 2 * Real.pi * Complex.I) = s z)
    (h : RightLimit (fun z => s (-z)) (Yf C A) L) : LeftLimit s (Yf A C) L := by
  intro ε hε
  obtain ⟨X₁, h1⟩ := h ε hε
  refine ⟨X₁, fun x hx => ?_⟩
  obtain ⟨δ₀, h2, h3⟩ := h1 x hx
  refine ⟨δ₀, h2, fun δ hδ hδ' κ θ Ξ T => ?_⟩
  have h4 := h3 δ hδ hδ' κ θ Ξ T
  have hr : ∀ z, root (fun z => s (-z)) z = -root s (-z) := by
    intro z
    unfold root
    have h5 : fderiv ℝ (fun z => s (-z)) z = -fderiv ℝ s (-z) := by
      have h6 := (ContinuousLinearEquiv.neg ℝ (M := ℂ)).comp_right_fderiv (f := s) (x := z)
      have h7 : (s ∘ (ContinuousLinearEquiv.neg ℝ (M := ℂ))) = fun z => s (-z) := by funext z; simp
      rw [h7] at h6
      rw [h6]; ext v; simp
    rw [h5]; apply Complex.ext <;> simp
  have hd : ∀ z, deriv (Yf C A) z = -deriv (Yf A C) (-z) := by
    intro z; rw [(hasDerivAt_Yf C A z).deriv, (hasDerivAt_Yf A C (-z)).deriv]; rw [neg_neg]; ring
  have hy : ∀ z, Yf C A z = Yf A C (-z) := by intro z; unfold Yf; rw [neg_neg]; ring
  have hf : ∀ z, fieldX (fun z => s (-z)) (Yf C A) θ Ξ z = -fieldX s (Yf A C) θ Ξ (-z) := by
    intro z; simp only [fieldX, hr, hd, hy, Complex.neg_im]; ring
  have hper : Function.Periodic (fun t => fieldX s (Yf A C) θ Ξ (pt (-x) t)) (2 * Real.pi) := by
    intro t
    have h5 : pt (-x) (t + 2 * Real.pi) = pt (-x) t + 2 * Real.pi * Complex.I := by simp [pt]; ring
    simp only [fieldX, h5, hs, Yf_periodic, root_periodic hs, deriv_periodic (Yf_periodic A C)]
  have hfl : flux (fun z => s (-z)) (Yf C A) θ Ξ x = -flux s (Yf A C) θ Ξ (-x) := by
    unfold flux
    simp only [hf, pt_neg]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (f := fun t => fieldX s (Yf A C) θ Ξ (pt (-x) t))]
    have := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    simp only [neg_add_cancel, zero_add] at this
    rw [neg_zero, this]
  rw [← hfl]; exact h4

variable {s : ℂ → ℝ} {Y : ℂ → ℂ}

/-- **The energy inequality** with its equality case. -/
theorem energy_nonneg (H : IsSigned s) (hY : Differentiable ℂ Y) (hs : ∀ z, s (z + 2 * Real.pi * Complex.I) = s z)
    (hYp : ∀ z, Y (z + 2 * Real.pi * Complex.I) = Y z) {L L' : ℝ} (hR : RightLimit s Y L) (hL : LeftLimit s Y L') :
    0 ≤ L + L' ∧ (L + L' = 0 → ∀ z, s z ≠ 0 → root s z = deriv Y z) := by
  have hpi := Real.pi_pos
  have key : ∀ e : ℝ, 0 ≤ e → (∃ x₀ δ₁, 0 < δ₁ ∧ ∀ x ≥ x₀, ∀ δ, 0 < δ → δ < δ₁ → ∀ κ θ Ξ, IsTrunc δ κ θ Ξ →
      e ≤ ∫ u in (-x)..x, ∫ t in (0 : ℝ)..(2 * Real.pi), ‖(κ (s (pt u t)) : ℂ) * root s (pt u t) - deriv Y (pt u t)‖ ^ 2) → e ≤ L + L' := by
    rintro e _ ⟨x₀, δ₁, hδ₁, h1⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨X₁, h2⟩ := hR (ε / 2) (by positivity)
    obtain ⟨X₂, h3⟩ := hL (ε / 2) (by positivity)
    let x := max x₀ (max X₁ X₂)
    obtain ⟨d₁, hd₁, h4⟩ := h2 x ((le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨d₂, hd₂, h5⟩ := h3 x ((le_max_right _ _).trans (le_max_right _ _))
    let δ := min δ₁ (min d₁ d₂) / 2
    have hm : 0 < min δ₁ (min d₁ d₂) := by positivity
    have hδ : 0 < δ := by positivity
    have hδ1 : δ < min δ₁ (min d₁ d₂) := by simp only [δ]; linarith
    obtain ⟨κ, θ, Ξ, T⟩ := exists_trunc hδ
    have h6 := h1 x (le_max_left _ _) δ hδ (hδ1.trans_le (min_le_left _ _)) κ θ Ξ T
    rw [energy_eq H hY hδ T hs hYp] at h6
    have h7 := (abs_le.1 (h4 δ hδ (hδ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) κ θ Ξ T)).2
    have h8 := (abs_le.1 (h5 δ hδ (hδ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) κ θ Ξ T)).2
    linarith
  refine ⟨key 0 le_rfl ⟨0, 1, one_pos, fun x hx δ _ _ κ θ Ξ _ => ?_⟩, fun h0 => ?_⟩
  · exact intervalIntegral.integral_nonneg (by linarith) fun u _ => intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀, hz₁⟩ := hcon
  have hrc : ∀ z, s z ≠ 0 → ContinuousAt (root s) z := fun z hz => by
    obtain ⟨w, hw, hq⟩ := H.loc' hz
    exact hw.deriv.continuousAt.congr (hq.mono fun q hq => hq.2.symm)
  have hdc : Continuous (deriv Y) := (hY.contDiff (n := 1)).continuous_deriv le_rfl
  let O : Set ℂ := {z | s z ≠ 0 ∧ root s z ≠ deriv Y z}
  have hO : ∀ z ∈ O, ∀ᶠ q in 𝓝 z, q ∈ O := by
    rintro z ⟨h1, h2⟩
    exact (H.cont.continuousAt.eventually_ne h1).and (((hrc z h1).sub hdc.continuousAt).eventually_ne (sub_ne_zero.2 h2) |>.mono
      fun q hq => sub_ne_zero.1 hq)
  obtain ⟨z₁, hz₁O, hz₁l, hz₁r⟩ : ∃ z ∈ O, 0 < z.im ∧ z.im < 2 * Real.pi := by
    have hper : ∀ (n : ℤ) z, z ∈ O → z + n * (2 * Real.pi * Complex.I) ∈ O := by
      have hp1 : Function.Periodic s (2 * Real.pi * Complex.I) := hs
      have hp2 : Function.Periodic (root s) (2 * Real.pi * Complex.I) := root_periodic hs
      have hp3 : Function.Periodic (deriv Y) (2 * Real.pi * Complex.I) := deriv_periodic hYp
      rintro n z ⟨h1, h2⟩
      exact ⟨by rw [hp1.int_mul n z]; exact h1, by rw [hp2.int_mul n z, hp3.int_mul n z]; exact h2⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let n : ℤ := -⌊z₀.im / (2 * Real.pi)⌋
    let z₂ : ℂ := z₀ + n * (2 * Real.pi * Complex.I)
    have him : z₂.im = z₀.im - ⌊z₀.im / (2 * Real.pi)⌋ * (2 * Real.pi) := by simp [z₂, n]; ring
    have h3 : 0 ≤ z₂.im := by
      rw [him]
      have := Int.floor_le (z₀.im / (2 * Real.pi))
      rw [le_div_iff₀ h2pi] at this; linarith
    have h4 : z₂.im < 2 * Real.pi := by
      rw [him]
      have := Int.lt_floor_add_one (z₀.im / (2 * Real.pi))
      rw [div_lt_iff₀ h2pi] at this; linarith
    have h5 : z₂ ∈ O := hper n z₀ ⟨hz₀, hz₁⟩
    have h6 : Tendsto (fun u : ℝ => z₂ + u * Complex.I) (𝓝[>] 0) (𝓝 z₂) := by
      have : Continuous fun u : ℝ => z₂ + u * Complex.I := by fun_prop
      have := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h7 : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo (0 : ℝ) (2 * Real.pi - z₂.im) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨u, h8, h9⟩ := ((h6.eventually (hO _ h5)).and h7).exists
    refine ⟨_, h8, ?_, ?_⟩ <;> simp <;> linarith [h9.1, h9.2]
  obtain ⟨h1, h2⟩ := hz₁O
  set a := ‖root s z₁ - deriv Y z₁‖ ^ 2 / 2 with ha
  have ha0 : 0 < a := by
    have : 0 < ‖root s z₁ - deriv Y z₁‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
    positivity
  have hev : ∀ᶠ q in 𝓝 z₁, |s z₁| / 2 < |s q| ∧ a < ‖root s q - deriv Y q‖ ^ 2 := by
    have h3 : 0 < |s z₁| := abs_pos.2 h1
    refine (H.cont.abs.continuousAt.eventually (lt_mem_nhds (by linarith : |s z₁| / 2 < |s z₁|))).and ?_
    refine (((hrc z₁ h1).sub hdc.continuousAt).norm.pow 2).eventually (lt_mem_nhds ?_)
    show a < ‖root s z₁ - deriv Y z₁‖ ^ 2
    linarith
  obtain ⟨r₀, hr₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r > 0, 2 * r < r₀ ∧ r ≤ z₁.im ∧ z₁.im + r ≤ 2 * Real.pi := by
    refine ⟨min (r₀ / 4) (min z₁.im (2 * Real.pi - z₁.im)), by
      refine lt_min (by linarith) (lt_min hz₁l (by linarith)), ?_, ?_, ?_⟩
    · linarith [min_le_left (r₀ / 4) (min z₁.im (2 * Real.pi - z₁.im))]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · linarith [(min_le_right (r₀ / 4) (min z₁.im (2 * Real.pi - z₁.im))).trans (min_le_right _ _)]
  have hbox : ∀ u ∈ Icc (z₁.re - r) (z₁.re + r), ∀ t ∈ Icc (z₁.im - r) (z₁.im + r), pt u t ∈ ball z₁ r₀ := by
    intro u hu t ht
    rw [mem_ball, dist_eq_norm]
    have h3 : pt u t - z₁ = ((u - z₁.re : ℝ) : ℂ) + ((t - z₁.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [pt]
    rw [h3]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 : |u - z₁.re| ≤ r := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h5 : |t - z₁.im| ≤ r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  have hfin := key (4 * r ^ 2 * a) (by positivity) ⟨|z₁.re| + r, |s z₁| / 4, by have := abs_pos.2 h1; positivity, ?_⟩
  · have : 0 < 4 * r ^ 2 * a := by positivity
    linarith
  intro x hx δ hδ hδ' κ θ Ξ T
  let F : ℝ → ℝ → ℝ := fun u t => ‖(κ (s (pt u t)) : ℂ) * root s (pt u t) - deriv Y (pt u t)‖ ^ 2
  have hpc : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by unfold pt; fun_prop
  have hFc : Continuous (Function.uncurry F) :=
    (((cont_trunc_root H hδ T).comp hpc).sub (hdc.comp hpc)).norm.pow 2
  have hF0 : ∀ u t, 0 ≤ F u t := fun u t => sq_nonneg _
  have hFl : ∀ u ∈ Icc (z₁.re - r) (z₁.re + r), ∀ t ∈ Icc (z₁.im - r) (z₁.im + r), a ≤ F u t := by
    intro u hu t ht
    obtain ⟨h3, h4⟩ := hb _ (hbox u hu t ht)
    simp only [F]
    rw [T.one _ (by linarith), Complex.ofReal_one, one_mul]
    exact h4.le
  have hIc : ∀ c d, Continuous fun u => ∫ t in c..d, F u t := fun c d =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc c d
  have hab := abs_le.1 (le_refl |z₁.re|)
  calc 4 * r ^ 2 * a = ∫ _ in (z₁.re - r)..(z₁.re + r), (2 * r * a) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ u in (z₁.re - r)..(z₁.re + r), ∫ t in (0 : ℝ)..(2 * Real.pi), F u t := by
        refine intervalIntegral.integral_mono_on (by linarith) (by simp) ((hIc _ _).intervalIntegrable _ _) fun u hu => ?_
        calc 2 * r * a = ∫ _ in (z₁.im - r)..(z₁.im + r), a := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ t in (z₁.im - r)..(z₁.im + r), F u t :=
              intervalIntegral.integral_mono_on (by linarith) (by simp) ((hFc.uncurry_left u).intervalIntegrable _ _) fun t ht => hFl u hu t ht
          _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), F u t :=
              intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) (Eventually.of_forall fun t => hF0 u t)
                ((hFc.uncurry_left u).intervalIntegrable _ _)
    _ ≤ ∫ u in (-x)..x, ∫ t in (0 : ℝ)..(2 * Real.pi), F u t :=
        intervalIntegral.integral_mono_interval (by linarith [hab.1]) (by linarith) (by linarith [hab.2])
          (Eventually.of_forall fun u => intervalIntegral.integral_nonneg (by linarith) fun t _ => hF0 u t) ((hIc _ _).intervalIntegrable _ _)

end DNPOS
