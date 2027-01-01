/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FderivImComp

@[expose] public section

/-!
# An energy identity with a cut-off

HAND PROOF. Let s be a continuous function that near each point with s ≠ 0 is the imaginary part of a holomorphic function w. Let Y be entire. Both have the period 2πi. Let κ be a cut-off, 0 on [−δ, δ] and 1 outside [−2δ, 2δ], and let θ' = κ, Ξ' = κ². The file proves that the integral of |κ(s)·`root s` − Y'|² over the rectangle [a, b] × [0, 2π] is the difference of the fluxes at the two ends (`energy_eq`). Here `root s` is locally w'.
(1) The cut-off comes from a smooth transition function, and θ, Ξ are its integrals. They satisfy |θ(r) − r| ≤ 2δ and |θ(r)| ≤ |r| (`exists_trunc`, `trunc_bound`, `trunc_le`).
(2) Let y = Im Y. The field Ξ(s)∇s − 2θ(s)∇y + y∇y has the divergence |κ(s)∇s − ∇y|² (`field_div`). Near a point with s = 0 the terms with the cut-off are 0. Near each other point put s = Im w and use that Im w and y are harmonic; the rest is a computation.
(3) The integrand is continuous, because the cut-off is 0 near the zeros of s (`cont_trunc_root`).
(4) Use the divergence theorem on the rectangle. The two horizontal sides cancel by periodicity.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology MeasureTheory

namespace DNPOS

theorem trunc_bound {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h0 : ∀ r, 0 ≤ ψ r) (h1 : ∀ r, ψ r ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (h2 : ∀ r, 2 * δ ≤ |r| → ψ r = 1) (r : ℝ) : |(∫ u in (0 : ℝ)..r, ψ u) - r| ≤ 2 * δ := by
  have hi : ∀ a b, IntervalIntegrable ψ volume a b := fun a b => hψ.intervalIntegrable a b
  have hsmall : ∀ r, |(∫ u in (0 : ℝ)..r, ψ u) - r| ≤ |r| := by
    intro r
    have h3 : (∫ u in (0 : ℝ)..r, ψ u) - r = ∫ u in (0 : ℝ)..r, (ψ u - 1) := by
      rw [intervalIntegral.integral_sub (hi _ _) (by simp)]; simp
    rw [h3]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := 1) (f := fun u => ψ u - 1) (fun u _ => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 u, h1 u])
    simpa using this
  have htail : ∀ a, 2 * δ ≤ |a| → (∀ u ∈ uIcc a r, 2 * δ ≤ |u|) → |a| ≤ 2 * δ → |(∫ u in (0 : ℝ)..r, ψ u) - r| ≤ 2 * δ := by
    intro a _ h4 h5
    have h6 : (∫ u in a..r, ψ u) = r - a := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun u hu => h2 u (h4 u hu))]; simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a r), h6]
    have := hsmall a
    rw [show (∫ u in (0 : ℝ)..a, ψ u) + (r - a) - r = (∫ u in (0 : ℝ)..a, ψ u) - a by ring]
    linarith
  rcases le_total |r| (2 * δ) with h | h
  · exact (hsmall r).trans h
  · rcases le_total 0 r with h3 | h3
    · rw [abs_of_nonneg h3] at h
      refine htail (2 * δ) (by rw [abs_of_pos (by linarith)]) (fun u hu => ?_) (by rw [abs_of_pos (by linarith)])
      rw [uIcc_of_le h] at hu
      exact hu.1.trans (le_abs_self u)
    · rw [abs_of_nonpos h3] at h
      refine htail (-(2 * δ)) (by rw [abs_neg, abs_of_pos (by linarith)]) (fun u hu => ?_) (by rw [abs_neg, abs_of_pos (by linarith)])
      rw [uIcc_of_ge (by linarith)] at hu
      have := neg_le_abs u
      linarith [hu.2]

theorem trunc_le {ψ : ℝ → ℝ} (h0 : ∀ r, 0 ≤ ψ r) (h1 : ∀ r, ψ r ≤ 1) (r : ℝ) : |∫ u in (0 : ℝ)..r, ψ u| ≤ |r| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := 1) (f := ψ) (fun u _ => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 u, h1 u])
  simpa using this

/-- `κ` is a cut-off that is `0` on `[-δ, δ]` and `1` outside `[-2δ, 2δ]`; `θ' = κ`, `Ξ' = κ²`. -/
structure IsTrunc (δ : ℝ) (κ θ Ξ : ℝ → ℝ) : Prop where
  cont : Continuous κ
  dθ : ∀ r, HasDerivAt θ (κ r) r
  dΞ : ∀ r, HasDerivAt Ξ (κ r ^ 2) r
  zero : ∀ r, |r| ≤ δ → κ r = 0 ∧ θ r = 0 ∧ Ξ r = 0
  one : ∀ r, 2 * δ ≤ |r| → κ r = 1
  θ_sub : ∀ r, |θ r - r| ≤ 2 * δ
  Ξ_sub : ∀ r, |Ξ r - r| ≤ 2 * δ
  θ_le : ∀ r, |θ r| ≤ |r|
  Ξ_le : ∀ r, |Ξ r| ≤ |r|

theorem exists_trunc {δ : ℝ} (hδ : 0 < δ) : ∃ κ θ Ξ : ℝ → ℝ, IsTrunc δ κ θ Ξ := by
  let κ : ℝ → ℝ := fun r => Real.smoothTransition ((|r| - δ) / δ)
  have hc : Continuous κ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hc2 : Continuous fun r => κ r ^ 2 := hc.pow 2
  have h0 : ∀ r, 0 ≤ κ r := fun r => Real.smoothTransition.nonneg _
  have h1 : ∀ r, κ r ≤ 1 := fun r => Real.smoothTransition.le_one _
  have hz : ∀ r, |r| ≤ δ → κ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have ho : ∀ r, 2 * δ ≤ |r| → κ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)
  have hint : ∀ ψ : ℝ → ℝ, (∀ r, |r| ≤ δ → ψ r = 0) → ∀ r, |r| ≤ δ → (∫ u in (0 : ℝ)..r, ψ u) = 0 := by
    intro ψ hψ r hr
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => hψ u ?_)]
    · simp
    · have h3 := Set.abs_sub_left_of_mem_uIcc hu
      simp only [sub_zero] at h3
      exact h3.trans hr
  have h20 : ∀ r, 0 ≤ κ r ^ 2 := fun r => sq_nonneg _
  have h21 : ∀ r, κ r ^ 2 ≤ 1 := fun r => pow_le_one₀ (h0 r) (h1 r)
  refine ⟨κ, fun r => ∫ u in (0 : ℝ)..r, κ u, fun r => ∫ u in (0 : ℝ)..r, κ u ^ 2, hc, fun r => ?_, fun r => ?_, fun r hr => ?_, ho,
    trunc_bound hc h0 h1 hδ ho, trunc_bound hc2 h20 h21 hδ (fun r hr => by rw [ho r hr]; simp), trunc_le h0 h1, trunc_le h20 h21⟩
  · exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  · exact intervalIntegral.integral_hasDerivAt_right (hc2.intervalIntegrable _ _) (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  · exact ⟨hz r hr, hint κ hz r hr, hint _ (fun r hr => by rw [hz r hr]; simp) r hr⟩

/-- `s` is continuous, and where `s ≠ 0` it is locally the imaginary part of a holomorphic function. -/
structure IsSigned (s : ℂ → ℝ) : Prop where
  cont : Continuous s
  loc : ∀ z, s z ≠ 0 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w z ∧ ∀ᶠ q in 𝓝 z, s q = (w q).im

variable {s : ℂ → ℝ} {Y : ℂ → ℂ} {δ : ℝ} {κ θ Ξ : ℝ → ℝ}

theorem IsSigned.loc' (H : IsSigned s) {z : ℂ} (hz : s z ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w z ∧ ∀ᶠ q in 𝓝 z, s q = (w q).im ∧ root s q = deriv w q := by
  obtain ⟨w, hw, hq⟩ := H.loc z hz
  refine ⟨w, hw, ?_⟩
  filter_upwards [hq, hq.eventually_nhds, hw.eventually_analyticAt] with q h1 h2 h3
  refine ⟨h1, ?_⟩
  unfold root
  rw [((fderiv_im_comp h3.differentiableAt).congr_of_eventuallyEq h2).fderiv]
  apply Complex.ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The components of the field `Ξ(s) ∇s - 2 θ(s) ∇y + y ∇y`, `y = Im Y`. -/
noncomputable def fieldX (s : ℂ → ℝ) (Y : ℂ → ℂ) (θ Ξ : ℝ → ℝ) (z : ℂ) : ℝ :=
  Ξ (s z) * (root s z).im - 2 * θ (s z) * (deriv Y z).im + (Y z).im * (deriv Y z).im

noncomputable def fieldY (s : ℂ → ℝ) (Y : ℂ → ℂ) (θ Ξ : ℝ → ℝ) (z : ℂ) : ℝ :=
  Ξ (s z) * (root s z).re - 2 * θ (s z) * (deriv Y z).re + (Y z).im * (deriv Y z).re

theorem hasFDerivAt_im {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z) :
    HasFDerivAt (fun z => (F z).im) (Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ)) z :=
  fderiv_im_comp hF.differentiableAt

theorem hasFDerivAt_re {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z) :
    HasFDerivAt (fun z => (F z).re) (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ)) z :=
  Complex.reCLM.hasFDerivAt.comp z (hF.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)

/-- The divergence of the field is `|κ(s) ∇s - ∇y|²`. -/
theorem field_div (H : IsSigned s) (hY : Differentiable ℂ Y) (hδ : 0 < δ) (T : IsTrunc δ κ θ Ξ) (z : ℂ) :
    ∃ P' Q' : ℂ →L[ℝ] ℝ, HasFDerivAt (fieldX s Y θ Ξ) P' z ∧ HasFDerivAt (fieldY s Y θ Ξ) Q' z ∧
      P' 1 + Q' Complex.I = ‖(κ (s z) : ℂ) * root s z - deriv Y z‖ ^ 2 := by
  have hYa : ∀ z, AnalyticAt ℂ Y z := fun z => hY.analyticAt z
  have y0 := hasFDerivAt_im (hYa z)
  have y1 := hasFDerivAt_im (hYa z).deriv
  have y2 := hasFDerivAt_re (hYa z).deriv
  by_cases hz : s z = 0
  · have h1 : ∀ᶠ q in 𝓝 z, |s q| < δ := H.cont.abs.continuousAt.eventually_lt continuousAt_const (by simpa [hz] using hδ)
    have e1 : fieldX s Y θ Ξ =ᶠ[𝓝 z] fun z => (Y z).im * (deriv Y z).im := h1.mono fun q hq => by
      obtain ⟨_, h2, h3⟩ := T.zero _ hq.le; simp [fieldX, h2, h3]
    have e2 : fieldY s Y θ Ξ =ᶠ[𝓝 z] fun z => (Y z).im * (deriv Y z).re := h1.mono fun q hq => by
      obtain ⟨_, h2, h3⟩ := T.zero _ hq.le; simp [fieldY, h2, h3]
    refine ⟨_, _, (y0.mul y1).congr_of_eventuallyEq e1, (y0.mul y2).congr_of_eventuallyEq e2, ?_⟩
    rw [(T.zero (s z) (by rw [hz]; simpa using hδ.le)).1]
    rw [Complex.ofReal_zero, zero_mul, zero_sub, norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring
  · obtain ⟨w, hw, hq⟩ := H.loc' hz
    have w0 := hasFDerivAt_im hw
    have w1 := hasFDerivAt_im hw.deriv
    have w2 := hasFDerivAt_re hw.deriv
    have t1 := (T.dΞ ((w z).im)).comp_hasFDerivAt z w0
    have t2 := (T.dθ ((w z).im)).comp_hasFDerivAt z w0
    have e1 : fieldX s Y θ Ξ =ᶠ[𝓝 z] fun z => Ξ ((w z).im) * (deriv w z).im - 2 * θ ((w z).im) * (deriv Y z).im + (Y z).im * (deriv Y z).im :=
      hq.mono fun q hq => by simp only [fieldX, hq.1, hq.2]
    have e2 : fieldY s Y θ Ξ =ᶠ[𝓝 z] fun z => Ξ ((w z).im) * (deriv w z).re - 2 * θ ((w z).im) * (deriv Y z).re + (Y z).im * (deriv Y z).re :=
      hq.mono fun q hq => by simp only [fieldY, hq.1, hq.2]
    refine ⟨_, _, (((t1.mul w1).sub ((t2.const_mul 2).mul y1)).add (y0.mul y1)).congr_of_eventuallyEq e1,
      (((t1.mul w2).sub ((t2.const_mul 2).mul y2)).add (y0.mul y2)).congr_of_eventuallyEq e2, ?_⟩
    rw [hq.self_of_nhds.1, hq.self_of_nhds.2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring

theorem cont_trunc_root (H : IsSigned s) (hδ : 0 < δ) (T : IsTrunc δ κ θ Ξ) : Continuous fun z => (κ (s z) : ℂ) * root s z := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : s z = 0
  · have h1 : ∀ᶠ q in 𝓝 z, |s q| < δ := H.cont.abs.continuousAt.eventually_lt continuousAt_const (by simpa [hz] using hδ)
    exact (continuousAt_const (y := (0 : ℂ))).congr (h1.mono fun q hq => by simp [(T.zero _ hq.le).1])
  · obtain ⟨w, hw, hq⟩ := H.loc' hz
    exact (Complex.continuous_ofReal.comp (T.cont.comp H.cont)).continuousAt.mul
      (hw.deriv.continuousAt.congr (hq.mono fun q hq => hq.2.symm))

theorem root_periodic {s : ℂ → ℝ} {c : ℂ} (hs : ∀ z, s (z + c) = s z) (z : ℂ) : root s (z + c) = root s z := by
  unfold root
  have : fderiv ℝ s (z + c) = fderiv ℝ s z := by
    rw [← fderiv_comp_add_right c]; simp only [hs]
  rw [this]

theorem deriv_periodic {Y : ℂ → ℂ} {c : ℂ} (hY : ∀ z, Y (z + c) = Y z) (z : ℂ) : deriv Y (z + c) = deriv Y z := by
  rw [← deriv_comp_add_const]; simp only [hY]

/-- The point `x + i t`. -/
noncomputable def pt (x t : ℝ) : ℂ := x + t * Complex.I

/-- The flux through the circle at `x`. -/
noncomputable def flux (s : ℂ → ℝ) (Y : ℂ → ℂ) (θ Ξ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), fieldX s Y θ Ξ (pt x t)

/-- **The energy identity on a rectangle.** -/
theorem energy_eq (H : IsSigned s) (hY : Differentiable ℂ Y) (hδ : 0 < δ) (T : IsTrunc δ κ θ Ξ)
    (hs : ∀ z, s (z + 2 * Real.pi * Complex.I) = s z) (hYp : ∀ z, Y (z + 2 * Real.pi * Complex.I) = Y z) (a b : ℝ) :
    (∫ x in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), ‖(κ (s (pt x t)) : ℂ) * root s (pt x t) - deriv Y (pt x t)‖ ^ 2)
      = flux s Y θ Ξ b - flux s Y θ Ξ a := by
  choose P' Q' hP hQ hPQ using fun z => field_div H hY hδ T z
  let L : ℝ × ℝ →L[ℝ] ℂ := (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL : ∀ p : ℝ × ℝ, L p = pt p.1 p.2 := fun p => by simp [L, pt, mul_comm]
  have h1 : ∀ p, HasFDerivAt (fun p : ℝ × ℝ => fieldX s Y θ Ξ (L p)) ((P' (L p)).comp L) p := fun p => (hP _).comp p L.hasFDerivAt
  have h2 : ∀ p, HasFDerivAt (fun p : ℝ × ℝ => fieldY s Y θ Ξ (L p)) ((Q' (L p)).comp L) p := fun p => (hQ _).comp p L.hasFDerivAt
  have hval : ∀ p : ℝ × ℝ, ((P' (L p)).comp L) (1, 0) + ((Q' (L p)).comp L) (0, 1)
      = ‖(κ (s (L p)) : ℂ) * root s (L p) - deriv Y (L p)‖ ^ 2 := by
    intro p
    rw [← hPQ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL (1, 0), hL (0, 1)]
    simp [pt]
  have hcont : Continuous fun p : ℝ × ℝ => ‖(κ (s (L p)) : ℂ) * root s (L p) - deriv Y (L p)‖ ^ 2 := by
    have := (cont_trunc_root H hδ T).comp L.continuous
    have h3 : Continuous (deriv Y) := (hY.contDiff (n := 1)).continuous_deriv le_rfl
    exact ((this.sub (h3.comp L.continuous)).norm.pow 2)
  have key := integral2_divergence_prod_of_hasFDerivAt (fun p : ℝ × ℝ => fieldX s Y θ Ξ (L p)) (fun p : ℝ × ℝ => fieldY s Y θ Ξ (L p))
    (fun p => (P' (L p)).comp L) (fun p => (Q' (L p)).comp L) a 0 b (2 * Real.pi)
    (fun p _ => (h1 p).continuousAt.continuousWithinAt) (fun p _ => (h2 p).continuousAt.continuousWithinAt)
    (fun p _ => h1 p) (fun p _ => h2 p) (by
      simp only [hval]
      exact hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have e : (∫ x in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), ‖(κ (s (pt x t)) : ℂ) * root s (pt x t) - deriv Y (pt x t)‖ ^ 2)
      = ∫ x in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi), (((P' (L (x, t))).comp L) (1, 0) + ((Q' (L (x, t))).comp L) (0, 1)) :=
    intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => by
      have := hval (x, y)
      simp only [hL] at this ⊢
      exact this.symm
  rw [e, key]
  simp only [hL]
  have h4 : ∀ x : ℝ, fieldY s Y θ Ξ (pt x (2 * Real.pi)) = fieldY s Y θ Ξ (pt x 0) := by
    intro x
    have h5 : pt x (2 * Real.pi) = pt x 0 + 2 * Real.pi * Complex.I := by simp [pt]
    simp only [fieldY, h5, hs, hYp, root_periodic hs, deriv_periodic hYp]
  simp only [h4, flux]
  ring

end DNPOS
