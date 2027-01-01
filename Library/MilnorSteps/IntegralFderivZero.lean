/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.StDerivBdd

@[expose] public section

/-!
# Green's formula with a cut-off for the signed potential

HAND PROOF. (1) The integral over the plane of a directional derivative of a `C¹` function with compact support is 0 (`integral_fderiv_zero`). (2) `integral_Dg`: if `f` is `C¹` with compact support in an open set on which `s` is holomorphic, then `∫ ∇f · ∇(Im ∫ s) = 0`. The integrand is the divergence of `f ∇h` with `h` harmonic; the Cauchy-Riemann equations remove the second derivatives, and (1) applies to the two components.
(3) `Tc δ` is a `C¹` function with `Tc δ v = 0` for `|v| ≤ δ`, `Tc δ v = v` for `|v| > 2δ`, `|Tc δ v| ≤ |v|`, and a derivative that is bounded independently of `δ`. (4) `green`: let `w = ±u` be the signed potential and `g` the branch with `w = Im ∫ g`, both 0 where `u = 0`; let `B' = S` and let `η` be a `C¹` cut-off with compact support off the poles. The function `η Tc_δ(w)` is `C¹` with compact support in `{u > 0}`.
Apply (2) to `η Im B` with `S`, to `η Tc_δ(w)` with `S`, and to `η Tc_δ(w)` with `g`, and add them with the factors `1, -2, 1`: the integral is 0 for each `δ`. As `δ → 0`, `Tc_δ(w) → w`, and the derivative of `Tc_δ` at `w` tends to 1 where `w ≠ 0`. All integrands are bounded on the compact support of `η`, so dominated convergence gives
`∫ (Im B - 2w) ∇η·∇Im B + w ∇η·∇w + η |S - g|² = 0`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

theorem integral_fderiv_zero {V : ℂ → ℝ} (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V) (v : ℂ) :
    Integrable (fun p => fderiv ℝ V p v) ∧ ∫ p, fderiv ℝ V p v = 0 := by
  have h1 : Continuous fun p => fderiv ℝ V p v := (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : HasCompactSupport fun p => fderiv ℝ V p v := hc.fderiv_apply (𝕜 := ℝ) v
  have hi := h1.integrable_of_hasCompactSupport h2 (μ := (volume : Measure ℂ))
  have hV' := hV.continuous.integrable_of_hasCompactSupport hc (μ := (volume : Measure ℂ))
  refine ⟨hi, ?_⟩
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure ℂ))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := V) (f' := fun p => fderiv ℝ V p v) (g := fun _ => (1:ℝ)) (g' := fun _ => 0) (v := v)
    (by simpa using hi) (by simp) (by simpa using hV')
    (fun p _ => ((hV.differentiable one_ne_zero p).hasFDerivAt).hasLineDerivAt v)
    (fun p _ => (hasFDerivAt_const (1:ℝ) p).hasLineDerivAt v |>.congr_deriv (by simp))
  simp at this
  linarith

/-- `∇f · ∇h` for `h = Im H`, `H' = s` -/
noncomputable def Dg (f : ℂ → ℝ) (s : ℂ → ℂ) (p : ℂ) : ℝ := fderiv ℝ f p 1 * (s p).im + fderiv ℝ f p I * (s p).re

/-- divergence theorem for `f ∇h`, `h` harmonic near the support of `f` -/
theorem integral_Dg {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {s : ℂ → ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hs : DifferentiableOn ℂ s O) (hsub : tsupport f ⊆ O) :
    Integrable (Dg f s) ∧ ∫ p, Dg f s p = 0 := by
  have hsC : ∀ p ∈ O, ContDiffAt ℝ 1 s p := fun p hp =>
    ((hs.analyticAt (hO.mem_nhds hp)).contDiffAt (n := 1)).restrict_scalars ℝ
  have off : ∀ p, p ∉ tsupport f → f =ᶠ[𝓝 p] 0 := fun p hp => notMem_tsupport_iff_eventuallyEq.1 hp
  have c1 : ContDiff ℝ 1 fun p => f p * (s p).im := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport f
    · exact hf.contDiffAt.mul (Complex.imCLM.contDiff.contDiffAt.comp p (hsC p (hsub hp)))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [off p hp] with q hq; simp [hq]
  have c2 : ContDiff ℝ 1 fun p => f p * (s p).re := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport f
    · exact hf.contDiffAt.mul (Complex.reCLM.contDiff.contDiffAt.comp p (hsC p (hsub hp)))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [off p hp] with q hq; simp [hq]
  obtain ⟨i1, j1⟩ := integral_fderiv_zero c1 (hc.mul_right) 1
  obtain ⟨i2, j2⟩ := integral_fderiv_zero c2 (hc.mul_right) I
  have e : Dg f s = fun p => fderiv ℝ (fun p => f p * (s p).im) p 1 + fderiv ℝ (fun p => f p * (s p).re) p I := by
    funext p
    by_cases hp : p ∈ tsupport f
    · have hd := (hs.differentiableAt (hO.mem_nhds (hsub hp))).hasDerivAt
      have h1 : HasFDerivAt (fun q => (s q).im) (imL (deriv s p)) p := hasFDerivAt_im hd
      have h2 : HasFDerivAt (fun q => (s q).re) (imL (I * deriv s p)) p := by
        have := hasFDerivAt_im (hd.const_mul I)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp)
      have hf' := (hf.differentiable one_ne_zero p).hasFDerivAt
      rw [(hf'.fun_mul h1).fderiv, (hf'.fun_mul h2).fderiv, Dg]
      simp
      ring
    · have h1 : (fun p => f p * (s p).im) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [off p hp] with q hq; simp [hq]
      have h2 : (fun p => f p * (s p).re) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [off p hp] with q hq; simp [hq]
      rw [Dg, h1.fderiv_eq, h2.fderiv_eq, (off p hp).fderiv_eq]; simp
  rw [e]
  exact ⟨i1.add i2, by rw [integral_add i1 i2, j1, j2, add_zero]⟩

/-- the cut-off near the value `0` -/
noncomputable def Tc (δ v : ℝ) : ℝ := v * Real.smoothTransition ((v / δ) ^ 2 - 1)

theorem Tc_zero {δ v : ℝ} (hδ : 0 < δ) (h : |v| ≤ δ) : Tc δ v = 0 := by
  rw [Tc, Real.smoothTransition.zero_of_nonpos, mul_zero]
  have : |v / δ| ≤ 1 := by rw [abs_div, abs_of_pos hδ, div_le_one hδ]; exact h
  have := (sq_le_one_iff_abs_le_one _).2 this
  linarith

theorem Tc_eq {δ v : ℝ} (hδ : 0 < δ) (h : 2 * δ < |v|) : Tc δ v = v := by
  rw [Tc, Real.smoothTransition.one_of_one_le, mul_one]
  have : 2 < |v / δ| := by rw [abs_div, abs_of_pos hδ, lt_div_iff₀ hδ]; exact h
  have : 2 ^ 2 < |v / δ| ^ 2 := by gcongr
  rw [sq_abs] at this; linarith

theorem Tc_le (δ v : ℝ) : |Tc δ v| ≤ |v| := by
  rw [Tc, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem Tc_contDiff (δ : ℝ) : ContDiff ℝ 1 (Tc δ) := by
  unfold Tc
  exact contDiff_id.mul ((Real.smoothTransition.contDiff (n := 1)).comp (((contDiff_id.div_const δ).pow 2).sub contDiff_const))

theorem Tc_deriv_eq {δ v : ℝ} (hδ : 0 < δ) (h : 2 * δ < |v|) : deriv (Tc δ) v = 1 := by
  have : Tc δ =ᶠ[𝓝 v] id := by
    filter_upwards [(continuous_abs.continuousAt (x := v)).eventually (lt_mem_nhds h)] with y hy
    exact Tc_eq hδ hy
  rw [this.deriv_eq]; simp

theorem Tc_deriv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ δ > 0, ∀ v, |deriv (Tc δ) v| ≤ M := by
  obtain ⟨D, hD0, hD⟩ := st_deriv_bdd
  refine ⟨1 + 8 * D, by positivity, fun δ hδ v => ?_⟩
  by_cases h : 2 * δ < |v|
  · rw [Tc_deriv_eq hδ h, abs_one]; linarith
  have h1 : HasDerivAt (fun v : ℝ => (v / δ) ^ 2 - 1) (2 * (v / δ) * (1 / δ)) v := by
    have := (((hasDerivAt_id v).div_const δ).pow 2).sub_const 1
    simpa using this
  have h2 := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero ((v / δ) ^ 2 - 1)).hasDerivAt).comp v h1
  have h3 := (hasDerivAt_id v).mul h2
  have h4 : deriv (Tc δ) v = _ := h3.deriv
  rw [h4]
  simp only [id, one_mul, Function.comp]
  refine (abs_add_le _ _).trans ?_
  have hvd : |v / δ| ≤ 2 := by rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; exact not_lt.1 h
  have h5 : v * (deriv Real.smoothTransition ((v / δ) ^ 2 - 1) * (2 * (v / δ) * (1 / δ))) =
      deriv Real.smoothTransition ((v / δ) ^ 2 - 1) * (2 * (v / δ) ^ 2) := by field_simp
  rw [h5, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  have h6 : |2 * (v / δ) ^ 2| ≤ 8 := by
    rw [abs_mul, abs_pow, abs_two]
    have : |v / δ| ^ 2 ≤ 2 ^ 2 := by gcongr
    linarith
  have h7 := mul_le_mul (hD ((v / δ) ^ 2 - 1)) h6 (abs_nonneg _) hD0
  have := Real.smoothTransition.le_one ((v / δ) ^ 2 - 1)
  linarith

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

open Classical in
/-- the signed potential -/
noncomputable def sw (Pole : Set ℂ) (u : ℂ → ℝ) (σ : ℂ → ℝ) (p : ℂ) : ℝ := if p ∈ Up Pole u then σ p * u p else 0

open Classical in
/-- the branch `ε_j g_j` on `Ω_j`, and `0` on `{u = 0}` -/
noncomputable def sg (Pole : Set ℂ) (u : ℂ → ℝ) (σ : ℂ → ℝ) (p : ℂ) : ℂ := if p ∈ Up Pole u then (σ p : ℂ) * gp u p else 0

/-- **Green's formula with a cut-off.** -/
theorem green (hP : Pot φ Pole u) {σ : ℂ → ℝ}
    (hσ : ∀ p ∈ Up Pole u, (σ p = 1 ∨ σ p = -1) ∧ ∀ᶠ q in 𝓝 p, σ q = σ p)
    {B S : ℂ → ℂ} (hBS : ∀ p, p ∉ Pole → HasDerivAt B (S p) p) {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hηP : ∀ p ∈ tsupport η, p ∉ Pole) :
    ∫ p, (((B p).im - 2 * sw Pole u σ p) * Dg η S p + sw Pole u σ p * Dg η (sg Pole u σ) p
      + η p * ‖S p - sg Pole u σ p‖ ^ 2) = 0 := by
  set w := sw Pole u σ with hw
  set g := sg Pole u σ with hg
  have hOP : IsOpen Poleᶜ := hP.closed.isOpen_compl
  have hU := hP.isOpen
  have hSd : DifferentiableOn ℂ S Poleᶜ := by
    have h1 : DifferentiableOn ℂ B Poleᶜ := fun p hp => (hBS p hp).differentiableAt.differentiableWithinAt
    exact (h1.deriv hOP).congr fun p hp => (hBS p hp).deriv.symm
  have hwabs : ∀ p, p ∉ Pole → |w p| = u p := by
    intro p hp
    rw [hw, sw]
    split_ifs with h
    · rcases (hσ p h).1 with h1 | h1 <;> rw [h1] <;> simp [abs_of_pos h.2]
    · have : u p = 0 := le_antisymm (not_lt.1 fun h' => h ⟨hp, h'⟩) (hP.nonneg hp)
      rw [this, abs_zero]
  have hwd : ∀ p ∈ Up Pole u, HasFDerivAt w (imL (g p)) p ∧ ContDiffAt ℝ 1 w p ∧ DifferentiableAt ℂ g p ∧ ‖g p‖ ^ 2 = ‖φ p‖ := by
    intro p hp
    obtain ⟨r, hr, G, hG⟩ := hP.pos hp
    have e0 : ∀ᶠ q in 𝓝 p, q ∈ ball p r := ball_mem_nhds p hr
    have e1 : ∀ᶠ q in 𝓝 p, q ∈ ball p r ∧ σ q = σ p := e0.and (hσ p hp).2
    have e2 : w =ᶠ[𝓝 p] fun q => ((σ p : ℂ) * G q).im := by
      filter_upwards [e1] with q hq
      rw [hw, sw, if_pos (hG q hq.1).1, hq.2, (hG q hq.1).2.2.2.2.1, Complex.im_ofReal_mul]
    have hgp : g p = σ p * gp u p := by rw [hg, sg, if_pos hp]
    have h1 := (hG p (mem_ball_self hr)).2.1.const_mul (σ p : ℂ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgp]; exact (hasFDerivAt_im h1).congr_of_eventuallyEq e2
    · refine ContDiffAt.congr_of_eventuallyEq ?_ e2
      have h2 : DifferentiableOn ℂ (fun q => (σ p : ℂ) * G q) (ball p r) := fun q hq =>
        ((hG q hq).2.1.const_mul _).differentiableAt.differentiableWithinAt
      exact Complex.imCLM.contDiff.contDiffAt.comp p
        (((h2.analyticAt (ball_mem_nhds p hr)).contDiffAt (n := 1)).restrict_scalars ℝ)
    · have e3 : g =ᶠ[𝓝 p] fun q => (σ p : ℂ) * gp u q := by
        filter_upwards [e1] with q hq
        rw [hg, sg, if_pos (hG q hq.1).1, hq.2]
      exact ((hG p (mem_ball_self hr)).2.2.2.1.const_mul _).congr_of_eventuallyEq e3
    · rw [hgp, norm_mul, mul_pow, ← norm_pow (gp u p), (hG p (mem_ball_self hr)).2.2.1]
      rcases (hσ p hp).1 with h1 | h1 <;> rw [h1] <;> simp
  have hg0 : ∀ p, p ∉ Up Pole u → g p = 0 ∧ w p = 0 := fun p hp => by
    rw [hg, hw, sg, sw, if_neg hp, if_neg hp]; exact ⟨rfl, rfl⟩
  have hgU : DifferentiableOn ℂ g (Up Pole u) := fun p hp => (hwd p hp).2.2.1.differentiableWithinAt
  have hTw : ∀ δ > 0, ∀ p, p ∉ Pole → ContDiffAt ℝ 1 (fun q => Tc δ (w q)) p ∧
      HasFDerivAt (fun q => Tc δ (w q)) (deriv (Tc δ) (w p) • imL (g p)) p := by
    intro δ hδ p hp
    by_cases hpU : p ∈ Up Pole u
    · obtain ⟨h1, h2, -⟩ := hwd p hpU
      exact ⟨(Tc_contDiff δ).contDiffAt.comp p h2,
        (((Tc_contDiff δ).differentiable one_ne_zero (w p)).hasDerivAt).comp_hasFDerivAt p h1⟩
    · have hu0 : u p = 0 := le_antisymm (not_lt.1 fun h' => hpU ⟨hp, h'⟩) (hP.nonneg hp)
      have e1 : (fun q => Tc δ (w q)) =ᶠ[𝓝 p] fun _ => 0 := by
        have h3 : ∀ᶠ q in 𝓝 p, q ∈ Poleᶜ := hOP.mem_nhds hp
        filter_upwards [h3, (hP.contAt hp).eventually (gt_mem_nhds (by rw [hu0]; exact hδ))] with q hq1 hq2
        exact Tc_zero hδ (by rw [hwabs q hq1]; exact le_of_lt hq2)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq e1, ?_⟩
      rw [(hg0 p hpU).1]
      have : (deriv (Tc δ) (w p) • imL 0) = 0 := by ext <;> simp
      rw [this]
      exact (hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq e1
  have off : ∀ p, p ∉ tsupport η → η =ᶠ[𝓝 p] 0 := fun p hp => notMem_tsupport_iff_eventuallyEq.1 hp
  have hηd := fun p => (hη.differentiable one_ne_zero p).hasFDerivAt
  have hf1 : ∀ δ > 0, ContDiff ℝ 1 fun p => η p * Tc δ (w p) := by
    intro δ hδ
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport η
    · exact hη.contDiffAt.mul (hTw δ hδ p (hηP p hp)).1
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [off p hp] with q hq; simp [hq]
  have hf1c : ∀ δ : ℝ, HasCompactSupport fun p => η p * Tc δ (w p) := fun δ => hηc.mul_right
  have hf1s : ∀ δ > 0, tsupport (fun p => η p * Tc δ (w p)) ⊆ Up Pole u := by
    intro δ hδ p hp
    have h1 : p ∈ tsupport η := (tsupport_mul_subset_left) hp
    have h2 := hηP p h1
    refine ⟨h2, ?_⟩
    by_contra h3
    have hu0 : u p = 0 := le_antisymm (not_lt.1 h3) (hP.nonneg h2)
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hp
    have h3 : ∀ᶠ q in 𝓝 p, q ∈ Poleᶜ := hOP.mem_nhds h2
    filter_upwards [h3, (hP.contAt h2).eventually (gt_mem_nhds (by rw [hu0]; exact hδ))] with q hq1 hq2
    show η q * Tc δ (w q) = 0
    rw [Tc_zero hδ (by rw [hwabs q hq1]; exact le_of_lt hq2), mul_zero]
  have hf3 : ContDiff ℝ 1 fun p => η p * (B p).im := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport η
    · have h1 : DifferentiableOn ℂ B Poleᶜ := fun p hp => (hBS p hp).differentiableAt.differentiableWithinAt
      exact hη.contDiffAt.mul (Complex.imCLM.contDiff.contDiffAt.comp p
        (((h1.analyticAt (hOP.mem_nhds (hηP p hp))).contDiffAt (n := 1)).restrict_scalars ℝ))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [off p hp] with q hq; simp [hq]
  have I1 := fun δ (hδ : δ > 0) => integral_Dg (hf1 δ hδ) (hf1c δ) hU hgU (hf1s δ hδ)
  have I2 := fun δ (hδ : δ > 0) => integral_Dg (hf1 δ hδ) (hf1c δ) hOP hSd (fun p hp => (hf1s δ hδ hp).1)
  have I3 := integral_Dg hf3 (hηc.mul_right) hOP hSd
    (fun p hp => hηP p (tsupport_mul_subset_left hp))
  have P1 : ∀ δ > 0, ∀ (s : ℂ → ℂ) p, Dg (fun p => η p * Tc δ (w p)) s p =
      Tc δ (w p) * Dg η s p + η p * (deriv (Tc δ) (w p) * ((g p).im * (s p).im + (g p).re * (s p).re)) := by
    intro δ hδ s p
    by_cases hp : p ∈ tsupport η
    · rw [Dg, ((hηd p).fun_mul (hTw δ hδ p (hηP p hp)).2).fderiv, Dg]
      simp; ring
    · have h1 : (fun p => η p * Tc δ (w p)) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [off p hp] with q hq; simp [hq]
      rw [Dg, Dg, h1.fderiv_eq, (off p hp).fderiv_eq, (off p hp).self_of_nhds]; simp
  have P3 : ∀ p, Dg (fun p => η p * (B p).im) S p = (B p).im * Dg η S p + η p * ((S p).im ^ 2 + (S p).re ^ 2) := by
    intro p
    by_cases hp : p ∈ tsupport η
    · rw [Dg, ((hηd p).fun_mul (hasFDerivAt_im (hBS p (hηP p hp)))).fderiv, Dg]
      simp; ring
    · have h1 : (fun p => η p * (B p).im) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [off p hp] with q hq; simp [hq]
      rw [Dg, Dg, h1.fderiv_eq, (off p hp).fderiv_eq, (off p hp).self_of_nhds]; simp
  set Fδ : ℝ → ℂ → ℝ := fun δ p => Dg (fun p => η p * (B p).im) S p
      - 2 * Dg (fun p => η p * Tc δ (w p)) S p + Dg (fun p => η p * Tc δ (w p)) g p with hF
  have hFi : ∀ δ > 0, Integrable (Fδ δ) ∧ ∫ p, Fδ δ p = 0 := by
    intro δ hδ
    have a1 := I3.1.sub ((I2 δ hδ).1.const_mul 2)
    refine ⟨a1.add (I1 δ hδ).1, ?_⟩
    have := integral_add a1 (I1 δ hδ).1
    simp only [Pi.sub_apply] at this
    rw [hF]; simp only
    rw [this, integral_sub I3.1 ((I2 δ hδ).1.const_mul 2), integral_const_mul, I3.2, (I2 δ hδ).2, (I1 δ hδ).2]
    simp
  have hK : IsCompact (tsupport η) := hηc
  have cη : Continuous fun p => fderiv ℝ η p := hη.continuous_fderiv one_ne_zero
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (cη.clm_apply (continuous_const (y := (1:ℂ)))).continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (cη.clm_apply (continuous_const (y := I))).continuousOn
  obtain ⟨M3, hM3⟩ := hK.exists_bound_of_continuousOn (f := S) (fun p hp =>
    (hSd.differentiableAt (hOP.mem_nhds (hηP p hp))).continuousAt.continuousWithinAt)
  obtain ⟨M4, hM4⟩ := hK.exists_bound_of_continuousOn (f := φ) (fun p hp =>
    (hP.diff p (hηP p hp)).continuousAt.continuousWithinAt)
  obtain ⟨M5, hM5⟩ := hK.exists_bound_of_continuousOn (f := u) (fun p hp =>
    (hP.contAt (hηP p hp)).continuousWithinAt)
  obtain ⟨M6, hM6⟩ := hK.exists_bound_of_continuousOn (f := fun p => (B p).im) (fun p hp =>
    (Complex.continuous_im.continuousAt.comp (hBS p (hηP p hp)).continuousAt).continuousWithinAt)
  obtain ⟨M7, hM7⟩ := hK.exists_bound_of_continuousOn (f := η) hη.continuous.continuousOn
  obtain ⟨MT, hMT0, hMT⟩ := Tc_deriv_bdd
  have hgM : ∀ p ∈ tsupport η, ‖g p‖ ≤ max M4 0 + 1 := by
    intro p hp
    by_cases hpU : p ∈ Up Pole u
    · have h1 := (hwd p hpU).2.2.2
      have h2 := (hM4 p hp).trans (le_max_left M4 0)
      nlinarith [norm_nonneg (g p), le_max_right M4 0]
    · rw [(hg0 p hpU).1, norm_zero]; positivity
  set a1 := max M1 0; set a2 := max M2 0; set a3 := max M3 0; set a4 := max M4 0 + 1
  set a5 := max M5 0; set a6 := max M6 0; set a7 := max M7 0
  have DgB : ∀ p ∈ tsupport η, ∀ (s : ℂ → ℂ) (c : ℝ), 0 ≤ c → ‖s p‖ ≤ c → |Dg η s p| ≤ (a1 + a2) * c := by
    intro p hp s c hc0 hc
    rw [Dg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    have q1 := (hM1 p hp).trans (le_max_left M1 0)
    have q2 := (hM2 p hp).trans (le_max_left M2 0)
    rw [Real.norm_eq_abs] at q1 q2
    exact add_le_add (mul_le_mul q1 ((Complex.abs_im_le_norm _).trans hc) (abs_nonneg _) (le_max_right _ _))
      (mul_le_mul q2 ((Complex.abs_re_le_norm _).trans hc) (abs_nonneg _) (le_max_right _ _))
  set Mtot := a6 * ((a1 + a2) * a3) + a7 * (a3 * a3 + a3 * a3) + 2 * (a5 * ((a1 + a2) * a3) + a7 * (MT * (a4 * a3 + a4 * a3)))
    + (a5 * ((a1 + a2) * a4) + a7 * (MT * (a4 * a4 + a4 * a4))) with hMtot
  have hbound : ∀ δ > 0, ∀ p, ‖Fδ δ p‖ ≤ (tsupport η).indicator (fun _ => Mtot) p := by
    intro δ hδ p
    by_cases hp : p ∈ tsupport η
    · rw [indicator_of_mem hp, hF]
      simp only
      rw [P1 δ hδ, P1 δ hδ, P3]
      have n0 : (0:ℝ) ≤ a1 := le_max_right _ _
      have n0' : (0:ℝ) ≤ a2 := le_max_right _ _
      have n3 : (0:ℝ) ≤ a3 := le_max_right _ _
      have n4 : (0:ℝ) ≤ a4 := by positivity
      have n5 : (0:ℝ) ≤ a5 := le_max_right _ _
      have n6 : (0:ℝ) ≤ a6 := le_max_right _ _
      have n7 : (0:ℝ) ≤ a7 := le_max_right _ _
      have hS := (hM3 p hp).trans (le_max_left M3 0)
      have hgp := hgM p hp
      have hTb : |Tc δ (w p)| ≤ a5 := by
        refine (Tc_le _ _).trans ?_
        rw [hwabs p (hηP p hp)]
        exact (le_abs_self _).trans ((hM5 p hp).trans (le_max_left _ _))
      have hB6 : |(B p).im| ≤ a6 := (hM6 p hp).trans (le_max_left _ _)
      have hη7 : |η p| ≤ a7 := (hM7 p hp).trans (le_max_left _ _)
      have hT' := hMT δ hδ (w p)
      have r1 := (Complex.abs_im_le_norm (S p)).trans hS
      have r2 := (Complex.abs_re_le_norm (S p)).trans hS
      have r3 := (Complex.abs_im_le_norm (g p)).trans hgp
      have r4 := (Complex.abs_re_le_norm (g p)).trans hgp
      have d1 := DgB p hp S a3 n3 hS
      have d2 := DgB p hp g a4 n4 hgp
      have mm : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} h1 h2 => by
        rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      have aa : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x + y| ≤ X + Y := fun h1 h2 =>
        (abs_add_le _ _).trans (add_le_add h1 h2)
      have t1 : |(B p).im * Dg η S p + η p * ((S p).im ^ 2 + (S p).re ^ 2)| ≤ a6 * ((a1 + a2) * a3) + a7 * (a3 * a3 + a3 * a3) := by
        rw [sq, sq]; exact aa (mm hB6 d1) (mm hη7 (aa (mm r1 r1) (mm r2 r2)))
      have t2 := aa (mm hTb d1) (mm hη7 (mm hT' (aa (mm r3 r1) (mm r4 r2))))
      have t3 := aa (mm hTb d2) (mm hη7 (mm hT' (aa (mm r3 r3) (mm r4 r4))))
      rw [Real.norm_eq_abs, hMtot]
      refine aa ?_ t3
      rw [sub_eq_add_neg]
      refine aa t1 ?_
      rw [abs_neg, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left t2 (by norm_num)
    · rw [indicator_of_notMem hp, hF]
      simp only
      rw [P1 δ hδ, P1 δ hδ, P3, Dg, Dg, (off p hp).fderiv_eq, (off p hp).self_of_nhds]; simp
  have hlim : Tendsto (fun k : ℕ => ∫ p, Fδ (1 / ((k:ℝ) + 1)) p) atTop (𝓝 (∫ p, (((B p).im - 2 * w p) * Dg η S p + w p * Dg η g p
      + η p * ‖S p - g p‖ ^ 2))) := by
    refine tendsto_integral_of_dominated_convergence ((tsupport η).indicator (fun _ => Mtot))
      (fun k => (hFi _ (by positivity)).1.aestronglyMeasurable) ?_ (fun k => Eventually.of_forall (hbound _ (by positivity))) ?_
    · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
    · refine Eventually.of_forall fun p => ?_
      have hsq : ‖S p - g p‖ ^ 2 = (S p).im ^ 2 + (S p).re ^ 2 - 2 * ((g p).im * (S p).im + (g p).re * (S p).re)
          + ((g p).im * (g p).im + (g p).re * (g p).re) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      by_cases hwp : w p = 0
      ·
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        rw [hF]; simp only
        rw [P1 _ (by positivity), P1 _ (by positivity), P3, hwp, hsq]
        by_cases hpU : p ∈ Up Pole u
        · exfalso
          have := hwabs p hpU.1
          rw [hwp, abs_zero] at this; have := hpU.2; linarith
        · rw [(hg0 p hpU).1]; simp [Tc]
      · refine tendsto_const_nhds.congr' ?_
        have hpos : 0 < |w p| := abs_pos.2 hwp
        have h1 : ∀ᶠ k : ℕ in atTop, 1 / ((k:ℝ) + 1) < |w p| / 2 :=
          tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity))
        filter_upwards [h1] with k hk
        have hk0 : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
        rw [hF]; simp only
        rw [P1 _ hk0, P1 _ hk0, P3, Tc_eq hk0 (by linarith), Tc_deriv_eq hk0 (by linarith), hsq]; ring
  have h0 : (fun k : ℕ => ∫ p, Fδ (1 / ((k:ℝ) + 1)) p) = fun _ => 0 := by
    funext k; exact (hFi _ (by positivity)).2
  rw [h0] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

end PLZ1
