/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ImEqOfReal
public import Library.MilnorTools.HasHeightOfHt

@[expose] public section

/-!
# Height functions and real integrals between zeros

HAND PROOF. (1) `heightOn_of_pot`: a potential `u ≥ 0` in the sense of `Pot` is a height function: it is continuous, it is 0 at the zeros of `φ`, and locally `u = |Im G|` with `G'² = φ`. (2) `real_of_height`: the converse. Let `h` be a height function and let `(δ, g)` be a path between two zeros. Near each interior point of the path there is a holomorphic `w` with `h = |Im w|` and `w'² = φ`; choose its sign so that `w' = g` along the path. Two such `w` differ by a constant `c`. If `Im c ≠ 0`, the equality `|Im w + Im c| = |Im w|` makes `Im w` constant on an open set, so `w' = 0`, against `g ≠ 0`. So `Im c = 0`, and the
numbers `Im w(δ(τ))` are one function `S` on the open interval, with `|S| = h(δ(τ))` and the derivative `Im(g δ')` outside finitely many points. At both ends `h` is 0, so `S` extends there by 0 and is continuous. So the integral of `Im(g δ')` is `0 - 0 = 0`. (3) `hasHeight_of_mem`: by (1) and the potential of a point of `Π_{n,m}`, a point `x ≠ 0` of `Π_{n,m}` has a height function. (4) `real_of_hasHeight`: if `e² φ_x` has a height function, then `e ∫ g` is real between zeros, by (2) for `e g`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

theorem heightOn_of_pot {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ} (H : Pot φ Pole u) (hu : ∀ p, 0 ≤ u p) :
    DNPOS.HeightOn Poleᶜ φ u := by
  refine ⟨fun p hp => ?_, fun p _ => hu p, fun p hp h0 => (H.zero p hp h0).1, fun p hp h0 => ?_⟩
  · by_cases h0 : φ p = 0
    · exact (H.zero p hp h0).2.continuousWithinAt
    · obtain ⟨r, hr, G, γ, h⟩ := H.loc p hp h0
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun q => |(G q).im|) p :=
        (Complex.continuous_im.continuousAt.comp (h p (mem_ball_self hr)).2.2.1.continuousAt).abs
      refine h1.congr ?_
      filter_upwards [ball_mem_nhds p hr] with q hq
      exact (h q hq).2.2.2.2.2.symm
  · obtain ⟨r, hr, G, γ, h⟩ := H.loc p hp h0
    refine ⟨G, ?_, ?_⟩
    · have hd : DifferentiableOn ℂ G (ball p r) := fun q hq => (h q hq).2.2.1.differentiableAt.differentiableWithinAt
      exact hd.analyticAt (ball_mem_nhds p hr)
    · filter_upwards [ball_mem_nhds p hr] with q hq
      exact ⟨(h q hq).2.2.2.2.2, by rw [(h q hq).2.2.1.deriv]; exact (h q hq).2.2.2.1⟩

/-- the converse: a height function makes the integrals between zeros real -/
theorem real_of_height {φ : ℂ → ℂ} {Pole : Set ℂ} {h : ℂ → ℝ} (hP : IsClosed Pole) (hφc : ∀ p, p ∉ Pole → ContinuousAt φ p)
    (H : DNPOS.HeightOn Poleᶜ φ h)
    {δ g : ℝ → ℂ} {s t : ℝ} (P : IsPath φ Pole δ g s t) (h1 : φ (δ s) = 0) (h2 : φ (δ t) = 0) :
    (val δ g s t).im = 0 := by
  classical
  have key : ∀ τ ∈ Ioo s t, ∃ w : ℂ → ℂ, AnalyticAt ℂ w (δ τ) ∧ (∀ᶠ q in 𝓝 (δ τ), h q = |(w q).im| ∧ deriv w q ^ 2 = φ q) ∧
      deriv w (δ τ) = g τ := by
    intro τ hτ
    obtain ⟨w, hw, hq⟩ := H.loc (δ τ) (P.pole τ (Ioo_subset_Icc_self hτ)) (P.free τ hτ)
    have h3 : deriv w (δ τ) ^ 2 = g τ ^ 2 := by
      rw [hq.self_of_nhds.2, P.root τ (Ioo_subset_Icc_self hτ)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact ⟨w, hw, hq, h4⟩
    · refine ⟨-w, hw.neg, ?_, ?_⟩
      · filter_upwards [hq] with q h5
        refine ⟨by simpa using h5.1, ?_⟩
        rw [deriv.neg, neg_sq]; exact h5.2
      · rw [deriv.neg, h4, neg_neg]
  choose! w hw hq hd using key
  have uniq : ∀ (z : ℂ) (w₁ w₂ : ℂ → ℂ), AnalyticAt ℂ w₁ z → AnalyticAt ℂ w₂ z →
      (∀ᶠ q in 𝓝 z, h q = |(w₁ q).im| ∧ deriv w₁ q ^ 2 = φ q) → (∀ᶠ q in 𝓝 z, h q = |(w₂ q).im| ∧ deriv w₂ q ^ 2 = φ q) →
      deriv w₁ z = deriv w₂ z → deriv w₂ z ≠ 0 → (w₁ z).im = (w₂ z).im := by
    intro z w₁ w₂ a1 a2 b1 b2 hdd hne
    obtain ⟨c, e, he, hc⟩ := DNPOS.sign_const a1 a2 (by filter_upwards [b1, b2] with q x1 x2; rw [x1.2, x2.2]) hne
    have hd1 : deriv w₁ z = e * deriv w₂ z := by
      have hh : w₁ =ᶠ[𝓝 z] fun q => e * w₂ q + c := hc
      rw [hh.deriv_eq]
      exact ((a2.differentiableAt.hasDerivAt.const_mul e).add_const c).deriv
    have he1 : e = 1 := by
      rw [hdd] at hd1
      exact (mul_right_cancel₀ hne (by rw [one_mul]; exact hd1)).symm
    subst he1
    have hz := hc.self_of_nhds
    simp only [one_mul] at hz hc
    suffices hc0 : c.im = 0 by rw [hz]; simp [hc0]
    by_contra hci
    have hloc : ∀ᶠ q in 𝓝 z, (w₂ q).im = -c.im / 2 := by
      filter_upwards [hc, b1, b2] with q x0 x1 x2
      have h3 : |(w₂ q).im + c.im| = |(w₂ q).im| := by rw [← x2.1, x1.1, x0]; simp
      rcases abs_eq_abs.1 h3 with h4 | h4
      · exact absurd (by linarith) hci
      · linarith
    have hopen := a2.eventually_constant_or_nhds_le_map_nhds
    rcases hopen with h5 | h5
    · apply hne
      have : w₂ =ᶠ[𝓝 z] fun _ => w₂ z := h5
      rw [this.deriv_eq]; simp
    · have h6 : ∀ᶠ v in 𝓝 (w₂ z), v.im = -c.im / 2 := h5 (Filter.mem_map.2 hloc)
      obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff.1 h6
      have h8 := h7 (y := w₂ z) (by simpa using hε)
      have h9 := h7 (y := w₂ z + (ε/2 : ℝ) * I) (by
        rw [dist_eq_norm]; simp [abs_of_pos hε]; linarith)
      simp at h8 h9
      linarith
  have gne : ∀ τ ∈ Ioo s t, g τ ≠ 0 := fun τ hτ h0 => P.free τ hτ (by
    rw [← P.root τ (Ioo_subset_Icc_self hτ), h0]; ring)
  let S : ℝ → ℝ := fun τ => if τ ∈ Ioo s t then (w τ (δ τ)).im else 0
  have hSabs : ∀ τ ∈ Icc s t, |S τ| = h (δ τ) := by
    intro τ hτ
    by_cases h3 : τ ∈ Ioo s t
    · simp only [S, if_pos h3]; exact (hq τ h3).self_of_nhds.1.symm
    · simp only [S, if_neg h3, abs_zero]
      have h4 : φ (δ τ) = 0 := by
        rcases eq_or_lt_of_le hτ.1 with h5 | h5
        · rw [← h5]; exact h1
        · rcases eq_or_lt_of_le hτ.2 with h6 | h6
          · rw [h6]; exact h2
          · exact absurd ⟨h5, h6⟩ h3
      exact (H.zero _ (P.pole τ hτ) h4).symm
  have hloc : ∀ τ ∈ Ioo s t, ∀ᶠ σ in 𝓝 τ, S σ = (w τ (δ σ)).im ∧ deriv (w τ) (δ σ) = g σ ∧ AnalyticAt ℂ (w τ) (δ σ) := by
    intro τ hτ
    have hδ : ContinuousAt δ τ := P.cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
    have hg : ContinuousAt g τ := P.gcont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
    have e1 := hδ.eventually ((hw τ hτ).eventually_analyticAt)
    have e2 := hδ.eventually ((hq τ hτ).eventually_nhds)
    have e3 : ∀ᶠ σ in 𝓝 τ, deriv (w τ) (δ σ) + g σ ≠ 0 := by
      have h5 : ContinuousAt (fun σ => deriv (w τ) (δ σ) + g σ) τ :=
        ((hw τ hτ).deriv.continuousAt.comp hδ).add hg
      refine h5.eventually_ne ?_
      simp only [hd τ hτ]
      intro h6; exact gne τ hτ (by linear_combination h6 / 2)
    filter_upwards [e1, e2, e3, Ioo_mem_nhds hτ.1 hτ.2] with σ a1 a2 a3 a4
    have h6 : deriv (w τ) (δ σ) = g σ := by
      have h7 : deriv (w τ) (δ σ) ^ 2 = g σ ^ 2 := by
        rw [a2.self_of_nhds.2, P.root σ (Ioo_subset_Icc_self a4)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h7 with h8 | h8
      · exact h8
      · exact absurd (by rw [h8]; ring) a3
    refine ⟨?_, h6, a1⟩
    simp only [S, if_pos a4]
    exact uniq _ _ _ (hw σ a4) a1 (hq σ a4) a2 (by rw [hd σ a4, h6]) (by rw [h6]; exact gne σ a4)
  have hScont : ContinuousOn S (Icc s t) := by
    intro τ hτ
    by_cases h3 : τ ∈ Ioo s t
    · refine ContinuousAt.continuousWithinAt ?_
      have h4 : ContinuousAt (fun σ => (w τ (δ σ)).im) τ :=
        Complex.continuous_im.continuousAt.comp ((hw τ h3).continuousAt.comp (P.cont.continuousAt (Icc_mem_nhds h3.1 h3.2)))
      refine h4.congr ?_
      filter_upwards [hloc τ h3] with σ hσ using hσ.1.symm
    · have h0 : S τ = 0 := if_neg h3
      have h4 : ContinuousWithinAt (fun σ => |S σ|) (Icc s t) τ := by
        have h5 : ContinuousWithinAt (fun σ => h (δ σ)) (Icc s t) τ :=
          (H.cont _ (P.pole τ hτ)).comp (P.cont τ hτ) (fun σ hσ => P.pole σ hσ)
        exact h5.congr (fun σ hσ => hSabs σ hσ) (hSabs τ hτ)
      unfold ContinuousWithinAt at h4 ⊢
      simp only [h0, abs_zero] at h4 ⊢
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 h4
  obtain ⟨F, C, hF⟩ := P.pw
  have hS := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le S (fun τ => (g τ * deriv δ τ).im) P.le
    F.countable_toSet hScont (fun τ hτ => by
      have h3 := hloc τ hτ.1
      have h4 := (hF τ hτ.1 (by simpa using hτ.2)).1.differentiableAt one_ne_zero |>.hasDerivAt
      have h5 : HasDerivAt (fun σ => w τ (δ σ)) (g τ * deriv δ τ) τ := by
        have := (hw τ hτ.1).differentiableAt.hasDerivAt.comp τ h4
        rw [hd τ hτ.1] at this; exact this
      have h6 : HasDerivAt (fun σ => (w τ (δ σ)).im) (g τ * deriv δ τ).im τ :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ h5)
      exact h6.congr_of_eventuallyEq (by filter_upwards [h3] with σ hσ using hσ.1))
    (by exact ⟨P.integrable.1.im, P.integrable.2.im⟩)
  have h7 : (val δ g s t).im = ∫ τ in s..t, (g τ * deriv δ τ).im := by
    unfold val
    exact (Complex.imCLM.intervalIntegral_comp_comm P.integrable).symm
  rw [h7, hS]; simp [S]

theorem pole_compl {n : ℕ} (x : Fin n → ℂ) : (pole x)ᶜ = DNPOS.dom x := by
  ext p
  simp only [pole, DNPOS.dom, mem_compl_iff, mem_setOf_eq, not_and_or, ← zc_pos_iff, ne_eq]

theorem upot_nonneg {φ : ℂ → ℂ} {Pole : Set ℂ} (p : ℂ) : 0 ≤ upot φ Pole p := by
  unfold upot; split_ifs <;> positivity

/-- a nonzero point of `Π_{n,m}` has a height function and real residues -/
theorem hasHeight_of_mem {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) :
    DNPOS.HasHeight m 1 x := by
  refine DNPOS.hasHeight_of_ht hn hm one_ne_zero ⟨phi m x, upot (phi m x) (pole x), ?_, ?_, ?_⟩
  · intro p hp
    rw [← pole_compl] at hp
    exact (phi_differentiableAt m x hp).continuousAt.continuousWithinAt
  · intro p hp
    rw [phi_eq m x hp, zpow_neg]
    have : p ^ (2 * (m:ℤ)) = p ^ (2 * m) := by norm_cast
    rw [this]
    have h2 : p ^ (2 * m) ≠ 0 := pow_ne_zero _ hp
    field_simp
  · rw [← pole_compl]
    exact heightOn_of_pot (pot_phi (by omega) hx hx0) upot_nonneg

/-- the converse, with a constant `e`: `e · ∫ g_x dp` is real between zeros -/
theorem real_of_hasHeight {n m : ℕ} {e : ℂ} (he : e ≠ 0) {x : Fin n → ℂ} (H : DNPOS.HasHeight m e x)
    {δ g : ℝ → ℂ} {s t : ℝ} (P : IsPath (phi m x) (pole x) δ g s t) (h1 : phi m x (δ s) = 0) (h2 : phi m x (δ t) = 0) :
    (e * val δ g s t).im = 0 := by
  obtain ⟨F, h, hFc, hF, Hh⟩ := H.ht
  have hF' : ∀ p, p ∈ DNPOS.dom x → F p = e ^ 2 * phi m x p := by
    have h3 : ∀ p, p ≠ 0 → F p = e ^ 2 * phi m x p := by
      intro p hp
      have h2 : p ^ (2 * m) ≠ 0 := pow_ne_zero _ hp
      refine mul_right_cancel₀ h2 ?_
      rw [hF p hp, phi_eq m x hp, zpow_neg]
      have : p ^ (2 * (m:ℤ)) = p ^ (2 * m) := by norm_cast
      rw [this]; field_simp
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      have hz : (0:ℂ) ∉ pole x := by rw [← mem_compl_iff, pole_compl]; exact hp
      have hU : DNPOS.dom x ∈ 𝓝 (0:ℂ) := by
        rw [← pole_compl]; exact (pole_isClosed x).isOpen_compl.mem_nhds hz
      have c1 : ContinuousAt F 0 := (hFc 0 hp).continuousAt hU
      have c2 : ContinuousAt (fun p => e ^ 2 * phi m x p) 0 := (phi_differentiableAt m x hz).continuousAt.const_mul _
      have h4 : F =ᶠ[𝓝[≠] 0] fun p => e ^ 2 * phi m x p := by
        filter_upwards [self_mem_nhdsWithin] with p hp using h3 p hp
      exact tendsto_nhds_unique (c1.tendsto.mono_left nhdsWithin_le_nhds)
        ((c2.tendsto.mono_left nhdsWithin_le_nhds).congr' h4.symm)
    · exact h3 p hp0
  have P' : IsPath F (pole x) δ (fun τ => e * g τ) s t := by
    have hd : ∀ τ ∈ Icc s t, δ τ ∈ DNPOS.dom x := fun τ hτ => by rw [← pole_compl]; exact P.pole τ hτ
    refine ⟨P.le, P.cont, P.pw, continuousOn_const.mul P.gcont, fun τ hτ => ?_, P.pole, fun τ hτ => ?_⟩
    · rw [hF' _ (hd τ hτ), ← P.root τ hτ]; ring
    · rw [hF' _ (hd τ (Ioo_subset_Icc_self hτ))]
      exact mul_ne_zero (pow_ne_zero _ he) (P.free τ hτ)
  rw [← pole_compl] at Hh hF' hFc
  have := real_of_height (pole_isClosed x) (fun p hp => (hFc p hp).continuousAt ((pole_isClosed x).isOpen_compl.mem_nhds hp)) Hh P'
    (by rw [hF' _ (P.pole s ⟨le_rfl, P.le⟩), h1, mul_zero]) (by rw [hF' _ (P.pole t ⟨P.le, le_rfl⟩), h2, mul_zero])
  rw [← this]
  congr 1
  unfold val
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext τ; ring

end PLZ1
