/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HeightSegment

@[expose] public section

/-!
# The points with real periods form a closed set

HAND PROOF. For `x ∈ ℂⁿ`, `x ≠ 0`, all periods of `e √φ_x dp` are real if there is a height: a continuous function `h ≥ 0` of `p` that is `0` at the zeros of `f_x = e² φ_x` and that is locally `|Im w|` for a primitive `w` with `(w')² = f_x`; and the two residue forms must be real. Let `x ≠ 0` be a limit of points `y` with this property, along
an ultrafilter, and let `h_y` be their heights.
(1) `local_family`. Near a point `p₀ ≠ 0` with `f_x(p₀) ≠ 0` there are primitives `W_y` of a square root of `f_y`, for all `y` near `x`, that depend continuously on `y`: take the principal square root of `f_y(p) / f_x(p₀)`, which is near `1`, and integrate on a disc.
(2) The heights `h_y(p)` are bounded for each `p ≠ 0`, because `h_y(p) ≤ M |p ∓ y_k|` near `p` with a uniform `M` (`est`, `exists_dir`). So the limit `H(p)` along the ultrafilter exists, and `H ≥ 0`.
(3) At `p₀ ≠ 0` with `f_x(p₀) ≠ 0`, `h_y = |Im W_y + c_y|` on a disc with a real constant `c_y` (`height_const`). The `c_y` are bounded, so they have a limit `c`, and `H = |Im W_x + c|`.
(4) At `p₀ ≠ 0` with `f_x(p₀) = 0`, `p₀ = ± x_k` for some `k`, and the bound in (2) gives `H(p) ≤ M |p - p₀|`. So `H(p₀) = 0` and `H` is continuous there.
(5) The residue forms are continuous, so they are real at `x`.
(6) The point `p = 0` is needed only if some `x_(k₀) = 0`. Then `f_x` extends to a polynomial `Q`. If `Q(0) = 0`, a second coordinate is `0`, and a uniform bound (`est0`) gives `H(p) ≤ M |p|`, so `H` extends by `0`. If `Q(0) ≠ 0`, let `S` be a primitive of a square root of `Q` on a disc. The disc without `0` is connected (it is the image
of a half plane by the exponential function, `punctured_preconnected`), so `H = |Im S + c|` on it with one constant `c`, and this formula extends `H` to `0`.
If `e = 0`, the height `0` has the required properties.

FIDELITY. This is a support file. It states no printed result. The set in `hasHeight_closed` contains the point `0`.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

/-- A family of local primitives of a square root of `ff m e y`, for `y` near `x`. -/
theorem local_family (m : ℕ) (e : ℂ) {x : Fin n → ℂ} {p₀ : ℂ} (hp₀ : p₀ ≠ 0) (h0 : ff m e x p₀ ≠ 0) :
    ∃ ρ > 0, ∃ W : (Fin n → ℂ) → ℂ → ℂ, (∀ y ∈ ball x ρ, DifferentiableOn ℂ (W y) (ball p₀ ρ) ∧
        ∀ p ∈ ball p₀ ρ, p ≠ 0 ∧ deriv (W y) p ^ 2 = ff m e y p ∧ ff m e y p ≠ 0) ∧
      ∀ p ∈ ball p₀ ρ, Tendsto (fun y => W y p) (𝓝 x) (𝓝 (W x p)) := by
  obtain ⟨r, hr⟩ := (IsAlgClosed.exists_eq_mul_self (ff m e x p₀))
  let a : (Fin n → ℂ) × ℂ → ℂ := fun z => ff m e z.1 z.2 / ff m e x p₀
  have ha : ContinuousAt a (x, p₀) := (ff_cont m e hp₀).div_const _
  have ha0 : a (x, p₀) = 1 := div_self h0
  have h1 : ∀ᶠ z in 𝓝 (x, p₀), ‖a z - 1‖ < 1 ∧ z.2 ≠ 0 := by
    refine ((ha.sub continuousAt_const).norm.eventually (gt_mem_nhds ?_)).and (continuous_snd.continuousAt.eventually_ne hp₀)
    show ‖a (x, p₀) - 1‖ < 1
    rw [ha0, sub_self, norm_zero]; exact one_pos
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, ‖a (y, p) - 1‖ < 1 ∧ p ≠ 0 := fun y hy p hp => h2 (y, p) (by rw [← ball_prod_same]; exact ⟨hy, hp⟩)
  let G : (Fin n → ℂ) × ℂ → ℂ := fun z => r * a z ^ (1 / 2 : ℂ)
  have hsl : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, a (y, p) ∈ Complex.slitPlane := fun y hy p hp => by
    refine Complex.ball_one_subset_slitPlane ?_
    rw [mem_ball, dist_eq_norm]; exact (h3 y hy p hp).1
  have hGc : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, ContinuousAt G (y, p) := fun y hy p hp =>
    continuousAt_const.mul (((ff_cont m e (h3 y hy p hp).2).div_const _).cpow continuousAt_const (hsl y hy p hp))
  have hG2 : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, G (y, p) ^ 2 = ff m e y p ∧ ff m e y p ≠ 0 := by
    intro y hy p hp
    constructor
    · simp only [G]
      rw [mul_pow, ← Complex.cpow_mul_nat]
      norm_num
      simp only [a]
      rw [sq, ← hr]; field_simp
    · intro h4
      have h5 := (h3 y hy p hp).1
      simp only [a, h4, zero_div, zero_sub, norm_neg, norm_one, lt_irrefl] at h5
  have hGd : ∀ y ∈ ball x ρ, DifferentiableOn ℂ (fun p => G (y, p)) (ball p₀ ρ) := by
    intro y hy p hp
    have h4 : DifferentiableAt ℂ (fun p => a (y, p)) p := by
      have h5 : DifferentiableAt ℂ (fun p : ℂ => e ^ 2 * (∏ k, (p ^ 2 - y k ^ 2) ^ m)) p := by fun_prop
      have h6 : DifferentiableAt ℂ (fun p : ℂ => p ^ (2 * m)) p := by fun_prop
      exact (h5.div h6 (pow_ne_zero _ (h3 y hy p hp).2)).div_const _
    exact ((h4.cpow (differentiableAt_const _) (hsl y hy p hp)).const_mul r).differentiableWithinAt
  have hW : ∀ y, ∃ W : ℂ → ℂ, y ∈ ball x ρ → W p₀ = 0 ∧ ∀ p ∈ ball p₀ ρ, HasDerivAt W (G (y, p)) p := by
    intro y
    by_cases hy : y ∈ ball x ρ
    · obtain ⟨W, h4, h5⟩ := (hGd y hy).isExactOn_ball.with_val_at p₀ 0
      exact ⟨W, fun _ => ⟨h4, h5⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose W hW using hW
  have hxx : x ∈ ball x ρ := mem_ball_self hρ
  refine ⟨ρ / 2, by positivity, W, fun y hy => ⟨fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · have hy' : y ∈ ball x ρ := ball_subset_ball (by linarith) hy
    exact ((hW y hy').2 p (ball_subset_ball (by linarith) hp)).differentiableAt.differentiableWithinAt
  · have hy' : y ∈ ball x ρ := ball_subset_ball (by linarith) hy
    have hp' : p ∈ ball p₀ ρ := ball_subset_ball (by linarith) hp
    exact ⟨(h3 y hy' p hp').2, by rw [((hW y hy').2 p hp').deriv]; exact (hG2 y hy' p hp').1, (hG2 y hy' p hp').2⟩
  · have hK : closedBall p₀ (ρ / 2) ⊆ ball p₀ ρ := closedBall_subset_ball (by linarith)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h4 : ∀ᶠ y in 𝓝 x, ∀ q ∈ closedBall p₀ (ρ / 2), ‖G (y, q) - G (x, q)‖ < ε / ρ := by
      refine (isCompact_closedBall p₀ (ρ / 2)).eventually_forall_of_forall_eventually (P := fun y q => ‖G (y, q) - G (x, q)‖ < ε / ρ) fun q hq => ?_
      have h5 : ContinuousAt (fun z : (Fin n → ℂ) × ℂ => G (z.1, z.2) - G (x, z.2)) (x, q) := by
        refine (hGc x hxx q (hK hq)).sub ?_
        exact ContinuousAt.comp (f := fun z : (Fin n → ℂ) × ℂ => (x, z.2)) (g := G) (hGc x hxx q (hK hq)) (by fun_prop)
      refine h5.norm.eventually (gt_mem_nhds ?_)
      simp only [sub_self, norm_zero]; positivity
    filter_upwards [h4, ball_mem_nhds x hρ] with y h5 hy
    have h6 := (convex_closedBall p₀ (ρ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun q => W y q - W x q) (f' := fun q => G (y, q) - G (x, q))
      (C := ε / ρ) (fun q hq => (((hW y hy).2 q (hK hq)).sub ((hW x hxx).2 q (hK hq))).hasDerivWithinAt) (fun q hq => (h5 q hq).le)
      (mem_closedBall_self (by positivity)) (ball_subset_closedBall hp)
    simp only [(hW y hy).1, (hW x hxx).1, sub_self, sub_zero] at h6
    rw [dist_eq_norm]
    have h7 : ‖p - p₀‖ < ρ / 2 := by rw [← dist_eq_norm]; exact hp
    calc _ ≤ ε / ρ * ‖p - p₀‖ := h6
      _ ≤ ε / ρ * (ρ / 2) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith

theorem exists_dir {x : Fin n → ℂ} (hx : x ≠ 0) (p : ℂ) : ∃ k, x k ≠ 0 ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ 0 ≤ (p * (starRingEnd ℂ) (s * x k)).re := by
  obtain ⟨k, hk⟩ : ∃ l, x l ≠ 0 := by by_contra hcon; push Not at hcon; exact hx (funext hcon)
  refine ⟨k, hk, ?_⟩
  rcases le_total 0 (p * (starRingEnd ℂ) (x k)).re with h1 | h1
  · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h1⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [neg_one_mul, map_neg, mul_neg, Complex.neg_re]; linarith

theorem punctured_preconnected (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h1 : ball (0 : ℂ) r \ {0} = Complex.exp '' {z | Real.exp z.re < r} := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Complex.log p, ?_, Complex.exp_log h2⟩
      show Real.exp (Complex.log p).re < r
      rw [← Complex.norm_exp, Complex.exp_log h2]; simpa using h1
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by rw [mem_ball_zero_iff, Complex.norm_exp]; exact hz, Complex.exp_ne_zero z⟩
  rw [h1]
  refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
  rcases le_or_gt r 0 with hr | hr
  · have : {z : ℂ | Real.exp z.re < r} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact hr.trans (Real.exp_pos _).le
    rw [this]; exact isPreconnected_empty
  · have : {z : ℂ | Real.exp z.re < r} = {z : ℂ | z.re < Real.log r} := by ext z; exact (Real.lt_log_iff_exp_lt hr).symm
    rw [this]; exact (convex_halfSpace_re_lt _).isPreconnected

set_option maxHeartbeats 1600000 in
/-- **The points with real periods form a closed set.** -/
theorem hasHeight_closed (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} : IsClosed {x : Fin n → ℂ | x = 0 ∨ HasHeight m e x} := by
  classical
  rw [isClosed_iff_ultrafilter]
  intro x 𝒰 hle hS
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  right
  have hH : ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), HasHeight m e y := by
    have h1 : ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), y ≠ 0 := hle (isOpen_compl_singleton.mem_nhds hx0)
    filter_upwards [hS, h1] with y h2 h3 using h2.resolve_left h3
  let hh : (Fin n → ℂ) → ℂ → ℝ := fun y => if H : HasHeight m e y then H.ht.choose_spec.choose else fun _ => 0
  have hD : ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), Dat m e y (hh y) := by
    filter_upwards [hH] with y H
    have : hh y = H.ht.choose_spec.choose := by simp only [hh, H, dite_true]
    rw [this]; exact ⟨_, H.ht.choose_spec.choose_spec⟩
  have hNn : ∀ p, p ≠ 0 → ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), 0 ≤ hh y p := fun p hp => by
    filter_upwards [hD] with y ⟨F, _, _, H⟩ using H.nonneg p (Or.inl hp)
  have hcoord : ∀ k, Tendsto (fun y : Fin n → ℂ => y k) 𝒰 (𝓝 (x k)) := fun k => ((continuous_apply k).tendsto x).mono_left hle
  have hest : ∀ p₁, p₁ ≠ 0 → ∀ k, x k ≠ 0 → ∀ s : ℂ, (s = 1 ∨ s = -1) → 0 ≤ (p₁ * (starRingEnd ℂ) (s * x k)).re →
      ∃ M ≥ 0, ∃ ρ > 0, ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), ∀ p ∈ ball p₁ ρ, hh y p ≤ M * ‖p - s * y k‖ := by
    intro p₁ hp₁ k hk s hs hre
    obtain ⟨M, hM, ρ, hρ, h1⟩ := est hm e hp₁ hk hs hre
    refine ⟨M, hM, ρ, hρ, ?_⟩
    filter_upwards [hD, hle (ball_mem_nhds x hρ)] with y h2 h3 using h1 y h3 _ h2
  let HL : ℂ → ℝ := fun p => limUnder (𝒰 : Filter (Fin n → ℂ)) fun y => hh y p
  have hlim : ∀ p, p ≠ 0 → Tendsto (fun y => hh y p) 𝒰 (𝓝 (HL p)) := by
    intro p hp
    obtain ⟨k, hk, s, hs, hre⟩ := exists_dir hx0 p
    obtain ⟨M, hM, ρ, hρ, h1⟩ := hest p hp k hk s hs hre
    have h2 : ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), hh y p ∈ Icc 0 (M * (‖p - s * x k‖ + 1)) := by
      have h3 : Tendsto (fun y : Fin n → ℂ => ‖p - s * y k‖) 𝒰 (𝓝 ‖p - s * x k‖) := (tendsto_const_nhds.sub ((hcoord k).const_mul s)).norm
      filter_upwards [h1, hNn p hp, h3.eventually (gt_mem_nhds (lt_add_one _))] with y h4 h5 h6
      exact ⟨h5, (h4 p (mem_ball_self hρ)).trans (mul_le_mul_of_nonneg_left h6.le hM)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun y => hh y p) (le_principal_iff.2 h2)
    have h7 : Tendsto (fun y => hh y p) 𝒰 (𝓝 a) := ha
    simp only [HL]
    rw [h7.limUnder_eq]; exact h7
  have hLn : ∀ p, p ≠ 0 → 0 ≤ HL p := fun p hp => ge_of_tendsto (hlim p hp) (hNn p hp)
  have factB : ∀ p₀, p₀ ≠ 0 → ff m e x p₀ ≠ 0 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w p₀ ∧ ∀ᶠ q in 𝓝 p₀, HL q = |(w q).im| ∧ deriv w q ^ 2 = ff m e x q := by
    intro p₀ hp₀ hf0
    obtain ⟨ρ, hρ, W, hW1, hW2⟩ := local_family m e hp₀ hf0
    have hp₀m : p₀ ∈ ball p₀ ρ := mem_ball_self hρ
    have h1 : ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), ∃ c : ℝ, ∀ p ∈ ball p₀ ρ, hh y p = |(W y p).im + c| := by
      filter_upwards [hD, hle (ball_mem_nhds x hρ)] with y ⟨F, _, hF, H⟩ hy
      obtain ⟨h2, h3⟩ := hW1 y hy
      refine height_const (f := F) isOpen_ball (convex_ball p₀ ρ).isPreconnected ⟨p₀, hp₀m⟩ (fun p hp => ?_) h2 (fun p hp => ?_) (fun p hp => ?_)
      · exact H.loc p (Or.inl (h3 p hp).1) (by rw [ff_eq hF (h3 p hp).1]; exact (h3 p hp).2.2)
      · rw [ff_eq hF (h3 p hp).1]; exact (h3 p hp).2.1
      · rw [ff_eq hF (h3 p hp).1]; exact (h3 p hp).2.2
    let c : (Fin n → ℂ) → ℝ := fun y => if H : ∃ c : ℝ, ∀ p ∈ ball p₀ ρ, hh y p = |(W y p).im + c| then H.choose else 0
    have hc : ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), ∀ p ∈ ball p₀ ρ, hh y p = |(W y p).im + c y| := by
      filter_upwards [h1] with y H
      have : c y = H.choose := by simp only [c, H, dite_true]
      rw [this]; exact H.choose_spec
    have hWt : ∀ p ∈ ball p₀ ρ, Tendsto (fun y => W y p) 𝒰 (𝓝 (W x p)) := fun p hp => (hW2 p hp).mono_left hle
    have hcb : ∀ᶠ y in (𝒰 : Filter (Fin n → ℂ)), c y ∈ closedBall (0 : ℝ) (HL p₀ + 1 + (‖W x p₀‖ + 1)) := by
      filter_upwards [hc, (hlim p₀ hp₀).eventually (gt_mem_nhds (lt_add_one _)), (hWt p₀ hp₀m).norm.eventually (gt_mem_nhds (lt_add_one _))] with y h2 h3 h4
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have h5 := h2 p₀ hp₀m
      have h6 : |c y| ≤ |(W y p₀).im + c y| + |(W y p₀).im| := by
        have := abs_sub ((W y p₀).im + c y) (W y p₀).im
        rwa [add_sub_cancel_left] at this
      have h7 := Complex.abs_im_le_norm (W y p₀)
      linarith
    obtain ⟨c₀, _, hc₀⟩ := (isCompact_closedBall (0 : ℝ) _).ultrafilter_le_nhds (𝒰.map c) (le_principal_iff.2 hcb)
    have hc₀' : Tendsto c 𝒰 (𝓝 c₀) := hc₀
    have hHL : ∀ p ∈ ball p₀ ρ, HL p = |(W x p).im + c₀| := by
      intro p hp
      have h2 : Tendsto (fun y => |(W y p).im + c y|) 𝒰 (𝓝 |(W x p).im + c₀|) :=
        (((Complex.continuous_im.tendsto _).comp (hWt p hp)).add hc₀').abs
      have hp0 : p ≠ 0 := ((hW1 x (mem_ball_self hρ)).2 p hp).1
      exact tendsto_nhds_unique (hlim p hp0) (h2.congr' (hc.mono fun y h3 => (h3 p hp).symm))
    obtain ⟨h2, h3⟩ := hW1 x (mem_ball_self hρ)
    refine ⟨fun q => W x q + c₀ * Complex.I, (h2.analyticAt (ball_mem_nhds p₀ hρ)).add analyticAt_const, ?_⟩
    filter_upwards [ball_mem_nhds p₀ hρ] with q hq
    refine ⟨by rw [hHL q hq]; simp, ?_⟩
    rw [deriv_add_const]; exact (h3 q hq).2.1
  have factC : ∀ p₀, p₀ ≠ 0 → ff m e x p₀ = 0 → e ≠ 0 → HL p₀ = 0 ∧ ContinuousAt HL p₀ := by
    intro p₀ hp₀ hf0 he
    unfold ff at hf0
    have h1 := (div_eq_zero_iff.1 hf0).resolve_right (pow_ne_zero _ hp₀)
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 he))
    have h2 : p₀ ^ 2 = x k ^ 2 := sub_eq_zero.1 (pow_eq_zero_iff (by omega) |>.1 hk)
    obtain ⟨s, hs, hsk⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ s * x k = p₀ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact ⟨1, Or.inl rfl, by rw [h3, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h3, neg_one_mul]⟩
    have hk0 : x k ≠ 0 := fun h0 => hp₀ (by rw [← hsk, h0, mul_zero])
    obtain ⟨M, hM, ρ, hρ, h3⟩ := hest p₀ hp₀ k hk0 s hs (by rw [hsk, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _)
    have h4 : ∀ᶠ p in 𝓝 p₀, HL p ≤ M * ‖p - p₀‖ ∧ 0 ≤ HL p := by
      filter_upwards [ball_mem_nhds p₀ hρ, isOpen_compl_singleton.mem_nhds hp₀] with p hp hp0
      refine ⟨?_, hLn p hp0⟩
      have h5 : Tendsto (fun y : Fin n → ℂ => M * ‖p - s * y k‖) 𝒰 (𝓝 (M * ‖p - s * x k‖)) :=
        ((tendsto_const_nhds.sub ((hcoord k).const_mul s)).norm).const_mul M
      rw [hsk] at h5
      exact le_of_tendsto_of_tendsto (hlim p hp0) h5 (h3.mono fun y h6 => h6 p hp)
    have h5 : HL p₀ = 0 := by
      have := h4.self_of_nhds
      rw [sub_self, norm_zero, mul_zero] at this
      exact le_antisymm this.1 this.2
    refine ⟨h5, ?_⟩
    unfold ContinuousAt
    rw [h5]
    refine squeeze_zero' (h4.mono fun p hp => hp.2) (h4.mono fun p hp => hp.1) ?_
    have : Continuous fun p : ℂ => M * ‖p - p₀‖ := by fun_prop
    simpa using this.tendsto p₀
  have hr1 : (rho1 m e x).im = 0 := by
    have h1 : Tendsto (fun y => (rho1 (n := n) m e y).im) 𝒰 (𝓝 (rho1 m e x).im) :=
      ((Complex.continuous_im.comp (isF_rho hn hm e).1.continuous).tendsto x).mono_left hle
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hH.mono fun y H => H.r1.symm))
  have hr2 : (rho2 m e x).im = 0 := by
    have h1 : Tendsto (fun y => (rho2 (n := n) m e y).im) 𝒰 (𝓝 (rho2 m e x).im) :=
      ((Complex.continuous_im.comp (isF_rho hn hm e).2.continuous).tendsto x).mono_left hle
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hH.mono fun y H => H.r2.symm))
  refine ⟨hr1, hr2, ?_⟩
  by_cases he : e = 0
  · subst he
    refine ⟨fun _ => 0, fun _ => 0, continuousOn_const, fun p _ => by simp, continuousOn_const, fun _ _ => le_refl _, fun _ _ _ => rfl, fun _ _ h => (h rfl).elim⟩
  have hffmul : ∀ p, p ≠ 0 → ff m e x p * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m := fun p hp => by
    unfold ff; exact div_mul_cancel₀ _ (pow_ne_zero _ hp)
  have hffc : ∀ p, p ≠ 0 → ContinuousAt (ff m e x) p := fun p hp =>
    ContinuousAt.comp (f := fun p : ℂ => (x, p)) (g := fun z : (Fin n → ℂ) × ℂ => ff m e z.1 z.2) (ff_cont m e hp) (by fun_prop)
  have hLc : ∀ p, p ≠ 0 → ContinuousAt HL p := by
    intro p hp
    by_cases h1 : ff m e x p = 0
    · exact (factC p hp h1 he).2
    · obtain ⟨w, hw, hq⟩ := factB p hp h1
      exact ((Complex.continuous_im.continuousAt.comp hw.continuousAt).abs).congr (hq.mono fun q h2 => h2.1.symm)
  by_cases hz : ∃ k, x k = 0
  swap
  · have hdom : ∀ p ∈ dom x, p ≠ 0 := fun p hp => hp.resolve_right hz
    exact ⟨ff m e x, HL, fun p hp => (hffc p (hdom p hp)).continuousWithinAt, hffmul, fun p hp => (hLc p (hdom p hp)).continuousWithinAt,
      fun p hp => hLn p (hdom p hp), fun p hp h1 => (factC p (hdom p hp) h1 he).1, fun p hp h1 => factB p (hdom p hp) h1⟩
  obtain ⟨k₀, hk₀⟩ := hz
  have hdom : dom x = univ := eq_univ_of_forall fun p => Or.inr ⟨k₀, hk₀⟩
  let Q : ℂ → ℂ := fun p => e ^ 2 * ∏ k ∈ Finset.univ.erase k₀, (p ^ 2 - x k ^ 2) ^ m
  have hQd : Differentiable ℂ Q := by simp only [Q]; fun_prop
  have hQf : ∀ p, p ≠ 0 → Q p = ff m e x p := by
    intro p hp
    refine mul_right_cancel₀ (pow_ne_zero (2 * m) hp) ?_
    rw [hffmul p hp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hk₀]
    simp only [Q]
    rw [show (p ^ 2 - 0 ^ 2 : ℂ) = p ^ 2 by ring, ← pow_mul]; ring
  have hQm : ∀ p, p ≠ 0 → Q p * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m := fun p hp => by rw [hQf p hp, hffmul p hp]
  have fin : ∀ v : ℝ, 0 ≤ v → ContinuousAt (fun p => if p = 0 then v else HL p) 0 → (Q 0 = 0 → v = 0) →
      (Q 0 ≠ 0 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ ∀ᶠ q in 𝓝 0, (if q = 0 then v else HL q) = |(w q).im| ∧ deriv w q ^ 2 = Q q) →
      ∃ (F : ℂ → ℂ) (h : ℂ → ℝ), ContinuousOn F (dom x) ∧ (∀ p, p ≠ 0 → F p * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m) ∧
        HeightOn (dom x) F h := by
    intro v hv hvc hv0 hvl
    have hev : ∀ p : ℂ, p ≠ 0 → (fun p => if p = 0 then v else HL p) =ᶠ[𝓝 p] HL := fun p hp => by
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
      have hq' : q ≠ 0 := hq
      simp only [hq', ite_false]
    refine ⟨Q, fun p => if p = 0 then v else HL p, hQd.continuous.continuousOn, hQm, fun p _ => ?_, fun p _ => ?_, fun p _ h1 => ?_, fun p _ h1 => ?_⟩
    · by_cases hp : p = 0
      · rw [hp]; exact hvc.continuousWithinAt
      · exact ((hLc p hp).congr (hev p hp).symm).continuousWithinAt
    · by_cases hp : p = 0
      · simp only [hp, ite_true]; exact hv
      · simp only [hp, ite_false]; exact hLn p hp
    · by_cases hp : p = 0
      · simp only [hp, ite_true]; subst hp; exact hv0 h1
      · simp only [hp, ite_false]; exact (factC p hp (by rw [← hQf p hp]; exact h1) he).1
    · by_cases hp : p = 0
      · subst hp; exact hvl h1
      · obtain ⟨w, hw, hq⟩ := factB p hp (by rw [← hQf p hp]; exact h1)
        refine ⟨w, hw, ?_⟩
        filter_upwards [hq, hev p hp, isOpen_compl_singleton.mem_nhds hp] with q h2 h3 h4
        exact ⟨h3.trans h2.1, by rw [hQf q h4]; exact h2.2⟩
  by_cases hQ0 : Q 0 = 0
  ·
    obtain ⟨k₁, hk₁, hk₁0⟩ : ∃ k₁, k₀ ≠ k₁ ∧ x k₁ = 0 := by
      obtain ⟨k, hk, hk'⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 hQ0).resolve_left (pow_ne_zero 2 he))
      refine ⟨k, (Finset.ne_of_mem_erase hk).symm, ?_⟩
      have := pow_eq_zero_iff (by omega) |>.1 hk'
      simpa using this
    obtain ⟨M, hM, h1⟩ := est0 hm e (x := x) hk₁
    have h2 : ∀ p, p ≠ 0 → ‖p‖ ≤ 1 → HL p ≤ M * ‖p‖ := by
      intro p hp hp1
      have hn0 := norm_pos_iff.2 hp
      have t0 : Tendsto (fun y : Fin n → ℂ => ‖y k₀‖) 𝒰 (𝓝 0) := by have := (hcoord k₀).norm; rwa [hk₀, norm_zero] at this
      have t1 : Tendsto (fun y : Fin n → ℂ => ‖y k₁‖) 𝒰 (𝓝 0) := by have := (hcoord k₁).norm; rwa [hk₁0, norm_zero] at this
      have h3 : Tendsto (fun y : Fin n → ℂ => M * (‖p‖ + ‖y k₀‖ + ‖y k₁‖)) 𝒰 (𝓝 (M * (‖p‖ + 0 + 0))) := ((tendsto_const_nhds.add t0).add t1).const_mul M
      rw [add_zero, add_zero] at h3
      refine le_of_tendsto_of_tendsto (hlim p hp) h3 ?_
      filter_upwards [hD, hle (ball_mem_nhds x one_pos), t0.eventually (gt_mem_nhds hn0), t1.eventually (gt_mem_nhds hn0)] with y h4 h5 h6 h7
      exact h1 y h5 _ h4 p hp hp1 h6.le h7.le
    refine fin 0 le_rfl ?_ (fun _ => rfl) (fun h => (h hQ0).elim)
    unfold ContinuousAt
    simp only [ite_true]
    refine squeeze_zero' (g := fun p => M * ‖p‖) (Eventually.of_forall fun p => ?_) ?_ ?_
    · by_cases hp : p = 0
      · simp [hp]
      · simp only [hp, ite_false]; exact hLn p hp
    · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with p hp
      by_cases hp0 : p = 0
      · simp [hp0]
      · simp only [hp0, ite_false]; exact h2 p hp0 (by rw [mem_ball_zero_iff] at hp; exact hp.le)
    · have : Continuous fun p : ℂ => M * ‖p‖ := by fun_prop
      simpa using this.tendsto 0
  ·
    obtain ⟨r, hr⟩ := (IsAlgClosed.exists_eq_mul_self (Q 0))
    have h1 : ∀ᶠ q in 𝓝 (0 : ℂ), ‖Q q / Q 0 - 1‖ < 1 := by
      have : ContinuousAt (fun q => ‖Q q / Q 0 - 1‖) 0 := by have := hQd.continuous; fun_prop
      refine this.eventually (gt_mem_nhds ?_)
      show ‖Q 0 / Q 0 - 1‖ < 1
      rw [div_self hQ0, sub_self, norm_zero]; exact one_pos
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have hsl : ∀ q ∈ ball (0 : ℂ) ρ, Q q / Q 0 ∈ Complex.slitPlane := fun q hq =>
      Complex.ball_one_subset_slitPlane (by rw [mem_ball, dist_eq_norm]; exact h2 q hq)
    have hQn : ∀ q ∈ ball (0 : ℂ) ρ, Q q ≠ 0 := fun q hq h4 => by
      have h5 := h2 q hq
      rw [h4, zero_div, zero_sub, norm_neg, norm_one] at h5; exact lt_irrefl _ h5
    have hGd : DifferentiableOn ℂ (fun q => r * (Q q / Q 0) ^ (1 / 2 : ℂ)) (ball 0 ρ) := fun q hq =>
      ((((hQd q).div_const _).cpow (differentiableAt_const _) (hsl q hq)).const_mul r).differentiableWithinAt
    obtain ⟨S, hS⟩ := hGd.isExactOn_ball
    have hS2 : ∀ q ∈ ball (0 : ℂ) ρ, deriv S q ^ 2 = Q q := by
      intro q hq
      rw [(hS q hq).deriv, mul_pow, ← Complex.cpow_mul_nat]
      norm_num
      rw [sq, ← hr]; field_simp
    have hSd : DifferentiableOn ℂ S (ball 0 ρ) := fun q hq => (hS q hq).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc⟩ := height_const (f := Q) (h := HL) (S := S) (isOpen_ball.sdiff isClosed_singleton) (punctured_preconnected ρ)
      ⟨((ρ / 2 : ℝ) : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith, by
        simp only [mem_singleton_iff, Complex.ofReal_eq_zero]; positivity⟩
      (fun p hp => by
        have hp0 : p ≠ 0 := hp.2
        obtain ⟨w, hw, hq⟩ := factB p hp0 (by rw [← hQf p hp0]; exact hQn p hp.1)
        refine ⟨w, hw, ?_⟩
        filter_upwards [hq, isOpen_compl_singleton.mem_nhds hp0] with q h3 h4
        exact ⟨h3.1, by rw [hQf q h4]; exact h3.2⟩)
      (hSd.mono sdiff_subset) (fun p hp => hS2 p hp.1) (fun p hp => hQn p hp.1)
    have hev : ∀ᶠ q in 𝓝 (0 : ℂ), (if q = 0 then |(S 0).im + c| else HL q) = |(S q).im + c| := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with q hq
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [hq0, ite_false]; exact hc q ⟨hq, hq0⟩
    have hSa : AnalyticAt ℂ S 0 := hSd.analyticAt (ball_mem_nhds _ hρ)
    refine fin |(S 0).im + c| (abs_nonneg _) ?_ (fun h => (hQ0 h).elim) (fun _ => ⟨fun q => S q + c * Complex.I, hSa.add analyticAt_const, ?_⟩)
    · exact (((Complex.continuous_im.continuousAt.comp hSa.continuousAt).add continuousAt_const).abs).congr (hev.mono fun q hq => hq.symm)
    · filter_upwards [hev, ball_mem_nhds (0 : ℂ) hρ] with q h3 h4
      refine ⟨by rw [h3]; simp, ?_⟩
      rw [deriv_add_const]; exact hS2 q h4

end DNPOS
