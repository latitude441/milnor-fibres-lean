/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PowLeSelf
public import Library.MilnorTools.PuncturedPreconnected

@[expose] public section

/-!
# Square roots of a family of quadratic differentials, and limits of the heights

HAND PROOF.
1. `local_family'`. Let `f(y,p)` be continuous near `(x, p₀)` and holomorphic in `p`, with `f(x, p₀) ≠ 0`. Choose `r` with `r² = f(x, p₀)`. Near `(x, p₀)` the number `f/f(x, p₀)` has distance less than `1` from `1`, so `G = r (f/f(x, p₀))^(1/2)`, with the principal power, is continuous, is holomorphic in `p`, and `G² = f`. Let `W_y` be the primitive of `G(y, ·)` on a ball around `p₀` with `W_y(p₀) = 0`. Then `(W_y')² = f(y, ·) ≠ 0`. The functions `G(y, ·)` converge to `G(x, ·)` uniformly on a compact ball. So the mean value inequality gives `W_y(p) → W_x(p)`.
2. `limit_step`. Let an ultrafilter be given on the parameters `s`, with `g(s) → x`, and let `h_s` be heights that are locally `|Im w|` with `w'² = f(g(s), ·)`. On the ball `h_s = |Im W_(g(s)) + c_s|` for a real constant `c_s` (`height_const`). If the heights are bounded at one point, the numbers `c_s` are bounded. So they have a limit `c` along the ultrafilter by compactness, and `h_s(p) → |Im W_x(p) + c|` for each `p` of the ball.
3. `fam_cont`. The forms to which steps 1 and 2 apply are continuous in the parameters and in `p`, and holomorphic in `p` where `p ≠ 0` and `p²` is not one of the `x_k²`. They are formed from functions with these properties by finite sums, products and quotients with denominators that are not zero there.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem local_family' {P : Type*} [PseudoMetricSpace P] {f : P → ℂ → ℂ} {x : P} {p₀ : ℂ}
    (hf : ∀ᶠ w : P × ℂ in 𝓝 (x, p₀), ContinuousAt (fun w : P × ℂ => f w.1 w.2) w ∧ DifferentiableAt ℂ (f w.1) w.2) (h0 : f x p₀ ≠ 0) :
    ∃ ρ > 0, ∃ W : P → ℂ → ℂ, (∀ y ∈ ball x ρ, DifferentiableOn ℂ (W y) (ball p₀ ρ) ∧ ∀ p ∈ ball p₀ ρ, deriv (W y) p ^ 2 = f y p ∧ f y p ≠ 0) ∧
      ∀ p ∈ ball p₀ ρ, Tendsto (fun y => W y p) (𝓝 x) (𝓝 (W x p)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (f x p₀)
  let a : P × ℂ → ℂ := fun z => f z.1 z.2 / f x p₀
  have ha : ContinuousAt a (x, p₀) := hf.self_of_nhds.1.div_const _
  have ha0 : a (x, p₀) = 1 := div_self h0
  have h1 : ∀ᶠ z in 𝓝 (x, p₀), ‖a z - 1‖ < 1 := by
    refine (ha.sub continuousAt_const).norm.eventually (gt_mem_nhds ?_)
    show ‖a (x, p₀) - 1‖ < 1
    rw [ha0, sub_self, norm_zero]; exact one_pos
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hf)
  have h3 : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, ‖a (y, p) - 1‖ < 1 ∧ ContinuousAt (fun w : P × ℂ => f w.1 w.2) (y, p) ∧ DifferentiableAt ℂ (f y) p :=
    fun y hy p hp => h2 (y, p) (by rw [← ball_prod_same]; exact ⟨hy, hp⟩)
  let G : P × ℂ → ℂ := fun z => r * a z ^ (1 / 2 : ℂ)
  have hsl : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, a (y, p) ∈ Complex.slitPlane := fun y hy p hp => by
    refine Complex.ball_one_subset_slitPlane ?_
    rw [mem_ball, dist_eq_norm]; exact (h3 y hy p hp).1
  have hGc : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, ContinuousAt G (y, p) := fun y hy p hp =>
    continuousAt_const.mul (((h3 y hy p hp).2.1.div_const _).cpow continuousAt_const (hsl y hy p hp))
  have hG2 : ∀ y ∈ ball x ρ, ∀ p ∈ ball p₀ ρ, G (y, p) ^ 2 = f y p ∧ f y p ≠ 0 := by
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
    have h4 : DifferentiableAt ℂ (fun p => a (y, p)) p := (h3 y hy p hp).2.2.div_const _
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
    exact ⟨by rw [((hW y hy').2 p hp').deriv]; exact (hG2 y hy' p hp').1, (hG2 y hy' p hp').2⟩
  · have hK : closedBall p₀ (ρ / 2) ⊆ ball p₀ ρ := closedBall_subset_ball (by linarith)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h4 : ∀ᶠ y in 𝓝 x, ∀ q ∈ closedBall p₀ (ρ / 2), ‖G (y, q) - G (x, q)‖ < ε / ρ := by
      refine (isCompact_closedBall p₀ (ρ / 2)).eventually_forall_of_forall_eventually (P := fun y q => ‖G (y, q) - G (x, q)‖ < ε / ρ) fun q hq => ?_
      have h5 : ContinuousAt (fun z : P × ℂ => G (z.1, z.2) - G (x, z.2)) (x, q) := by
        refine (hGc x hxx q (hK hq)).sub ?_
        exact ContinuousAt.comp (f := fun z : P × ℂ => (x, z.2)) (g := G) (hGc x hxx q (hK hq)) (by fun_prop)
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

/-- **Limits of heights, one point.** -/
theorem limit_step {P : Type*} [PseudoMetricSpace P] {f : P → ℂ → ℂ} {x : P} {p₀ : ℂ}
    (hf : ∀ᶠ w : P × ℂ in 𝓝 (x, p₀), ContinuousAt (fun w : P × ℂ => f w.1 w.2) w ∧ DifferentiableAt ℂ (f w.1) w.2) (h0 : f x p₀ ≠ 0)
    (𝒰 : Ultrafilter ℝ) {g : ℝ → P} (hg : Tendsto g 𝒰 (𝓝 x)) {h : ℝ → ℂ → ℝ} (hloc : ∀ᶠ s in (𝒰 : Filter ℝ), ∀ᶠ p in 𝓝 p₀, True)
    {N : Set ℂ} (hN : N ∈ 𝓝 p₀) (hh : ∀ᶠ s in (𝒰 : Filter ℝ), ∀ p ∈ N, f (g s) p ≠ 0 → Loc (f (g s)) (h s) p) :
    ∃ ρ > 0, ball p₀ ρ ⊆ N ∧ ∀ q ∈ ball p₀ ρ, (∃ M, ∀ᶠ s in (𝒰 : Filter ℝ), |h s q| ≤ M) →
      ∃ (W : ℂ → ℂ) (c : ℝ), DifferentiableOn ℂ W (ball p₀ ρ) ∧ (∀ p ∈ ball p₀ ρ, deriv W p ^ 2 = f x p) ∧
        ∀ p ∈ ball p₀ ρ, Tendsto (fun s => h s p) 𝒰 (𝓝 |(W p).im + c|) := by
  classical
  obtain ⟨ρ₁, hρ₁, W, hW1, hW2⟩ := local_family' hf h0
  obtain ⟨ρ₂, hρ₂, hN2⟩ := Metric.mem_nhds_iff.1 hN
  set ρ := min ρ₁ ρ₂ with hρd
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hb1 : ball p₀ ρ ⊆ ball p₀ ρ₁ := ball_subset_ball (min_le_left _ _)
  refine ⟨ρ, hρ, (ball_subset_ball (min_le_right _ _)).trans hN2, fun q hq ⟨M, hM⟩ => ?_⟩
  have h1 : ∀ᶠ s in (𝒰 : Filter ℝ), ∃ c : ℝ, ∀ p ∈ ball p₀ ρ, h s p = |(W (g s) p).im + c| := by
    filter_upwards [hh, hg.eventually (ball_mem_nhds x hρ₁)] with s h2 h3
    obtain ⟨h4, h5⟩ := hW1 _ h3
    exact height_const (f := f (g s)) isOpen_ball (convex_ball p₀ ρ).isPreconnected ⟨p₀, mem_ball_self hρ⟩
      (fun p hp => h2 p (hN2 (ball_subset_ball (min_le_right _ _) hp)) (h5 p (hb1 hp)).2) (h4.mono hb1) (fun p hp => (h5 p (hb1 hp)).1) (fun p hp => (h5 p (hb1 hp)).2)
  let c : ℝ → ℝ := fun s => if H : ∃ c : ℝ, ∀ p ∈ ball p₀ ρ, h s p = |(W (g s) p).im + c| then H.choose else 0
  have hc : ∀ᶠ s in (𝒰 : Filter ℝ), ∀ p ∈ ball p₀ ρ, h s p = |(W (g s) p).im + c s| := by
    filter_upwards [h1] with s H
    have : c s = H.choose := by simp only [c, H, dite_true]
    rw [this]; exact H.choose_spec
  have hWt : ∀ p ∈ ball p₀ ρ, Tendsto (fun s => W (g s) p) 𝒰 (𝓝 (W x p)) := fun p hp => (hW2 p (hb1 hp)).comp hg
  have hcb : ∀ᶠ s in (𝒰 : Filter ℝ), c s ∈ closedBall (0 : ℝ) (M + (‖W x q‖ + 1)) := by
    filter_upwards [hc, hM, (hWt q hq).norm.eventually (gt_mem_nhds (lt_add_one _))] with s h2 h3 h4
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h5 := h2 q hq
    rw [h5, abs_abs] at h3
    have h6 : |c s| ≤ |(W (g s) q).im + c s| + |(W (g s) q).im| := by
      have := abs_sub ((W (g s) q).im + c s) (W (g s) q).im
      rwa [add_sub_cancel_left] at this
    have h7 := Complex.abs_im_le_norm (W (g s) q)
    linarith
  obtain ⟨c₀, _, hc₀⟩ := (isCompact_closedBall (0 : ℝ) _).ultrafilter_le_nhds (𝒰.map c) (le_principal_iff.2 hcb)
  have hc₀' : Tendsto c 𝒰 (𝓝 c₀) := hc₀
  obtain ⟨h2, h3⟩ := hW1 x (mem_ball_self hρ₁)
  refine ⟨W x, c₀, h2.mono hb1, fun p hp => (h3 p (hb1 hp)).1, fun p hp => ?_⟩
  exact (((Complex.continuous_im.tendsto _).comp (hWt p hp)).add hc₀').abs.congr' (hc.mono fun s h3 => (h3 p hp).symm)

/-- The family of the scalar forms is continuous and holomorphic in `p`. -/
theorem fam_cont (m : ℕ) (e₀ : ℂ) {x y : Fin n → ℂ} {p : ℂ} (hp : p ≠ 0) (h : ∀ k, p ^ 2 ≠ x k ^ 2) :
    ContinuousAt (fun w : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ => phi m w.1.1 w.2 * (e₀ + kk m w.1.1 w.1.2 w.2) ^ 2) ((x, y), p) ∧
      DifferentiableAt ℂ (fun p => phi m x p * (e₀ + kk m x y p) ^ 2) p := by
  constructor
  · unfold phi kk vk
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hp)) (ContinuousAt.pow (continuousAt_const.add ?_) 2)
    refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (h k)))
  · exact ((phi_an hp).mul ((analyticAt_const.add (kk_an h)).pow 2)).differentiableAt

end DNPOS
