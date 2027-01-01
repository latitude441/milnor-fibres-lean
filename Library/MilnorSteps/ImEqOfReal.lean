/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.MemPiSetOfPiA

@[expose] public section

/-!
# The potential `|Im ∫ √φ|`

HAND PROOF. `φ` is holomorphic off a closed set `Pole`. (1) `local_root`: near a point with `φ ≠ 0` the function `γ = g₀ (φ/φ(p₀))^(1/2)` with `g₀² = φ(p₀)` is holomorphic with `γ² = φ`, and it has a primitive `G` on a small disc. (2) Assume that the integral of `√φ` along each path between two zeros of `φ` is real. Let two paths go from zeros to the same point `p` with `φ(p) ≠ 0`. After a change of sign
their roots agree at `p`, so the first path and the reversed second path make one path between two zeros. The difference of the two integrals is real, so `|Im|` of the two integrals is the same (`im_eq_of_real`). So `u(p) = |Im ∫ √φ|` is well defined; put `u = 0` where `φ = 0`. (3) `pot_upot`: `u` is a potential in the sense of `Pot`. Near a regular `p₀` extend one path by a segment: then `u = |Im(G + c)|` with a constant `c`.
Near a zero `u` is continuous, because by hypothesis there are paths from a zero with a small integral. (4) `pot_phi`: for a point `x ≠ 0` of `Π_{n,m}` the function `φ` of `x` fulfils the hypotheses. The paths are segments and circular arcs that start at a zero `x_k ≠ 0` or at 0, and avoid the pole at 0; the proof goes by the cases `p = 0`, `p ≠ 0` and by the position of the zero.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

open scoped Interval

/-- `u` is locally `|Im G|` with `G'^2 = φ` off the zeros, and is `0` and continuous at the zeros. -/
structure Pot (φ : ℂ → ℂ) (Pole : Set ℂ) (u : ℂ → ℝ) : Prop where
  closed : IsClosed Pole
  diff : ∀ p, p ∉ Pole → DifferentiableAt ℂ φ p
  loc : ∀ p₀, p₀ ∉ Pole → φ p₀ ≠ 0 → ∃ r > 0, ∃ G γ : ℂ → ℂ, ∀ p ∈ ball p₀ r,
    p ∉ Pole ∧ φ p ≠ 0 ∧ HasDerivAt G (γ p) p ∧ γ p ^ 2 = φ p ∧ DifferentiableAt ℂ γ p ∧ u p = |(G p).im|
  zero : ∀ p, p ∉ Pole → φ p = 0 → u p = 0 ∧ ContinuousAt u p

/-- a holomorphic root with a primitive near a regular point -/
theorem local_root {φ : ℂ → ℂ} {Pole : Set ℂ} (hP : IsClosed Pole)
    (hd : ∀ p, p ∉ Pole → DifferentiableAt ℂ φ p) {p₀ : ℂ} (h0 : p₀ ∉ Pole) (h1 : φ p₀ ≠ 0) :
    ∃ r > 0, ∃ G γ : ℂ → ℂ, ∀ p ∈ ball p₀ r,
      p ∉ Pole ∧ φ p ≠ 0 ∧ HasDerivAt G (γ p) p ∧ γ p ^ 2 = φ p ∧ DifferentiableAt ℂ γ p := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℂ, g₀ ^ 2 = φ p₀ := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hc : ContinuousAt (fun p => φ p / φ p₀) p₀ := (hd p₀ h0).continuousAt.div_const _
  have ev : ∀ᶠ p in 𝓝 p₀, p ∉ Pole ∧ φ p / φ p₀ ∈ slitPlane := by
    have e1 : ∀ᶠ p in 𝓝 p₀, p ∈ Poleᶜ := hP.isOpen_compl.mem_nhds h0
    refine e1.and (hc.eventually (isOpen_slitPlane.mem_nhds ?_))
    simp [div_self h1]
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
  set γ : ℂ → ℂ := fun p => g₀ * (φ p / φ p₀) ^ (1/2 : ℂ) with hγ
  have hγd : ∀ p ∈ ball p₀ r, DifferentiableAt ℂ γ p := fun p hp =>
    (((hd p (hb p hp).1).div_const _).cpow_const (hb p hp).2).const_mul _
  obtain ⟨G, hG⟩ := (show DifferentiableOn ℂ γ (ball p₀ r) from
    fun p hp => (hγd p hp).differentiableWithinAt).isExactOn_ball
  refine ⟨r, hr, G, γ, fun p hp => ⟨(hb p hp).1, ?_, hG p hp, ?_, hγd p hp⟩⟩
  · intro hh
    have := slitPlane_ne_zero (hb p hp).2
    exact this (by simp [hh])
  · rw [hγ]
    simp only
    rw [mul_pow, hg₀, ← Complex.cpow_nat_mul]; norm_num; field_simp

section

variable {φ : ℂ → ℂ} {Pole : Set ℂ}

/-- a path from a zero to `p` -/
def FromZero (φ : ℂ → ℂ) (Pole : Set ℂ) (p : ℂ) (v : ℂ) : Prop :=
  ∃ (δ g : ℝ → ℂ) (s t : ℝ), IsPath φ Pole δ g s t ∧ φ (δ s) = 0 ∧ δ t = p ∧ v = val δ g s t

open Classical in
/-- `u(p) = |Im ∫ g|` over a path from a zero to `p` -/
noncomputable def upot (φ : ℂ → ℂ) (Pole : Set ℂ) (p : ℂ) : ℝ :=
  if h : φ p ≠ 0 ∧ ∃ v, FromZero φ Pole p v then |(h.2.choose).im| else 0

theorem im_eq_of_real (hR : ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath φ Pole δ g s t → φ (δ s) = 0 → φ (δ t) = 0 →
      (val δ g s t).im = 0) {p v v' : ℂ} (hp : φ p ≠ 0) (h : FromZero φ Pole p v)
    (h' : FromZero φ Pole p v') : |v.im| = |v'.im| := by
  obtain ⟨δ, g, s, t, P, z, e, rfl⟩ := h
  obtain ⟨δ', g', s', t', P', z', e', rfl⟩ := h'
  have key : ∀ g'' : ℝ → ℂ, IsPath φ Pole δ' g'' s' t' → g'' t' = g t →
      (val δ g s t).im = (val δ' g'' s' t').im := by
    intro g'' P'' hg
    have P₂ := P''.rev.shift (-t' - t)
    have V₂ := (val_shift (δ := fun τ => δ' (-τ)) (g := fun τ => g'' (-τ)) (s := -t') (t := -s') (-t' - t)).trans
      (val_rev (δ := δ') (g := g'') (s := s') (t := t'))
    rw [show -t' - (-t' - t) = t by ring] at P₂ V₂
    obtain ⟨Q, VQ⟩ := P.concat P₂ (by rw [show -(t + (-t' - t)) = t' by ring, e, e'])
      (by rw [show -(t + (-t' - t)) = t' by ring, hg]) (by rw [e]; exact hp)
    have hst : s ≤ t := P.le
    have hlt : ¬ (-s' - (-t' - t) ≤ t) := by
      intro h3
      have h4 : s' = t' := le_antisymm P''.le (by linarith)
      rw [h4, e'] at z'; exact hp z'
    have := hR _ _ _ _ Q (by simp only [hst, if_true]; exact z) (by
      simp only [hlt, if_false]
      rw [show -(-s' - (-t' - t) + (-t' - t)) = s' by ring]; exact z')
    rw [VQ, V₂, add_im, neg_im] at this
    linarith
  have hsq : g' t' ^ 2 = g t ^ 2 := by
    rw [P'.root t' ⟨P'.le, le_rfl⟩, P.root t ⟨P.le, le_rfl⟩, e, e']
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
  · rw [key g' P' h3]
  · rw [key _ P'.neg (by simp [h3]), val_neg, neg_im, abs_neg]

theorem upot_eq (hR : ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath φ Pole δ g s t → φ (δ s) = 0 → φ (δ t) = 0 →
      (val δ g s t).im = 0) {p v : ℂ} (hp : φ p ≠ 0) (h : FromZero φ Pole p v) :
    upot φ Pole p = |v.im| := by
  have h1 : φ p ≠ 0 ∧ ∃ v, FromZero φ Pole p v := ⟨hp, v, h⟩
  rw [upot, dif_pos h1]
  exact im_eq_of_real hR hp h1.2.choose_spec h

theorem pot_upot (hP : IsClosed Pole) (hd : ∀ p, p ∉ Pole → DifferentiableAt ℂ φ p)
    (hR : ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath φ Pole δ g s t → φ (δ s) = 0 → φ (δ t) = 0 →
      (val δ g s t).im = 0)
    (hex : ∀ p, p ∉ Pole → φ p ≠ 0 → ∃ v, FromZero φ Pole p v)
    (hsm : ∀ z, z ∉ Pole → φ z = 0 → ∀ ε > 0, ∀ᶠ q in 𝓝 z, φ q ≠ 0 → ∃ v, FromZero φ Pole q v ∧ ‖v‖ ≤ ε) :
    Pot φ Pole (upot φ Pole) := by
  refine ⟨hP, hd, fun p₀ h0 h1 => ?_, fun z hz h0 => ?_⟩
  · obtain ⟨r, hr, G, γ, hG⟩ := local_root hP hd h0 h1
    obtain ⟨v, δ, g, s, t, P, z, e, hv⟩ := hex p₀ h0 h1
    obtain ⟨g', P', hg'⟩ : ∃ g', IsPath φ Pole δ g' s t ∧ g' t = γ p₀ := by
      have hsq : g t ^ 2 = γ p₀ ^ 2 := by
        rw [P.root t ⟨P.le, le_rfl⟩, e, (hG p₀ (mem_ball_self hr)).2.2.2.1]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
      · exact ⟨g, P, h3⟩
      · exact ⟨_, P.neg, by simp [h3]⟩
    refine ⟨r, hr, fun p => G p + (val δ g' s t - G p₀), γ, fun p hp => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hG p hp
    refine ⟨a1, a2, a3.add_const _, a4, a5, ?_⟩
    have hseg : ∀ τ ∈ Icc (0:ℝ) 1, p₀ + τ * (p - p₀) ∈ ball p₀ r := by
      intro τ hτ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      rw [mem_ball, dist_eq_norm] at hp
      nlinarith [hτ.2, norm_nonneg (p - p₀)]
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => p₀ + τ * (p - p₀)) (p - p₀) τ := fun τ => by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (p - p₀)).const_add p₀
    have hγc : ContinuousOn (fun τ : ℝ => γ (p₀ + τ * (p - p₀))) (Icc 0 1) := fun τ hτ =>
      ((hG _ (hseg τ hτ)).2.2.2.2.continuousAt.comp (f := fun τ : ℝ => p₀ + τ * (p - p₀)) (hderiv τ).continuousAt).continuousWithinAt
    have S : IsPath φ Pole (fun τ : ℝ => p₀ + τ * (p - p₀)) (fun τ => γ (p₀ + τ * (p - p₀))) 0 1 :=
      ⟨zero_le_one, by fun_prop, ⟨∅, ‖p - p₀‖, fun τ _ _ =>
        ⟨(contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)), by rw [(hderiv τ).deriv]⟩⟩,
        hγc, fun τ hτ => (hG _ (hseg τ hτ)).2.2.2.1, fun τ hτ => (hG _ (hseg τ hτ)).1,
        fun τ hτ => (hG _ (hseg τ (Ioo_subset_Icc_self hτ))).2.1⟩
    have VS : val (fun τ : ℝ => p₀ + τ * (p - p₀)) (fun τ => γ (p₀ + τ * (p - p₀))) 0 1 = G p - G p₀ := by
      have h5 : ∀ τ ∈ uIcc (0:ℝ) 1, HasDerivAt (fun τ : ℝ => G (p₀ + τ * (p - p₀)))
          (γ (p₀ + τ * (p - p₀)) * deriv (fun τ : ℝ => p₀ + τ * (p - p₀)) τ) τ := by
        intro τ hτ
        rw [uIcc_of_le zero_le_one] at hτ
        rw [(hderiv τ).deriv]
        exact (hG _ (hseg τ hτ)).2.2.1.comp τ (hderiv τ)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt h5 S.integrable
      rw [val, this]; simp
    have S' := S.shift (-t)
    have VS' := (val_shift (δ := fun τ : ℝ => p₀ + τ * (p - p₀)) (g := fun τ => γ (p₀ + τ * (p - p₀)))
      (s := 0) (t := 1) (-t)).trans VS
    rw [show (0:ℝ) - -t = t by ring] at S' VS'
    obtain ⟨Q, VQ⟩ := P'.concat S' (by rw [e]; simp) (by rw [hg']; simp) (by rw [e]; exact h1)
    have h6 : ¬ (1 - -t ≤ t) := by intro h; linarith
    rw [upot_eq hR a2 ⟨_, _, _, _, Q, by simp only [P'.le, if_true]; exact z, by simp only [h6, if_false]; push_cast; ring, rfl⟩,
      VQ, VS']
    congr 2; ring
  · have hu0 : upot φ Pole z = 0 := by rw [upot, dif_neg]; exact fun h => h.1 h0
    refine ⟨hu0, ?_⟩
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [hsm z hz h0 (ε/2) (by linarith)] with q hq
    rw [hu0, Real.dist_eq, sub_zero]
    by_cases h1 : φ q = 0
    · rw [upot, dif_neg (fun h => h.1 h1)]; simpa using hε
    · obtain ⟨v, hv, hv2⟩ := hq h1
      rw [upot_eq hR h1 hv, abs_abs]
      exact ((Complex.abs_im_le_norm _).trans hv2).trans_lt (by linarith)

end

/-- the potential of a point of `Π_{n,m}` -/
theorem pot_phi {n m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) :
    Pot (phi m x) (pole x) (upot (phi m x) (pole x)) := by
  refine pot_upot (pole_isClosed x) (fun p hp => phi_differentiableAt m x hp) hx ?_ ?_
  · intro p hp hp1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hx0
    have hk : x k ≠ 0 := hk
    by_cases hp0 : p = 0
    ·
      have hz : zc x ≠ 0 := fun hh => hp ⟨hp0, hh⟩
      have hpe : ∀ q, q ∉ pole x := fun q hh => hz hh.2
      have hco : ContinuousOn (fun τ : ℝ => phi m x (x k + τ * (p - x k))) (Icc 0 1) := fun τ _ =>
        ((phi_differentiableAt m x (hpe _)).continuousAt.comp (f := fun τ : ℝ => x k + τ * (p - x k))
          (by fun_prop)).continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hco
      obtain ⟨a, g, ha, P, z, -⟩ := exists_path_segment m x (x k) p (fun τ _ => hpe _)
        ((phi_eq_zero_iff hm x hk).2 ⟨k, rfl⟩) (Real.sqrt (max M 0)) (fun τ hτ => by
          rw [Real.sq_sqrt (le_max_right _ _)]; exact (hM τ hτ).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
      exact ⟨_, _, g, a, 1, P, z, by push_cast; ring, rfl⟩
    · obtain ⟨y, hy2, hy0, hyre⟩ : ∃ y : ℂ, y ^ 2 = x k ^ 2 ∧ y ≠ 0 ∧ 0 ≤ (y * (starRingEnd ℂ) p).re := by
        rcases le_total 0 (x k * (starRingEnd ℂ) p).re with h | h
        · exact ⟨x k, rfl, hk, h⟩
        · exact ⟨- x k, by ring, neg_ne_zero.2 hk, by rw [neg_mul, neg_re]; linarith⟩
      have hne : ∀ τ ∈ Icc (0:ℝ) 1, y + τ * (p - y) ≠ 0 := by
        intro τ hτ h0
        have h3 : ‖y + τ * (p - y)‖ ^ 2 =
            (1 - τ) ^ 2 * ‖y‖ ^ 2 + τ ^ 2 * ‖p‖ ^ 2 + 2 * τ * (1 - τ) * (y * (starRingEnd ℂ) p).re := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply]; ring
        rw [h0, norm_zero, zero_pow two_ne_zero] at h3
        have h1 : 0 ≤ 2 * τ * (1 - τ) * (y * (starRingEnd ℂ) p).re :=
          mul_nonneg (mul_nonneg (by linarith [hτ.1]) (by linarith [hτ.2])) hyre
        have h4 : 0 < ‖y‖ ^ 2 := by have := norm_pos_iff.2 hy0; positivity
        have h5 : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp0; positivity
        rcases hτ.1.eq_or_lt with h | h
        · rw [← h] at h3; norm_num at h3; exact hy0 (by simpa using h3.symm)
        · have := mul_pos (pow_pos h 2) h5
          have := mul_nonneg (sq_nonneg (1 - τ)) h4.le
          linarith
      have hco : ContinuousOn (fun τ : ℝ => phi m x (y + τ * (p - y))) (Icc 0 1) := fun τ hτ =>
        ((phi_differentiableAt m x (fun hh => hne τ hτ hh.1)).continuousAt.comp (f := fun τ : ℝ => y + τ * (p - y))
          (by fun_prop)).continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hco
      obtain ⟨a, g, ha, P, z, -⟩ := exists_path_segment m x y p (fun τ hτ hh => hne τ hτ hh.1)
        ((phi_eq_zero_iff hm x hy0).2 ⟨k, hy2⟩) (Real.sqrt (max M 0)) (fun τ hτ => by
          rw [Real.sq_sqrt (le_max_right _ _)]; exact (hM τ hτ).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
      exact ⟨_, _, g, a, 1, P, z, by push_cast; ring, rfl⟩
  · intro z hz hz0 ε hε
    obtain ⟨M, hM, ρ₀, hρ₀, E⟩ := end_path hm x z hz0 hz
    set ρ := min ρ₀ (ε / (M + 1)) with hρ
    have hρ1 : 0 < ρ := by positivity
    have hMρ : M * ρ ≤ ε := by
      have : ρ * (M + 1) ≤ ε := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      nlinarith
    filter_upwards [ball_mem_nhds z hρ1] with q hq hq1
    by_cases hc : z = 0 ∧ q = 0
    · exact absurd (by have h9 := hz0; rw [hc.1] at h9; rw [hc.2]; exact h9) hq1
    have hr : 0 < if z = 0 then ‖q‖ else 1 := by
      split_ifs with h
      · exact norm_pos_iff.2 fun hh => hc ⟨h, hh⟩
      · exact one_pos
    obtain ⟨δ, g, a, b, P, z', e, -, hv⟩ := (E ρ _ hρ1 (min_le_left _ _) hr).self_of_nhds q
      (fun h => by rw [if_pos h]) (by rwa [mem_ball, dist_eq_norm] at hq) hq1
    exact ⟨_, ⟨δ, g, a, b, P, z', e, rfl⟩, hv.trans hMρ⟩

end PLZ1
