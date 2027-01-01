/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RightForm

@[expose] public section

/-!
# Uniform bounds for a height function along segments

HAND PROOF. A height `h` of `F` is continuous and `≥ 0`, it is `0` where `F = 0`, and near each other point `h = |Im w|` with `(w')² = F`.
1. `height_segment`: let `F(ζ) = 0` and `|F| ≤ M²` on the segment from `ζ` to `p`. Take the last zero of `F` on the segment; there `h = 0`. After it, `h` changes along the segment with a slope of at most `|w'| |p - ζ| ≤ M |p - ζ|`. So `h(p) ≤ M |p - ζ|`; at the zero this is by continuity.
2. `est`: let `F(p) = e² ∏ (p² - y_k²)^m / p^(2m)`. Let `p₁ ≠ 0` and `s x_k` have a scalar product `≥ 0`, with `s = ±1`. Then the segment from `s x_k` to `p₁` does not meet `0`. By continuity and compactness this holds, with one bound for `F`, for all `y` near `x` and all `p` near `p₁`. The point `s y_k` is a zero of `F`, so step 1 gives `h(p) ≤ M |p - s y_k|` with one `M`.
3. `est0`: near `0`, let `|y_a| ≤ |y_b| ≤ |p| ≤ 1`. Go from the zero `s y_b`, with the sign `s` for which the scalar product with `p` is `≥ 0`. On this segment `|y_b|² ≤ 2 |q|²`, so the factor of `a` is at most `(3 |q|²)^m`, which cancels the denominator `q^(2m)`, and the other factors are bounded. So `F` is bounded on the segment. If `y_b = 0`, then `y_a = 0` too, `F` extends over `0` with the value `0`, and the segment from `0` is used. Step 1 gives the bound.

FIDELITY. This is a support file and states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

theorem height_segment {U : Set ℂ} {F : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn U F h) (hF : ContinuousOn F U) {ζ p : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ζ + t * (p - ζ) ∈ U) (hz : F ζ = 0) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (ζ + t * (p - ζ))‖ ≤ M ^ 2) : h p ≤ M * ‖p - ζ‖ := by
  let γ : ℝ → ℂ := fun t => ζ + t * (p - ζ)
  have hγ : Continuous γ := by fun_prop
  have hγ1 : γ 1 = p := by simp [γ]
  have hγ0 : γ 0 = ζ := by simp [γ]
  have hu : ContinuousOn (fun t => h (γ t)) (Icc 0 1) := H.cont.comp hγ.continuousOn hseg
  have hFγ : ContinuousOn (fun t => F (γ t)) (Icc 0 1) := hF.comp hγ.continuousOn hseg
  let Z : Set ℝ := Icc 0 1 ∩ {t | F (γ t) = 0}
  have hZc : IsClosed Z := by
    have : Z = Icc 0 1 ∩ (fun t => F (γ t)) ⁻¹' {0} := by ext t; simp [Z]
    rw [this]; exact hFγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZK : IsCompact Z := isCompact_Icc.of_isClosed_subset hZc inter_subset_left
  have hZn : Z.Nonempty := ⟨0, ⟨le_refl _, zero_le_one⟩, by show F (γ 0) = 0; rw [hγ0, hz]⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hZK.exists_isMaxOn hZn continuousOn_id
  have ht₀' : F (γ t₀) = 0 := ht₀.2
  have h0 : h (γ t₀) = 0 := H.zero _ (hseg _ ht₀.1) ht₀'
  have hL : 0 ≤ M * ‖p - ζ‖ := by positivity
  rcases ht₀.1.2.eq_or_lt with h1 | h1
  · rw [h1, hγ1] at h0; rw [h0]; exact hL
  have key : ∀ t₁ ∈ Ioo t₀ 1, h (γ 1) ≤ h (γ t₁) + M * ‖p - ζ‖ * (1 - t₁) := by
    intro t₁ ht₁
    have hsub : Icc t₁ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (ht₀.1.1.trans ht₁.1.le)
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => h (γ t)) (a := t₁) (b := 1) (hu.mono hsub)
      (B := fun t => h (γ t₁) + M * ‖p - ζ‖ * (t - t₁)) (B' := fun _ => M * ‖p - ζ‖) (by simp) (by fun_prop) (fun t _ => ?_) (fun t ht r hr => ?_)
      (right_mem_Icc.2 ht₁.2.le)
    · have := (((hasDerivAt_id t).sub_const t₁).const_mul (M * ‖p - ζ‖)).const_add (h (γ t₁))
      simpa using this.hasDerivWithinAt
    · have ht' : t ∈ Icc (0 : ℝ) 1 := hsub ⟨ht.1, ht.2.le⟩
      have hFt : F (γ t) ≠ 0 := fun h2 => by
        have : t ≤ t₀ := hmax ⟨ht', h2⟩
        linarith [ht.1, ht₁.1]
      obtain ⟨w, hw, hq⟩ := H.loc _ (hseg t ht') hFt
      have hd : HasDerivAt (fun s => w (γ s)) (deriv w (γ t) * (p - ζ)) t := by
        have h2 : HasDerivAt γ (p - ζ) t := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (p - ζ)).const_add ζ
          simpa [γ] using this
        exact HasDerivAt.comp_of_eq t hw.differentiableAt.hasDerivAt h2 rfl
      have hn : ‖deriv w (γ t) * (p - ζ)‖ < r := by
        refine lt_of_le_of_lt ?_ hr
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h2 := hb t ht'
        change ‖F (γ t)‖ ≤ M ^ 2 at h2
        rw [← hq.self_of_nhds.2, norm_pow] at h2
        exact le_of_sq_le_sq h2 hM
      have h3 := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t)).1 (hd.hasDerivWithinAt (s := Ioi t))
      have h4 : ∀ᶠ z in 𝓝[>] t, ‖slope (fun s => w (γ s)) t z‖ < r := h3.norm.eventually (gt_mem_nhds hn)
      have h5 : ∀ᶠ z in 𝓝[>] t, h (γ z) = |(w (γ z)).im| := (hγ.continuousAt.eventually (hq.mono fun q h6 => h6.1)).filter_mono nhdsWithin_le_nhds
      refine ((h4.and h5).and self_mem_nhdsWithin).frequently.mono fun z hz => ?_
      obtain ⟨⟨h6, h7⟩, h8⟩ := hz
      have h9 : 0 < z - t := sub_pos.2 h8
      refine lt_of_le_of_lt ?_ h6
      rw [slope_def_field, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h9, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h9.le)
      rw [h7, hq.self_of_nhds.1]
      refine (abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hlim : Tendsto (fun t₁ => h (γ t₁) + M * ‖p - ζ‖ * (1 - t₁)) (𝓝[>] t₀) (𝓝 (h (γ t₀) + M * ‖p - ζ‖ * (1 - t₀))) := by
    refine Tendsto.add ?_ ?_
    · exact ((hu t₀ ht₀.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT h1) fun t ht => ⟨ht₀.1.1.trans ht.1.le, ht.2⟩)))
    · exact ((by fun_prop : Continuous fun t₁ : ℝ => M * ‖p - ζ‖ * (1 - t₁)).tendsto t₀).mono_left nhdsWithin_le_nhds
  have h2 := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT h1] with t₁ ht₁ using key t₁ ht₁)
  rw [h0, hγ1] at h2
  nlinarith [ht₀.1.1]

variable {n : ℕ}

/-- `e² φ_x (p)` for `p ≠ 0`. -/
noncomputable def ff (m : ℕ) (e : ℂ) (x : Fin n → ℂ) (p : ℂ) : ℂ := e ^ 2 * (∏ k, (p ^ 2 - x k ^ 2) ^ m) / p ^ (2 * m)

theorem ff_cont (m : ℕ) (e : ℂ) {x : Fin n → ℂ} {p : ℂ} (hp : p ≠ 0) : ContinuousAt (fun z : (Fin n → ℂ) × ℂ => ff m e z.1 z.2) (x, p) := by
  unfold ff
  refine ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hp)

theorem ff_eq {m : ℕ} {e : ℂ} {x : Fin n → ℂ} {F : ℂ → ℂ} (hF : ∀ p, p ≠ 0 → F p * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m) {p : ℂ}
    (hp : p ≠ 0) : F p = ff m e x p := by
  unfold ff; rw [← hF p hp, mul_div_assoc, div_self (pow_ne_zero _ hp), mul_one]

/-- The data of a height function at `y`. -/
def Dat (m : ℕ) (e : ℂ) (y : Fin n → ℂ) (h : ℂ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F (dom y) ∧ (∀ p, p ≠ 0 → F p * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - y k ^ 2) ^ m) ∧ HeightOn (dom y) F h

/-- A uniform bound near a point `p₁ ≠ 0`. -/
theorem est {m : ℕ} (hm : 1 ≤ m) (e : ℂ) {x : Fin n → ℂ} {p₁ : ℂ} (hp₁ : p₁ ≠ 0) {k : Fin n} (hk : x k ≠ 0) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hre : 0 ≤ (p₁ * (starRingEnd ℂ) (s * x k)).re) :
    ∃ M ≥ 0, ∃ ρ > 0, ∀ y ∈ ball x ρ, ∀ h, Dat m e y h → ∀ p ∈ ball p₁ ρ, h p ≤ M * ‖p - s * y k‖ := by
  have hs1 : ‖s‖ = 1 := by rcases hs with h | h <;> rw [h] <;> simp
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> ring
  set ζ := s * x k with hζ
  have hζ0 : ζ ≠ 0 := mul_ne_zero (by rw [← norm_pos_iff, hs1]; exact one_pos) hk
  let γ : ℝ → ℂ := fun t => ζ + t * (p₁ - ζ)
  have hγ : Continuous γ := by fun_prop
  have hγ0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := by
    intro t ht h0
    have h1 := congrArg (fun z => (z * (starRingEnd ℂ) ζ).re) h0
    have h2 : (γ t * (starRingEnd ℂ) ζ).re = (1 - t) * ‖ζ‖ ^ 2 + t * (p₁ * (starRingEnd ℂ) ζ).re := by
      have : γ t * (starRingEnd ℂ) ζ = ((1 - t : ℝ) : ℂ) * (ζ * (starRingEnd ℂ) ζ) + (t : ℂ) * (p₁ * (starRingEnd ℂ) ζ) := by
        simp only [γ]; push_cast; ring
      rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_conj]
      rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [zero_mul, Complex.zero_re] at h1
    rw [h2] at h1
    have h3 : 0 < ‖ζ‖ ^ 2 := by have := norm_pos_iff.2 hζ0; positivity
    have h4 : 1 - t = 0 := by
      have h5 : 0 ≤ t * (p₁ * (starRingEnd ℂ) ζ).re := mul_nonneg ht.1 hre
      have h6 : 0 ≤ (1 - t) * ‖ζ‖ ^ 2 := mul_nonneg (by linarith [ht.2]) h3.le
      have h7 : (1 - t) * ‖ζ‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 h7).resolve_right h3.ne'
    have h5 : t = 1 := by linarith
    apply hp₁
    simpa [γ, h5] using h0
  obtain ⟨c, hc, hc'⟩ : ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖γ t‖ := by
    obtain ⟨t, ht, ht'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hγ.norm.continuousOn
    exact ⟨‖γ t‖, norm_pos_iff.2 (hγ0 t ht), fun u hu => ht' hu⟩
  set C := ‖ζ‖ + ‖p₁‖ + c with hC
  let Q : Set ((Fin n → ℂ) × ℂ) := closedBall x 1 ×ˢ (closedBall 0 C ∩ {q | c / 2 ≤ ‖q‖})
  have hQ : IsCompact Q := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (f := fun z => ff m e z.1 z.2) (fun z hz => (ff_cont m e (norm_pos_iff.1 (by
    have : c / 2 ≤ ‖z.2‖ := hz.2.2
    linarith))).continuousWithinAt)
  refine ⟨Real.sqrt (max B 0), Real.sqrt_nonneg _, min 1 (c / 2), by positivity, fun y hy h ⟨F, hFc, hF, H⟩ p hp => ?_⟩
  have hy1 : ‖y - x‖ < 1 := by rw [mem_ball, dist_eq_norm] at hy; exact hy.trans_le (min_le_left _ _)
  have hy2 : ‖y - x‖ < c / 2 := by rw [mem_ball, dist_eq_norm] at hy; exact hy.trans_le (min_le_right _ _)
  have hp2 : ‖p - p₁‖ < c / 2 := by rw [mem_ball, dist_eq_norm] at hp; exact hp.trans_le (min_le_right _ _)
  have hyk : ‖s * y k - ζ‖ < c / 2 := by
    rw [hζ, ← mul_sub, norm_mul, hs1, one_mul]
    exact (norm_le_pi_norm (y - x) k).trans_lt hy2
  have hclose : ∀ t ∈ Icc (0 : ℝ) 1, ‖(s * y k + t * (p - s * y k)) - γ t‖ ≤ c / 2 := by
    intro t ht
    have : (s * y k + t * (p - s * y k)) - γ t = ((1 - t : ℝ) : ℂ) * (s * y k - ζ) + (t : ℂ) * (p - p₁) := by
      simp only [γ]; push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2]
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, c / 2 ≤ ‖s * y k + t * (p - s * y k)‖ := by
    intro t ht
    have h1 := hc' t ht
    have h2 := hclose t ht
    have h3 := norm_sub_norm_le (γ t) (s * y k + t * (p - s * y k))
    rw [norm_sub_rev] at h3
    linarith
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, s * y k + t * (p - s * y k) ≠ 0 := fun t ht => norm_pos_iff.1 (by linarith [hlow t ht])
  refine height_segment H hFc (fun t ht => Or.inl (hne t ht)) ?_ (Real.sqrt_nonneg _) fun t ht => ?_
  · have h0 : s * y k ≠ 0 := by simpa using hne 0 ⟨le_refl _, zero_le_one⟩
    rw [ff_eq hF h0]
    unfold ff
    rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero, zero_div]
    rw [mul_pow, hs2, one_mul, sub_self, zero_pow (by omega)]
  · rw [ff_eq hF (hne t ht), Real.sq_sqrt (le_max_right _ _)]
    refine (hB (y, _) ⟨by rw [mem_closedBall, dist_eq_norm]; exact hy1.le, ?_, hlow t ht⟩).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    have h1 := hclose t ht
    have h2 : ‖γ t‖ ≤ ‖ζ‖ + ‖p₁‖ := by
      have : γ t = ((1 - t : ℝ) : ℂ) * ζ + (t : ℂ) * p₁ := by simp only [γ]; push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul _ ζ, norm_mul _ p₁, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
      nlinarith [ht.1, ht.2, norm_nonneg ζ, norm_nonneg p₁]
    have h3 := norm_sub_norm_le (s * y k + t * (p - s * y k)) (γ t)
    rw [hC]; linarith

/-- A uniform bound near `0`, if two of the numbers `x_k` are `0`. -/
theorem est0 {m : ℕ} (hm : 1 ≤ m) (e : ℂ) {x : Fin n → ℂ} {k₀ k₁ : Fin n} (hne : k₀ ≠ k₁) :
    ∃ M ≥ 0, ∀ y ∈ ball x 1, ∀ h, Dat m e y h → ∀ p, p ≠ 0 → ‖p‖ ≤ 1 → ‖y k₀‖ ≤ ‖p‖ → ‖y k₁‖ ≤ ‖p‖ → h p ≤ M * (‖p‖ + ‖y k₀‖ + ‖y k₁‖) := by
  set L := 1 + (‖x‖ + 1) ^ 2 with hL
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith [sq_nonneg (‖x‖ + 1)]
  set M := Real.sqrt (‖e‖ ^ 2 * (3 ^ m * L ^ (m * n))) with hM
  have hM2 : M ^ 2 = ‖e‖ ^ 2 * (3 ^ m * L ^ (m * n)) := Real.sq_sqrt (by positivity)
  have key : ∀ a b : Fin n, a ≠ b → ∀ y ∈ ball x 1, ‖y a‖ ≤ ‖y b‖ → ∀ h, Dat m e y h → ∀ p, p ≠ 0 → ‖p‖ ≤ 1 → ‖y b‖ ≤ ‖p‖ → h p ≤ M * (‖p‖ + ‖y b‖) := by
    rintro a b hab y hy hyab h ⟨F, hFc, hF, H⟩ p hp0 hp1 hbp
    have hy1 : ∀ k, ‖y k‖ ≤ ‖x‖ + 1 := by
      intro k
      rw [mem_ball, dist_eq_norm] at hy
      have h1 := norm_le_pi_norm y k
      have h2 := norm_sub_norm_le y x
      linarith
    obtain ⟨s, hs, hre⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ 0 ≤ (p * (starRingEnd ℂ) (s * y b)).re := by
      rcases le_total 0 (p * (starRingEnd ℂ) (y b)).re with h1 | h1
      · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h1⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [neg_one_mul, map_neg, mul_neg, Complex.neg_re]; linarith
    have hs1 : ‖s‖ = 1 := by rcases hs with h | h <;> rw [h] <;> simp
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> ring
    set ζ := s * y b with hζ
    have hζn : ‖ζ‖ = ‖y b‖ := by rw [hζ, norm_mul, hs1, one_mul]
    have hlow : ∀ t ∈ Icc (0 : ℝ) 1, ‖ζ‖ ^ 2 ≤ 2 * ‖ζ + t * (p - ζ)‖ ^ 2 := by
      intro t ht
      have h1 : ‖ζ + t * (p - ζ)‖ ^ 2 = (1 - t) ^ 2 * ‖ζ‖ ^ 2 + t ^ 2 * ‖p‖ ^ 2 + 2 * ((1 - t) * t) * (p * (starRingEnd ℂ) ζ).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
      have h2 : 0 ≤ (1 - t) * t := mul_nonneg (by linarith [ht.2]) ht.1
      have h3 : ‖ζ‖ ^ 2 ≤ ‖p‖ ^ 2 := by rw [hζn]; gcongr
      have h4 : t ^ 2 * ‖ζ‖ ^ 2 ≤ t ^ 2 * ‖p‖ ^ 2 := by gcongr
      nlinarith [mul_nonneg h2 hre, sq_nonneg (2 * t - 1), mul_nonneg (sq_nonneg (2 * t - 1)) (sq_nonneg ‖ζ‖)]
    have hup : ∀ t ∈ Icc (0 : ℝ) 1, ‖ζ + t * (p - ζ)‖ ≤ 1 := by
      intro t ht
      have : ζ + t * (p - ζ) = ((1 - t : ℝ) : ℂ) * ζ + (t : ℂ) * p := by push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul _ ζ, norm_mul _ p, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
      have : ‖ζ‖ ≤ 1 := by rw [hζn]; exact hbp.trans hp1
      nlinarith [ht.1, ht.2]
    have hbd : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ 1 → ‖ζ‖ ^ 2 ≤ 2 * ‖q‖ ^ 2 → ‖F q‖ ≤ M ^ 2 := by
      intro q hq hq1 hq2
      have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq
      rw [ff_eq hF hq]
      unfold ff
      rw [norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity), hM2, norm_prod]
      have h1 : ∏ k, ‖(q ^ 2 - y k ^ 2) ^ m‖ ≤ (3 * ‖q‖ ^ 2) ^ m * L ^ (m * n) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        · rw [norm_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, norm_pow]
          have : ‖y a‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by rw [hζn]; gcongr
          linarith
        · calc ∏ k ∈ Finset.univ.erase a, ‖(q ^ 2 - y k ^ 2) ^ m‖ ≤ ∏ _k ∈ Finset.univ.erase a, L ^ m := by
                gcongr with k _
                rw [norm_pow]
                refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
                refine (norm_sub_le _ _).trans ?_
                rw [norm_pow, norm_pow, hL]
                have h3 : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
                have h4 : ‖y k‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hy1 k) 2
                linarith
            _ = (L ^ m) ^ (Finset.univ.erase a).card := by rw [Finset.prod_const]
            _ ≤ (L ^ m) ^ n := by
                refine pow_le_pow_right₀ (one_le_pow₀ hL1) ?_
                refine (Finset.card_erase_le).trans ?_
                simp
            _ = L ^ (m * n) := by rw [← pow_mul]
      calc ‖e‖ ^ 2 * ∏ k, ‖(q ^ 2 - y k ^ 2) ^ m‖ ≤ ‖e‖ ^ 2 * ((3 * ‖q‖ ^ 2) ^ m * L ^ (m * n)) := by gcongr
        _ = ‖e‖ ^ 2 * (3 ^ m * L ^ (m * n)) * ‖q‖ ^ (2 * m) := by rw [mul_pow, ← pow_mul]; ring
    have h1 : h p ≤ M * ‖p - ζ‖ := by
      by_cases hz : ζ = 0
      · have hb0 : y b = 0 := by rw [← norm_eq_zero, ← hζn, hz, norm_zero]
        have ha0 : y a = 0 := by rw [← norm_eq_zero]; exact le_antisymm (by rw [hb0, norm_zero] at hyab; exact hyab) (norm_nonneg _)
        have hdom : dom y = univ := eq_univ_of_forall fun p => Or.inr ⟨b, hb0⟩
        rw [hdom] at hFc H
        have hFc' := continuousOn_univ.1 hFc
        have hF0 : F 0 = 0 := by
          have h2 : F = fun q => e ^ 2 * (q ^ (2 * m) * ∏ k ∈ (Finset.univ.erase a).erase b, (q ^ 2 - y k ^ 2) ^ m) := by
            refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hFc' (by fun_prop) fun q hq => ?_
            refine mul_right_cancel₀ (pow_ne_zero (2 * m) hq) ?_
            rw [hF q hq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩), ha0, hb0]
            rw [show (q ^ 2 - 0 ^ 2 : ℂ) = q ^ 2 by ring, ← pow_mul]; ring
          rw [h2]; simp only
          rw [zero_pow (by omega), zero_mul, mul_zero]
        have hall : ∀ q : ℂ, ‖q‖ < 1 → ‖F q‖ ≤ M ^ 2 := by
          intro q hq
          by_cases hq0 : q = 0
          · rw [hq0, hF0, norm_zero]; positivity
          · exact hbd q hq0 hq.le (by rw [hz, norm_zero, zero_pow two_ne_zero]; positivity)
        refine height_segment H hFc (fun _ _ => mem_univ _) (by rw [hz, hF0]) (Real.sqrt_nonneg _) fun t ht => ?_
        by_cases hq0 : ζ + t * (p - ζ) = 0
        · rw [hq0, hF0, norm_zero]; positivity
        · exact hbd _ hq0 (hup t ht) (by rw [hz, norm_zero, zero_pow two_ne_zero]; positivity)
      · have hn0 : ∀ t ∈ Icc (0 : ℝ) 1, ζ + t * (p - ζ) ≠ 0 := by
          intro t ht h0
          have h2 := hlow t ht
          rw [h0, norm_zero] at h2
          have := norm_pos_iff.2 hz
          nlinarith
        refine height_segment H hFc (fun t ht => Or.inl (hn0 t ht)) ?_ (Real.sqrt_nonneg _) fun t ht => hbd _ (hn0 t ht) (hup t ht) (hlow t ht)
        rw [ff_eq hF hz]
        unfold ff
        rw [Finset.prod_eq_zero (Finset.mem_univ b), mul_zero, zero_div]
        rw [mul_pow, hs2, one_mul, sub_self, zero_pow (by omega)]
    refine h1.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.sqrt_nonneg _))
    rw [hζn]
  refine ⟨M, Real.sqrt_nonneg _, fun y hy h hD p hp0 hp1 h0 h1 => ?_⟩
  rcases le_total ‖y k₀‖ ‖y k₁‖ with h2 | h2
  · refine (key k₀ k₁ hne y hy h2 h hD p hp0 hp1 h1).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    linarith [norm_nonneg (y k₀)]
  · refine (key k₁ k₀ hne.symm y hy h2 h hD p hp0 hp1 h0).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    linarith [norm_nonneg (y k₁)]

end DNPOS
