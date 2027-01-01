/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Curves along which a height function grows, and a sign function

HAND PROOF. A height function `h` of `f dz²` is continuous and `≥ 0`, is `0` at the zeros of `f`,
and is near each point with `h > 0` the imaginary part of a holomorphic `w` with `w'² = f`. So `r =
w'` depends only on `h` (it is read from the real derivative of `h`), is analytic and not `0` where
`h > 0`, and `r² = f` there.

(1) `exists_up`. Assume that for each `η > 0` there is a `c` with `|f| ≥ 1/c²` where `h ≥ η`. Along
a solution of `γ' = i / r(γ)` the height grows with speed `1` (`height_deriv`). The field `i / r` is
cut off to a Lipschitz field of compact support that agrees with `i / r` on a ball and where `h ≥
2η` (`exists_field`). The theorem of Picard and Lindelöf gives solutions on `[0, T]` for all starts
near a given point. The height does not fall along them, and the speed is at most `c`, so they stay
in the region where the field was not changed. Gronwall's inequality gives the continuous dependence
on the start and the uniqueness.

(2) `exists_sign`. Let `σ₀ = ±1` be locally constant on `S ∩ {h > 0}`, where `S` contains `{h > M}`.
Put `σ(p) = σ₀` at the end of the upward curve of length `M` from `p`; its end has height `> M`, so
it is in `S`. By (1) `σ` is locally constant where `h > 0`. If the ball of radius `c M` about `p`
has its points with `h > 0` in `S`, and `|f| > 1/c²` there, then the curve stays in the ball, `σ₀`
is constant along it, and `σ(p) = σ₀(p)`. A translation that keeps `h` and `σ₀` carries upward
curves to upward curves, so it keeps `σ`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

open Metric Set Filter Topology

open scoped NNReal

namespace DNPOS

/-- `h` is a height function for the quadratic differential `f dz²` on the plane: `h ≥ 0` is continuous, `h = 0` at the zeros of `f`, and
where `h > 0` it is locally the imaginary part of a primitive `w` of a square root of `f`. -/
structure IsHeight (f : ℂ → ℂ) (h : ℂ → ℝ) : Prop where
  cont : Continuous h
  nonneg : ∀ p, 0 ≤ h p
  zero : ∀ p, f p = 0 → h p = 0
  loc : ∀ p, 0 < h p → ∃ w : ℂ → ℂ, AnalyticAt ℂ w p ∧ ∀ᶠ q in 𝓝 p, h q = (w q).im ∧ deriv w q ^ 2 = f q

/-- The square root of `f` on `{h > 0}` that belongs to the height function. -/
noncomputable def root (h : ℂ → ℝ) (p : ℂ) : ℂ := ⟨fderiv ℝ h p Complex.I, fderiv ℝ h p 1⟩

variable {f : ℂ → ℂ} {h : ℂ → ℝ}

theorem fderiv_im_comp {w : ℂ → ℂ} {q : ℂ} (hw : DifferentiableAt ℂ w q) :
    HasFDerivAt (fun z => (w z).im) (Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv w q)).restrictScalars ℝ)) q :=
  Complex.imCLM.hasFDerivAt.comp q (hw.hasDerivAt.hasFDerivAt.restrictScalars ℝ)

theorem IsHeight.loc' (H : IsHeight f h) {p : ℂ} (hp : 0 < h p) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w p ∧ ∀ᶠ q in 𝓝 p, h q = (w q).im ∧ root h q = deriv w q ∧ root h q ^ 2 = f q ∧ AnalyticAt ℂ w q ∧
      HasFDerivAt h (Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (root h q)).restrictScalars ℝ)) q := by
  obtain ⟨w, hw, hq⟩ := H.loc p hp
  refine ⟨w, hw, ?_⟩
  filter_upwards [hq, hq.eventually_nhds, hw.eventually_analyticAt] with q h1 h2 h3
  have h4 : h =ᶠ[𝓝 q] fun z => (w z).im := h2.mono fun z hz => hz.1
  have h5 := (fderiv_im_comp h3.differentiableAt).congr_of_eventuallyEq h4
  have h6 : root h q = deriv w q := by
    unfold root
    rw [h5.fderiv]
    apply Complex.ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
  exact ⟨h1.1, h6, by rw [h6]; exact h1.2, h3, by rw [h6]; exact h5⟩

theorem IsHeight.hasFDerivAt (H : IsHeight f h) {p : ℂ} (hp : 0 < h p) :
    HasFDerivAt h (Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (root h p)).restrictScalars ℝ)) p := by
  obtain ⟨w, _, hq⟩ := H.loc' hp
  exact hq.self_of_nhds.2.2.2.2

theorem IsHeight.root_sq (H : IsHeight f h) {p : ℂ} (hp : 0 < h p) : root h p ^ 2 = f p := by
  obtain ⟨w, _, hq⟩ := H.loc' hp
  exact hq.self_of_nhds.2.2.1

theorem IsHeight.root_ne (H : IsHeight f h) {p : ℂ} (hp : 0 < h p) : root h p ≠ 0 := by
  intro h0
  have h1 := H.root_sq hp
  rw [h0] at h1
  have := H.zero p (by rw [← h1]; simp)
  linarith

theorem IsHeight.root_analytic (H : IsHeight f h) {p : ℂ} (hp : 0 < h p) : AnalyticAt ℂ (root h) p := by
  obtain ⟨w, hw, hq⟩ := H.loc' hp
  exact hw.deriv.congr (hq.mono fun q h1 => h1.2.1.symm)

theorem IsHeight.contDiffAt (H : IsHeight f h) {p : ℂ} (hp : 0 < h p) : ContDiffAt ℝ 1 h p := by
  obtain ⟨w, hw, hq⟩ := H.loc' hp
  have h1 : ContDiffAt ℝ 1 (fun z => (w z).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p (hw.contDiffAt.restrict_scalars ℝ)
  exact h1.congr_of_eventuallyEq (hq.mono fun q h1 => h1.1)

theorem exists_field (H : IsHeight f h) {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (hB : ∀ p, η ≤ h p → 1 ≤ c ^ 2 * ‖f p‖) (p₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ (K : ℝ≥0) (v : ℂ → ℂ), LipschitzWith K v ∧ (∀ p, ‖v p‖ ≤ c) ∧
      (∀ p ∈ closedBall p₀ ρ, 2 * η ≤ h p → v p = Complex.I / root h p) ∧
      ∀ p, 2 * η ≤ h p → ∃ s : ℝ, 0 ≤ s ∧ v p = s * (Complex.I / root h p) := by
  let b : ContDiffBump p₀ := ⟨ρ, ρ + 1, hρ, by linarith⟩
  let κ : ℂ → ℝ := fun p => Real.smoothTransition ((h p - η) / η)
  have hκ0 : ∀ p, 0 ≤ κ p := fun p => Real.smoothTransition.nonneg _
  have hκ1 : ∀ p, κ p ≤ 1 := fun p => Real.smoothTransition.le_one _
  let v : ℂ → ℂ := fun p => ((κ p * b p : ℝ) : ℂ) * (Complex.I / root h p)
  have hv : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : 0 < h p
    · have h1 : ContDiffAt ℝ 1 κ p := by
        refine Real.smoothTransition.contDiff.contDiffAt.comp p ?_
        exact ((H.contDiffAt hp).sub contDiffAt_const).div_const _
      have h2 : ContDiffAt ℝ 1 (fun p => (Complex.I / root h p : ℂ)) p := by
        have : AnalyticAt ℂ (fun p => Complex.I / root h p) p := analyticAt_const.div (H.root_analytic hp) (H.root_ne hp)
        exact this.contDiffAt.restrict_scalars ℝ
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p (h1.mul b.contDiffAt)).mul h2
    · have h3 : ∀ᶠ q in 𝓝 p, h q < η := H.cont.continuousAt.eventually_lt continuousAt_const (by push Not at hp; linarith)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (h3.mono fun q hq => ?_)
      have : κ q = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
      simp [v, this]
  have hcs : HasCompactSupport v := by
    refine HasCompactSupport.intro b.hasCompactSupport.isCompact fun p hp => ?_
    have : b p = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [v, this]
  obtain ⟨K, hK⟩ := hv.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  refine ⟨K, v, hK, fun p => ?_, fun p hp h2 => ?_, fun p h2 => ⟨κ p * b p, mul_nonneg (hκ0 p) b.nonneg, rfl⟩⟩
  · by_cases hp : η ≤ h p
    · have hp0 : 0 < h p := lt_of_lt_of_le hη hp
      have h1 := hB p hp
      rw [← H.root_sq hp0, norm_pow, ← mul_pow] at h1
      have h2 : 1 ≤ c * ‖root h p‖ := by
        by_contra hcon
        push Not at hcon
        have : (c * ‖root h p‖) ^ 2 < 1 := pow_lt_one₀ (by positivity) hcon two_ne_zero
        linarith
      have h3 : 0 < ‖root h p‖ := norm_pos_iff.2 (H.root_ne hp0)
      have h4 : ‖Complex.I / root h p‖ ≤ c := by
        rw [norm_div, Complex.norm_I, div_le_iff₀ h3]; exact h2
      calc ‖v p‖ = |κ p * b p| * ‖Complex.I / root h p‖ := by simp [v, norm_mul]
        _ ≤ 1 * c := by
          refine mul_le_mul ?_ h4 (norm_nonneg _) zero_le_one
          rw [abs_of_nonneg (mul_nonneg (hκ0 p) b.nonneg)]
          exact mul_le_one₀ (hκ1 p) b.nonneg b.le_one
        _ = c := one_mul c
    · have : κ p = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
      simp [v, this, hc.le]
  · have h3 : κ p = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith)
    have h4 : b p = 1 := b.one_of_mem_closedBall hp
    simp [v, h3, h4]

/-- An upward curve of length `T` (in the height). -/
structure IsUp (h : ℂ → ℝ) (T : ℝ) (x : ℂ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 T)
  start : γ 0 = x
  deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (Complex.I / root h (γ t)) (Ici t) t
  height : ∀ t ∈ Icc 0 T, h (γ t) = h x + t

theorem height_deriv (H : IsHeight f h) {γ : ℝ → ℂ} {t s : ℝ} (hp : 0 < h (γ t))
    (hd : HasDerivWithinAt γ (s * (Complex.I / root h (γ t))) (Ici t) t) : HasDerivWithinAt (fun t => h (γ t)) s (Ici t) t := by
  have h1 := (H.hasFDerivAt hp).comp_hasDerivWithinAt t hd
  have h2 := H.root_ne hp
  convert h1 using 1
  · rfl
  change s = (((s : ℂ) * (Complex.I / root h (γ t))) • root h (γ t)).im
  rw [smul_eq_mul, show (s : ℂ) * (Complex.I / root h (γ t)) * root h (γ t) = s * Complex.I by field_simp]
  simp

theorem IsUp.mem_ball (H : IsHeight f h) {η c T : ℝ} (hc : 0 < c) (hη : 0 < η) (hB : ∀ p, η ≤ h p → 1 ≤ c ^ 2 * ‖f p‖) {x : ℂ} {γ : ℝ → ℂ}
    (hx : η ≤ h x) (hγ : IsUp h T x γ) : ∀ t ∈ Icc 0 T, γ t ∈ closedBall x (c * T) := by
  intro t ht
  have hge : ∀ t ∈ Icc 0 T, η ≤ h (γ t) := fun t ht => by rw [hγ.height t ht]; linarith [ht.1]
  have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := γ) (C := c) hγ.cont hγ.deriv (fun s hs => by
    have h2 := hge s ⟨hs.1, hs.2.le⟩
    have hp0 : 0 < h (γ s) := lt_of_lt_of_le hη h2
    have h1 := hB _ h2
    rw [← H.root_sq hp0, norm_pow, ← mul_pow] at h1
    have h2 : 1 ≤ c * ‖root h (γ s)‖ := by
      by_contra hcon
      push Not at hcon
      have : (c * ‖root h (γ s)‖) ^ 2 < 1 := pow_lt_one₀ (by positivity) hcon two_ne_zero
      linarith
    rw [norm_div, Complex.norm_I, div_le_iff₀ (norm_pos_iff.2 (H.root_ne hp0))]; exact h2) t ht
  rw [mem_closedBall, dist_eq_norm]
  rw [hγ.start, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hc.le)

/-- Existence of upward curves near a point, with continuous dependence on the start, and uniqueness. -/
theorem exists_up (H : IsHeight f h) (hB : ∀ η > 0, ∃ c > 0, ∀ p, η ≤ h p → 1 ≤ c ^ 2 * ‖f p‖) {T : ℝ} (hT : 0 ≤ T) {p₀ : ℂ} (hp : 0 < h p₀) :
    ∃ U ∈ 𝓝 p₀, ∃ φ : ℂ → ℝ → ℂ, (∀ x ∈ U, IsUp h T x (φ x)) ∧ ContinuousOn (fun x => φ x T) U ∧
      ∀ x ∈ U, ∀ γ, IsUp h T x γ → γ T = φ x T := by
  set η := h p₀ / 3 with hηd
  have hη : 0 < η := by positivity
  obtain ⟨c, hc, hB'⟩ := hB η hη
  have hcT : 0 ≤ c * T := by positivity
  obtain ⟨K, v, hK, hvc, hv1, hv2⟩ := exists_field H hη hc hB' p₀ (ρ := c * T + 1) (by positivity)
  set U : Set ℂ := {x | 2 * η < h x} ∩ closedBall p₀ 1 with hU
  have hUn : U ∈ 𝓝 p₀ := by
    refine inter_mem ((isOpen_lt continuous_const H.cont).mem_nhds ?_) (closedBall_mem_nhds _ one_pos)
    show 2 * η < h p₀
    rw [hηd]; linarith
  have hsol : ∀ x : ℂ, ∃ γ : ℝ → ℂ, γ 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (v (γ t)) (Icc 0 T) t := by
    intro x
    have hPL : IsPicardLindelof (fun _ => v) (tmin := 0) (tmax := T) ⟨0, le_refl _, hT⟩ x ⟨c * T, hcT⟩ 0 ⟨c, hc.le⟩ K := by
      refine ⟨fun t _ => hK.lipschitzOnWith, fun x _ => continuousOn_const, fun t _ x _ => hvc x, ?_⟩
      simp only [NNReal.coe_mk, sub_zero, sub_self, NNReal.coe_zero, max_eq_left hT]
      exact le_refl _
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose φ hφ0 hφ using hsol
  have hcont : ∀ x, ContinuousOn (φ x) (Icc 0 T) := fun x t ht => (hφ x t ht).continuousWithinAt
  have hder : ∀ x, ∀ t ∈ Ico 0 T, HasDerivWithinAt (φ x) (v (φ x t)) (Ici t) t := fun x t ht =>
    (hφ x t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE_of_mem ⟨le_refl t, ht.2⟩) (Icc_subset_Icc_left ht.1))
  have hball : ∀ x ∈ U, ∀ t ∈ Icc 0 T, φ x t ∈ closedBall p₀ (c * T + 1) := by
    intro x hx t ht
    have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := φ x) (C := c) (hcont x) (hder x) (fun s _ => hvc _) t ht
    rw [hφ0, sub_zero] at h1
    have h2 : dist x p₀ ≤ 1 := hx.2
    have h3 : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2 hc.le
    rw [mem_closedBall]
    calc dist (φ x t) p₀ ≤ dist (φ x t) x + dist x p₀ := dist_triangle _ _ _
      _ ≤ c * T + 1 := by rw [dist_eq_norm (φ x t)]; linarith
  have hup : ∀ x ∈ U, ∀ t ∈ Icc 0 T, h x ≤ h (φ x t) := by
    intro x hx
    have hx2 : 2 * η < h x := hx.1
    have hcl : IsClosed ({t | h x ≤ h (φ x t)} ∩ Icc 0 T) := by
      have : ({t | h x ≤ h (φ x t)} ∩ Icc 0 T) = Icc 0 T ∩ (fun t => h (φ x t)) ⁻¹' Ici (h x) := by ext t; simp [and_comm]
      rw [this]
      exact (H.cont.comp_continuousOn (hcont x)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    refine hcl.Icc_subset_of_forall_exists_gt (by simp [hφ0]) fun t ht y hy => ?_
    have ht' : t ∈ Icc 0 T := ⟨ht.2.1, ht.2.2.le⟩
    have h1 : h x ≤ h (φ x t) := ht.1
    have h2 := height_deriv H (γ := φ x) (s := 1) (t := t) (by linarith) (by
      have := hder x t ht.2
      rw [hv1 _ (hball x hx t ht') (by linarith)] at this
      simpa using this)
    have h3 := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t)).1 (h2.mono Ioi_subset_Ici_self)
    have h4 : ∀ᶠ z in 𝓝[>] t, 0 < slope (fun t => h (φ x t)) t z := h3.eventually (lt_mem_nhds one_pos)
    have h5 : ∀ᶠ z in 𝓝[>] t, z ∈ Ioc t y := Ioc_mem_nhdsGT hy
    obtain ⟨z, h6, h7⟩ := (h4.and h5).exists
    refine ⟨z, ?_, h7⟩
    rw [slope_def_field] at h6
    have h8 : 0 < z - t := by linarith [h7.1]
    have h9 := (div_pos_iff_of_pos_right h8).1 h6
    show h x ≤ h (φ x z)
    linarith
  have hIsUp : ∀ x ∈ U, IsUp h T x (φ x) := by
    intro x hx
    have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (φ x) (Complex.I / root h (φ x t)) (Ici t) t := by
      intro t ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      rw [← hv1 _ (hball x hx t ht') (hx.1.le.trans (hup x hx t ht'))]
      exact hder x t ht
    refine ⟨hcont x, hφ0 x, hd, fun t ht => ?_⟩
    have h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => h (φ x t) - t) 0 (Ici t) t := by
      intro t ht
      have h2 := height_deriv H (γ := φ x) (s := 1) (t := t) (by
        have := hup x hx t ⟨ht.1, ht.2.le⟩; have h3 : 2 * η < h x := hx.1; linarith) (by simpa using hd t ht)
      simpa using h2.fun_sub (hasDerivWithinAt_id t _)
    have h2 := constant_of_has_deriv_right_zero ((H.cont.comp_continuousOn (hcont x)).sub continuousOn_id) h1 t ht
    change h (φ x t) - t = h (φ x 0) - 0 at h2
    rw [hφ0] at h2
    linarith
  refine ⟨U, hUn, φ, hIsUp, ?_, ?_⟩
  · have : LipschitzWith ⟨Real.exp (K * T), (Real.exp_pos _).le⟩ fun x => φ x T := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h1 := dist_le_of_trajectories_ODE (v := fun _ => v) (K := K) (fun _ => hK) (hcont x) (hder x) (hcont y) (hder y)
        (δ := dist x y) (by rw [hφ0, hφ0]) T ⟨hT, le_refl _⟩
      rw [sub_zero] at h1
      rw [mul_comm]; exact h1
    exact this.continuous.continuousOn
  · intro x hx γ hγ
    have h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Ici t) t := by
      intro t ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      have hx2 : 2 * η < h x := hx.1
      have h2 := hγ.mem_ball H hc hη hB' (by linarith) t ht'
      have h3 : γ t ∈ closedBall p₀ (c * T + 1) := by
        rw [mem_closedBall] at h2 ⊢
        have h4 : dist x p₀ ≤ 1 := hx.2
        linarith [dist_triangle (γ t) x p₀]
      rw [hv1 _ h3 (by rw [hγ.height t ht']; linarith [ht.1])]
      exact hγ.deriv t ht
    have h2 := dist_le_of_trajectories_ODE (v := fun _ => v) (K := K) (fun _ => hK) hγ.cont h1 (hcont x) (hder x)
        (δ := 0) (by rw [hφ0, hγ.start, dist_self]) T ⟨hT, le_refl _⟩
    rw [zero_mul] at h2
    exact dist_le_zero.1 h2

/-- **The sign function.** `M` is a height, `S` is a set that contains `{h > M}`, and `σ₀` is locally constant with values `±1` on
`S ∩ {h > 0}`. Then there is a locally constant function on `{h > 0}` with values `±1` that agrees with `σ₀` at each point whose ball of
radius `c M` is in `S`, where `f` is large on this ball. -/
theorem exists_sign (H : IsHeight f h) (hB : ∀ η > 0, ∃ c > 0, ∀ p, η ≤ h p → 1 ≤ c ^ 2 * ‖f p‖) {M : ℝ} (hM : 0 < M) (S : Set ℂ)
    (σ₀ : ℂ → ℝ) (hv : ∀ p, σ₀ p = 1 ∨ σ₀ p = -1) (hS : ∀ p, M < h p → p ∈ S)
    (hσ : ∀ p ∈ S, 0 < h p → ∀ᶠ q in 𝓝 p, σ₀ q = σ₀ p) :
    ∃ σ : ℂ → ℝ, (∀ p, σ p = 1 ∨ σ p = -1) ∧ (∀ p, 0 < h p → ∀ᶠ q in 𝓝 p, σ q = σ p) ∧
      (∀ p, 0 < h p → (∃ c > 0, ∀ q ∈ closedBall p (c * M), 0 < h q → q ∈ S ∧ 1 < c ^ 2 * ‖f q‖) → σ p = σ₀ p) ∧
      ∀ c : ℂ, (∀ p, h (p + c) = h p) → (∀ p, σ₀ (p + c) = σ₀ p) → ∀ p, σ (p + c) = σ p := by
  classical
  have key := fun p (hp : 0 < h p) => exists_up H hB hM.le hp
  choose! U hU φ hφ hc hu using key
  let σ : ℂ → ℝ := fun p => if 0 < h p then σ₀ (φ p p M) else 1
  have hin : ∀ p, 0 < h p → p ∈ U p := fun p hp => mem_of_mem_nhds (hU p hp)
  have hMM : ∀ x γ, 0 < h x → IsUp h M x γ → M < h (γ M) := fun x γ hx hγ => by
    rw [hγ.height M ⟨hM.le, le_refl _⟩]; linarith
  refine ⟨σ, fun p => ?_, fun p hp => ?_, fun p hp ⟨c, hc0, hcb⟩ => ?_, fun c h1 h2 p => ?_⟩
  · by_cases hp : 0 < h p
    · simp only [σ, hp, ite_true]; exact hv _
    · simp [σ, hp]
  · have h1 : ∀ᶠ q in 𝓝 p, σ₀ (φ p q M) = σ₀ (φ p p M) := by
      have h2 := hMM p _ hp (hφ p hp p (hin p hp))
      have h3 : ContinuousAt (fun x => φ p x M) p := (hc p hp).continuousAt (hU p hp)
      exact h3.eventually (hσ _ (hS _ h2) (hM.trans h2))
    filter_upwards [h1, hU p hp, H.cont.continuousAt.eventually (lt_mem_nhds hp)] with q h2 h3 h4
    simp only [σ, h4, hp, ite_true]
    rw [hu p hp q h3 _ (hφ q h4 q (hin q h4)), h2]
  · simp only [σ, hp, ite_true]
    have hup := hφ p hp p (hin p hp)
    set γ := φ p p with hγ
    have hball : ∀ t ∈ Icc 0 M, γ t ∈ closedBall p (c * M) := by
      have h1 := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun t => γ t - p) (a := 0) (b := M)
        (f' := fun t => Complex.I / root h (γ t)) (B := fun t => c * t) (B' := fun _ => c) (hup.cont.sub continuousOn_const)
        (fun t ht => by simpa using (hup.deriv t ht).sub_const p) (by simp [hup.start])
        (fun t => by simpa using (hasDerivAt_id t).const_mul c) (fun t ht h2 => by
          have h3 : 0 < h (γ t) := by rw [hup.height t ⟨ht.1, ht.2.le⟩]; linarith [ht.1]
          have h4 : γ t ∈ closedBall p (c * M) := by
            rw [mem_closedBall, dist_eq_norm, h2]; exact mul_le_mul_of_nonneg_left ht.2.le hc0.le
          have h5 := (hcb _ h4 h3).2
          rw [← H.root_sq h3, norm_pow, ← mul_pow] at h5
          have h6 : 1 < c * ‖root h (γ t)‖ := by
            by_contra hcon
            push Not at hcon
            have : (c * ‖root h (γ t)‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hcon
            linarith
          rw [norm_div, Complex.norm_I, div_lt_iff₀ (norm_pos_iff.2 (H.root_ne h3))]; exact h6)
      intro t ht
      rw [mem_closedBall, dist_eq_norm]
      exact (h1 ht).trans (mul_le_mul_of_nonneg_left ht.2 hc0.le)
    have hconst : ∀ t ∈ Icc 0 M, σ₀ (γ t) = σ₀ (γ 0) := by
      have h1 : ContinuousOn (fun t => σ₀ (γ t)) (Icc 0 M) := by
        intro t ht
        have h2 : 0 < h (γ t) := by rw [hup.height t ht]; linarith [ht.1]
        have h3 := (hσ _ (hcb _ (hball t ht) h2).1 h2)
        have h4 : ∀ᶠ s in 𝓝[Icc 0 M] t, σ₀ (γ s) = σ₀ (γ t) := (hup.cont t ht).eventually h3
        exact (tendsto_const_nhds (x := σ₀ (γ t))).congr' (h4.mono fun s hs => hs.symm)
      intro t ht
      exact isPreconnected_Icc.constant_of_mapsTo (T := ({1, -1} : Set ℝ)) (Set.toFinite _).isDiscrete h1 (fun t _ => by simpa using hv (γ t)) ht
        ⟨le_refl _, hM.le⟩
    rw [hconst M ⟨hM.le, le_refl _⟩, hup.start]
  · by_cases hp : 0 < h p
    · have hp' : 0 < h (p + c) := by rw [h1]; exact hp
      simp only [σ, hp, hp', ite_true]
      have hup := hφ p hp p (hin p hp)
      have hr : ∀ z, root h (z + c) = root h z := by
        intro z
        unfold root
        rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := h) (x := z) c]
        simp only [h1]
      have h3 : IsUp h M (p + c) (fun t => φ p p t + c) :=
        ⟨hup.cont.add continuousOn_const, by simp only [hup.start], fun t ht => by
          simp only [hr]; exact (hup.deriv t ht).add_const c, fun t ht => by simp only [h1]; exact hup.height t ht⟩
      rw [← hu (p + c) hp' (p + c) (hin _ hp') _ h3]
      exact h2 _
    · have hp' : ¬ 0 < h (p + c) := by rw [h1]; exact hp
      simp [σ, hp, hp']

end DNPOS
