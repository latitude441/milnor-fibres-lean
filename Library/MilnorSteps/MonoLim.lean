/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.Signs

@[expose] public section

/-!
# Green's formula for the ring cut-off, and the monotone limit

HAND PROOF. (1) The function `eo R` is 1 for `|p| ≤ R`, 0 for `|p|² ≥ 2R²`, and grows with `R`. (2) `sg_meas`: the signed potential `w` and its branch `g` are continuous on the open set `{u > 0}` and 0 outside it, so they are measurable, with `g² = φ` and `|w| = u` there. (3) `cut`: apply Green's formula with the cut-off `η = eo R - eo R⁻¹` if 0 is a pole, and `η = eo R` if not. The support of `η` is compact and has no pole. The gradient of `η` is radial, so the terms with `∇η` are
the integrals of the density `Yd` against the ring weights `rho R` and `rho R⁻¹`. All functions are bounded on the compact set that carries them, so they are integrable. This gives the formula for `∫ η |S - g|²`. (4) `mono_lim`: for `F ≥ 0` the functions `(eo R - ι eo R⁻¹) F` grow with `R` to `F` almost everywhere. If their integrals tend to `L`, monotone convergence shows that `F` is integrable with the integral `L`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

theorem eo_one {R : ℝ} (hR : 0 < R) {p : ℂ} (h : ‖p‖ ≤ R) : eo R p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : ‖p‖ ^ 2 / R ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; gcongr
  linarith

theorem eo_zero {R : ℝ} (hR : 0 < R) {p : ℂ} (h : 2 * R ^ 2 ≤ ‖p‖ ^ 2) : eo R p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 ≤ ‖p‖ ^ 2 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact h
  linarith

theorem eo_mono {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') (p : ℂ) : eo R p ≤ eo R' p := by
  apply Real.smoothTransition.monotone
  have : ‖p‖ ^ 2 / R' ^ 2 ≤ ‖p‖ ^ 2 / R ^ 2 := by gcongr
  linarith

theorem Dg_sub {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (ι : ℝ) (s : ℂ → ℂ) (p : ℂ) :
    Dg (fun q => f q - ι * g q) s p = Dg f s p - ι * Dg g s p := by
  have h1 := (hf.differentiable one_ne_zero p).hasFDerivAt
  have h2 := ((hg.differentiable one_ne_zero p).hasFDerivAt).const_mul ι
  have h3 : fderiv ℝ (fun q => f q - ι * g q) p = fderiv ℝ f p - ι • fderiv ℝ g p := (h1.sub h2).fderiv
  unfold Dg
  rw [h3]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem intK {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ} (hm : AEStronglyMeasurable f volume) {C : ℝ} (hb : ∀ p ∈ K, |f p| ≤ C)
    (h0 : ∀ p, p ∉ K → f p = 0) : Integrable f := by
  have h1 : IntegrableOn f K volume := Measure.integrableOn_of_bounded (M := C) hK.measure_lt_top.ne hm
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun p hp => by rw [Real.norm_eq_abs]; exact hb p hp))
  exact (integrableOn_iff_integrable_of_support_subset fun p hp => by_contra fun h => hp (h0 p h)).1 h1

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

/-- the density of the ring integrals -/
noncomputable def Yd (Pole : Set ℂ) (u : ℂ → ℝ) (σ : ℂ → ℝ) (B S : ℂ → ℂ) (p : ℂ) : ℝ :=
  (sw Pole u σ p - (B p).im) * (p * S p).im - sw Pole u σ p * (p * (sg Pole u σ p - S p)).im

theorem sg_meas (hP : Pot φ Pole u) {σ : ℂ → ℝ}
    (hσ : ∀ p ∈ Up Pole u, (σ p = 1 ∨ σ p = -1) ∧ ∀ᶠ q in 𝓝 p, σ q = σ p) :
    AEStronglyMeasurable (sg Pole u σ) volume ∧ AEStronglyMeasurable (sw Pole u σ) volume ∧
    (∀ p, p ∉ Pole → ‖sg Pole u σ p‖ ^ 2 ≤ ‖φ p‖ ∧ |sw Pole u σ p| ≤ u p) ∧
    ∀ p ∈ Up Pole u, sg Pole u σ p ^ 2 = φ p ∧ DifferentiableAt ℂ (sg Pole u σ) p := by
  classical
  have hU := hP.isOpen
  have h1 : ContinuousOn (fun p => (σ p : ℂ) * gp u p) (Up Pole u) := by
    intro p hp
    obtain ⟨r, hr, G, hG⟩ := hP.pos hp
    have e : (fun p => (σ p : ℂ) * gp u p) =ᶠ[𝓝 p] fun q => (σ p : ℂ) * gp u q := by
      filter_upwards [(hσ p hp).2] with q hq; rw [hq]
    exact ((continuousAt_const.mul (hG p (mem_ball_self hr)).2.2.2.1.continuousAt).congr e.symm).continuousWithinAt
  have h2 : ContinuousOn (fun p => σ p * u p) (Up Pole u) := by
    intro p hp
    have e : (fun p => σ p * u p) =ᶠ[𝓝 p] fun q => σ p * u q := by
      filter_upwards [(hσ p hp).2] with q hq; rw [hq]
    exact ((continuousAt_const.mul (hP.contAt hp.1)).congr e.symm).continuousWithinAt
  have i1 : sg Pole u σ = (Up Pole u).indicator fun p => (σ p : ℂ) * gp u p := by
    funext p; rw [sg, indicator_apply]
  have i2 : sw Pole u σ = (Up Pole u).indicator fun p => σ p * u p := by
    funext p; rw [sw, indicator_apply]
  have hsq : ∀ p ∈ Up Pole u, sg Pole u σ p ^ 2 = φ p := by
    intro p hp
    obtain ⟨r, hr, G, hG⟩ := hP.pos hp
    rw [sg, if_pos hp, mul_pow, (hG p (mem_ball_self hr)).2.2.1]
    rcases (hσ p hp).1 with h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, ?_, fun p hp => ⟨hsq p hp, ?_⟩⟩
  · rw [i1]; exact (aestronglyMeasurable_indicator_iff hU.measurableSet).2 (h1.aestronglyMeasurable hU.measurableSet)
  · rw [i2]; exact (aestronglyMeasurable_indicator_iff hU.measurableSet).2 (h2.aestronglyMeasurable hU.measurableSet)
  · intro p hp
    by_cases h : p ∈ Up Pole u
    · refine ⟨by rw [← norm_pow, hsq p h], ?_⟩
      rw [sw, if_pos h, abs_mul, abs_of_pos h.2]
      rcases (hσ p h).1 with h' | h' <;> rw [h'] <;> simp
    · rw [sg, sw, if_neg h, if_neg h]; simp; exact hP.nonneg hp
  · obtain ⟨r, hr, G, hG⟩ := hP.pos hp
    have e : sg Pole u σ =ᶠ[𝓝 p] fun q => (σ p : ℂ) * gp u q := by
      filter_upwards [(hσ p hp).2, hU.mem_nhds hp] with q hq hq2; rw [sg, if_pos hq2, hq]
    exact ((hG p (mem_ball_self hr)).2.2.2.1.const_mul _).congr_of_eventuallyEq e

/-- Green's formula for one cut-off function -/
theorem cut (hP : Pot φ Pole u) {hole : Prop} [Decidable hole] (hPole : ∀ p, p ∈ Pole ↔ p = 0 ∧ hole) {σ : ℂ → ℝ}
    (hσ : ∀ p ∈ Up Pole u, (σ p = 1 ∨ σ p = -1) ∧ ∀ᶠ q in 𝓝 p, σ q = σ p)
    {B S : ℂ → ℂ} (hBS : ∀ p, p ∉ Pole → HasDerivAt B (S p) p) (hSc : ∀ p, p ∉ Pole → ContinuousAt S p) (hBm : Measurable B) (hSm : Measurable S) {R : ℝ} (hR : 2 ≤ R) :
    Integrable (fun p => (eo R p - (if hole then 1 else 0) * eo R⁻¹ p) * ‖S p - sg Pole u σ p‖ ^ 2) ∧
    ∫ p, (eo R p - (if hole then 1 else 0) * eo R⁻¹ p) * ‖S p - sg Pole u σ p‖ ^ 2 =
      -(∫ p, rho R p * Yd Pole u σ B S p) + (if hole then 1 else 0) * ∫ p, rho R⁻¹ p * Yd Pole u σ B S p := by
  set ι : ℝ := if hole then 1 else 0 with hι
  have hR0 : 0 < R := by linarith
  have hRi : 0 < R⁻¹ := inv_pos.2 hR0
  have hRi1 : R⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hR0 (by norm_num)]; norm_num; exact hR
  let K : Set ℂ := {p | ‖p‖ ≤ 2 * R ∧ (hole → R⁻¹ ≤ ‖p‖)}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0:ℂ) (2 * R)).of_isClosed_subset ?_ fun p hp => mem_closedBall_zero_iff.2 hp.1
    by_cases h : hole
    · simp only [K, h, true_imp_iff]
      exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const continuous_norm)
    · simp only [K, h, false_imp_iff, and_true]
      exact isClosed_le continuous_norm continuous_const
  have hKP : ∀ p ∈ K, p ∉ Pole := by
    intro p hp h
    obtain ⟨h1, h2⟩ := (hPole p).1 h
    have := hp.2 h2; rw [h1, norm_zero] at this; linarith
  obtain ⟨m1, m2, m3, -⟩ := sg_meas hP hσ
  set η : ℂ → ℝ := fun p => eo R p - ι * eo R⁻¹ p with hη
  have hηd : ContDiff ℝ 1 η := (eo_contDiff R).sub (contDiff_const.mul (eo_contDiff R⁻¹))
  have hη0 : ∀ p, p ∉ K → η p = 0 := by
    intro p hp
    simp only [K, mem_setOf_eq, not_and_or, not_le, Classical.not_imp] at hp
    rcases hp with hp | ⟨h, hp⟩
    · have h1 : eo R p = 0 := eo_zero hR0 (by nlinarith)
      have h2 : eo R⁻¹ p = 0 := eo_zero hRi (by
        have : R⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hRi.le (by linarith)
        nlinarith)
      simp only [hη, h1, h2]; simp
    · have h1 : eo R p = 1 := eo_one hR0 (by linarith)
      have h2 : eo R⁻¹ p = 1 := eo_one hRi hp.le
      simp only [hη, h1, h2, hι, if_pos h]; simp
  have hts : tsupport η ⊆ K := closure_minimal (fun p hp => by_contra fun h => hp (hη0 p h)) hK.isClosed
  have hηc : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport _) hts
  have G := green hP hσ hBS hηd hηc (fun p hp => hKP p (hts hp))
  have hρ1 : ∀ p, p ∉ K → rho R p = 0 := by
    intro p hp; by_contra h
    obtain ⟨h1, h2⟩ := rho_supp hR0 h
    exact hp ⟨h2, fun _ => by linarith⟩
  have hρ2 : ∀ p, p ∉ K → rho R⁻¹ p = 0 := by
    intro p hp; by_contra h
    obtain ⟨h1, h2⟩ := rho_supp hRi h
    exact hp ⟨by linarith, fun _ => h1⟩
  have b0 : ∀ {f : ℂ → ℂ}, (∀ p, p ∉ Pole → ContinuousAt f p) → ∃ C, ∀ p ∈ K, ‖f p‖ ≤ C := fun {f} h =>
    hK.exists_bound_of_continuousOn fun p hp => (h p (hKP p hp)).continuousWithinAt
  obtain ⟨CS, hCS⟩ := b0 hSc
  obtain ⟨CB, hCB⟩ := b0 fun p hp => (hBS p hp).continuousAt
  obtain ⟨Cφ, hCφ⟩ := b0 fun p hp => (hP.diff p hp).continuousAt
  obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn (f := u) fun p hp => (hP.contAt (hKP p hp)).continuousWithinAt
  obtain ⟨Cη, hCη⟩ := hK.exists_bound_of_continuousOn hηd.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (rho_cont R).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (rho_cont R⁻¹).continuousOn
  have hsg : ∀ p ∈ K, ‖sg Pole u σ p‖ ≤ |Cφ| + 1 := by
    intro p hp
    have h1 := (m3 p (hKP p hp)).1.trans ((hCφ p hp).trans (le_abs_self _))
    nlinarith [norm_nonneg (sg Pole u σ p), abs_nonneg Cφ]
  have hsw : ∀ p ∈ K, |sw Pole u σ p| ≤ |Cu| := fun p hp =>
    (m3 p (hKP p hp)).2.trans ((le_abs_self _).trans ((hCu p hp).trans (le_abs_self _)))
  have hS' : ∀ p ∈ K, ‖S p‖ ≤ |CS| := fun p hp => (hCS p hp).trans (le_abs_self _)
  have hB' : ∀ p ∈ K, ‖B p‖ ≤ |CB| := fun p hp => (hCB p hp).trans (le_abs_self _)
  have mm : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have aa : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x - y| ≤ X + Y := fun h1 h2 =>
    (abs_sub _ _).trans (add_le_add h1 h2)
  have hY : ∀ p ∈ K, |Yd Pole u σ B S p| ≤ (|Cu| + |CB|) * (2 * R * |CS|) + |Cu| * (2 * R * ((|Cφ| + 1) + |CS|)) := by
    intro p hp
    have hp2 : ‖p‖ ≤ 2 * R := hp.1
    refine aa (mm (aa (hsw p hp) ((Complex.abs_im_le_norm _).trans (hB' p hp))) ?_) (mm (hsw p hp) ?_)
    · refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul]; exact mul_le_mul hp2 (hS' p hp) (norm_nonneg _) (by linarith)
    · refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul hp2 ((norm_sub_le _ _).trans (add_le_add (hsg p hp) (hS' p hp))) (norm_nonneg _) (by linarith)
  have hYm : AEStronglyMeasurable (Yd Pole u σ B S) volume := by
    have x1 : AEStronglyMeasurable S volume := hSm.aestronglyMeasurable
    have x2 : AEStronglyMeasurable B volume := hBm.aestronglyMeasurable
    have x3 : AEStronglyMeasurable (fun p : ℂ => p) volume := aestronglyMeasurable_id
    have im : ∀ {f : ℂ → ℂ}, AEStronglyMeasurable f volume → AEStronglyMeasurable (fun p => (f p).im) volume := fun h =>
      Complex.continuous_im.comp_aestronglyMeasurable h
    exact ((m2.sub (im x2)).mul (im (x3.mul x1))).sub (m2.mul (im (x3.mul (m1.sub x1))))
  have I1 : Integrable fun p => rho R p * Yd Pole u σ B S p :=
    intK hK ((rho_cont R).aestronglyMeasurable.mul hYm) (fun p hp => mm (hC1 p hp) (hY p hp)) fun p hp => by rw [hρ1 p hp, zero_mul]
  have I2 : Integrable fun p => rho R⁻¹ p * Yd Pole u σ B S p :=
    intK hK ((rho_cont R⁻¹).aestronglyMeasurable.mul hYm) (fun p hp => mm (hC2 p hp) (hY p hp)) fun p hp => by rw [hρ2 p hp, zero_mul]
  have I3 : Integrable fun p => η p * ‖S p - sg Pole u σ p‖ ^ 2 := by
    refine intK hK (C := Cη * (|CS| + (|Cφ| + 1)) ^ 2) (hηd.continuous.aestronglyMeasurable.mul ((hSm.aestronglyMeasurable.sub m1).norm.pow 2)) (fun p hp => mm (hCη p hp) ?_) fun p hp => by rw [hη0 p hp, zero_mul]
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hS' p hp) (hsg p hp))
  refine ⟨I3, ?_⟩
  have form : ∀ p, ((B p).im - 2 * sw Pole u σ p) * Dg η S p + sw Pole u σ p * Dg η (sg Pole u σ) p + η p * ‖S p - sg Pole u σ p‖ ^ 2 =
      (rho R p * Yd Pole u σ B S p - ι * (rho R⁻¹ p * Yd Pole u σ B S p)) + η p * ‖S p - sg Pole u σ p‖ ^ 2 := by
    intro p
    rw [hη, Dg_sub (eo_contDiff R) (eo_contDiff R⁻¹), Dg_sub (eo_contDiff R) (eo_contDiff R⁻¹), Dg_eo, Dg_eo, Dg_eo, Dg_eo, Yd, mul_sub p, Complex.sub_im]
    ring
  rw [integral_congr_ae (Eventually.of_forall form)] at G
  have G' : (∫ p, (rho R p * Yd Pole u σ B S p - ι * (rho R⁻¹ p * Yd Pole u σ B S p))) + ∫ p, η p * ‖S p - sg Pole u σ p‖ ^ 2 = 0 := by
    have I4 : Integrable fun p => rho R p * Yd Pole u σ B S p - ι * (rho R⁻¹ p * Yd Pole u σ B S p) := I1.sub (I2.const_mul ι)
    rw [← integral_add I4 I3]; exact G
  rw [integral_sub I1 (I2.const_mul ι), integral_const_mul] at G'
  show ∫ p, η p * ‖S p - sg Pole u σ p‖ ^ 2 = _
  linarith

/-- the monotone limit -/
theorem mono_lim {F : ℂ → ℝ} (hF0 : ∀ p, 0 ≤ F p) (hFm : AEStronglyMeasurable F volume) {ι : ℝ} (hι : ι = 0 ∨ ι = 1)
    (hi : ∀ R : ℝ, 2 ≤ R → Integrable fun p => (eo R p - ι * eo R⁻¹ p) * F p) {L : ℝ}
    (hL : Tendsto (fun R : ℝ => ∫ p, (eo R p - ι * eo R⁻¹ p) * F p) atTop (𝓝 L)) : Integrable F ∧ ∫ p, F p = L := by
  let f : ℕ → ℂ → ℝ := fun k p => (eo ((k:ℝ) + 2) p - ι * eo ((k:ℝ) + 2)⁻¹ p) * F p
  have hk : ∀ k : ℕ, (2:ℝ) ≤ (k:ℝ) + 2 := fun k => by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hηnn : ∀ (R : ℝ), 2 ≤ R → ∀ p, 0 ≤ eo R p - ι * eo R⁻¹ p := by
    intro R hR p
    have h1 : eo R⁻¹ p ≤ eo R p := eo_mono (by positivity) (by
      have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) p
    have h2 : 0 ≤ eo R p := Real.smoothTransition.nonneg _
    rcases hι with h | h <;> rw [h] <;> linarith
  have hf0 : ∀ k p, 0 ≤ f k p := fun k p => mul_nonneg (hηnn _ (hk k) p) (hF0 p)
  have hmono : ∀ p, Monotone fun k => f k p := by
    intro p a b hab
    refine mul_le_mul_of_nonneg_right ?_ (hF0 p)
    have hab' : (a:ℝ) + 2 ≤ (b:ℝ) + 2 := by have : (a:ℝ) ≤ b := by exact_mod_cast hab
                                            linarith
    have h1 := eo_mono (by have := hk a; linarith) hab' p
    have h2 : eo ((b:ℝ) + 2)⁻¹ p ≤ eo ((a:ℝ) + 2)⁻¹ p := eo_mono (by have := hk b; positivity) (inv_anti₀ (by have := hk a; linarith) hab') p
    rcases hι with h | h <;> rw [h] <;> linarith
  have hT : Tendsto (fun k : ℕ => (k:ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : ∀ p, p ≠ 0 → Tendsto (fun k => f k p) atTop (𝓝 (F p)) := by
    intro p hp
    refine tendsto_const_nhds.congr' ?_
    have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
    filter_upwards [hT.eventually (eventually_ge_atTop ‖p‖), hT.eventually (eventually_ge_atTop (2 / ‖p‖))] with k h1 h2
    have hk0 : (0:ℝ) < (k:ℝ) + 2 := by have := hk k; linarith
    have a1 : eo ((k:ℝ) + 2) p = 1 := eo_one hk0 h1
    have a2 : eo ((k:ℝ) + 2)⁻¹ p = 0 := eo_zero (by positivity) (by
      rw [div_le_iff₀ hn] at h2
      have h3 : 2 * ((k:ℝ) + 2)⁻¹ ≤ ‖p‖ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hk0]; linarith
      have h4 : 0 < ((k:ℝ) + 2)⁻¹ := by positivity
      nlinarith)
    simp only [f, a1, a2]; ring
  have hae : ∀ᵐ p : ℂ, p ≠ 0 := by simpa using (Measure.ae_ne volume (0:ℂ))
  have LT := lintegral_tendsto_of_tendsto_of_monotone (μ := volume) (f := fun k p => ENNReal.ofReal (f k p)) (F := fun p => ENNReal.ofReal (F p))
    (fun k => (hi _ (hk k)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun p a b hab => ENNReal.ofReal_le_ofReal (hmono p hab))
    (hae.mono fun p hp => (ENNReal.continuous_ofReal.tendsto _).comp (hlim p hp))
  have LT2 : Tendsto (fun k : ℕ => ∫⁻ p, ENNReal.ofReal (f k p)) atTop (𝓝 (ENNReal.ofReal L)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (hL.comp hT)
    refine h1.congr fun k => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hi _ (hk k)) (Eventually.of_forall (hf0 k))
  have hEq : ∫⁻ p, ENNReal.ofReal (F p) = ENNReal.ofReal L := tendsto_nhds_unique LT LT2
  have hL0 : 0 ≤ L := ge_of_tendsto' (hL.comp hT) fun k => integral_nonneg (hf0 k)
  have hInt : Integrable F := by
    refine ⟨hFm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0), hEq]; exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm, hEq, ENNReal.toReal_ofReal hL0]

end PLZ1
