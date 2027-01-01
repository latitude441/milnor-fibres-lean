/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ImEqOfReal

@[expose] public section

/-!
# Vertical trajectories of a potential, and the signs on `{u > 0}`

HAND PROOF. Let `u` be a potential of `φ`: locally `u = |Im G|` with `G'² = φ`. (1) On the open set `{u > 0}` there is a branch `g₊` of the root of `φ` whose local primitive has the imaginary part `u` (`Pot.pos`). (2) Let `Y = χ(u) i / g₊` with a cut-off `χ` that is 0 for `u ≤ c/2` and 1 for `u ≥ 3c/4`, and `Y = 0` outside `{u > 0}`. The bounds `Bnd` for `φ` and `φ'` where `u ≥ c/2`, and at the poles, show that `Y` is bounded and differentiable with a bounded derivative, so it is a Lipschitz map (`Y_deriv`). So the trajectories exist for all times. (3) A trajectory does not meet a pole, by uniqueness, because
`Y = 0` there. If it starts with `u ≥ c`, then `u` grows with speed 1 along it (`Traj.u_eq`): locally the primitive of `g₊` grows by `i t`. (4) `Traj.stay`: let `H` be the given primitive on the end region `E`. Along the trajectory `H` moves with speed 1, so a trajectory that starts in `E` with `|H|` large stays in `E` for a bounded time. (5) `exists_sign`: from `p` with `u(p) > 0` follow the trajectory for the time `M₀`. Then `u ≥ M₀`, so its end is in `E`, and `Im H = ± u ≠ 0` there. Let `σ(p)` be this sign. The end depends continuously on `p`, so `σ` is locally constant. If `p` itself is far out in `E`, the
trajectory stays in `E`, and `Im H` is not 0 along it, so the sign is that of `Im H(p)`.

FIDELITY. The file is a support file for the lemma on the half planes in Section 8 (Lemma 8.8), part on the signs. The printed statement is in the folder `MilnorFibres/`.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

open scoped Interval NNReal

/-- `v ↦ Im (c v)` -/
noncomputable def imL (c : ℂ) : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)

@[simp] theorem imL_apply (c v : ℂ) : imL c v = (c * v).im := rfl

theorem hasFDerivAt_im {G : ℂ → ℂ} {c p : ℂ} (h : HasDerivAt G c p) :
    HasFDerivAt (fun q => (G q).im) (imL c) p := by
  have h1 : HasFDerivAt G ((ContinuousLinearMap.mul ℝ ℂ) c) p := by
    refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext <;> simp [mul_comm]
  exact Complex.imCLM.hasFDerivAt.comp p h1

/-- the branch `g₊` of `φ^(1/2)` with `dF = g₊ dp` and `Im F = u` -/
noncomputable def gp (u : ℂ → ℝ) (p : ℂ) : ℂ := ((fderiv ℝ u p I : ℝ) : ℂ) + I * ((fderiv ℝ u p 1 : ℝ) : ℂ)

theorem gp_eq {u : ℂ → ℝ} {G : ℂ → ℂ} {c p : ℂ} (h : HasDerivAt G c p)
    (hu : u =ᶠ[𝓝 p] fun q => (G q).im) : gp u p = c ∧ HasFDerivAt u (imL c) p := by
  have h1 := (hasFDerivAt_im h).congr_of_eventuallyEq hu
  refine ⟨?_, h1⟩
  rw [gp, h1.fderiv]
  apply Complex.ext <;> simp

/-- the open set `{u > 0}` -/
def Up (Pole : Set ℂ) (u : ℂ → ℝ) : Set ℂ := {p | p ∉ Pole ∧ 0 < u p}

variable {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ}

theorem Pot.nonneg (h : Pot φ Pole u) {p : ℂ} (hp : p ∉ Pole) : 0 ≤ u p := by
  by_cases h0 : φ p = 0
  · exact (h.zero p hp h0).1.ge
  · obtain ⟨r, hr, G, γ, hG⟩ := h.loc p hp h0
    rw [(hG p (mem_ball_self hr)).2.2.2.2.2]; exact abs_nonneg _

theorem Pot.contAt (h : Pot φ Pole u) {p : ℂ} (hp : p ∉ Pole) : ContinuousAt u p := by
  by_cases h0 : φ p = 0
  · exact (h.zero p hp h0).2
  · obtain ⟨r, hr, G, γ, hG⟩ := h.loc p hp h0
    have h1 : u =ᶠ[𝓝 p] fun q => |(G q).im| := by
      filter_upwards [ball_mem_nhds p hr] with q hq using (hG q hq).2.2.2.2.2
    refine ContinuousAt.congr ?_ h1.symm
    exact (Complex.continuous_im.continuousAt.comp (hG p (mem_ball_self hr)).2.2.1.continuousAt).abs

theorem Pot.ne_zero (h : Pot φ Pole u) {p : ℂ} (hp : p ∈ Up Pole u) : φ p ≠ 0 := fun h0 => by
  have := (h.zero p hp.1 h0).1; have := hp.2; linarith

theorem Pot.isOpen (h : Pot φ Pole u) : IsOpen (Up Pole u) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have e1 : ∀ᶠ p in 𝓝 p, p ∈ Poleᶜ := h.closed.isOpen_compl.mem_nhds hp.1
  filter_upwards [e1, (h.contAt hp.1).eventually (lt_mem_nhds hp.2)] with q h1 h2 using ⟨h1, h2⟩

/-- on `{u > 0}` the function `u` is locally the imaginary part of a primitive of `g₊` -/
theorem Pot.pos (h : Pot φ Pole u) {p₀ : ℂ} (hp : p₀ ∈ Up Pole u) :
    ∃ r > 0, ∃ G : ℂ → ℂ, ∀ p ∈ ball p₀ r, p ∈ Up Pole u ∧ HasDerivAt G (gp u p) p ∧ gp u p ^ 2 = φ p ∧
      DifferentiableAt ℂ (gp u) p ∧ u p = (G p).im ∧ HasFDerivAt u (imL (gp u p)) p := by
  obtain ⟨r, hr, G, γ, hG⟩ := h.loc p₀ hp.1 (h.ne_zero hp)
  have h0 := (hG p₀ (mem_ball_self hr)).2.2.2.2.2
  have hne : (G p₀).im ≠ 0 := fun hh => by rw [hh, abs_zero] at h0; have := hp.2; linarith
  obtain ⟨e, he, he2, hepos⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e ^ 2 = 1 ∧ 0 < e * (G p₀).im := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨-1, Or.inr rfl, by norm_num, by linarith⟩
    · exact ⟨1, Or.inl rfl, by norm_num, by linarith⟩
  have hc : ContinuousAt (fun q => e * (G q).im) p₀ := continuousAt_const.mul
    (Complex.continuous_im.continuousAt.comp (hG p₀ (mem_ball_self hr)).2.2.1.continuousAt)
  obtain ⟨r', hr', hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hc.eventually (lt_mem_nhds hepos)).and ((h.isOpen.mem_nhds hp : ∀ᶠ q in 𝓝 p₀, q ∈ Up Pole u)))
  set ρ := min r r' with hρ
  have hu : ∀ p ∈ ball p₀ ρ, u p = ((e : ℂ) * G p).im := by
    intro p hp
    have h1 := (hb p (ball_subset_ball (min_le_right _ _) hp)).1
    rw [(hG p (ball_subset_ball (min_le_left _ _) hp)).2.2.2.2.2, Complex.re_ofReal_mul |> fun _ => Complex.im_ofReal_mul]
    rcases he with rfl | rfl
    · rw [one_mul] at h1 ⊢; exact abs_of_pos h1
    · have : (G p).im < 0 := by linarith
      rw [abs_of_neg this]; ring
  have hd : ∀ p ∈ ball p₀ ρ, HasDerivAt (fun q => (e : ℂ) * G q) (e * γ p) p := fun p hp =>
    (hG p (ball_subset_ball (min_le_left _ _) hp)).2.2.1.const_mul _
  have hgp : ∀ p ∈ ball p₀ ρ, gp u p = e * γ p ∧ HasFDerivAt u (imL (e * γ p)) p := fun p hp =>
    gp_eq (hd p hp) (by filter_upwards [isOpen_ball.mem_nhds hp] with q hq using hu q hq)
  refine ⟨ρ, by positivity, fun q => (e : ℂ) * G q, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hG p (ball_subset_ball (min_le_left _ _) hp)
  refine ⟨(hb p (ball_subset_ball (min_le_right _ _) hp)).2, by rw [(hgp p hp).1]; exact hd p hp, ?_, ?_, hu p hp,
    by rw [(hgp p hp).1]; exact (hgp p hp).2⟩
  · rw [(hgp p hp).1, mul_pow, a4]
    have : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he2
    rw [this, one_mul]
  · have : gp u =ᶠ[𝓝 p] fun q => (e : ℂ) * γ q := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq using (hgp q hq).1
    exact (a5.const_mul _).congr_of_eventuallyEq this

/-- Growth of `φ` where `u ≥ c`, and at the poles. -/
structure Bnd (φ : ℂ → ℂ) (Pole : Set ℂ) (u : ℂ → ℝ) : Prop where
  low : ∀ c > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ p, p ∉ Pole → c ≤ u p → 1 ≤ K * ‖φ p‖ ∧ ‖deriv φ p‖ ^ 2 ≤ K * ‖φ p‖ ^ 3
  pole : ∀ q ∈ Pole, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 q, p ≠ q → 1 ≤ C * ‖p - q‖ ^ 4 * ‖φ p‖

theorem st_deriv_bdd : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |deriv Real.smoothTransition x| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun x => ?_⟩
  by_cases h : x ∈ Icc (0:ℝ) 1
  · exact (hD x h).trans (le_max_left _ _)
  · have : deriv Real.smoothTransition x = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (mem_Iio.1 hy).le
        rw [this.deriv_eq]; simp
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (mem_Ioi.1 hy).le
        rw [this.deriv_eq]; simp
    rw [this, abs_zero]; exact le_max_right _ _

/-- the cut-off in the values of `u` -/
noncomputable def chi (c v : ℝ) : ℝ := Real.smoothTransition (4 * v / c - 2)

theorem chi_zero {c v : ℝ} (hc : 0 < c) (h : v ≤ c / 2) : chi c v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_iff₀ hc]; linarith

theorem chi_one {c v : ℝ} (hc : 0 < c) (h : 3 * c / 4 ≤ v) : chi c v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith

theorem chi_le (c v : ℝ) : |chi c v| ≤ 1 := by
  unfold chi; rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem chi_hasDerivAt (c v : ℝ) :
    HasDerivAt (chi c) (deriv Real.smoothTransition (4 * v / c - 2) * (4 / c)) v := by
  have h1 : HasDerivAt (fun v : ℝ => 4 * v / c - 2) (4 / c) v := by
    simpa using (((hasDerivAt_id v).const_mul 4).div_const c).sub_const 2
  exact (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp v h1

open Classical in
/-- the vertical vector field `i / g₊`, cut off where `u` is small -/
noncomputable def Y (Pole : Set ℂ) (u : ℂ → ℝ) (c : ℝ) (p : ℂ) : ℂ :=
  if p ∈ Up Pole u then (chi c (u p) : ℂ) * (I / gp u p) else 0

theorem Y_deriv (h : Pot φ Pole u) (hB : Bnd φ Pole u) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ≥0, ∃ L : ℝ≥0, LipschitzWith K (Y Pole u c) ∧ ∀ p, ‖Y Pole u c p‖ ≤ L := by
  obtain ⟨K, hK0, hK⟩ := hB.low (c/2) (by linarith)
  obtain ⟨D, hD0, hD⟩ := st_deriv_bdd
  have hbdd : ∀ p, ‖Y Pole u c p‖ ≤ Real.sqrt K := by
    intro p
    by_cases hp : p ∈ Up Pole u
    · rw [Y, if_pos hp]
      by_cases hu : u p ≤ c / 2
      · rw [chi_zero hc hu]; simp
      obtain ⟨r, hr, G, hG⟩ := h.pos hp
      have h2 := (hG p (mem_ball_self hr)).2.2.1
      have h3 := (hK p hp.1 (not_le.1 hu).le).1
      have hg : gp u p ≠ 0 := fun hh => h.ne_zero hp (by rw [← h2, hh]; simp)
      have hgn := norm_pos_iff.2 hg
      rw [norm_mul, Complex.norm_real, norm_div, Complex.norm_I]
      have h4 : 1 / ‖gp u p‖ ≤ Real.sqrt K := by
        apply Real.le_sqrt_of_sq_le
        rw [div_pow, one_pow, div_le_iff₀ (by positivity), ← norm_pow, h2]; exact h3
      calc _ ≤ 1 * (1 / ‖gp u p‖) := mul_le_mul_of_nonneg_right (chi_le _ _) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact h4
    · rw [Y, if_neg hp, norm_zero]; exact Real.sqrt_nonneg _
  have hder : ∀ p, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (Y Pole u c) L p ∧ ‖L‖ ≤ D * (4 / c) + Real.sqrt K := by
    intro p
    have triv : (Y Pole u c =ᶠ[𝓝 p] fun _ => 0) → ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (Y Pole u c) L p ∧ ‖L‖ ≤ D * (4 / c) + Real.sqrt K :=
      fun he => ⟨0, (hasFDerivAt_const (0:ℂ) p).congr_of_eventuallyEq he, by rw [norm_zero]; positivity⟩
    by_cases hpP : p ∈ Pole
    · obtain ⟨C, hC0, hC⟩ := hB.pole p hpP
      refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
      have : (Y Pole u c) =O[𝓝 p] fun q => ‖q - p‖ ^ 2 := by
        refine Asymptotics.IsBigO.of_bound (Real.sqrt C) ?_
        filter_upwards [hC] with q hq
        by_cases hqp : q = p
        · subst hqp; rw [Y, if_neg (fun hh => hh.1 hpP)]; simp
        by_cases hqU : q ∈ Up Pole u
        · obtain ⟨r, hr, G, hG⟩ := h.pos hqU
          have h2 := (hG q (mem_ball_self hr)).2.2.1
          have hg : gp u q ≠ 0 := fun hh => h.ne_zero hqU (by rw [← h2, hh]; simp)
          have hgn := norm_pos_iff.2 hg
          have h3 := hq hqp
          rw [Y, if_pos hqU, norm_mul, Complex.norm_real, norm_div, Complex.norm_I, norm_pow, norm_norm]
          have h4 : 1 / ‖gp u q‖ ≤ Real.sqrt C * ‖q - p‖ ^ 2 := by
            have h5 : Real.sqrt C * ‖q - p‖ ^ 2 = Real.sqrt (C * ‖q - p‖ ^ 4) := by
              rw [Real.sqrt_mul hC0, show ‖q - p‖ ^ 4 = (‖q - p‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
            rw [h5]
            apply Real.le_sqrt_of_sq_le
            rw [div_pow, one_pow, div_le_iff₀ (by positivity), ← norm_pow (gp u q) 2, h2]; exact h3
          calc _ ≤ 1 * (1 / ‖gp u q‖) := mul_le_mul_of_nonneg_right (chi_le _ _) (by positivity)
            _ ≤ _ := by rw [one_mul]; exact h4
        · rw [Y, if_neg hqU, norm_zero]; positivity
      exact this.hasFDerivAt (by norm_num)
    by_cases hu : u p < c / 2
    · apply triv
      filter_upwards [(h.contAt hpP).eventually (gt_mem_nhds hu)] with q hq
      by_cases hqU : q ∈ Up Pole u
      · rw [Y, if_pos hqU, chi_zero hc (le_of_lt hq)]; simp
      · rw [Y, if_neg hqU]
    have hpU : p ∈ Up Pole u := ⟨hpP, by linarith [not_lt.1 hu]⟩
    obtain ⟨r, hr, G, hG⟩ := h.pos hpU
    obtain ⟨-, a2, a3, a4, a5, a6⟩ := hG p (mem_ball_self hr)
    have hg : gp u p ≠ 0 := fun hh => h.ne_zero hpU (by rw [← a3, hh]; simp)
    have hgn := norm_pos_iff.2 hg
    obtain ⟨b1, b2⟩ := hK p hpP (not_lt.1 hu)
    have hY : Y Pole u c =ᶠ[𝓝 p] fun q => (chi c (u q) : ℂ) * (I / gp u q) := by
      filter_upwards [h.isOpen.mem_nhds hpU] with q hq
      rw [Y, if_pos hq]
    have hφ' : 2 * gp u p * deriv (gp u) p = deriv φ p := by
      have e1 : (fun q => gp u q ^ 2) =ᶠ[𝓝 p] φ := by
        filter_upwards [ball_mem_nhds p hr] with q hq using (hG q hq).2.2.1
      rw [← e1.deriv_eq]
      have := (a4.hasDerivAt.pow 2).deriv
      rw [show (fun q => gp u q ^ 2) = (gp u) ^ 2 from rfl, this]; push_cast; ring
    set d := deriv (gp u) p with hd
    have h1 : HasDerivAt (fun q => I / gp u q) (-(I * d) / gp u p ^ 2) p := by
      have := (hasDerivAt_const p I).div a4.hasDerivAt hg
      convert this using 1; simp [hd]
    have h1' : HasFDerivAt (fun q => I / gp u q) (ContinuousLinearMap.mul ℝ ℂ (-(I * d) / gp u p ^ 2)) p := by
      refine (h1.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
      ext <;> simp [mul_comm]
    set e := deriv Real.smoothTransition (4 * u p / c - 2) * (4 / c) with he
    have h2 : HasFDerivAt (fun q => (chi c (u q) : ℂ)) (Complex.ofRealCLM.comp (e • imL (gp u p))) p := by
      have := (chi_hasDerivAt c (u p)).comp_hasFDerivAt p a6
      exact Complex.ofRealCLM.hasFDerivAt.comp p this
    refine ⟨_, (h2.mul h1').congr_of_eventuallyEq hY, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have c1 : ‖(-(I * d) / gp u p ^ 2)‖ ≤ Real.sqrt K := by
      rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_pow]
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h5 : ‖deriv φ p‖ = 2 * ‖gp u p‖ * ‖d‖ := by rw [← hφ']; simp
      rw [h5, ← a3, norm_pow] at b2
      have h6 : ‖gp u p‖ ^ 2 * (4 * ‖d‖ ^ 2) ≤ ‖gp u p‖ ^ 2 * (K * (‖gp u p‖ ^ 2) ^ 2) := by nlinarith
      have h7 := le_of_mul_le_mul_left h6 (by positivity)
      nlinarith [sq_nonneg ‖d‖]
    have c2 : |e| ≤ D * (4 / c) := by
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < 4 / c)]
      exact mul_le_mul_of_nonneg_right (hD _) (by positivity)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', imL_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, add_comm]
    refine add_le_add ?_ ?_
    · rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have c3 : |(gp u p * v).im| ≤ ‖gp u p‖ * ‖v‖ := (Complex.abs_im_le_norm _).trans (norm_mul _ _).le
      calc 1 / ‖gp u p‖ * (|e| * |(gp u p * v).im|) ≤ 1 / ‖gp u p‖ * (D * (4 / c) * (‖gp u p‖ * ‖v‖)) := by gcongr
        _ = D * (4 / c) * ‖v‖ := by field_simp
    · rw [norm_mul, norm_mul, Complex.norm_real]
      calc _ ≤ 1 * (Real.sqrt K * ‖v‖) := by gcongr; exact chi_le _ _
        _ = _ := one_mul _
  refine ⟨⟨D * (4 / c) + Real.sqrt K, by positivity⟩, ⟨Real.sqrt K, by positivity⟩, ?_, hbdd⟩
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun p => ?_) (fun p => ?_)
  · obtain ⟨L, hL, -⟩ := hder p; exact hL.differentiableAt
  · obtain ⟨L, hL, hL2⟩ := hder p; rw [hL.fderiv]; exact hL2

/-- a trajectory of `Y` on `[0,T]` -/
def Traj (Pole : Set ℂ) (u : ℂ → ℝ) (c T : ℝ) (p : ℂ) (γ : ℝ → ℂ) : Prop :=
  γ 0 = p ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (Y Pole u c (γ t)) (Icc 0 T) t

theorem exists_traj (h : Pot φ Pole u) (hB : Bnd φ Pole u) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 ≤ T) (p : ℂ) :
    ∃ γ, Traj Pole u c T p γ := by
  obtain ⟨K, L, hK, hL⟩ := Y_deriv h hB hc
  have hPL : IsPicardLindelof (fun _ : ℝ => Y Pole u c) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ p
      (L * ⟨T, hT⟩) 0 L K := by
    refine ⟨fun t _ => hK.lipschitzOnWith, fun x _ => continuousOn_const, fun t _ x _ => hL x, ?_⟩
    simp only [sub_zero, NNReal.coe_zero]
    rw [max_eq_left (by simpa using hT)]
    exact le_of_eq rfl
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem Traj.cont {c T : ℝ} {p : ℂ} {γ : ℝ → ℂ} (h : Traj Pole u c T p γ) : ContinuousOn γ (Icc 0 T) :=
  fun t ht => (h.2 t ht).continuousWithinAt

/-- a trajectory never meets a pole -/
theorem Traj.notMem (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {c T : ℝ} (hc : 0 < c) {p : ℂ} {γ : ℝ → ℂ}
    (h : Traj Pole u c T p γ) (hp : p ∉ Pole) : ∀ t ∈ Icc 0 T, γ t ∉ Pole := by
  intro t ht hh
  obtain ⟨K, L, hK, hL⟩ := Y_deriv hP hB hc
  have h0 : Y Pole u c (γ t) = 0 := by rw [Y, if_neg]; exact fun h => h.1 hh
  have := ODE_solution_unique_of_mem_Icc_left (v := fun _ => Y Pole u c) (s := fun _ => univ) (K := K)
    (f := γ) (g := fun _ => γ t) (a := 0) (b := t) (fun _ _ => hK.lipschitzOnWith)
    (h.cont.mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs => ((h.2 s ⟨hs.1.le, hs.2.trans ht.2⟩).mono (Icc_subset_Icc le_rfl ht.2)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem hs)) (fun _ _ => mem_univ _) continuousOn_const
    (fun s hs => by simp only [h0]; exact hasDerivWithinAt_const _ _ _) (fun _ _ => mem_univ _) rfl
  have h1 := this ⟨le_rfl, ht.1⟩
  simp only [h.1] at h1
  exact hp (h1 ▸ hh)

/-- along a trajectory `u` grows with speed one -/
theorem Traj.u_eq (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {c T : ℝ} (hc : 0 < c) {p : ℂ} {γ : ℝ → ℂ}
    (h : Traj Pole u c T p γ) (hp : p ∉ Pole) (hu : c ≤ u p) : ∀ t ∈ Icc 0 T, u (γ t) = u p + t := by
  have hnp := h.notMem hP hB hc hp
  by_cases hT : 0 ≤ T
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) hT
  have hcont : ContinuousOn (fun t => u (γ t)) (Icc 0 T) := fun t ht =>
    (hP.contAt (hnp t ht)).comp_continuousWithinAt (h.cont t ht)
  have key : Icc 0 T ⊆ {t | u (γ t) = u p + t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp [h.1]) ?_
    · have : {t | u (γ t) = u p + t} ∩ Icc 0 T = Icc 0 T ∩ (fun t => u (γ t) - (u p + t)) ⁻¹' {0} := by
        ext t; simp [and_comm, sub_eq_zero]
      rw [this]
      exact (hcont.sub (by fun_prop)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    · rintro t ⟨ht1, ht2⟩ y hy
      have ht1 : u (γ t) = u p + t := ht1
      have hut : 3 * c / 4 < u (γ t) := by rw [ht1]; linarith [ht2.1]
      have ev : ∀ᶠ s in 𝓝[Icc 0 T] t, 3 * c / 4 < u (γ s) :=
        (hcont t ⟨ht2.1, ht2.2.le⟩).eventually (lt_mem_nhds hut)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
      obtain ⟨ε, hε, hev⟩ := ev
      set z := min (min y T) (t + ε / 2) with hz
      have htz : t < z := lt_min (lt_min hy ht2.2) (by linarith)
      have hzT : z ≤ T := (min_le_left _ _).trans (min_le_right _ _)
      have hin : ∀ s ∈ Icc t z, 3 * c / 4 < u (γ s) := fun s hs => by
        refine hev ?_ ⟨ht2.1.trans hs.1, hs.2.trans hzT⟩
        have := hs.2.trans (min_le_right _ _)
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith
      have hder : ∀ s ∈ Ico t z, HasDerivWithinAt (fun s => u (γ s) - s) 0 (Ici s) s := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨ht2.1.trans hs.1, hs.2.le.trans hzT⟩
        have hus := hin s ⟨hs.1, hs.2.le⟩
        have hU : γ s ∈ Up Pole u := ⟨hnp s hsT, by linarith⟩
        obtain ⟨r, hr, G, hG⟩ := hP.pos hU
        obtain ⟨-, a2, a3, a4, a5, a6⟩ := hG _ (mem_ball_self hr)
        have hg : gp u (γ s) ≠ 0 := fun hh => hP.ne_zero hU (by rw [← a3, hh]; simp)
        have h1 : HasDerivWithinAt γ (Y Pole u c (γ s)) (Ici s) s :=
          (h.2 s hsT).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hsT.1, hs.2.trans_le hzT⟩)
        have h2 := a6.comp_hasDerivWithinAt s h1
        have h3 : imL (gp u (γ s)) (Y Pole u c (γ s)) = 1 := by
          rw [Y, if_pos hU, chi_one hc hus.le, imL_apply]
          rw [show gp u (γ s) * (((1:ℝ):ℂ) * (I / gp u (γ s))) = I by push_cast; field_simp]; simp
        rw [h3] at h2
        have h4 := h2.sub (hasDerivWithinAt_id s _)
        rw [sub_self] at h4; exact h4
      have := constant_of_has_deriv_right_zero (f := fun s => u (γ s) - s) (a := t) (b := z)
        ((hcont.mono (Icc_subset_Icc ht2.1 hzT)).sub continuousOn_id) hder z ⟨htz.le, le_rfl⟩
      refine ⟨z, ?_, htz, (min_le_left _ _).trans (min_le_left _ _)⟩
      show u (γ z) = u p + z
      have this' : u (γ z) - z = u (γ t) - t := this
      linarith
  exact key

/-- A neighbourhood `E` of the ends, with one function `H` such that `H' ^ 2 = φ` and `u = |Im H|` there. -/
structure Ends (Pole : Set ℂ) (u : ℂ → ℝ) (E : Set ℂ) (H : ℂ → ℂ) (M₀ M₁ : ℝ) : Prop where
  open_ : IsOpen E
  sub : ∀ p ∈ E, p ∉ Pole
  diff : ∀ p ∈ E, ∃ c, HasDerivAt H c p
  abs : ∀ p ∈ E, u p = |(H p).im|
  pos : 0 < M₀
  high : ∀ p, p ∉ Pole → M₀ ≤ u p → p ∈ E
  far : ∀ p, p ∉ Pole → p ∈ closure {q ∈ E | M₁ ≤ ‖H q‖} → p ∈ E

theorem Ends.deriv_eq (hP : Pot φ Pole u) {E : Set ℂ} {H : ℂ → ℂ} {M₀ M₁ : ℝ} (hE : Ends Pole u E H M₀ M₁)
    {p : ℂ} (hp : p ∈ E) (hu : 0 < u p) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * u p = (H p).im ∧ HasDerivAt H (e * gp u p) p := by
  obtain ⟨c, hc⟩ := hE.diff p hp
  have h1 := hE.abs p hp
  have hne : (H p).im ≠ 0 := fun hh => by rw [hh, abs_zero] at h1; linarith
  have hcont : ContinuousAt (fun q => (H q).im) p := Complex.continuous_im.continuousAt.comp hc.continuousAt
  rcases lt_or_gt_of_ne hne with h2 | h2
  · refine ⟨-1, Or.inr rfl, by rw [h1, abs_of_neg h2]; ring, ?_⟩
    have : u =ᶠ[𝓝 p] fun q => (-H q).im := by
      filter_upwards [hcont.eventually (gt_mem_nhds h2), hE.open_.mem_nhds hp] with q hq hq2
      rw [hE.abs q hq2, abs_of_neg hq, neg_im]
    rw [(gp_eq hc.neg this).1]; simpa using hc
  · refine ⟨1, Or.inl rfl, by rw [h1, abs_of_pos h2]; ring, ?_⟩
    have : u =ᶠ[𝓝 p] fun q => (H q).im := by
      filter_upwards [hcont.eventually (lt_mem_nhds h2), hE.open_.mem_nhds hp] with q hq hq2
      rw [hE.abs q hq2, abs_of_pos hq]
    rw [(gp_eq hc this).1]; simpa using hc

/-- a trajectory that starts far out in `E` stays in `E` -/
theorem Traj.stay (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {E : Set ℂ} {H : ℂ → ℂ} {M₀ M₁ : ℝ}
    (hE : Ends Pole u E H M₀ M₁) {c T : ℝ} (hc : 0 < c) {p : ℂ} {γ : ℝ → ℂ}
    (h : Traj Pole u c T p γ) (hp : p ∈ E) (hu : c ≤ u p) (hfar : M₁ + T ≤ ‖H p‖) :
    ∀ t ∈ Icc 0 T, γ t ∈ E := by
  by_cases hT : 0 ≤ T
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) hT
  have hnp := h.notMem hP hB hc (hE.sub p hp)
  have hueq := h.u_eq hP hB hc (hE.sub p hp) hu
  have key : Icc 0 T ⊆ {t | γ t ∈ E ∧ ‖H p‖ - t ≤ ‖H (γ t)‖} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp [h.1, hp]) ?_
    · refine isClosed_of_closure_subset fun t ht => ?_
      have htI : t ∈ Icc 0 T := isClosed_Icc.closure_subset (closure_mono inter_subset_right ht)
      have hcl : γ t ∈ closure {q ∈ E | M₁ ≤ ‖H q‖} := by
        have h1 : ContinuousWithinAt γ ({t | γ t ∈ E ∧ ‖H p‖ - t ≤ ‖H (γ t)‖} ∩ Icc 0 T) t :=
          (h.cont t htI).mono inter_subset_right
        refine h1.mem_closure ht ?_
        rintro s ⟨⟨hs1, hs2⟩, hs3⟩
        exact ⟨hs1, by linarith [hs3.2]⟩
      have hEt := hE.far _ (hnp t htI) hcl
      refine ⟨⟨hEt, ?_⟩, htI⟩
      obtain ⟨c', hc'⟩ := hE.diff _ hEt
      have h2 : ContinuousWithinAt (fun s => ‖H p‖ - s - ‖H (γ s)‖) ({t | γ t ∈ E ∧ ‖H p‖ - t ≤ ‖H (γ t)‖} ∩ Icc 0 T) t := by
        refine ContinuousWithinAt.sub (by fun_prop) ?_
        exact (hc'.continuousAt.comp_continuousWithinAt ((h.cont t htI).mono inter_subset_right)).norm
      have h3 := h2.mem_closure ht (t := Iic 0) (fun s hs => by
        show ‖H p‖ - s - ‖H (γ s)‖ ≤ 0
        linarith [hs.1.2])
      rw [isClosed_Iic.closure_eq] at h3
      have h4 : ‖H p‖ - t - ‖H (γ t)‖ ≤ 0 := h3
      linarith
    · rintro t ⟨⟨ht1, ht1'⟩, ht2⟩ y hy
      have htI : t ∈ Icc 0 T := ⟨ht2.1, ht2.2.le⟩
      have ev : ∀ᶠ s in 𝓝[Icc 0 T] t, γ s ∈ E := (h.cont t htI).eventually (hE.open_.mem_nhds ht1)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
      obtain ⟨ε, hε, hev⟩ := ev
      set z := min (min y T) (t + ε / 2) with hz
      have htz : t < z := lt_min (lt_min hy ht2.2) (by linarith)
      have hzT : z ≤ T := (min_le_left _ _).trans (min_le_right _ _)
      have hin : ∀ s ∈ Icc t z, γ s ∈ E := fun s hs => by
        refine hev ?_ ⟨ht2.1.trans hs.1, hs.2.trans hzT⟩
        have := hs.2.trans (min_le_right _ _)
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith
      have hcH : ContinuousOn (fun s => H (γ s)) (Icc t z) := fun s hs => by
        obtain ⟨c', hc'⟩ := hE.diff _ (hin s hs)
        exact hc'.continuousAt.comp_continuousWithinAt ((h.cont s ⟨ht2.1.trans hs.1, hs.2.trans hzT⟩).mono (Icc_subset_Icc ht2.1 hzT))
      have hder : ∀ s ∈ Ico t z, ∃ d : ℂ, HasDerivWithinAt (fun s => H (γ s)) d (Ici s) s ∧ ‖d‖ ≤ 1 := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨ht2.1.trans hs.1, hs.2.le.trans hzT⟩
        have hus : c ≤ u (γ s) := by rw [hueq s hsT]; linarith [hsT.1]
        have hU : γ s ∈ Up Pole u := ⟨hnp s hsT, by linarith⟩
        obtain ⟨e, he, -, he2⟩ := hE.deriv_eq hP (hin s ⟨hs.1, hs.2.le⟩) hU.2
        obtain ⟨r, hr, G, hG⟩ := hP.pos hU
        have a3 := (hG _ (mem_ball_self hr)).2.2.1
        have hg : gp u (γ s) ≠ 0 := fun hh => hP.ne_zero hU (by rw [← a3, hh]; simp)
        have h1 : HasDerivWithinAt γ (Y Pole u c (γ s)) (Ici s) s :=
          (h.2 s hsT).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hsT.1, hs.2.trans_le hzT⟩)
        refine ⟨_, he2.comp_hasDerivWithinAt s h1, ?_⟩
        rw [Y, if_pos hU, chi_one hc (by linarith)]
        rw [show (e:ℂ) * gp u (γ s) * (((1:ℝ):ℂ) * (I / gp u (γ s))) = e * I by push_cast; field_simp]
        rcases he with rfl | rfl <;> simp
      choose! d hd hd2 using hder
      have := norm_image_sub_le_of_norm_deriv_right_le_segment hcH hd (fun s hs => hd2 s hs) z ⟨htz.le, le_rfl⟩
      refine ⟨z, ⟨hin z ⟨htz.le, le_rfl⟩, ?_⟩, htz, (min_le_left _ _).trans (min_le_left _ _)⟩
      have h5 := norm_sub_norm_le (H (γ t)) (H (γ z))
      rw [norm_sub_rev] at h5
      linarith
  exact fun t ht => (key ht).1

/-- **The signs `ε_j`** (Lemma lem:half (2)): a locally constant sign on `{u > 0}` that compares the branch
with positive imaginary part and the given branch near the ends. -/
theorem exists_sign (hP : Pot φ Pole u) (hB : Bnd φ Pole u) {E : Set ℂ} {H : ℂ → ℂ} {M₀ M₁ : ℝ}
    (hE : Ends Pole u E H M₀ M₁) :
    ∃ σ : ℂ → ℝ, (∀ p ∈ Up Pole u, (σ p = 1 ∨ σ p = -1) ∧ ∀ᶠ q in 𝓝 p, σ q = σ p) ∧
      ∀ p ∈ E, 0 < u p → M₁ + M₀ ≤ ‖H p‖ → σ p * u p = (H p).im := by
  have hM := hE.pos
  have hex : ∀ p : ℂ, ∃ γ, p ∈ Up Pole u → Traj Pole u (u p) M₀ p γ := by
    intro p
    by_cases hp : p ∈ Up Pole u
    · obtain ⟨γ, hγ⟩ := exists_traj hP hB hp.2 hM.le p; exact ⟨γ, fun _ => hγ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose γ hγ using hex
  have hMm : M₀ ∈ Icc 0 M₀ := ⟨hM.le, le_rfl⟩
  have hend : ∀ p ∈ Up Pole u, γ p M₀ ∈ E ∧ 0 < u (γ p M₀) := fun p hp => by
    have h1 := (hγ p hp).u_eq hP hB hp.2 hp.1 le_rfl M₀ hMm
    have h2 := (hγ p hp).notMem hP hB hp.2 hp.1 M₀ hMm
    exact ⟨hE.high _ h2 (by rw [h1]; linarith [hp.2]), by rw [h1]; linarith [hp.2]⟩
  have hne : ∀ p ∈ E, 0 < u p → (H p).im ≠ 0 := fun p hp h0 hh => by
    have := hE.abs p hp; rw [hh, abs_zero] at this; linarith
  refine ⟨fun p => SignType.sign ((H (γ p M₀)).im), fun p hp => ⟨?_, ?_⟩, fun p hp hu hfar => ?_⟩
  · have := hne _ (hend p hp).1 (hend p hp).2
    rcases lt_or_gt_of_ne this with h | h
    · right; simp [sign_neg h]
    · left; simp [sign_pos h]
  ·
    set c := u p / 2 with hc
    have hc0 : 0 < c := by have := hp.2; positivity
    obtain ⟨K, L, hK, hL⟩ := Y_deriv hP hB hc0
    have conv : ∀ q ∈ Up Pole u, c ≤ u q → ∀ t ∈ Ico 0 M₀, HasDerivWithinAt (γ q) (Y Pole u c (γ q t)) (Ici t) t := by
      intro q hq hcq t ht
      have htI : t ∈ Icc 0 M₀ := ⟨ht.1, ht.2.le⟩
      have h1 := (hγ q hq).u_eq hP hB hq.2 hq.1 le_rfl t htI
      have h2 := (hγ q hq).notMem hP hB hq.2 hq.1 t htI
      have h3 : Y Pole u c (γ q t) = Y Pole u (u q) (γ q t) := by
        have hU : γ q t ∈ Up Pole u := ⟨h2, by rw [h1]; linarith [hq.2, ht.1]⟩
        rw [Y, Y, if_pos hU, if_pos hU, chi_one hc0 (by rw [h1]; linarith [ht.1]),
          chi_one hq.2 (by rw [h1]; linarith [ht.1, hq.2])]
      rw [h3]
      exact ((hγ q hq).2 t htI).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    have hcont : ContinuousAt (fun q => γ q M₀) p := by
      rw [Metric.continuousAt_iff']
      intro ε hε
      have hexp := Real.exp_pos (K * (M₀ - 0))
      filter_upwards [hP.isOpen.mem_nhds hp, (hP.contAt hp.1).eventually (lt_mem_nhds (by linarith [hp.2] : c < u p)),
        ball_mem_nhds p (by positivity : 0 < ε / Real.exp (K * (M₀ - 0)))] with q hq hcq hqp
      have := dist_le_of_trajectories_ODE (v := fun _ => Y Pole u c) (K := K) (f := γ q) (g := γ p) (a := 0) (b := M₀)
        (δ := dist q p) (fun _ => hK) (hγ q hq).cont (conv q hq (le_of_lt hcq)) (hγ p hp).cont (conv p hp (by linarith [hp.2]))
        (by rw [(hγ q hq).1, (hγ p hp).1]) M₀ hMm
      refine this.trans_lt ?_
      rw [mem_ball, lt_div_iff₀ hexp] at hqp; exact hqp
    obtain ⟨c', hc'⟩ := hE.diff _ (hend p hp).1
    have h4 : ContinuousAt (fun q => (H (γ q M₀)).im) p :=
      Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (g := H) (f := fun q => γ q M₀) hc'.continuousAt hcont)
    have h5 := hne _ (hend p hp).1 (hend p hp).2
    rcases lt_or_gt_of_ne h5 with h | h
    · filter_upwards [h4.eventually (gt_mem_nhds h)] with q hq; simp [sign_neg h, sign_neg hq]
    · filter_upwards [h4.eventually (lt_mem_nhds h)] with q hq; simp [sign_pos h, sign_pos hq]
  ·
    have hpU : p ∈ Up Pole u := ⟨hE.sub p hp, hu⟩
    have hst := (hγ p hpU).stay hP hB hE hu hp le_rfl hfar
    have hco : ContinuousOn (fun t => (H (γ p t)).im) (Icc 0 M₀) := fun t ht => by
      obtain ⟨c', hc'⟩ := hE.diff _ (hst t ht)
      exact Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (hc'.continuousAt.comp_continuousWithinAt ((hγ p hpU).cont t ht))
    have hnz : ∀ t ∈ Icc 0 M₀, (H (γ p t)).im ≠ 0 := fun t ht => hne _ (hst t ht) (by
      rw [(hγ p hpU).u_eq hP hB hu hpU.1 le_rfl t ht]; linarith [ht.1])
    have hsame : ((H p).im < 0 → (H (γ p M₀)).im < 0) ∧ (0 < (H p).im → 0 < (H (γ p M₀)).im) := by
      have h0 : H (γ p 0) = H p := by rw [(hγ p hpU).1]
      constructor
      · intro h
        by_contra h1
        have h2 := intermediate_value_Icc hM.le hco
        obtain ⟨t, ht, ht2⟩ := h2 (show (0:ℝ) ∈ Icc _ _ from ⟨by simp only [h0]; exact h.le, not_lt.1 h1⟩)
        exact hnz t ht ht2
      · intro h
        by_contra h1
        have h2 := intermediate_value_Icc' hM.le hco
        obtain ⟨t, ht, ht2⟩ := h2 (show (0:ℝ) ∈ Icc _ _ from ⟨not_lt.1 h1, by simp only [h0]; exact h.le⟩)
        exact hnz t ht ht2
    rw [hE.abs p hp]
    rcases lt_or_gt_of_ne (hne p hp hu) with h | h
    · rw [abs_of_neg h]; simp [sign_neg (hsame.1 h)]
    · rw [abs_of_pos h]; simp [sign_pos (hsame.2 h)]

end PLZ1
