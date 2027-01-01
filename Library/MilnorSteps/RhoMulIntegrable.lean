/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.IntegralFderivZero

@[expose] public section

/-!
# The ring weight `ρ_R` and the limit of its integrals

HAND PROOF. (1) `eo R` is a smooth cut-off function of `|p|²/R²`: it is 1 for `|p| ≤ R` and 0 for `|p| ≥ 2R`. Its derivative along a field `s` is `-ρ_R(p) Im(p s(p))` for `ρ_R` as defined (`Dg_eo`). The weight `ρ_R` is `≥ 0`, continuous, and 0 outside the ring `R ≤ |p| ≤ 2R`. In polar coordinates its integral is the difference of the end values of the cut-off function, times `2π`, that is `2π` (`rho_integral`). (2) `ring_mono`: the integral of `ρ_R p^i p̄^j` is 0 for `i ≠ j`, because the rotation by `π/(i - j)` changes its sign and keeps `ρ_R`. (3) `ring_im_im`: expand the product of the imaginary
parts of two Laurent polynomials in monomials; by (2) only the terms `a_i b̄_i μ_i`, with `μ_i = ∫ ρ_R |p|^(2i)`, and the terms `a_i b_(-i)` stay. (4) `μ_i` is at most `2π` times the maximum of `|p|^(2i)` on the ring. So `μ_i → 0` for `i < 0` and `R → ∞`, and for `i > 0` and `R → 0`. (5) `ring_limit`: replace `Z` by the given combination of products; the error is at most `2π ε`. By (3) the integral is a finite sum; the terms with `μ_i` in it either cancel or go to 0 by the hypotheses, and the terms without `μ_i` give the stated residue sum.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

open scoped ComplexConjugate

/-- the outer cut-off -/
noncomputable def eo (R : ℝ) (p : ℂ) : ℝ := Real.smoothTransition (2 - ‖p‖ ^ 2 / R ^ 2)

/-- the ring density; its total mass is `2π` -/
noncomputable def rho (R : ℝ) (p : ℂ) : ℝ := 2 / R ^ 2 * deriv Real.smoothTransition (2 - ‖p‖ ^ 2 / R ^ 2)

theorem eo_contDiff (R : ℝ) : ContDiff ℝ 1 (eo R) :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem Dg_eo {R : ℝ} (s : ℂ → ℂ) (p : ℂ) : Dg (eo R) s p = - (rho R p * (p * s p).im) := by
  have h1 : HasFDerivAt (fun p : ℂ => 2 - ‖p‖ ^ 2 / R ^ 2) (-((R ^ 2)⁻¹ • (2 • (innerSL ℝ p)))) p := by
    have := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.mul_const ((R ^ 2)⁻¹)).const_sub 2
    simpa [div_eq_mul_inv] using this
  have h2 := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - ‖p‖ ^ 2 / R ^ 2)).hasDerivAt).comp_hasFDerivAt p h1
  have h3 : fderiv ℝ (eo R) p = _ := h2.fderiv
  rw [Dg, h3, rho]
  simp [Complex.inner]
  ring

theorem st_deriv_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem st_deriv_zero {x : ℝ} (h : x ∉ Icc (0:ℝ) 1) : deriv Real.smoothTransition x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (mem_Iio.1 hy).le
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (mem_Ioi.1 hy).le
    rw [this.deriv_eq]; simp

theorem st_deriv_cont : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem rho_cont (R : ℝ) : Continuous (rho R) := by
  unfold rho
  exact continuous_const.mul (st_deriv_cont.comp (by fun_prop))

theorem rho_nonneg (R : ℝ) (p : ℂ) : 0 ≤ rho R p := mul_nonneg (by positivity) (st_deriv_nonneg _)

theorem rho_supp {R : ℝ} (hR : 0 < R) {p : ℂ} (h : rho R p ≠ 0) : R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R := by
  have h1 : 2 - ‖p‖ ^ 2 / R ^ 2 ∈ Icc (0:ℝ) 1 := by
    by_contra h2; exact h (by rw [rho, st_deriv_zero h2, mul_zero])
  have h2 : 1 ≤ ‖p‖ ^ 2 / R ^ 2 := by linarith [h1.2]
  have h3 : ‖p‖ ^ 2 / R ^ 2 ≤ 2 := by linarith [h1.1]
  rw [one_le_div (by positivity)] at h2
  rw [div_le_iff₀ (by positivity)] at h3
  constructor
  · exact (pow_le_pow_iff_left₀ hR.le (norm_nonneg _) two_ne_zero).1 h2
  · nlinarith [norm_nonneg p]

theorem rho_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (rho R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2 * R)) fun p hp => by
    rw [mem_closedBall_zero_iff]; exact (rho_supp hR hp).2

theorem rho_integral {R : ℝ} (hR : 0 < R) : ∫ p, rho R p = 2 * Real.pi := by
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun y : ℝ => 2 / R ^ 2 * deriv Real.smoothTransition (2 - y ^ 2 / R ^ 2))
  have h2 : ∫ y in Ioi (0:ℝ), y * (2 / R ^ 2 * deriv Real.smoothTransition (2 - y ^ 2 / R ^ 2)) = 1 := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => - Real.smoothTransition (2 - y ^ 2 / R ^ 2))
        (y * (2 / R ^ 2 * deriv Real.smoothTransition (2 - y ^ 2 / R ^ 2))) y := by
      intro y
      have h1 : HasDerivAt (fun y : ℝ => 2 - y ^ 2 / R ^ 2) (-(2 * y / R ^ 2)) y := by
        have := ((hasDerivAt_pow 2 y).div_const (R ^ 2)).const_sub 2
        simpa using this
      have := ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (2 - y ^ 2 / R ^ 2)).hasDerivAt).comp y h1).neg
      refine this.congr_deriv ?_
      ring
    have hz : ∀ y : ℝ, 2 * R ≤ y → 2 - y ^ 2 / R ^ 2 ≤ 0 := by
      intro y hy
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      nlinarith
    have ht : Tendsto (fun y : ℝ => - Real.smoothTransition (2 - y ^ 2 / R ^ 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * R)] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (hz y hy), neg_zero]
    have hi : IntegrableOn (fun y : ℝ => y * (2 / R ^ 2 * deriv Real.smoothTransition (2 - y ^ 2 / R ^ 2))) (Ioi 0) := by
      have hc : Continuous fun y : ℝ => y * (2 / R ^ 2 * deriv Real.smoothTransition (2 - y ^ 2 / R ^ 2)) :=
        continuous_id.mul (continuous_const.mul (st_deriv_cont.comp (by fun_prop)))
      refine (hc.integrable_of_hasCompactSupport ?_).integrableOn
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun y hy => ?_
      rw [mem_Icc, ← abs_le]
      by_contra h3
      apply hy
      have h4 : 2 * R < |y| := not_le.1 h3
      have h5 : 2 - y ^ 2 / R ^ 2 ∉ Icc (0:ℝ) 1 := fun h6 => by
        have := hz |y| h4.le
        rw [sq_abs] at this
        have h7 : 2 - y ^ 2 / R ^ 2 = 0 := le_antisymm this h6.1
        have h8 : y ^ 2 = 2 * R ^ 2 := by field_simp at h7; linarith
        rw [← sq_abs] at h8
        nlinarith
      show y * (2 / R ^ 2 * deriv Real.smoothTransition (2 - y ^ 2 / R ^ 2)) = 0
      rw [st_deriv_zero h5]; simp
    have := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt (fun y _ => hd y) hi ht
    rw [this]
    simp [Real.smoothTransition.one_of_one_le]
  simp only [Complex.finrank_real_complex, show 2 - 1 = 1 from rfl, pow_one, smul_eq_mul] at h1
  rw [h2] at h1
  have h3 : ∫ p, rho R p = ∫ p : ℂ, 2 / R ^ 2 * deriv Real.smoothTransition (2 - ‖p‖ ^ 2 / R ^ 2) := rfl
  rw [h3, h1]
  simp [Measure.real, Complex.volume_ball]

theorem rho_mul_integrable {R : ℝ} (hR : 0 < R) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : ContinuousOn f {p | R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R}) : Integrable fun p => rho R p • f p := by
  set K : Set ℂ := {p | R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R} with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0:ℂ) (2 * R)).of_isClosed_subset ?_ fun p hp => mem_closedBall_zero_iff.2 hp.2
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have h1 : IntegrableOn (fun p => rho R p • f p) K :=
    ((rho_cont R).continuousOn.smul hf).integrableOn_compact hKc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro p hp
  exact rho_supp hR fun h => hp (by simp [h])

theorem mono_cont {R : ℝ} (hR : 0 < R) (i j : ℤ) :
    ContinuousOn (fun p : ℂ => p ^ i * (conj p) ^ j) {p | R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R} := by
  have h0 : ∀ p ∈ {p : ℂ | R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R}, p ≠ 0 := fun p hp => norm_pos_iff.1 (hR.trans_le hp.1)
  exact (continuousOn_id.zpow₀ i fun p hp => Or.inl (h0 p hp)).mul
    (Complex.continuous_conj.continuousOn.zpow₀ j fun p hp => Or.inl ((map_ne_zero _).2 (h0 p hp)))

/-- rotation average -/
theorem ring_mono {R : ℝ} {i j : ℤ} (hij : i ≠ j) :
    ∫ p : ℂ, rho R p • (p ^ i * (conj p) ^ j) = 0 := by
  set a : Circle := Circle.exp (Real.pi / ((i - j : ℤ) : ℝ)) with ha
  have hk : ((i - j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hij
  have ha1 : (a : ℂ) ^ i * (conj (a : ℂ)) ^ j = -1 := by
    have h1 : conj (a : ℂ) = (a : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    rw [h1, inv_zpow, ← zpow_neg, ← zpow_add₀ (Circle.coe_ne_zero a), ha, Circle.coe_exp, ← Complex.exp_int_mul,
      ← sub_eq_add_neg]
    rw [show ((i - j : ℤ) : ℂ) * (((Real.pi / ((i - j : ℤ) : ℝ) : ℝ) : ℂ) * I) = Real.pi * I by
      have : ((i - j : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hij
      push_cast at this ⊢; field_simp]
    exact Complex.exp_pi_mul_I
  have h1 := (rotation a).measurePreserving.integral_comp (rotation a).toHomeomorph.measurableEmbedding
    (fun p : ℂ => rho R p • (p ^ i * (conj p) ^ j))
  have h2 : ∀ p : ℂ, rho R (rotation a p) • ((rotation a p) ^ i * (conj (rotation a p)) ^ j)
      = - (rho R p • (p ^ i * (conj p) ^ j)) := by
    intro p
    have : rho R (rotation a p) = rho R p := by rw [rho, rho, LinearIsometryEquiv.norm_map]
    rw [this, rotation_apply, map_mul, mul_zpow, mul_zpow,
      show (a:ℂ) ^ i * p ^ i * (conj (a:ℂ) ^ j * conj p ^ j) = ((a:ℂ) ^ i * conj (a:ℂ) ^ j) * (p ^ i * conj p ^ j) by ring,
      ha1]
    simp
  have h3 : ∫ p, rho R (rotation a p) • ((rotation a p) ^ i * (conj (rotation a p)) ^ j)
      = - ∫ p : ℂ, rho R p • (p ^ i * (conj p) ^ j) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall h2)
  have h4 : - ∫ p : ℂ, rho R p • (p ^ i * (conj p) ^ j) = ∫ p : ℂ, rho R p • (p ^ i * (conj p) ^ j) := h3.symm.trans h1
  have h5 : (2:ℂ) * ∫ p : ℂ, rho R p • (p ^ i * (conj p) ^ j) = 0 := by linear_combination -h4
  simpa using h5

/-- the moment `∫ ρ |p|^(2i)` -/
noncomputable def mu (R : ℝ) (i : ℤ) : ℂ := ∫ p : ℂ, rho R p • (p ^ i * (conj p) ^ i)

/-- a Laurent polynomial -/
noncomputable def Lp (s : Finset ℤ) (a : ℤ → ℂ) (p : ℂ) : ℂ := ∑ i ∈ s, a i * p ^ i

theorem Lp_cont {R : ℝ} (hR : 0 < R) (s : Finset ℤ) (a : ℤ → ℂ) : ContinuousOn (Lp s a) {p | R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R} := by
  unfold Lp
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  exact continuousOn_id.zpow₀ i fun p hp => Or.inl (norm_pos_iff.1 (hR.trans_le hp.1))

/-- average of a product of two imaginary parts of Laurent polynomials -/
theorem ring_im_im {R : ℝ} (hR : 0 < R) (M : ℤ) (a b : ℤ → ℂ) :
    ∫ p : ℂ, rho R p * ((Lp (Finset.Icc (-M) M) a p).im * (Lp (Finset.Icc (-M) M) b p).im) =
      1 / 2 * (∑ i ∈ Finset.Icc (-M) M, a i * conj (b i) * mu R i).re
        - Real.pi * (∑ i ∈ Finset.Icc (-M) M, a i * b (-i)).re := by
  set s := Finset.Icc (-M) M with hs
  have hmu0 : ∀ i j : ℤ, ∫ p : ℂ, rho R p • (p ^ i * (conj p) ^ j) = if i = j then mu R i else 0 := by
    intro i j; split_ifs with h
    · rw [h, mu]
    · exact ring_mono h
  have hint : ∀ i j : ℤ, Integrable fun p : ℂ => rho R p • (p ^ i * (conj p) ^ j) := fun i j =>
    rho_mul_integrable hR (mono_cont hR i j)
  have hhol : ∀ i j : ℤ, ∫ p : ℂ, rho R p • (p ^ (i + j) * (conj p) ^ (0:ℤ)) = if j = -i then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    intro i j
    rw [hmu0]
    by_cases h : j = -i
    · rw [if_pos (by omega), if_pos h, mu, h]
      simp only [add_neg_cancel, zpow_zero, mul_one]
      rw [integral_smul_const, rho_integral hR]; simp
    · rw [if_neg (by omega), if_neg h]
  have key : ∀ p : ℂ, rho R p * ((Lp s a p).im * (Lp s b p).im) =
      (∑ i ∈ s, ∑ j ∈ s, ((a i * conj (b j) / 2) * (rho R p • (p ^ i * (conj p) ^ j))
        - (a i * b j / 2) * (rho R p • (p ^ (i + j) * (conj p) ^ (0:ℤ))))).re := by
    intro p
    have e1 : ∀ z z' : ℂ, z.im * z'.im = ((z * conj z' - z * z') / 2).re := by
      intro z z'; simp [Complex.div_re, Complex.normSq]
    by_cases hp : p = 0
    · have : rho R p = 0 := by
        by_contra h; have := (rho_supp hR h).1; rw [hp, norm_zero] at this; linarith
      simp [this]
    rw [e1]
    have e2 : rho R p * ((Lp s a p * conj (Lp s b p) - Lp s a p * Lp s b p) / 2).re =
        ((rho R p : ℂ) * ((Lp s a p * conj (Lp s b p) - Lp s a p * Lp s b p) / 2)).re := by rw [Complex.re_ofReal_mul]
    rw [e2]
    congr 1
    unfold Lp
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_zpow₀, zpow_add₀ hp, Complex.real_smul, Complex.real_smul]; simp; ring
  rw [integral_congr_ae (Eventually.of_forall key)]
  have hI : ∀ i j : ℤ, Integrable fun p : ℂ => ((a i * conj (b j) / 2) * (rho R p • (p ^ i * (conj p) ^ j))
        - (a i * b j / 2) * (rho R p • (p ^ (i + j) * (conj p) ^ (0:ℤ)))) := fun i j =>
    ((hint i j).const_mul _).sub ((hint (i + j) 0).const_mul _)
  have hI2 : Integrable fun p : ℂ => ∑ i ∈ s, ∑ j ∈ s, ((a i * conj (b j) / 2) * (rho R p • (p ^ i * (conj p) ^ j))
        - (a i * b j / 2) * (rho R p • (p ^ (i + j) * (conj p) ^ (0:ℤ)))) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j
  have h1 := integral_re hI2
  simp only [RCLike.re_eq_complex_re] at h1
  rw [h1, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
  have h2 : ∀ i ∈ s, ∫ p : ℂ, ∑ j ∈ s, ((a i * conj (b j) / 2) * (rho R p • (p ^ i * (conj p) ^ j))
        - (a i * b j / 2) * (rho R p • (p ^ (i + j) * (conj p) ^ (0:ℤ)))) =
      a i * conj (b i) * mu R i / 2 - a i * b (-i) * ((Real.pi : ℝ) : ℂ) := by
    intro i hi
    rw [integral_finsetSum _ (fun j _ => hI i j)]
    have h3 : ∀ j ∈ s, ∫ p : ℂ, ((a i * conj (b j) / 2) * (rho R p • (p ^ i * (conj p) ^ j))
        - (a i * b j / 2) * (rho R p • (p ^ (i + j) * (conj p) ^ (0:ℤ)))) =
        (if i = j then a i * conj (b j) / 2 * mu R i else 0) - (if j = -i then a i * b j / 2 * ((2 * Real.pi : ℝ) : ℂ) else 0) := by
      intro j _
      rw [integral_sub ((hint i j).const_mul _) ((hint (i + j) 0).const_mul _), integral_const_mul, integral_const_mul,
        hmu0, hhol, mul_ite, mul_ite, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hi, Finset.sum_ite_eq', if_pos (by
      rw [hs, Finset.mem_Icc] at hi ⊢; omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Complex.sub_re, ← Finset.sum_div, ← Finset.sum_mul]
  rw [mul_comm (∑ i ∈ s, a i * b (-i)) _, Complex.re_ofReal_mul]
  simp [Complex.div_re, Complex.normSq]; ring

theorem mu_bound {R : ℝ} (hR : 0 < R) (i : ℤ) {c : ℝ} (hc : ∀ p : ℂ, R ≤ ‖p‖ → ‖p‖ ≤ 2 * R → (‖p‖ ^ 2) ^ i ≤ c) :
    ‖mu R i‖ ≤ 2 * Real.pi * c := by
  have hri : Integrable (rho R) := (rho_cont R).integrable_of_hasCompactSupport (rho_compact hR)
  rw [mu]
  refine (norm_integral_le_of_norm_le (hri.mul_const c) (Eventually.of_forall fun p => ?_)).trans ?_
  · by_cases h : rho R p = 0
    · simp [h]
    · obtain ⟨h1, h2⟩ := rho_supp hR h
      rw [norm_smul, Real.norm_of_nonneg (rho_nonneg R p), norm_mul, norm_zpow, norm_zpow, Complex.norm_conj, ← mul_zpow, ← sq]
      exact mul_le_mul_of_nonneg_left (hc p h1 h2) (rho_nonneg R p)
  · rw [integral_mul_const, rho_integral hR]

theorem mu_top {i : ℤ} (hi : i < 0) : Tendsto (fun R => mu R i) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hi.le
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun R : ℝ => 2 * Real.pi * ((R⁻¹) ^ 2) ^ k) atTop (𝓝 0) := by
    have := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).pow k).const_mul (2 * Real.pi)
    simpa [hk0] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  refine mu_bound hR i fun p h2 h3 => ?_
  rw [hk, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
  gcongr

theorem mu_zero {i : ℤ} (hi : 0 < i) : Tendsto (fun R => mu R i) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hi.le
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun R : ℝ => 2 * Real.pi * ((2 * R) ^ 2) ^ k) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun R : ℝ => 2 * Real.pi * ((2 * R) ^ 2) ^ k := by fun_prop
    have := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hk0] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with R hR
  refine mu_bound hR i fun p h2 h3 => ?_
  rw [hk, zpow_natCast]
  gcongr

/-- **The limit over the rings.** `S = Σ sc_k p^k`, `B' = S`, `E' = Σ e_k p^k`, and `Z` is the boundary density. -/
theorem ring_limit {l : Filter ℝ} (hl : ∀ᶠ R in l, 0 < R) (M : ℤ) (sc e : ℤ → ℂ) (c : ℂ)
    (h1 : sc (-1) = 0) (h2 : e (-1) = 0)
    (hP : ∀ i : ℤ, e (i - 1) ≠ 0 → Tendsto (fun R => mu R i) l (𝓝 0))
    (hee : ∀ i : ℤ, e (i - 1) ≠ 0 → e (-i - 1) = 0)
    {Z : ℂ → ℝ} (hZc : ∀ᶠ R in l, ContinuousOn Z {p | R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R})
    (hZ : ∀ ε > 0, ∀ᶠ R in l, ∀ p : ℂ, R ≤ ‖p‖ → ‖p‖ ≤ 2 * R →
      |Z p - ((Lp (Finset.Icc (-M) M) (fun i => e (i - 1) / i + if i = 0 then c else 0) p).im *
          (Lp (Finset.Icc (-M) M) (fun i => sc (i - 1)) p).im
        - (Lp (Finset.Icc (-M) M) (fun i => sc (i - 1) / i + e (i - 1) / i + if i = 0 then c else 0) p).im *
          (Lp (Finset.Icc (-M) M) (fun i => e (i - 1)) p).im)| ≤ ε) :
    Tendsto (fun R => ∫ p, rho R p * Z p) l
      (𝓝 (2 * Real.pi * (∑ i ∈ Finset.Icc (-M) M, sc (i - 1) / i * e (-i - 1)).re)) := by
  set s := Finset.Icc (-M) M with hs
  set a1 : ℤ → ℂ := fun i => e (i - 1) / i + if i = 0 then c else 0 with ha1
  set a2 : ℤ → ℂ := fun i => sc (i - 1) / i + e (i - 1) / i + if i = 0 then c else 0 with ha2
  set b1 : ℤ → ℂ := fun i => sc (i - 1) with hb1
  set b2 : ℤ → ℂ := fun i => e (i - 1) with hb2
  set Z₀ : ℂ → ℝ := fun p => (Lp s a1 p).im * (Lp s b1 p).im - (Lp s a2 p).im * (Lp s b2 p).im with hZ₀
  have main : Tendsto (fun R => ∫ p, rho R p * Z₀ p) l
      (𝓝 (2 * Real.pi * (∑ i ∈ s, sc (i - 1) / i * e (-i - 1)).re)) := by
    have form : ∀ᶠ R in l, ∫ p, rho R p * Z₀ p =
        (1 / 2 * (∑ i ∈ s, a1 i * conj (b1 i) * mu R i).re - Real.pi * (∑ i ∈ s, a1 i * b1 (-i)).re)
        - (1 / 2 * (∑ i ∈ s, a2 i * conj (b2 i) * mu R i).re - Real.pi * (∑ i ∈ s, a2 i * b2 (-i)).re) := by
      filter_upwards [hl] with R hR
      rw [← ring_im_im hR, ← ring_im_im hR, ← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [hZ₀]; ring
      · exact rho_mul_integrable hR ((Complex.continuous_im.comp_continuousOn (Lp_cont hR s a1)).mul
          (Complex.continuous_im.comp_continuousOn (Lp_cont hR s b1)))
      · exact rho_mul_integrable hR ((Complex.continuous_im.comp_continuousOn (Lp_cont hR s a2)).mul
          (Complex.continuous_im.comp_continuousOn (Lp_cont hR s b2)))
    have z1 : Tendsto (fun R => (∑ i ∈ s, a1 i * conj (b1 i) * mu R i).re) l (𝓝 0) := by
      have : Tendsto (fun R => ∑ i ∈ s, a1 i * conj (b1 i) * mu R i) l (𝓝 (∑ i ∈ s, (0:ℂ))) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; simpa [hb1, h1] using tendsto_const_nhds
        by_cases he : e (i - 1) = 0
        · simpa [ha1, he, hi] using tendsto_const_nhds
        · simpa using (hP i he).const_mul (a1 i * conj (b1 i))
      rw [Finset.sum_const_zero] at this
      exact (Complex.continuous_re.tendsto 0).comp this
    have z2 : Tendsto (fun R => (∑ i ∈ s, a2 i * conj (b2 i) * mu R i).re) l (𝓝 0) := by
      have : Tendsto (fun R => ∑ i ∈ s, a2 i * conj (b2 i) * mu R i) l (𝓝 (∑ i ∈ s, (0:ℂ))) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        by_cases he : e (i - 1) = 0
        · simpa [hb2, he] using tendsto_const_nhds
        · simpa using (hP i he).const_mul (a2 i * conj (b2 i))
      rw [Finset.sum_const_zero] at this
      exact (Complex.continuous_re.tendsto 0).comp this
    have val : 2 * Real.pi * (∑ i ∈ s, sc (i - 1) / i * e (-i - 1)).re =
        (1 / 2 * 0 - Real.pi * (∑ i ∈ s, a1 i * b1 (-i)).re) - (1 / 2 * 0 - Real.pi * (∑ i ∈ s, a2 i * b2 (-i)).re) := by
      have v1 : ∑ i ∈ s, a1 i * b1 (-i) = - ∑ i ∈ s, sc (i - 1) / i * e (-i - 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_
        · intro i hi; rw [hs, Finset.mem_Icc] at hi ⊢; omega
        · intro i hi; rw [hs, Finset.mem_Icc] at hi ⊢; omega
        · intro i _; simp
        · intro i _; simp
        · intro i _
          by_cases hi : i = 0
          · subst hi; simp [hb1, h1, h2]
          · simp only [ha1, hb1, hi, if_false, add_zero, neg_neg]; push_cast; rw [div_neg]; ring
      have v2 : ∑ i ∈ s, a2 i * b2 (-i) = ∑ i ∈ s, sc (i - 1) / i * e (-i - 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; simp [hb2, h2]
        by_cases he : e (i - 1) = 0
        · simp [ha2, hb2, he, hi]
        · simp [hb2, hee i he]
      rw [v1, v2, Complex.neg_re]; ring
    rw [val]
    refine Tendsto.congr' (form.mono fun R h => h.symm) ?_
    exact ((z1.const_mul _).sub tendsto_const_nhds).sub ((z2.const_mul _).sub tendsto_const_nhds)
  have hdiff : Tendsto (fun R => (∫ p, rho R p * Z p) - ∫ p, rho R p * Z₀ p) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hl, hZc, hZ (ε / (4 * Real.pi)) (by positivity)] with R hR hc hz
    have hZ₀c : ContinuousOn Z₀ {p | R ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * R} :=
      ((Complex.continuous_im.comp_continuousOn (Lp_cont hR s a1)).mul
          (Complex.continuous_im.comp_continuousOn (Lp_cont hR s b1))).sub
        ((Complex.continuous_im.comp_continuousOn (Lp_cont hR s a2)).mul
          (Complex.continuous_im.comp_continuousOn (Lp_cont hR s b2)))
    have i1 : Integrable fun p => rho R p * Z p := rho_mul_integrable hR hc
    have i2 : Integrable fun p => rho R p * Z₀ p := rho_mul_integrable hR hZ₀c
    have hri : Integrable (rho R) := (rho_cont R).integrable_of_hasCompactSupport (rho_compact hR)
    rw [← integral_sub i1 i2, dist_zero_right]
    refine (norm_integral_le_of_norm_le (hri.mul_const (ε / (4 * Real.pi))) (Eventually.of_forall fun p => ?_)).trans_lt ?_
    · by_cases h : rho R p = 0
      · simp [h]
      · obtain ⟨h1, h2⟩ := rho_supp hR h
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (rho_nonneg R p)]
        exact mul_le_mul_of_nonneg_left (hz p h1 h2) (rho_nonneg R p)
    · rw [integral_mul_const, rho_integral hR]
      have : 2 * Real.pi * (ε / (4 * Real.pi)) = ε / 2 := by field_simp; ring
      rw [this]; linarith
  have := main.add hdiff
  rw [add_zero] at this
  refine this.congr fun R => ?_
  ring

end PLZ1
