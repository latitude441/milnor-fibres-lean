/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Multi
public import Library.ThirdParty.MilnorOrlik.PaperLib.AlgebraicGeometry.SingularityTheory.WeightedHilbert

@[expose] public section

/-!
# The modified function exists for each small regular value of the gradient

`exist_mod`: for small `u ∈ ℂ^(d+1)`, if `S` is the finite set of the solutions of `∇g = u` and the Hessian of `g` is nondegenerate at each of them, then there is a
function with `Mod D ε d f S`.

HAND PROOF. All solutions of `∇g = u` are near 0 for small `u`: for `|z| ≥ ρ` take `t ∈ (0, 1]` with `|δ_t z| = ρ`; then `|∂_i g(z)| ≥ |∂_i g(δ_t z)|`, and `∇g` is not 0 on the
compact sphere. Let `χ` be a cutoff that is 1 near 0. The function `F - χ Re ∑ u_i z_i` is near `F` with its derivative; so its critical points in the band are near 0, where it is
`Re (g - ∑ u_i z_i)`; they are the solutions. Then use `sm_poly` and `multi`.
-/

noncomputable section
open Set Topology Filter MvPolynomial

namespace WLevel
variable {n : ℕ}

/-- the solutions of `∇g = u` are near 0 -/
theorem Dt.grad_big (D : Dt n) {ρ : ℝ} (hρ : 0 < ρ) : ∃ m > 0, ∀ z : Fin n → ℂ, ρ ≤ ‖z‖ → ∃ i, m ≤ ‖eval z (pderiv i D.g)‖ := by
  have cg : Continuous fun z : Fin n → ℂ => fun i => eval z (pderiv i D.g) := continuous_pi fun i => (eval_cd _).continuous
  have hsph : ∃ m > 0, ∀ y : Fin n → ℂ, ‖y‖ = ρ → m ≤ ‖fun i => eval y (pderiv i D.g)‖ := by
    rcases (Metric.sphere (0 : Fin n → ℂ) ρ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => absurd (h ▸ mem_sphere_zero_iff_norm.2 hy : y ∈ (∅ : Set _)) (notMem_empty y)⟩
    · obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : Fin n → ℂ) ρ).exists_isMinOn h cg.norm.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun w hw => hm (mem_sphere_zero_iff_norm.2 hw)⟩
      have := (D.hc y).1 fun i => congrFun h0 i
      rw [this, mem_sphere_zero_iff_norm, norm_zero] at hy
      exact hρ.ne hy
  obtain ⟨m, hm, hs⟩ := hsph
  refine ⟨m, hm, fun z hz => ?_⟩
  have ct : Continuous fun t : ℝ => ‖dl D.a (t : ℂ) z‖ := ((dl_cont D.a).comp (Complex.continuous_ofReal.prodMk continuous_const)).norm
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc zero_le_one ct.continuousOn (show ρ ∈ Icc _ _ by
    constructor
    · show ‖dl D.a ((0 : ℝ) : ℂ) z‖ ≤ ρ; rw [Complex.ofReal_zero, dl_zero D.ha, norm_zero]; exact hρ.le
    · show ρ ≤ ‖dl D.a ((1 : ℝ) : ℂ) z‖; rw [Complex.ofReal_one, dl_one]; exact hz)
  have h1 := hs _ hty
  by_contra h2
  push Not at h2
  refine absurd h1 (not_le.2 ((pi_norm_lt_iff hm).2 fun i => ?_))
  have h3 : eval (dl D.a (t : ℂ) z) (pderiv i D.g) = (t : ℂ) ^ (D.N - D.a i) * eval z (pderiv i D.g) := eval_dl (D.hg.pderiv_nat i) _ _
  rw [h3, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans_lt (h2 i)

/-- the linear polynomial `∑ u_i z_i` -/
def lp (u : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, C (u i) * X i
theorem lp_eval (u z : Fin n → ℂ) : eval z (lp u) = ∑ i, u i * z i := by simp [lp]
theorem lp_d (u : Fin n → ℂ) (i : Fin n) : pderiv i (lp u) = C (u i) := by
  unfold lp
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [pderiv_X, hj]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem lp_bd (u z : Fin n → ℂ) : |(eval z (lp u)).re| ≤ n * ‖u‖ * ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [lp_eval]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => show ‖u i * z i‖ ≤ ‖u‖ * ‖z‖ from ?_).trans ?_)
  · rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm z i) (norm_nonneg _) (norm_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem lp_dbd (u z : Fin n → ℂ) : ‖dRe (lp u) z‖ ≤ n * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h : dRe (lp u) z v = (eval v (lp u)).re := by
    show (dP (lp u) z v).re = _
    rw [dP_apply, lp_eval]; simp only [lp_d, eval_C]
  rw [h]; exact lp_bd u v

/-- the perturbation is small with its derivative -/
theorem pert {ρ : ℝ} (hρ : 0 < ρ) : ∃ (χ : (Fin n → ℂ) → ℝ) (A : ℝ), 0 < A ∧ ContDiff ℝ 1 χ ∧ (∀ z, ‖z‖ < ρ → χ =ᶠ[𝓝 z] fun _ => 1) ∧ (∀ z, 2 * ρ ≤ ‖z‖ → χ z = 0) ∧
    ∀ u z, |χ z * (eval z (lp u)).re| ≤ A * ‖u‖ ∧ ‖fderiv ℝ (fun z => χ z * (eval z (lp u)).re) z‖ ≤ A * ‖u‖ := by
  let χ : ContDiffBump (0 : Fin n → ℂ) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have cχ : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin n → ℂ) (2 * ρ)).exists_bound_of_continuousOn (cχ.continuous_fderiv one_ne_zero).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self (by positivity)))
  have z0 : ∀ z, 2 * ρ ≤ ‖z‖ → χ z = 0 := fun z hz => χ.zero_of_le_dist (by rwa [dist_zero_right])
  refine ⟨χ, n * (2 * ρ) + n + 1 + (n * (2 * ρ)) * B, by positivity, cχ, fun z hz => ?_, z0, fun u z => ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
  have hu := norm_nonneg u
  have hA : 0 ≤ n * (2 * ρ) * ‖u‖ := by positivity
  have hA2 : 0 ≤ n * (2 * ρ) * B * ‖u‖ := by positivity
  have hA3 : 0 ≤ (n : ℝ) * ‖u‖ := by positivity
  have hex : (n * (2 * ρ) + n + 1 + (n * (2 * ρ)) * B) * ‖u‖ = n * (2 * ρ) * ‖u‖ + n * ‖u‖ + ‖u‖ + n * (2 * ρ) * B * ‖u‖ := by ring
  have hD : fderiv ℝ (fun z => χ z * (eval z (lp u)).re) z = χ z • dRe (lp u) z + (eval z (lp u)).re • fderiv ℝ χ z :=
    ((cχ.differentiable one_ne_zero z).hasFDerivAt.mul (hasDRe (lp u) z)).fderiv
  rw [hD, hex]
  rcases le_or_gt ‖z‖ (2 * ρ) with h | h
  · have b1 : |(eval z (lp u)).re| ≤ n * (2 * ρ) * ‖u‖ := (lp_bd u z).trans (by
      have := mul_le_mul_of_nonneg_left h hA3
      linarith)
    have b2 : |χ z| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
    have b3 := hB z (by rwa [mem_closedBall_zero_iff])
    constructor
    · rw [abs_mul]
      have := mul_le_mul b2 b1 (abs_nonneg _) zero_le_one
      linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have c1 := mul_le_mul b2 (lp_dbd u z) (norm_nonneg _) zero_le_one
      have c2 := mul_le_mul b1 b3 (norm_nonneg _) hA
      linarith
  · have h1 : χ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt h] with w hw using z0 w hw.le
    rw [h1.fderiv_eq, h1.eq_of_nhds]
    simp only [zero_mul, abs_zero, fderiv_fun_const, Pi.zero_apply, smul_zero, zero_smul, add_zero, norm_zero]
    constructor <;> positivity

theorem exist_mod {d : ℕ} (D : Dt (d + 1)) {ε : ℝ} (hε : 0 < ε) (F0 : D.F 0 = 0) (hr : ∀ z, -(2 * ε) ≤ D.F z → D.F z ≤ 2 * ε → fderiv ℝ D.F z = 0 → z = 0) :
    ∃ τ > 0, ∀ u : Fin (d + 1) → ℂ, ‖u‖ < τ → ∀ S : Finset (Fin (d + 1) → ℂ), (∀ z, z ∈ S ↔ ∀ i, eval z (pderiv i D.g) = u i) → (∀ p ∈ S, Nd D.g p) → ∃ f, Mod D ε d f S := by
  have cF := D.F_cd
  have hR0 : D.R 0 = 0 := by unfold Dt.R; simp [fun i => (D.k_pos i).ne']
  have hnb : {z | D.R z < 1} ∩ {z | |D.F z| < ε / 4} ∈ 𝓝 (0 : Fin (d + 1) → ℂ) :=
    inter_mem ((isOpen_lt D.R_cd.continuous continuous_const).mem_nhds (by show D.R 0 < 1; rw [hR0]; exact one_pos))
      ((isOpen_lt cF.continuous.abs continuous_const).mem_nhds (by show |D.F 0| < _; rw [F0, abs_zero]; positivity))
  obtain ⟨ρ', hρ', hb⟩ := Metric.mem_nhds_iff.1 hnb
  let ρ := ρ' / 3
  have hρ : 0 < ρ := by positivity
  have hin : ∀ z : Fin (d + 1) → ℂ, ‖z‖ ≤ 2 * ρ → D.R z < 1 ∧ |D.F z| < ε / 4 := fun z hz => by
    refine hb (mem_ball_zero_iff.2 ?_)
    have : 2 * ρ = 2 / 3 * ρ' := by simp only [ρ]; ring
    linarith
  obtain ⟨χ, A, hA, cχ, χ1, χ0, hP⟩ := pert (n := d + 1) hρ
  -- the derivative of `F` is not small in the band away from 0
  have hm : ∃ m > 0, ∀ z, ρ ≤ ‖z‖ → |D.F z| ≤ 2 * ε → m ≤ ‖fderiv ℝ D.F z‖ := by
    have hK : IsCompact ({z | D.F z ≤ 2 * ε} ∩ ({z | -(2 * ε) ≤ D.F z} ∩ {z | ρ ≤ ‖z‖})) :=
      (D.F_compact _).inter_right ((isClosed_le continuous_const cF.continuous).inter (isClosed_le continuous_const continuous_norm))
    rcases Set.eq_empty_or_nonempty ({z | D.F z ≤ 2 * ε} ∩ ({z | -(2 * ε) ≤ D.F z} ∩ {z | ρ ≤ ‖z‖})) with h | h
    · exact ⟨1, one_pos, fun z h1 h2 => absurd (h ▸ ⟨(abs_le.1 h2).2, (abs_le.1 h2).1, h1⟩ : z ∈ (∅ : Set _)) (notMem_empty z)⟩
    · obtain ⟨y, hy, hm⟩ := hK.exists_isMinOn h (cF.continuous_fderiv one_ne_zero).norm.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun z h1 h2 => hm ⟨(abs_le.1 h2).2, (abs_le.1 h2).1, h1⟩⟩
      have h3 : ρ ≤ ‖y‖ := hy.2.2
      rw [hr y hy.2.1 hy.1 h0, norm_zero] at h3
      linarith
  obtain ⟨m, hm0, hm⟩ := hm
  obtain ⟨m', hm0', hm'⟩ := D.grad_big hρ
  refine ⟨min m' (min (ε / 4) m / A), by positivity, fun u hu S hS hN => ?_⟩
  have u1 : ‖u‖ < m' := hu.trans_le (min_le_left _ _)
  have u2 : A * ‖u‖ < min (ε / 4) m := by rw [← lt_div_iff₀' hA]; exact hu.trans_le (min_le_right _ _)
  have u3 := u2.trans_le (min_le_left _ _)
  have u4 := u2.trans_le (min_le_right _ _)
  let f0 : (Fin (d + 1) → ℂ) → ℝ := fun z => D.F z - χ z * (eval z (lp u)).re
  have cl : ContDiff ℝ 1 fun z => (eval z (lp u)).re := Complex.reCLM.contDiff.comp (eval_cd _)
  have cf0 : ContDiff ℝ 1 f0 := cF.sub (cχ.mul cl)
  have hclose : ∀ z, |f0 z - D.F z| < ε / 4 := fun z => by
    have := (hP u z).1
    rw [show f0 z - D.F z = -(χ z * (eval z (lp u)).re) by simp only [f0]; ring, abs_neg]
    exact this.trans_lt u3
  let h : MvPolynomial (Fin (d + 1)) ℂ := D.g - lp u
  have hh : ∀ z i, eval z (pderiv i h) = eval z (pderiv i D.g) - u i := fun z i => by simp only [h, map_sub, lp_d, eval_C]
  have hin0 : ∀ z, ‖z‖ < ρ → f0 =ᶠ[𝓝 z] fun z => (eval z h).re := fun z hz => by
    filter_upwards [χ1 z hz, continuous_norm.continuousAt.eventually_lt_const hz] with w hw hw2
    have h1 := (hin w (by linarith)).1
    show D.F w - χ w * (eval w (lp u)).re = _
    rw [hw, one_mul, map_sub, Complex.sub_re]
    rw [D.F_low h1.le]
  have hSin : ∀ p ∈ S, ‖p‖ < ρ := fun p hp => by
    by_contra h1
    obtain ⟨i, hi⟩ := hm' p (not_lt.1 h1)
    rw [(hS p).1 hp i] at hi
    linarith [norm_le_pi_norm u i]
  have hcr : ∀ z, fderiv ℝ f0 z = 0 → |f0 z| ≤ 5 / 4 * ε → z ∈ S := fun z h1 h2 => by
    rcases lt_or_ge ‖z‖ ρ with h3 | h3
    · rw [(hin0 z h3).fderiv_eq, (hasDRe h z).fderiv] at h1
      exact (hS z).2 fun i => by have := dRe_zero h1 i; rw [hh] at this; exact sub_eq_zero.1 this
    · exfalso
      have h4 : |D.F z| ≤ 2 * ε := by
        have := abs_lt.1 (hclose z); have h2 := abs_le.1 h2
        rw [abs_le]; constructor <;> linarith
      have h5 : fderiv ℝ f0 z = fderiv ℝ D.F z - fderiv ℝ (fun z => χ z * (eval z (lp u)).re) z :=
        ((cF.differentiable one_ne_zero z).hasFDerivAt.sub ((cχ.mul cl).differentiable one_ne_zero z).hasFDerivAt).fderiv
      rw [h1] at h5
      have h6 := hm z h3 h4
      rw [sub_eq_zero.1 h5.symm] at h6
      linarith [(hP u z).2]
  have hSm : ∀ p ∈ S, ∃ L : (Fin (d + 1) → ℂ) ≃L[ℝ] WW d × WW d, Sm f0 p L := fun p hp => by
    obtain ⟨L, hL⟩ := sm_poly h p (fun i => by rw [hh, (hS p).1 hp i, sub_self]) (by
      have h1 : ∀ i j, pderiv j (pderiv i h) = pderiv j (pderiv i D.g) := fun i j => by simp only [h, map_sub, lp_d, pderiv_C, sub_zero]
      intro v hv
      exact hN p hp v fun i => by simpa only [h1] using hv i)
    exact ⟨L, sm_congr (hin0 p (hSin p hp)) hL⟩
  obtain ⟨f, e1, e2, e3, e4, e5, -, e7⟩ := multi cf0 S hSm (Metric.isOpen_ball (x := 0) (ε := ρ)) (fun p hp => mem_ball_zero_iff.2 (hSin p hp)) (show 0 < ε / 4 by positivity) S le_rfl
  have hfin : ∀ z, ‖z‖ ≤ 2 * ρ → |f z| < ε := fun z hz => by
    have a1 := abs_lt.1 (hin z hz).2; have a2 := abs_lt.1 (hclose z); have a3 := abs_lt.1 (e3 z)
    rw [abs_lt]; constructor <;> linarith
  refine ⟨f, e1, fun z hz => ?_, e4, e5, fun p hp => hfin p (by linarith [hSin p hp]), fun z h1 h2 => ?_⟩
  · have : ‖z‖ ≤ 2 * ρ := by
      by_contra h1
      push Not at h1
      refine hz ?_
      rw [e2 z (fun h => by rw [mem_ball_zero_iff] at h; linarith)]
      show D.F z - χ z * _ = _
      rw [χ0 z h1.le]; ring
    exact ⟨(hin z this).2.trans (by linarith), hfin z this⟩
  · have hz : z ∈ S := (e7 z h1).elim (fun h3 => hcr z h3 (by
      have a3 := abs_lt.1 (e3 z); have a4 := abs_le.1 h2
      rw [abs_le]; constructor <;> linarith)) id
    exact ⟨hfin z (by linarith [hSin z hz]), hz⟩

end WLevel
end
end
