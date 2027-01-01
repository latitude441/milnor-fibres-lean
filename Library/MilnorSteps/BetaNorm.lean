/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SqrtDer

@[expose] public section

/-!
# Loops and paths between branch points give admissible motions

HAND PROOF. A path `δ` with a branch `g` of the root of `∏ (p - y_ν)^(e_ν)` is given. A motion moves the path with the points `y`. (1) `mk_loop`: for a closed path that meets no `y_ν`, with `g(0) = g(1)`, the constant motion `0` works; the quotients `1/(δ - y_ν)` are continuous. (2) `mk_path`: let the
path go from `y_a` to `y_b`. Take the motion `τ(s) = A + χ(s)(B - A)` with the coordinates `A`, `B` of the two ends and a smooth step `χ` that is `0` for `s ≤ 1/3` and `1` for `s ≥ 2/3`. Near each end `τ` is the coordinate of that end, so `(τ - y_ν)/(δ - y_ν)` stays continuous. (3) `wg_end`: the
quotient `g/(δ - y_a)` is integrable. For the exponent `1` its square is a bounded function divided by `δ - y_a`, and `|δ - y_a| ≥ c s(1-s)`; compare with the beta integral, whose integrand has the square norm `1/(s(1-s))` (`beta_norm`). For a larger exponent the quotient is bounded.

FIDELITY. This is a support file; it states no printed result.
-/

namespace PLZ1I

open Complex Set MeasureTheory Filter Topology

open scoped Interval

variable {ι : Type*} [Fintype ι] {e : ι → ℤ} {y₀ : ι → ℂ} {δ g : ℝ → ℂ}

/-- the path and the branch -/
structure PD (e : ι → ℤ) (y₀ : ι → ℂ) (δ g : ℝ → ℂ) : Prop where
  cont : ContinuousOn δ (Icc 0 1)
  pw : ∃ (F : Finset ℝ) (C : ℝ), ∀ s ∈ Ioo (0:ℝ) 1, s ∉ F → ContDiffAt ℝ 1 δ s ∧ ‖deriv δ s‖ ≤ C
  gcont : ContinuousOn g (Icc 0 1)
  root : ∀ s ∈ Icc (0:ℝ) 1, g s ^ 2 = ∏ ν, (δ s - y₀ ν) ^ (e ν)
  free : ∀ s ∈ Ioo (0:ℝ) 1, ∀ ν, δ s ≠ y₀ ν

theorem PD.pw' (P : PD e y₀ δ g) : ∃ (F : Finset ℝ) (C : ℝ), ∀ s ∈ Ioo (0:ℝ) 1, s ∉ F → DifferentiableAt ℝ δ s ∧ ‖deriv δ s‖ ≤ C := by
  obtain ⟨F, C, h⟩ := P.pw
  exact ⟨F, C, fun s hs hF => ⟨(h s hs hF).1.differentiableAt one_ne_zero, (h s hs hF).2⟩⟩

theorem mk_loop (P : PD e y₀ δ g) (h0 : δ 0 = δ 1) (hg : g 0 = g 1) (hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ ν, δ s ≠ y₀ ν) :
    Mv e y₀ δ g (fun _ => 0) (fun _ => 0) (fun ν s => -((δ s - y₀ ν)⁻¹ • (ContinuousLinearMap.proj ν : (ι → ℂ) →L[ℂ] ℂ))) where
  cont := P.cont
  pw := P.pw'
  gcont := P.gcont
  root := P.root
  free := P.free
  τd := fun s => hasDerivAt_const s _
  τ'c := continuous_const
  κc := fun ν => (((P.cont.sub continuousOn_const).inv₀ fun s hs => sub_ne_zero.2 (hf s hs ν)).smul continuousOn_const).neg
  κe := fun ν s hs ξ => by
    have := sub_ne_zero.2 (hf s hs ν)
    simp; field_simp
  bdd := fun ν => (Good.of_cont (P.gcont.div (P.cont.sub continuousOn_const) fun s hs => sub_ne_zero.2 (hf s hs ν))).w
  bd := Or.inr ⟨hg, h0, rfl, fun ν => by rw [h0]⟩

theorem beta_norm {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ‖(s : ℂ) ^ ((1/2 : ℂ) - 1) * (1 - (s : ℂ)) ^ ((1/2 : ℂ) - 1)‖ ^ 2 = 1 / (s * (1 - s)) := by
  have h1 : 0 < 1 - s := by linarith [hs.2]
  have h0 := hs.1
  have e1 : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((1/2 : ℂ) - 1).re = -(1/2) := by norm_num
  have e3 : ∀ t : ℝ, 0 < t → (t ^ (-(1/2) : ℝ)) ^ 2 = 1 / t := fun t ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num; exact Real.rpow_neg_one t
  rw [e1, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_cpow_eq_rpow_re_of_pos h1, e2, mul_pow, e3 _ h0, e3 _ h1]
  field_simp

theorem wg_end [DecidableEq ι] (P : PD e y₀ δ g) (pol : ∀ ν, 0 ≤ e ν ∨ ∀ s ∈ Icc (0:ℝ) 1, δ s ≠ y₀ ν) (a : ι) (ea : 1 ≤ e a)
    (sp : e a = 1 → ∃ c > 0, ∀ s ∈ Ioo (0:ℝ) 1, c * (s * (1 - s)) ≤ ‖δ s - y₀ a‖) : WG fun s => g s / (δ s - y₀ a) := by
  have hq : ContinuousOn (fun s => g s / (δ s - y₀ a)) (Ioo 0 1) :=
    (P.gcont.mono Ioo_subset_Icc_self).div ((P.cont.mono Ioo_subset_Icc_self).sub continuousOn_const) fun s hs => sub_ne_zero.2 (P.free s hs a)
  have hA : ContinuousOn (fun s => ∏ ν ∈ Finset.univ.erase a, (δ s - y₀ ν) ^ (e ν)) (Icc 0 1) :=
    continuousOn_finsetProd _ fun ν _ => (P.cont.sub continuousOn_const).zpow₀ _ fun s hs => (pol ν).symm.imp (fun h => sub_ne_zero.2 (h s hs)) id
  have hsq : ∀ s ∈ Ioo (0:ℝ) 1, (g s / (δ s - y₀ a)) ^ 2 = (δ s - y₀ a) ^ (e a - 2) * ∏ ν ∈ Finset.univ.erase a, (δ s - y₀ ν) ^ (e ν) := fun s hs => by
    have h0 := sub_ne_zero.2 (P.free s hs a)
    rw [div_pow, P.root s (Ioo_subset_Icc_self hs), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), zpow_sub₀ h0]
    have : (δ s - y₀ a) ^ (2:ℤ) = (δ s - y₀ a) ^ 2 := by norm_cast
    rw [this]; ring
  rcases ea.eq_or_lt with h1 | h1
  · obtain ⟨c, hc, hc'⟩ := sp h1.symm
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
    have hb := Complex.betaIntegral_convergent (u := 1/2) (v := 1/2) (by norm_num) (by norm_num)
    refine WG.of_le (C := 1 + |C| / c) hb hq fun s hs => ?_
    have h0 := sub_ne_zero.2 (P.free s hs a)
    have hs1 : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, beta_norm hs, ← norm_pow, hsq s hs, ← h1, norm_mul]
    have h2 : ‖(δ s - y₀ a) ^ ((1:ℤ) - 2)‖ ≤ 1 / (c * (s * (1 - s))) := by
      rw [show (1:ℤ) - 2 = -1 by norm_num, zpow_neg_one, norm_inv, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (hc' s hs)
    have h3 : 0 ≤ |C| / c := by positivity
    calc _ ≤ 1 / (c * (s * (1 - s))) * |C| := mul_le_mul h2 ((hC s (Ioo_subset_Icc_self hs)).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      _ = (|C| / c) * (1 / (s * (1 - s))) := by field_simp
      _ ≤ (1 + |C| / c) ^ 2 * (1 / (s * (1 - s))) := by gcongr; nlinarith
  · have hB : ContinuousOn (fun s => (δ s - y₀ a) ^ (e a - 2) * ∏ ν ∈ Finset.univ.erase a, (δ s - y₀ ν) ^ (e ν)) (Icc 0 1) :=
      ((P.cont.sub continuousOn_const).zpow₀ _ fun s _ => Or.inr (by omega)).mul hA
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
    refine Good.w ⟨hq, 1 + C, fun s hs => ?_⟩
    have h2 := hC s (Ioo_subset_Icc_self hs)
    rw [← hsq s hs, norm_pow] at h2
    nlinarith [norm_nonneg (g s / (δ s - y₀ a)), sq_nonneg (‖g s / (δ s - y₀ a)‖ - 1)]

open Classical in
/-- the motion of a path between the points `y_a` and `y_b` -/
theorem mk_path (P : PD e y₀ δ g) (pol : ∀ ν, 0 ≤ e ν ∨ ∀ s ∈ Icc (0:ℝ) 1, δ s ≠ y₀ ν) {a b : ι} (h0 : δ 0 = y₀ a) (h1 : δ 1 = y₀ b)
    (ea : 1 ≤ e a) (eb : 1 ≤ e b) (ia : ∀ ν, ν ≠ a → y₀ ν ≠ y₀ a) (ib : ∀ ν, ν ≠ b → y₀ ν ≠ y₀ b)
    (sp : e a = 1 ∨ e b = 1 → ∃ c > 0, ∀ s ∈ Ioo (0:ℝ) 1, c * (s * (1 - s)) ≤ ‖δ s - y₀ a‖ ∧ c * (s * (1 - s)) ≤ ‖δ s - y₀ b‖) :
    ∃ (τ τ' : ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)), Mv e y₀ δ g τ τ' κ ∧ ContDiff ℝ 1 τ ∧
      τ 0 = ContinuousLinearMap.proj a ∧ τ 1 = ContinuousLinearMap.proj b := by
  set A : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj a
  set B : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj b
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  have hχ : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have χ0 : ∀ s : ℝ, s ≤ 1/3 → χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have χ1 : ∀ s : ℝ, 2/3 ≤ s → χ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
  set τ : ℝ → ((ι → ℂ) →L[ℂ] ℂ) := fun s => A + χ s • (B - A)
  have hτ : ContDiff ℝ 1 τ := contDiff_const.add ((hχ.of_le (by norm_num)).smul contDiff_const)
  have τ0 : ∀ s : ℝ, s ≤ 1/3 → τ s = A := fun s hs => by simp only [τ, χ0 s hs]; ext ξ; simp
  have τ1 : ∀ s : ℝ, 2/3 ≤ s → τ s = B := fun s hs => by simp only [τ, χ1 s hs, one_smul, add_sub_cancel]
  have hd : ∀ s, HasDerivAt τ (deriv χ s • (B - A)) s := fun s =>
    (((hχ.differentiable (by norm_num)) s).hasDerivAt.smul_const (B - A)).const_add A
  have hgz : ∀ s ∈ Icc (0:ℝ) 1, ∀ ν, 1 ≤ e ν → δ s = y₀ ν → g s = 0 := fun s hs ν hν h => by
    have h2 := P.root s hs
    rw [Finset.prod_eq_zero (Finset.mem_univ ν) (by rw [h, sub_self]; exact zero_zpow _ (by omega))] at h2
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  have meet : ∀ s ∈ Icc (0:ℝ) 1, ∀ ν, δ s = y₀ ν → (s = 0 ∧ ν = a) ∨ (s = 1 ∧ ν = b) := fun s hs ν h => by
    rcases hs.1.eq_or_lt with h2 | h2
    · left; refine ⟨h2.symm, ?_⟩; by_contra h3; exact ia ν h3 (by rw [← h, ← h2, h0])
    rcases hs.2.eq_or_lt with h3 | h3
    · right; refine ⟨h3, ?_⟩; by_contra h4; exact ib ν h4 (by rw [← h, h3, h1])
    · exact absurd h (P.free s ⟨h2, h3⟩ ν)
  refine ⟨τ, fun s => deriv χ s • (B - A), fun ν s => (δ s - y₀ ν)⁻¹ • (τ s - ContinuousLinearMap.proj ν), ⟨P.cont, P.pw', P.gcont, P.root, P.free, hd,
    ((hχ.continuous_deriv (by norm_num)).smul continuous_const), fun ν s hs => ?_, fun ν s hs ξ => ?_, fun ν => ?_, Or.inl ⟨hgz 0 (by simp) a ea h0, hgz 1 (by simp) b eb h1⟩⟩, hτ, τ0 0 (by norm_num), τ1 1 (by norm_num)⟩
  · by_cases h : δ s = y₀ ν
    · have hz : ∀ᶠ t in 𝓝 s, τ t - ContinuousLinearMap.proj ν = 0 := by
        rcases meet s hs ν h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · filter_upwards [Iio_mem_nhds (show s < 1/3 by rw [h2]; norm_num)] with t ht; rw [τ0 t (le_of_lt ht), h3]; exact sub_self _
        · filter_upwards [Ioi_mem_nhds (show 2/3 < s by rw [h2]; norm_num)] with t ht; rw [τ1 t (le_of_lt ht), h3]; exact sub_self _
      have h4 : (fun t => (δ t - y₀ ν)⁻¹ • (τ t - ContinuousLinearMap.proj ν)) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [hz] with t ht; rw [ht]; ext ξ; simp
      exact (continuousAt_const.congr h4.symm).continuousWithinAt
    · exact (((P.cont s hs).sub continuousWithinAt_const).inv₀ (sub_ne_zero.2 h)).smul ((hτ.continuous.sub continuous_const).continuousWithinAt)
  · by_cases h : δ s = y₀ ν
    · have hz : τ s - ContinuousLinearMap.proj ν = 0 := by
        rcases meet s hs ν h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [τ0 s (by rw [h2]; norm_num), h3]; exact sub_self _
        · rw [τ1 s (by rw [h2]; norm_num), h3]; exact sub_self _
      have h5 := congrArg (fun L : (ι → ℂ) →L[ℂ] ℂ => L ξ) hz
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.zero_apply] at h5
      rw [h, sub_self, mul_zero, h5]
    · have := sub_ne_zero.2 h
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp
  · by_cases hνa : ν = a
    · subst hνa
      exact wg_end P pol ν ea fun h => by obtain ⟨c, hc, h2⟩ := sp (Or.inl h); exact ⟨c, hc, fun s hs => (h2 s hs).1⟩
    by_cases hνb : ν = b
    · subst hνb
      exact wg_end P pol ν eb fun h => by obtain ⟨c, hc, h2⟩ := sp (Or.inr h); exact ⟨c, hc, fun s hs => (h2 s hs).2⟩
    refine (Good.of_cont (P.gcont.div (P.cont.sub continuousOn_const) fun s hs => sub_ne_zero.2 fun h => ?_)).w
    rcases meet s hs ν h with ⟨-, h3⟩ | ⟨-, h3⟩
    exacts [hνa h3, hνb h3]

end PLZ1I
