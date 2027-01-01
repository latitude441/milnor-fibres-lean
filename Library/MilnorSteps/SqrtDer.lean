/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ExistsNear

@[expose] public section

/-!
# The derivative of an integral along a moved path

HAND PROOF. Let `T_y(s)` be the moved path, `T'_y` its derivative, `g_y` the moved branch with `g_y² = ∏ (T_y - y_ν)^(e_ν)`, and `V_ν(y) = ∫ T'_y g_y / (T_y - y_ν) ds`. (1) `sqrt_der`: a continuous square root of a differentiable function, not 0 at the point, is differentiable with the usual formula. So `g_y' = T'_y g_y ∑ (e_ν/2)/(T_y - y_ν)` (`gy_der`). (2) `exact0`: the integral of a derivative is 0 if the function has the same value at both ends; here the branch is 0 at both ends, or the path and the branch are closed (`bd_eq`). From `g_y` one gets `∑ (e_ν/2) V_ν = 0` (`sum_V`), and from `g_y T_y` the identity of Euler
`(1 + ∑ e_ν/2) F = -∑ (e_ν/2) y_ν V_ν` (`euler`). (3) `F_deriv`: differentiate `F(y) = ∫ T'_y g_y ds` under the integral sign; the functions are bounded and depend on `y` in a differentiable way. The part of the result that comes from the motion of the path is a total derivative, and its integral is 0 by (2). So `dF = -∑ (e_ν/2) V_ν dy_ν`. (4) `V_deriv`: in the same way `dV_ν` is the integral of `T'_y g_y/(T_y - y_ν) · ∑_l (e_l/2)(dy_ν - dy_l)/(T_y - y_l)`; the total derivative that is removed makes the terms with `dy_ν - dy_l` out of the terms with `dy_l`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1I

open Complex Set MeasureTheory Filter Topology

open scoped Interval

variable {ι : Type*} [Fintype ι]

variable {e : ι → ℤ} {y₀ : ι → ℂ} {δ g : ℝ → ℂ} {τ τ' : ℝ → ((ι → ℂ) →L[ℂ] ℂ)} {κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)}

theorem sqrt_der {f ψ : ℝ → ℂ} {ψ' : ℂ} {s : ℝ} (hc : ContinuousAt f s) (hs : ∀ᶠ z in 𝓝 s, f z ^ 2 = ψ z) (h0 : f s ≠ 0) (hd : HasDerivAt ψ ψ' s) :
    HasDerivAt f (ψ' / (2 * f s)) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  have h2 : f s + f s ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h0
  have h1 : Tendsto (fun z => (f z + f s)) (𝓝[≠] s) (𝓝 (f s + f s)) := (hc.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have h3 := hd.div h1 h2
  rw [← two_mul] at h3
  refine h3.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hs, h1.eventually_ne h2] with z hz hz2
  have hs' := hs.self_of_nhds
  rw [Pi.div_apply, div_eq_iff hz2, slope_def_module, slope_def_module, ← hz, ← hs', smul_mul_assoc]
  congr 1; ring

theorem app_der {τ : ℝ → ((ι → ℂ) →L[ℂ] ℂ)} {t' : (ι → ℂ) →L[ℂ] ℂ} {s : ℝ} (h : HasDerivAt τ t' s) (ξ : ι → ℂ) : HasDerivAt (fun s => τ s ξ) (t' ξ) s :=
  (((ContinuousLinearMap.apply ℂ ℂ ξ).restrictScalars ℝ).hasFDerivAt (x := τ s)).comp_hasDerivAt s h

/-- `(p - y_ν)^(-1)` times the branch, on the moved path -/
noncomputable def vv (e : ι → ℤ) (y₀ : ι → ℂ) (δ g : ℝ → ℂ) (κ : ι → ℝ → ((ι → ℂ) →L[ℂ] ℂ)) (ν : ι) (y : ι → ℂ) (s : ℝ) : ℂ :=
  g s / (δ s - y₀ ν) * (Pi e y₀ κ s y / ro y₀ κ ν s y)

theorem vv_eq (H : Mv e y₀ δ g τ τ' κ) (y : ι → ℂ) (ν : ι) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    vv e y₀ δ g κ ν y s = gy e y₀ g κ y s / (T y₀ δ τ y s - y ν) := by
  unfold vv gy; rw [T_sub H y ν hs, div_mul_div_comm]

variable {r : ℝ}

section pt

variable (H : Mv e y₀ δ g τ τ' κ) (hN : Near y₀ κ r) {y : ι → ℂ} (hy : y ∈ Metric.closedBall y₀ r)

include H hN hy

theorem T_ne {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ν : ι) : T y₀ δ τ y s - y ν ≠ 0 := by
  rw [T_sub H y ν (Ioo_subset_Icc_self hs)]
  exact mul_ne_zero (sub_ne_zero.2 (H.free s hs ν)) (ro_slit hN hy ν (Ioo_subset_Icc_self hs)).2

theorem kro {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ν : ι) (ξ : ι → ℂ) : κ ν s ξ / ro y₀ κ ν s y = (τ s ξ - ξ ν) / (T y₀ δ τ y s - y ν) := by
  have hsI := Ioo_subset_Icc_self hs
  have h1 := H.κe ν s hsI ξ
  have h2 := sub_ne_zero.2 (H.free s hs ν)
  have h3 := (ro_slit hN hy ν hsI).2
  rw [T_sub H y ν hsI, ← h1]; field_simp

theorem gy_ne {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : gy e y₀ g κ y s ≠ 0 := by
  intro h0
  have h := gy_sq H hN hy (Ioo_subset_Icc_self hs)
  rw [h0, zero_pow two_ne_zero] at h
  obtain ⟨ν, -, hν⟩ := Finset.prod_eq_zero_iff.1 h.symm
  exact zpow_ne_zero _ (T_ne H hN hy hs ν) hν

theorem gy_cont : ContinuousOn (gy e y₀ g κ y) (Icc 0 1) := by
  unfold gy; exact H.gcont.mul (slice (Pi_joint H hN) hy)

theorem T_cont : ContinuousOn (T y₀ δ τ y) (Icc 0 1) := by
  have h1 : Continuous τ := continuous_iff_continuousAt.2 fun s => (H.τd s).continuousAt
  unfold T; exact H.cont.add (h1.clm_apply continuous_const).continuousOn

theorem krc (ν : ι) (ξ : ι → ℂ) : ContinuousOn (fun s => κ ν s ξ / ro y₀ κ ν s y) (Icc 0 1) :=
  ((H.κc ν).clm_apply continuousOn_const).div (slice (ro_joint H ν r) hy) fun s hs => (ro_slit hN hy ν hs).2

theorem vv_good (ν : ι) : WG (vv e y₀ δ g κ ν y) :=
  (H.bdd ν).mul (Good.of_cont ((slice (Pi_joint H hN) hy).div (slice (ro_joint H ν r) hy) fun s hs => (ro_slit hN hy ν hs).2))

theorem gy_good : Good (gy e y₀ g κ y) := Good.of_cont (gy_cont H hN hy)

theorem T_der {s : ℝ} (h : DifferentiableAt ℝ δ s) : HasDerivAt (T y₀ δ τ y) (T' y₀ δ τ' y s) s := by
  unfold T T'
  exact h.hasDerivAt.add (app_der (H.τd s) _)

theorem gy_der {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (h : DifferentiableAt ℝ δ s) :
    HasDerivAt (gy e y₀ g κ y) (T' y₀ δ τ' y s * ∑ ν, (e ν / 2 : ℂ) * vv e y₀ δ g κ ν y s) s := by
  classical
  have hT := T_der H hN hy h
  have hn : Ioo (0:ℝ) 1 ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hψ : HasDerivAt (fun s => ∏ ν, (T y₀ δ τ y s - y ν) ^ (e ν)) (gy e y₀ g κ y s ^ 2 * ∑ ν, (e ν : ℂ) * (T' y₀ δ τ' y s / (T y₀ δ τ y s - y ν))) s := by
    have h1 := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun ν s => (T y₀ δ τ y s - y ν) ^ (e ν)) (f' := fun ν => (e ν : ℂ) * (T y₀ δ τ y s - y ν) ^ (e ν - 1) * T' y₀ δ τ' y s) (x := s)
      (fun ν _ => HasDerivAt.comp (h₂ := fun z : ℂ => z ^ (e ν)) s (hasDerivAt_zpow (e ν) _ (Or.inl (T_ne H hN hy hs ν))) (hT.sub_const (y ν)))
    convert h1 using 1
    rw [gy_sq H hN hy (Ioo_subset_Icc_self hs), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have h2 := T_ne H hN hy hs ν
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ν), zpow_sub_one₀ h2, smul_eq_mul]; field_simp
  have h2 := sqrt_der ((gy_cont H hN hy).continuousAt (Icc_mem_nhds hs.1 hs.2)) (by filter_upwards [hn] with z hz using gy_sq H hN hy (Ioo_subset_Icc_self hz)) (gy_ne H hN hy hs) hψ
  convert h2 using 1
  have h3 := gy_ne H hN hy hs
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [vv_eq H y ν (Ioo_subset_Icc_self hs)]
  have h2 := T_ne H hN hy hs ν
  field_simp

theorem bd_eq : gy e y₀ g κ y 0 = 0 ∧ gy e y₀ g κ y 1 = 0 ∨ (gy e y₀ g κ y 0 = gy e y₀ g κ y 1 ∧ T y₀ δ τ y 0 = T y₀ δ τ y 1 ∧ τ 0 = τ 1 ∧ ∀ ν, κ ν 0 = κ ν 1) := by
  rcases H.bd with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · left; unfold gy; rw [h1, h2]; simp
  · right
    refine ⟨?_, by unfold T; rw [h2, h3], h3, h4⟩
    unfold gy Pi ro; rw [h1]; simp only [h4]

theorem exact0 {E X Y : ℝ → ℂ} (hE : ContinuousOn E (Icc 0 1)) (h01 : E 0 = E 1) (hX : WG X) (hY : WG Y)
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ δ s → HasDerivAt E (T' y₀ δ τ' y s * X s + Y s) s) : ∫ s in (0:ℝ)..1, (T' y₀ δ τ' y s * X s + Y s) = 0 := by
  obtain ⟨F, C, hF⟩ := H.pw
  rw [integral_eq_of_hasDerivAt_off_countable_of_le E _ zero_le_one F.countable_toSet hE (fun s hs => hd s hs.1 (hF s hs.1 (by simpa using hs.2)).1) (T'_int H hX hY y), h01, sub_self]

/-- the integrals of `1/(p - y_ν)` times the branch -/
theorem sum_V : ∑ ν, (e ν / 2 : ℂ) * ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s = 0 := by
  have hz : WG (G := ℂ) fun _ => 0 := (Good.of_cont continuousOn_const).w
  have h := exact0 H hN hy (E := gy e y₀ g κ y) (X := fun s => ∑ ν, (e ν / 2 : ℂ) * vv e y₀ δ g κ ν y s) (Y := fun _ => 0) (gy_cont H hN hy)
    (by rcases bd_eq H hN hy with h | h; exacts [h.1.trans h.2.symm, h.1]) (WG.sum _ fun ν _ => (Good.of_cont continuousOn_const).mulw (vv_good H hN hy ν)) hz
    (fun s hs hd => by rw [add_zero]; exact gy_der H hN hy hs hd)
  rw [← h]
  simp only [add_zero, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun ν _ => by
    simpa using T'_int H ((Good.of_cont (f := fun _ => (e ν / 2 : ℂ)) continuousOn_const).mulw (vv_good H hN hy ν)) hz y]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring

/-- the identity of Euler -/
theorem euler : (1 + ∑ ν, (e ν / 2 : ℂ)) * (∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * gy e y₀ g κ y s) = - ∑ ν, (e ν / 2 : ℂ) * y ν * ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s := by
  have hz : WG (G := ℂ) fun _ => 0 := (Good.of_cont continuousOn_const).w
  have hc : ∀ c : ℂ, Good (G := ℂ) fun _ => c := fun c => Good.of_cont continuousOn_const
  have h := exact0 H hN hy (E := fun s => gy e y₀ g κ y s * T y₀ δ τ y s) (X := fun s => (1 + ∑ ν, (e ν / 2 : ℂ)) * gy e y₀ g κ y s + ∑ ν, ((e ν / 2 : ℂ) * y ν) * vv e y₀ δ g κ ν y s) (Y := fun _ => 0)
    ((gy_cont H hN hy).mul (T_cont H hN hy)) (by rcases bd_eq H hN hy with h | h; exacts [(by simp [h.1, h.2]), (by simp only [h.1, h.2.1])])
    (((hc _).mul (gy_good H hN hy)).w.add (WG.sum _ fun ν _ => (hc _).mulw (vv_good H hN hy ν))) hz
    (fun s hs hd => by
      have h1 := (gy_der H hN hy hs hd).mul (T_der H hN hy hd)
      convert h1 using 1
      rw [add_zero, add_mul, one_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      have : ∀ ν, T' y₀ δ τ' y s * ((e ν / 2 : ℂ) * vv e y₀ δ g κ ν y s) * T y₀ δ τ y s = T' y₀ δ τ' y s * ((e ν / 2 : ℂ) * gy e y₀ g κ y s) + T' y₀ δ τ' y s * ((e ν / 2 : ℂ) * y ν * vv e y₀ δ g κ ν y s) := fun ν => by
        rw [vv_eq H y ν (Ioo_subset_Icc_self hs)]
        have := T_ne H hN hy hs ν
        field_simp; ring
      rw [Finset.sum_congr rfl fun ν _ => this ν, Finset.sum_add_distrib]; ring)
  simp only [add_zero] at h
  have e1 : ∀ s, T' y₀ δ τ' y s * ((1 + ∑ ν, (e ν / 2 : ℂ)) * gy e y₀ g κ y s + ∑ ν, ((e ν / 2 : ℂ) * y ν) * vv e y₀ δ g κ ν y s) =
      (1 + ∑ ν, (e ν / 2 : ℂ)) * (T' y₀ δ τ' y s * gy e y₀ g κ y s) + ∑ ν, ((e ν / 2 : ℂ) * y ν) * (T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s) := fun s => by
    rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun ν _ => by ring
  have i1 : IntervalIntegrable (fun s => T' y₀ δ τ' y s * gy e y₀ g κ y s) volume 0 1 := by simpa using T'_int H (gy_good H hN hy).w hz y
  have i2 : ∀ ν, IntervalIntegrable (fun s => T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s) volume 0 1 := fun ν => by simpa using T'_int H (vv_good H hN hy ν) hz y
  have i3 : IntervalIntegrable (fun s => ∑ ν, ((e ν / 2 : ℂ) * y ν) * (T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s)) volume 0 1 := by
    have := IntervalIntegrable.sum Finset.univ (f := fun ν s => ((e ν / 2 : ℂ) * y ν) * (T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s)) fun ν _ => (i2 ν).const_mul _
    simpa [Finset.sum_fn] using this
  rw [intervalIntegral.integral_congr (fun s _ => e1 s), intervalIntegral.integral_add (i1.const_mul _) i3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun ν _ => (i2 ν).const_mul _] at h
  simp only [intervalIntegral.integral_const_mul] at h
  linear_combination h

end pt

/-- `dF = - ∑ (e_ν/2) V_ν dy_ν` -/
theorem F_deriv (H : Mv e y₀ δ g τ τ' κ) (hN : Near y₀ κ r) {y : ι → ℂ} (hy : y ∈ Metric.ball y₀ r) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * gy e y₀ g κ y s) L y ∧
      ∀ ξ, L ξ = - ∑ ν, (e ν / 2 : ℂ) * ξ ν * ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s := by
  have hyc := Metric.ball_subset_closedBall hy
  have hz : WG (G := ℂ) fun _ => 0 := (Good.of_cont continuousOn_const).w
  have hc : ∀ c : ℂ, Good (G := ℂ) fun _ => c := fun c => Good.of_cont continuousOn_const
  have hPi := Pi_joint H hN
  have hk' : ContinuousOn (fun q : ℝ × (ι → ℂ) => Pi e y₀ κ q.1 q.2 • ∑ ν, ((e ν / 2 : ℂ) / ro y₀ κ ν q.1 q.2) • κ ν q.1) (Bx y₀ r) :=
    hPi.smul (continuousOn_finsetSum _ fun ν _ => (continuousOn_const.div (ro_joint H ν r) fun q hq => (ro_slit hN hq.2 ν hq.1).2).smul (κ_joint H ν r))
  have h := int_deriv H hN.1 (Good.of_cont H.gcont).w hPi hk' (fun s hs z hz => Pi_dy hN (Metric.ball_subset_closedBall hz) hs) hy
  refine ⟨_, h, fun ξ => ?_⟩
  have hgk' : Good fun s => g s • (Pi e y₀ κ s y • ∑ ν, ((e ν / 2 : ℂ) / ro y₀ κ ν s y) • κ ν s) := (Good.of_cont H.gcont).smul (Good.of_cont (slice (k := fun s y => Pi e y₀ κ s y • ∑ ν, ((e ν / 2 : ℂ) / ro y₀ κ ν s y) • κ ν s) hk' hyc))
  have hI := T'_int H hgk'.w ((gy_good H hN hyc).smul (Good.of_cont H.τ'c.continuousOn)).w y
  refine (ContinuousLinearMap.intervalIntegral_apply hI ξ).trans ?_
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun s => (H.τd s).continuousAt
  have hτ : Good fun s => τ s ξ := Good.of_cont (hτc.clm_apply continuous_const).continuousOn
  have hτ' : Good fun s => τ' s ξ := Good.of_cont (H.τ'c.clm_apply continuous_const).continuousOn
  have gX : WG fun s => (∑ ν, (e ν / 2 : ℂ) * vv e y₀ δ g κ ν y s) * τ s ξ := (WG.sum _ fun ν _ => (hc _).mulw (vv_good H hN hyc ν)).mul hτ
  have gY : WG fun s => gy e y₀ g κ y s * τ' s ξ := ((gy_good H hN hyc).mul hτ').w
  have hE := exact0 H hN hyc (E := fun s => gy e y₀ g κ y s * τ s ξ) (X := fun s => (∑ ν, (e ν / 2 : ℂ) * vv e y₀ δ g κ ν y s) * τ s ξ) (Y := fun s => gy e y₀ g κ y s * τ' s ξ)
    ((gy_cont H hN hyc).mul (hτc.clm_apply continuous_const).continuousOn) (by rcases bd_eq H hN hyc with h | h; exacts [(by simp [h.1, h.2]), (by simp only [h.1, h.2.2.1])]) gX gY
    (fun s hs hd => by
      have h1 := (gy_der H hN hyc hs hd).mul (app_der (H.τd s) ξ)
      convert h1 using 1; ring)
  have i2 : ∀ ν, IntervalIntegrable (fun s => T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s) volume 0 1 := fun ν => by simpa using T'_int H (vv_good H hN hyc ν) hz y
  have iE : IntervalIntegrable (fun s => T' y₀ δ τ' y s * ((∑ ν, (e ν / 2 : ℂ) * vv e y₀ δ g κ ν y s) * τ s ξ) + gy e y₀ g κ y s * τ' s ξ) volume 0 1 := T'_int H gX gY y
  have i3 : IntervalIntegrable (fun s => ∑ ν, (-((e ν / 2 : ℂ) * ξ ν)) * (T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s)) volume 0 1 := by
    have := IntervalIntegrable.sum Finset.univ (f := fun ν s => (-((e ν / 2 : ℂ) * ξ ν)) * (T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s)) fun ν _ => (i2 ν).const_mul _
    simpa [Finset.sum_fn] using this
  have pt : ∀ᵐ s : ℝ, s ∈ Ι (0:ℝ) 1 → (T' y₀ δ τ' y s • (g s • (Pi e y₀ κ s y • ∑ ν, ((e ν / 2 : ℂ) / ro y₀ κ ν s y) • κ ν s)) + (g s * Pi e y₀ κ s y) • τ' s) ξ =
      (T' y₀ δ τ' y s * ((∑ ν, (e ν / 2 : ℂ) * vv e y₀ δ g κ ν y s) * τ s ξ) + gy e y₀ g κ y s * τ' s ξ) + ∑ ν, (-((e ν / 2 : ℂ) * ξ ν)) * (T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s) := by
    have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with s h1 h2
    rw [uIoc_of_le zero_le_one] at h2
    have hs : s ∈ Ioo (0:ℝ) 1 := ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
    have e1 : ∀ ν, (e ν / 2 : ℂ) / ro y₀ κ ν s y * κ ν s ξ = (e ν / 2 : ℂ) * ((τ s ξ - ξ ν) / (T y₀ δ τ y s - y ν)) := fun ν => by
      rw [← kro H hN hyc hs ν ξ]; ring
    rw [Finset.sum_congr rfl fun ν _ => e1 ν]
    have e2 : ∀ ν, vv e y₀ δ g κ ν y s = gy e y₀ g κ y s / (T y₀ δ τ y s - y ν) := fun ν => vv_eq H y ν (Ioo_subset_Icc_self hs)
    simp only [e2]
    unfold gy
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  refine (intervalIntegral.integral_congr_ae pt).trans ?_
  rw [intervalIntegral.integral_add iE i3, hE, zero_add,
    intervalIntegral.integral_finsetSum fun ν _ => (i2 ν).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [intervalIntegral.integral_const_mul]; ring

/-- the derivative of `V_ν` -/
theorem V_deriv (H : Mv e y₀ δ g τ τ' κ) (hN : Near y₀ κ r) {y : ι → ℂ} (hy : y ∈ Metric.ball y₀ r) (ν : ι) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * vv e y₀ δ g κ ν y s) L y ∧
      ∀ ξ, IntervalIntegrable (fun s => T' y₀ δ τ' y s * (vv e y₀ δ g κ ν y s * ∑ l, (e l / 2 : ℂ) * ((ξ ν - ξ l) / (T y₀ δ τ y s - y l)))) volume 0 1 ∧
        L ξ = ∫ s in (0:ℝ)..1, T' y₀ δ τ' y s * (vv e y₀ δ g κ ν y s * ∑ l, (e l / 2 : ℂ) * ((ξ ν - ξ l) / (T y₀ δ τ y s - y l))) := by
  have hyc := Metric.ball_subset_closedBall hy
  have hc : ∀ c : ℂ, Good (G := ℂ) fun _ => c := fun c => Good.of_cont continuousOn_const
  have hk : ContinuousOn (fun q : ℝ × (ι → ℂ) => Pi e y₀ κ q.1 q.2 / ro y₀ κ ν q.1 q.2) (Bx y₀ r) := (Pi_joint H hN).div (ro_joint H ν r) fun q hq => (ro_slit hN hq.2 ν hq.1).2
  have hk' : ContinuousOn (fun q : ℝ × (ι → ℂ) => (Pi e y₀ κ q.1 q.2 / ro y₀ κ ν q.1 q.2) • (∑ l, ((e l / 2 : ℂ) / ro y₀ κ l q.1 q.2) • κ l q.1 - (1 / ro y₀ κ ν q.1 q.2) • κ ν q.1)) (Bx y₀ r) :=
    hk.smul ((continuousOn_finsetSum _ fun l _ => (continuousOn_const.div (ro_joint H l r) fun q hq => (ro_slit hN hq.2 l hq.1).2).smul (κ_joint H l r)).sub
      ((continuousOn_const.div (ro_joint H ν r) fun q hq => (ro_slit hN hq.2 ν hq.1).2).smul (κ_joint H ν r)))
  have h := int_deriv H hN.1 (H.bdd ν) (k := fun s y => Pi e y₀ κ s y / ro y₀ κ ν s y)
    (k' := fun s y => (Pi e y₀ κ s y / ro y₀ κ ν s y) • (∑ l, ((e l / 2 : ℂ) / ro y₀ κ l s y) • κ l s - (1 / ro y₀ κ ν s y) • κ ν s)) hk hk' (fun s hs z hz => by
    have hz' := Metric.ball_subset_closedBall hz
    have h0 := (ro_slit hN hz' ν hs).2
    have h1 := (Pi_dy (e := e) hN hz' hs).mul ((hasDerivAt_inv h0).comp_hasFDerivAt z (ro_dy (y₀ := y₀) (κ := κ) ν s z))
    refine (h1.congr_fderiv ?_)
    ext ξ
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp]
    field_simp; ring) hy
  refine ⟨_, h, fun ξ => ?_⟩
  have hv := vv_good H hN hyc ν
  have hgk' : WG fun s => (g s / (δ s - y₀ ν)) • ((Pi e y₀ κ s y / ro y₀ κ ν s y) • (∑ l, ((e l / 2 : ℂ) / ro y₀ κ l s y) • κ l s - (1 / ro y₀ κ ν s y) • κ ν s)) :=
    (H.bdd ν).smul (Good.of_cont (slice (k := fun s y => (Pi e y₀ κ s y / ro y₀ κ ν s y) • (∑ l, ((e l / 2 : ℂ) / ro y₀ κ l s y) • κ l s - (1 / ro y₀ κ ν s y) • κ ν s)) hk' hyc))
  have hI := T'_int H hgk' (hv.smul (Good.of_cont H.τ'c.continuousOn)) y
  have hτ' : Good fun s => τ' s ξ := Good.of_cont (H.τ'c.clm_apply continuous_const).continuousOn
  have hkr : Good fun s => κ ν s ξ / ro y₀ κ ν s y := Good.of_cont (krc H hN hyc ν ξ)
  have gX : WG fun s => (∑ l, (e l / 2 : ℂ) * vv e y₀ δ g κ l y s) * (κ ν s ξ / ro y₀ κ ν s y) + (-1) * (vv e y₀ δ g κ ν y s * (κ ν s ξ / ro y₀ κ ν s y)) :=
    ((WG.sum _ fun l _ => (hc _).mulw (vv_good H hN hyc l)).mul hkr).add ((hc _).mulw (hv.mul hkr))
  have gY : WG fun s => vv e y₀ δ g κ ν y s * τ' s ξ := hv.mul hτ'
  have hE := exact0 H hN hyc (E := fun s => gy e y₀ g κ y s * (κ ν s ξ / ro y₀ κ ν s y)) (X := fun s => (∑ l, (e l / 2 : ℂ) * vv e y₀ δ g κ l y s) * (κ ν s ξ / ro y₀ κ ν s y) + (-1) * (vv e y₀ δ g κ ν y s * (κ ν s ξ / ro y₀ κ ν s y))) (Y := fun s => vv e y₀ δ g κ ν y s * τ' s ξ)
    ((gy_cont H hN hyc).mul (krc H hN hyc ν ξ)) (by
      rcases bd_eq H hN hyc with h | h
      · simp only [h.1, h.2, zero_mul]
      · have : ro y₀ κ ν 0 y = ro y₀ κ ν 1 y := by unfold ro; rw [h.2.2.2 ν]
        simp only [h.1, h.2.2.2 ν, this]) gX gY
    (fun s hs hd => by
      have hn : Ioo (0:ℝ) 1 ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
      have h0 := T_ne H hN hyc hs ν
      have h1 := (gy_der H hN hyc hs hd).mul (((app_der (H.τd s) ξ).sub_const (ξ ν)).div ((T_der H hN hyc hd).sub_const (y ν)) h0)
      have h2 : (fun s => gy e y₀ g κ y s * (κ ν s ξ / ro y₀ κ ν s y)) =ᶠ[𝓝 s] fun s => gy e y₀ g κ y s * ((τ s ξ - ξ ν) / (T y₀ δ τ y s - y ν)) := by
        filter_upwards [hn] with z hz; rw [kro H hN hyc hz ν ξ]
      refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
      rw [kro H hN hyc hs ν ξ, vv_eq H y ν (Ioo_subset_Icc_self hs)]
      generalize (∑ l, (e l / 2 : ℂ) * vv e y₀ δ g κ l y s) = S
      simp only [_root_.Pi.div_apply]
      field_simp; ring)
  have pt : ∀ᵐ s : ℝ, s ∈ Ι (0:ℝ) 1 → (T' y₀ δ τ' y s • ((g s / (δ s - y₀ ν)) • ((Pi e y₀ κ s y / ro y₀ κ ν s y) • (∑ l, ((e l / 2 : ℂ) / ro y₀ κ l s y) • κ l s - (1 / ro y₀ κ ν s y) • κ ν s))) + (g s / (δ s - y₀ ν) * (Pi e y₀ κ s y / ro y₀ κ ν s y)) • τ' s) ξ -
      (T' y₀ δ τ' y s * ((∑ l, (e l / 2 : ℂ) * vv e y₀ δ g κ l y s) * (κ ν s ξ / ro y₀ κ ν s y) + (-1) * (vv e y₀ δ g κ ν y s * (κ ν s ξ / ro y₀ κ ν s y))) + vv e y₀ δ g κ ν y s * τ' s ξ) =
      T' y₀ δ τ' y s * (vv e y₀ δ g κ ν y s * ∑ l, (e l / 2 : ℂ) * ((ξ ν - ξ l) / (T y₀ δ τ y s - y l))) := by
    have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with s h1 h2
    rw [uIoc_of_le zero_le_one] at h2
    have hs : s ∈ Ioo (0:ℝ) 1 := ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
    have e1 : ∀ ν, (e ν / 2 : ℂ) / ro y₀ κ ν s y * κ ν s ξ = (e ν / 2 : ℂ) * ((τ s ξ - ξ ν) / (T y₀ δ τ y s - y ν)) := fun ν => by
      rw [← kro H hN hyc hs ν ξ]; ring
    have e3 : 1 / ro y₀ κ ν s y * κ ν s ξ = (τ s ξ - ξ ν) / (T y₀ δ τ y s - y ν) := by rw [← kro H hN hyc hs ν ξ]; ring
    have e4 : g s / (δ s - y₀ ν) * (Pi e y₀ κ s y / ro y₀ κ ν s y) = vv e y₀ δ g κ ν y s := rfl
    rw [Finset.sum_congr rfl fun ν _ => e1 ν, e3, kro H hN hyc hs ν ξ, e4, ← mul_assoc (g s / (δ s - y₀ ν)), e4]
    have e2 : ∀ ν, vv e y₀ δ g κ ν y s = gy e y₀ g κ y s / (T y₀ δ τ y s - y ν) := fun ν => vv_eq H y ν (Ioo_subset_Icc_self hs)
    have e5 : (∑ l, (e l / 2 : ℂ) * vv e y₀ δ g κ l y s) * ((τ s ξ - ξ ν) / (T y₀ δ τ y s - y ν)) = vv e y₀ δ g κ ν y s * ∑ l, (e l / 2 : ℂ) * ((τ s ξ - ξ ν) / (T y₀ δ τ y s - y l)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [e2 l, e2 ν]; ring
    have e6 : ∑ l, (e l / 2 : ℂ) * ((ξ ν - ξ l) / (T y₀ δ τ y s - y l)) = ∑ l, (e l / 2 : ℂ) * ((τ s ξ - ξ l) / (T y₀ δ τ y s - y l)) - ∑ l, (e l / 2 : ℂ) * ((τ s ξ - ξ ν) / (T y₀ δ τ y s - y l)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e5, e6]; ring
  have iE : IntervalIntegrable (fun s => T' y₀ δ τ' y s * ((∑ l, (e l / 2 : ℂ) * vv e y₀ δ g κ l y s) * (κ ν s ξ / ro y₀ κ ν s y) + (-1) * (vv e y₀ δ g κ ν y s * (κ ν s ξ / ro y₀ κ ν s y))) + vv e y₀ δ g κ ν y s * τ' s ξ) volume 0 1 := T'_int H gX gY y
  have iD : IntervalIntegrable (fun s => (T' y₀ δ τ' y s • ((g s / (δ s - y₀ ν)) • ((Pi e y₀ κ s y / ro y₀ κ ν s y) • (∑ l, ((e l / 2 : ℂ) / ro y₀ κ l s y) • κ l s - (1 / ro y₀ κ ν s y) • κ ν s))) + (g s / (δ s - y₀ ν) * (Pi e y₀ κ s y / ro y₀ κ ν s y)) • τ' s) ξ) volume 0 1 :=
    ⟨(ContinuousLinearMap.apply ℂ ℂ ξ).integrable_comp hI.1, (ContinuousLinearMap.apply ℂ ℂ ξ).integrable_comp hI.2⟩
  have hS := intervalIntegral.integral_sub iD iE
  rw [hE, sub_zero] at hS
  refine ⟨(iD.sub iE).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 pt), (ContinuousLinearMap.intervalIntegral_apply hI ξ).trans ?_⟩
  exact hS.symm.trans (intervalIntegral.integral_congr_ae pt)

end PLZ1I
