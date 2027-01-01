/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# A continuous map that is holomorphic on many lines is holomorphic

HAND PROOF. (1) `c1_of_partial`: if the partial derivatives exist and are continuous on an open set, the map is complex differentiable there: change the coordinates one at a time and use the mean value estimate for each step. (2) `circ_cont`: a circle integral depends continuously on a parameter. (3) `c1_of_lines`: let `k` be continuous
on `T`, and in each coordinate direction let `k` be differentiable on a dense set of lines, off countably many points of each line. On such a line the Cauchy formula holds. Both sides of the formula are continuous in the line, so it holds on all lines near a given point. Then `k` has a power series on each
line, the partial derivative is a circle integral, and it is continuous by (2). Now use (1).

FIDELITY. This is a support file; it states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

open Topology Filter MeasureTheory

namespace PLZ5

variable {B : Type} [Fintype B] [DecidableEq B]

local notation "E" => (B → ℂ)

def ev (i : B) : B → ℂ := Pi.single i 1

theorem pi_dec (h : B → ℂ) : h = ∑ i, h i • ev i := by
  funext j; simp [ev, Finset.sum_apply, Pi.single_apply]

/-- **continuous partial derivatives give a holomorphic map** -/
theorem c1_of_partial {f : E → E} {T : Set E} (hT : IsOpen T) (d : B → E → E) (hd : ∀ i, ∀ o ∈ T, HasDerivAt (fun t : ℂ => f (o + t • ev i)) (d i o) 0) (hc : ∀ i, ContinuousOn (d i) T) : ContDiffOn ℂ 1 f T := by
  let L : E → E →L[ℂ] E := fun o => ∑ i, (ContinuousLinearMap.proj i : E →L[ℂ] ℂ).smulRight (d i o)
  have hL : ∀ o h, L o h = ∑ i, h i • d i o := fun o h => by simp [L]
  have key : ∀ o ∈ T, HasFDerivAt f (L o) o := by
    intro o ho
    let p : Finset B → E → E := fun S h => ∑ i ∈ S, h i • ev i
    have hp : ∀ S h, ‖p S h‖ ≤ ‖h‖ := fun S h => by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      have : p S h j = if j ∈ S then h j else 0 := by simp [p, ev, Finset.sum_apply, Pi.single_apply]
      rw [this]; split_ifs
      · exact norm_le_pi_norm h j
      · simp
    have main : ∀ S : Finset B, ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ‖f (o + p S h) - f o - ∑ i ∈ S, h i • d i o‖ ≤ S.card * ε * ‖h‖ := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro ε hε; exact ⟨1, one_pos, fun h _ => by simp [p]⟩
      | insert i S hi ih =>
        intro ε hε
        obtain ⟨δ, hδ, h1⟩ := ih ε hε
        have h2 : ∀ᶠ y in 𝓝 o, y ∈ T ∧ ‖d i y - d i o‖ ≤ ε := (show ∀ᶠ y in 𝓝 o, y ∈ T from hT.mem_nhds ho).and (((hc i).continuousAt (hT.mem_nhds ho)).eventually (Metric.closedBall_mem_nhds _ hε) |>.mono fun y hy => by simpa [dist_eq_norm] using hy)
        obtain ⟨δ', hδ', h3⟩ := Metric.eventually_nhds_iff.1 h2
        refine ⟨min δ δ', lt_min hδ hδ', fun h hh => ?_⟩
        have hh1 := lt_of_lt_of_le hh (min_le_left _ _)
        have hh2 := lt_of_lt_of_le hh (min_le_right _ _)
        have e1 : p (insert i S) h = p S h + h i • ev i := by simp only [p]; rw [Finset.sum_insert hi, add_comm]
        have h4 : ∀ t ∈ Metric.closedBall (0 : ℂ) ‖h i‖, o + p S h + t • ev i ∈ T ∧ ‖d i (o + p S h + t • ev i) - d i o‖ ≤ ε := fun t ht => by
          refine h3 ?_
          rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
          refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun j => ?_) hh2
          have : (p S h + t • ev i) j = if j = i then t else if j ∈ S then h j else 0 := by
            have : p S h j = if j ∈ S then h j else 0 := by simp [p, ev, Finset.sum_apply, Pi.single_apply]
            rw [Pi.add_apply, this]
            by_cases hj : j = i
            · subst hj; simp [ev, hi]
            · simp [ev, hj]
          rw [this]; split_ifs
          · exact (mem_closedBall_zero_iff.1 ht).trans (norm_le_pi_norm h i)
          · exact norm_le_pi_norm h j
          · simp
        have h5 : ∀ t ∈ Metric.closedBall (0 : ℂ) ‖h i‖, HasDerivWithinAt (fun t : ℂ => f (o + p S h + t • ev i) - t • d i o) (d i (o + p S h + t • ev i) - d i o) (Metric.closedBall 0 ‖h i‖) t := fun t ht => by
          have k := hd i _ (h4 t ht).1
          have k1 : HasDerivAt (fun s : ℂ => f (o + p S h + s • ev i)) (d i (o + p S h + t • ev i)) t := by
            have k2 := HasDerivAt.comp_sub_const (x := t) (a := t) (f := fun s : ℂ => f (o + p S h + t • ev i + s • ev i)) (by rw [sub_self]; exact k)
            refine k2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
            have k4 : o + p S h + s • (ev i : E) = o + p S h + t • ev i + (s - t) • ev i := by rw [sub_smul]; abel
            exact congrArg f k4
          have k3 := k1.sub ((hasDerivAt_id t).smul_const (d i o))
          rw [one_smul] at k3
          exact k3.hasDerivWithinAt
        have h6 := (convex_closedBall (0 : ℂ) ‖h i‖).norm_image_sub_le_of_norm_hasDerivWithin_le h5 (fun t ht => (h4 t ht).2) (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
        rw [sub_zero, zero_smul, zero_smul, sub_zero, add_zero] at h6
        rw [e1, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc]
        have h7 := h1 h hh1
        have e2 : f (o + p S h + h i • ev i) - f o - (h i • d i o + ∑ j ∈ S, h j • d j o) = (f (o + p S h + h i • ev i) - h i • d i o - f (o + p S h)) + (f (o + p S h) - f o - ∑ j ∈ S, h j • d j o) := by
          generalize f (o + p S h + h i • ev i) = a, f (o + p S h) = b, h i • d i o = c, ∑ j ∈ S, h j • d j o = e
          abel
        rw [e2]
        refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans ?_)
        have := mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) hε.le
        push_cast; nlinarith
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := main Finset.univ (ε / (Fintype.card B + 1)) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
    have h2 := h1 h (mem_ball_zero_iff.1 hh)
    rw [show p Finset.univ h = h from (pi_dec h).symm] at h2
    rw [hL]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Finset.card_univ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℂ) (n := 0) (f := f) hT
  rw [zero_add, contDiffOn_zero] at h
  refine h.2 ⟨fun o ho => (key o ho).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
  have h1 : ContinuousOn L T := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℂ E E (ContinuousLinearMap.proj i)).continuous).comp_continuousOn (hc i)
  exact h1.congr fun o ho => (key o ho).fderiv

theorem circ_cont {N : Set E} {r : ℝ} (hr : 0 ≤ r) {φ : E → ℂ → E} (h : ContinuousOn (fun q : E × ℂ => φ q.1 q.2) (N ×ˢ Metric.sphere 0 r)) : ContinuousOn (fun o => ∮ z in C(0, r), φ o z) N := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun q : N × ℝ => φ q.1.1 (circleMap 0 r q.2) := by
    refine h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_circleMap 0 r).comp continuous_snd)) fun q => ⟨q.1.2, circleMap_mem_sphere 0 hr q.2⟩
  have h2 : Continuous fun q : N × ℝ => deriv (circleMap 0 r) q.2 • φ q.1.1 (circleMap 0 r q.2) := by
    have h3 : Continuous fun q : N × ℝ => deriv (circleMap 0 r) q.2 := by
      simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const
    exact h3.smul h1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (x : N) θ => deriv (circleMap 0 r) θ • φ x.1 (circleMap 0 r θ)) h2 0 (2 * Real.pi)

/-- **a continuous map that is holomorphic on the lines of a dense set in each coordinate direction, off countably many points of each line, is holomorphic** -/
theorem c1_of_lines {k : E → E} {T : Set E} (hT : IsOpen T) (hk : ContinuousOn k T) (hD : ∀ i, Dense {w : E | ∃ s : Set ℂ, s.Countable ∧ ∀ t ∉ s, w + t • ev i ∈ T → DifferentiableAt ℂ (fun t => k (w + t • ev i)) t}) :
    ContDiffOn ℂ 1 k T := by
  have loc : ∀ i, ∀ y ∈ T, ∃ N, IsOpen N ∧ y ∈ N ∧ ∃ D : E → E, ContinuousOn D N ∧ ∀ o ∈ N, HasDerivAt (fun t : ℂ => k (o + t • ev i)) (D o) 0 := by
    intro i y hy
    obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hy)
    set r' := r / 2 with hr'
    have h0 : 0 < r' := by positivity
    have hev : ‖(ev i : E)‖ ≤ 1 := by unfold ev; rw [Pi.norm_single]; simp
    have hin : ∀ o ∈ Metric.ball y r', ∀ z ∈ Metric.closedBall (0 : ℂ) r', o + z • ev i ∈ T := fun o ho z hz => by
      refine h1 ?_
      rw [Metric.mem_closedBall, dist_eq_norm, show o + z • ev i - y = (o - y) + z • ev i by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      have k1 : ‖o - y‖ < r' := by rwa [← dist_eq_norm]
      have k2 : ‖z‖ ≤ r' := mem_closedBall_zero_iff.1 hz
      nlinarith [norm_nonneg z, norm_nonneg (ev i : E)]
    have hlin : Continuous fun q : E × ℂ => q.1 + q.2 • (ev i : E) := by fun_prop
    have cK : ContinuousOn (fun q : E × ℂ => k (q.1 + q.2 • ev i)) (Metric.ball y r' ×ˢ Metric.closedBall 0 r') := hk.comp hlin.continuousOn fun q hq => hin _ hq.1 _ hq.2
    have hsph : Metric.sphere (0 : ℂ) r' ⊆ Metric.closedBall 0 r' := Metric.sphere_subset_closedBall
    have cl : ∀ o ∈ Metric.ball y r', ContinuousOn (fun z : ℂ => k (o + z • ev i)) (Metric.closedBall 0 r') := fun o ho => cK.comp (f := fun z : ℂ => ((o, z) : E × ℂ)) (by fun_prop) fun z hz => ⟨ho, hz⟩
    have cauchy : ∀ s ∈ Metric.ball (0 : ℂ) r', Set.EqOn (fun o => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r'), (z - s)⁻¹ • k (o + z • ev i)) (fun o => k (o + s • ev i)) (Metric.ball y r') := by
      intro s hs
      refine Set.EqOn.of_subset_closure (s := Metric.ball y r' ∩ {w : E | ∃ s : Set ℂ, s.Countable ∧ ∀ t ∉ s, w + t • ev i ∈ T → DifferentiableAt ℂ (fun t => k (w + t • ev i)) t}) ?_ ?_ ?_ Set.inter_subset_left ((hD i).open_subset_closure_inter Metric.isOpen_ball)
      · rintro o ⟨ho, S, hS, h2⟩
        exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable hS hs (cl o ho) fun x hx => h2 x hx.2 (hin o ho x (Metric.ball_subset_closedBall hx.1))
      · suffices h : ContinuousOn (fun q : E × ℂ => (q.2 - s)⁻¹ • k (q.1 + q.2 • ev i)) (Metric.ball y r' ×ˢ Metric.sphere 0 r') from
          (circ_cont h0.le (φ := fun o z => (z - s)⁻¹ • k (o + z • ev i)) h).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
        have hi : ContinuousOn (fun q : E × ℂ => (q.2 - s)⁻¹) (Metric.ball y r' ×ˢ Metric.sphere 0 r') := by
          refine ContinuousOn.inv₀ (continuous_snd.sub continuous_const).continuousOn fun q hq h => ?_
          have h2 : ‖q.2‖ = r' := mem_sphere_zero_iff_norm.1 hq.2
          rw [sub_eq_zero.1 h] at h2
          exact (mem_ball_zero_iff.1 hs).ne h2
        exact hi.smul (cK.mono (Set.prod_mono_right hsph))
      · exact cK.comp (f := fun o : E => ((o, s) : E × ℂ)) (by fun_prop) fun o ho => ⟨ho, Metric.ball_subset_closedBall hs⟩
    refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self h0, fun o => cauchyPowerSeries (fun z => k (o + z • ev i)) 0 r' 1 fun _ => 1, ?_, fun o ho => ?_⟩
    · simp only [cauchyPowerSeries_apply]
      suffices h : ContinuousOn (fun q : E × ℂ => (1 / (q.2 - 0)) ^ 1 • (q.2 - 0)⁻¹ • k (q.1 + q.2 • ev i)) (Metric.ball y r' ×ˢ Metric.sphere 0 r') from
        (circ_cont h0.le (φ := fun o z => (1 / (z - 0)) ^ 1 • (z - 0)⁻¹ • k (o + z • ev i)) h).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
      have hne : ∀ q ∈ Metric.ball y r' ×ˢ Metric.sphere (0 : ℂ) r', q.2 - 0 ≠ 0 := fun q hq h => by
        have h2 : ‖q.2‖ = r' := mem_sphere_zero_iff_norm.1 hq.2
        rw [sub_zero] at h
        rw [h, norm_zero] at h2; exact h0.ne h2
      have hi : ContinuousOn (fun q : E × ℂ => q.2 - 0) (Metric.ball y r' ×ˢ Metric.sphere 0 r') := (continuous_snd.sub continuous_const).continuousOn
      exact ((continuousOn_const.div hi hne).pow 1).smul ((hi.inv₀ hne).smul (cK.mono (Set.prod_mono_right hsph)))
    · have hci : CircleIntegrable (fun z => k (o + z • ev i)) 0 (⟨r', h0.le⟩ : NNReal) := ((cl o ho).mono hsph).circleIntegrable h0.le
      have h2 := (hasFPowerSeriesOn_cauchy_integral hci (show (0 : NNReal) < ⟨r', h0.le⟩ from h0)).hasFPowerSeriesAt.hasDerivAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) h0] with s hs
      exact (cauchy s hs ho).symm
  refine c1_of_partial hT (fun i o => deriv (fun t : ℂ => k (o + t • ev i)) 0) (fun i o ho => ?_) fun i y hy => ?_
  · obtain ⟨N, -, h1, D, -, h2⟩ := loc i o ho
    exact (h2 o h1).differentiableAt.hasDerivAt
  · obtain ⟨N, h0, h1, D, h2, h3⟩ := loc i y hy
    refine ((h2.congr fun o ho => (h3 o ho).deriv).continuousAt (h0.mem_nhds h1)).continuousWithinAt

/-- the regular points of a fibre are isolated, so they are countably many -/
theorem fib {F : E → E} {S : Set E} (hS : IsOpen S) (hF : ContDiffOn ℂ 1 F S) (w : E) : {z | z ∈ S ∧ F z = w ∧ LinearMap.ker (fderiv ℂ F z : E →ₗ[ℂ] E) = ⊥}.Countable := by
  refine IsLindelof.countable (HereditarilyLindelofSpace.isLindelof _) ?_
  rw [discreteTopology_subtype_iff]
  rintro z ⟨h1, h2, h3⟩
  have hd := ((hF.contDiffAt (hS.mem_nhds h1)).differentiableAt one_ne_zero).hasFDerivAt
  let L := (LinearEquiv.ofInjectiveEndo _ (LinearMap.ker_eq_bot.1 h3)).toContinuousLinearEquiv
  have hL : ((L : E →L[ℂ] E) : E → E) = fderiv ℂ F z := rfl
  have h4 := hd.eventually_ne (c := w) ⟨_, by rw [← hL]; exact L.antilipschitzWith⟩
  rw [Filter.inf_principal_eq_bot]
  exact h4.mono fun x hx h => hx h.2.1

/-- **the inverse of a holomorphic homeomorphism is holomorphic** if it is so off the images of finitely many hyperplanes -/
theorem inv_hol {J : Type} [Finite J] (g : OpenPartialHomeomorph E E) (α : J → E →L[ℂ] ℂ) (hα : ∀ j, α j ≠ 0) (hg : ContDiffOn ℂ 1 g g.source)
    (hk : ∀ y ∈ g.target, (∀ j, α j (g.symm y) ≠ 0) → ContDiffAt ℂ 1 g.symm y) : ContDiffOn ℂ 1 g.symm g.target := by
  refine c1_of_lines g.open_target g.continuousOn_symm fun i => ?_
  have hv : ∀ j, ∃ v, α j v = 1 := fun j => by
    obtain ⟨v, hv⟩ : ∃ v, α j v ≠ 0 := by
      by_contra h; push Not at h; exact hα j (ContinuousLinearMap.ext h)
    exact ⟨(α j v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  choose v hv using hv
  let p : J → E → E := fun j z => z - α j z • v j
  let F : J → E → E := fun j z => g (p j z) + α j z • ev i
  let S : J → Set E := fun j => p j ⁻¹' g.source
  have hp : ∀ j, ContDiff ℂ 1 (p j) := fun j => contDiff_id.sub ((α j).contDiff.smul contDiff_const)
  have hS : ∀ j, IsOpen (S j) := fun j => g.open_source.preimage (hp j).continuous
  have hF : ∀ j, ContDiffOn ℂ 1 (F j) (S j) := fun j => (hg.comp (hp j).contDiffOn fun z hz => hz).add ((α j).contDiff.smul contDiff_const).contDiffOn
  let C : J → Set E := fun j => {z | z ∈ S j ∧ LinearMap.ker (fderiv ℂ (F j) z : E →ₗ[ℂ] E) ≠ ⊥}
  have hnull : ∀ j, volume (F j '' C j) = 0 := fun j => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun z => (fderiv ℂ (F j) z).restrictScalars ℝ) (fun z hz => ?_) fun z hz => ?_
    · exact (((hF j).contDiffAt ((hS j).mem_nhds hz.1)).differentiableAt one_ne_zero).hasFDerivAt.restrictScalars ℝ |>.hasFDerivWithinAt
    · by_contra h
      refine hz.2 (LinearMap.ker_eq_bot.2 ?_)
      have h1 := LinearMap.bot_lt_ker_of_det_eq_zero (f := ((fderiv ℂ (F j) z).restrictScalars ℝ : E →ₗ[ℝ] E))
      have h2 : IsUnit (LinearMap.det ((fderiv ℂ (F j) z).restrictScalars ℝ : E →ₗ[ℝ] E)) := isUnit_iff_ne_zero.2 h
      intro a b hab
      exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h2)).injective hab
  have hN : volume (⋃ j, F j '' C j) = 0 := measure_iUnion_null hnull
  have hd : Dense (⋃ j, F j '' C j)ᶜ := interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null hN)
  refine hd.mono fun w hw => ?_
  refine ⟨⋃ j, {t | w + t • ev i ∈ g.target ∧ α j (g.symm (w + t • ev i)) = 0}, Set.countable_iUnion fun j => ?_, fun t ht hT => ?_⟩
  ·
    have h1 := fib (hS j) (hF j) w
    refine Set.MapsTo.countable_of_injOn (f := fun t => g.symm (w + t • ev i) - t • v j) (t := _) (fun t ht => ?_) (fun t ht t' ht' h => ?_) h1
    · have e1 : α j (g.symm (w + t • ev i) - t • v j) = -t := by rw [map_sub, ht.2, map_smul, hv, smul_eq_mul]; ring
      have e2 : p j (g.symm (w + t • ev i) - t • v j) = g.symm (w + t • ev i) := by
        show _ - α j _ • v j = _
        rw [e1]; module
      have e3 : g.symm (w + t • ev i) - t • v j ∈ S j := by show p j _ ∈ g.source; rw [e2]; exact g.map_target ht.1
      have e4 : F j (g.symm (w + t • ev i) - t • v j) = w := by
        show g (p j _) + α j _ • ev i = w
        rw [e2, e1, g.right_inv ht.1]; module
      refine ⟨e3, e4, ?_⟩
      by_contra h
      exact hw (Set.mem_iUnion.2 ⟨j, _, ⟨e3, h⟩, e4⟩)
    · have e1 : ∀ t ∈ {t | w + t • ev i ∈ g.target ∧ α j (g.symm (w + t • ev i)) = 0}, α j (g.symm (w + t • ev i) - t • v j) = -t := fun t ht => by rw [map_sub, ht.2, map_smul, hv, smul_eq_mul]; ring
      have := congrArg (α j) h
      simp only at this
      rw [e1 t ht, e1 t' ht'] at this
      exact neg_injective this
  · have h1 := hk _ hT fun j hj => ht (Set.mem_iUnion.2 ⟨j, hT, hj⟩)
    have h2 : DifferentiableAt ℂ (fun t : ℂ => w + t • (ev i : E)) t := by fun_prop
    exact (h1.differentiableAt one_ne_zero).comp t h2

end PLZ5
