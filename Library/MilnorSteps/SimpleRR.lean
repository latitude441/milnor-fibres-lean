/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FlatYUniq
public import Library.MilnorTools.InAApply

@[expose] public section

/-!
# The normal coordinate at a point: flat functions near `z` that vanish on the mirrors of `z`

HAND PROOF. Let the mirrors of `z` be those of a standard parabolic subgroup with the components `P_c`. Let `p_c` be the maps to the component spaces that carry the flat system of a component to that of the group, with the projection as the differential at `z` (`form_ex`). (1) `div_lin`: a holomorphic function that is 0 on a hyperplane `l = 0` is `l u`. So a root of a component, applied to `p_c(x)`, is the root of the group times a function `u` with `u(z) = 1` (`fac_ex`). (2) `gd_near`: near `z` the map `(p_c)` has a surjective differential, it maps regular points to regular points, and it carries flat functions of the
components to flat functions. (3) `cp_inj`: the summands of `∑ f'_c ∘ p_c` are determined by the sum: the differential of `(p_c)` is surjective, so the derivatives of the summands are determined, and a flat function with the derivative 0 at a regular point is 0. (4) `cp_move`: the property to be such a sum is open and closed in a connected set of regular points. (5) `cp_van`: such a sum on a sector tends to 0 at the points of the common mirror space `Y` of `z`, by homogeneity of the summands along a segment. (6) `cp_surj`: conversely a flat function on a sector that tends to 0 on `Y` is such a sum: the sums form a space of the dimension
`∑ |P_c| = codim Y` by (3), they are in the space of these functions by (5), and that space has at most this dimension. (7) `normal_std` collects (1) to (6), and the same for continuations along paths.

FIDELITY. `NormalAt` writes the statement of the lemma on the normal coordinate (Lemma A.1) at one point, and `normal_std` proves it at a point whose mirrors are those of a standard parabolic subgroup. The full printed statement is in the folder `MilnorFibres/`; this file is a support file for it.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

namespace PLZ5

open Topology Filter Set

section Div

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- a holomorphic function near `z` that vanishes on the hyperplane `l = 0` is `l u` with `u` holomorphic, `u(z)` = the derivative in a direction `v`, `l v = 1` -/
theorem div_lin {g : E → ℂ} {z v : E} {l : E →L[ℂ] ℂ} (hg : AnalyticAt ℂ g z) (hv : l v = 1) (hz : l z = 0) (h0 : ∀ᶠ x in 𝓝 z, l x = 0 → g x = 0) :
    ∃ u : E → ℂ, AnalyticAt ℂ u z ∧ u z = fderiv ℂ g z v ∧ ∀ᶠ x in 𝓝 z, g x = l x * u x := by
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hc : ContinuousAt (fun x => fderiv ℂ g x v) z := (hg.fderiv.continuousAt).clm_apply continuousAt_const
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.1 (((hg.eventually_analyticAt).and h0).and (hc.eventually (Metric.ball_mem_nhds _ one_pos)))
  let q : ℝ → E → E := fun r x => x - ((1 - r : ℝ) : ℂ) • l x • v
  have hq : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball z (R / (1 + ‖l‖ * ‖v‖)), q r x ∈ Metric.ball z R := fun r hr x hx => by
    have k0 : 0 < 1 + ‖l‖ * ‖v‖ := by positivity
    rw [mem_ball_iff_norm] at hx ⊢
    have k1 : l x = l (x - z) := by rw [map_sub, hz, sub_zero]
    have k2 : ‖q r x - z‖ ≤ ‖x - z‖ + ‖l‖ * ‖x - z‖ * ‖v‖ := by
      show ‖x - ((1 - r : ℝ) : ℂ) • l x • v - z‖ ≤ _
      rw [show x - ((1 - r : ℝ) : ℂ) • l x • v - z = (x - z) - ((1 - r : ℝ) : ℂ) • l x • v by abel]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2])]
      have k3 : ‖l x‖ ≤ ‖l‖ * ‖x - z‖ := by rw [k1]; exact l.le_opNorm _
      calc (1 - r) * (‖l x‖ * ‖v‖) ≤ 1 * (‖l x‖ * ‖v‖) := mul_le_mul_of_nonneg_right (by linarith [hr.1]) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right k3 (norm_nonneg _)
    rw [lt_div_iff₀ k0] at hx
    calc _ ≤ _ := k2
      _ = ‖x - z‖ * (1 + ‖l‖ * ‖v‖) := by ring
      _ < R := hx
  set S := Metric.ball z (R / (1 + ‖l‖ * ‖v‖)) with hS
  have hR' : 0 < R / (1 + ‖l‖ * ‖v‖) := by positivity
  let u : E → ℂ := fun x => ∫ r in (0 : ℝ)..1, fderiv ℂ g (q r x) v
  have hd : DifferentiableOn ℂ (fun x => fderiv ℂ g x v) (Metric.ball z R) := fun x hx => ((hb x hx).1.1.fderiv.differentiableAt.clm_apply (differentiableAt_const _)).differentiableWithinAt
  have qd : ∀ r, Differentiable ℂ (q r) := fun r => by
    show Differentiable ℂ fun x => x - ((1 - r : ℝ) : ℂ) • l x • v
    exact differentiable_id.sub ((l.differentiable.smul_const v).const_smul _)
  have qc : Continuous fun a : ℝ × E => q a.1 a.2 := by
    show Continuous fun a : ℝ × E => a.2 - ((1 - a.1 : ℝ) : ℂ) • l a.2 • v
    fun_prop
  have hu : DifferentiableOn ℂ u S := by
    refine (HOLX.int_hol (F := ℂ) (P := E) (S := S) (D := {(0 : ℝ)}) (h := fun _ r x => fderiv ℂ g (q r x) v) (C := ‖fderiv ℂ g z v‖ + 1) Metric.isOpen_ball ?_ ?_ ?_).2 0 rfl
    · exact hd.continuousOn.comp (f := fun a : ℝ × ℝ × E => q a.2.1 a.2.2) (qc.comp continuous_snd).continuousOn fun a ha => hq _ ⟨ha.2.1.1.le, ha.2.1.2⟩ _ ha.2.2
    · exact fun _ _ r hr => hd.comp (qd r).differentiableOn fun x hx => hq r ⟨hr.1.le, hr.2⟩ x hx
    · intro _ _ r hr x hx
      have := (hb _ (hq r ⟨hr.1.le, hr.2⟩ x hx)).2
      rw [dist_eq_norm] at this
      calc _ = ‖(fderiv ℂ g (q r x) v - fderiv ℂ g z v) + fderiv ℂ g z v‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  refine ⟨u, CLSOL.AN.analyticAt_fd hu (Metric.ball_mem_nhds z hR'), ?_, ?_⟩
  · have : ∀ r : ℝ, q r z = z := fun r => by show z - ((1 - r : ℝ) : ℂ) • l z • v = z; rw [hz]; simp
    show ∫ r in (0 : ℝ)..1, fderiv ℂ g (q r z) v = _
    simp [this]
  · filter_upwards [Metric.ball_mem_nhds z hR'] with x hx
    have h1 : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => g (q r x)) (l x * fderiv ℂ g (q r x) v) r := fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      have k1 : HasDerivAt (fun r : ℝ => q r x) (l x • v) r := by
        have a1 : HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (-1 : ℂ) r := by
          have := ((hasDerivAt_id r).const_sub 1).ofReal_comp
          simpa using this
        exact ((a1.smul_const (l x • v)).const_sub x).congr_deriv (by simp)
      have k2 := ((hb _ (hq r hr x hx)).1.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r k1
      refine k2.congr_deriv ?_
      show fderiv ℂ g (q r x) (l x • v) = _
      rw [map_smul, smul_eq_mul]
    have h2 : ContinuousOn (fun r : ℝ => l x * fderiv ℂ g (q r x) v) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hd.continuousOn.comp (f := fun r : ℝ => q r x) (qc.comp (continuous_id.prodMk continuous_const)).continuousOn fun r hr => hq r hr x hx)
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2.intervalIntegrable
    have h4 : g (q 0 x) = 0 := (hb _ (hq 0 ⟨le_rfl, zero_le_one⟩ x hx)).1.2 (by
      show l (x - ((1 - (0 : ℝ) : ℝ) : ℂ) • l x • v) = 0
      rw [map_sub, map_smul, map_smul, hv]; simp)
    have h5 : q 1 x = x := by show x - ((1 - (1 : ℝ) : ℝ) : ℂ) • l x • v = x; simp
    rw [h4, h5, sub_zero, intervalIntegral.integral_const_mul] at h3
    exact h3.symm

end Div

section Nf

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSLINK (em pcs pchi Comps)

open SOLM (IsSolm)

open CLSOL (NoMirror RR mem_RR)

open CLHREAL (wC)

open Z3Flat

open Z3Sec (YC Zr Kz Nr)

open LINKM (Pts)

attribute [local instance] FUSSLINK.setFin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ ∀ i ∈ N, b i = 0)

/-- the space `V'_ℂ = ∏ ℂ^(P c)` -/
abbrev VP (P : Fin r → Set B) := ∀ c, P c → ℂ

/-- the projection of `V_ℂ` to `V'_ℂ` -/
noncomputable def PP (cs : CoxeterSystem M W) (P : Fin r → Set B) : (B → ℂ) →L[ℂ] VP P := ContinuousLinearMap.pi fun c => CXV.prL cs (P c)

/-- the inclusion of `V'_ℂ` in `V_ℂ` -/
noncomputable def JJ (P : Fin r → Set B) : VP P →L[ℂ] (B → ℂ) := ∑ c, (CXV.incL (P c)).comp (ContinuousLinearMap.proj c)

include hP in
theorem PP_JJ (e : VP P) : PP cs P (JJ P e) = e := by
  funext c
  show CXV.prL cs (P c) (JJ P e) = e c
  have h1 : JJ P e = ∑ d, CXV.incL (P d) (e d) := by simp [JJ, ContinuousLinearMap.sum_apply]
  rw [h1, map_sum, Finset.sum_eq_single c]
  · exact CXV.proj_inc (cs := cs) (CXV.prL_spec cs (P c)) (e c)
  · intro d _ hd
    refine CXV.nondeg (pcs cs (P c)) fun i => ?_
    rw [CXV.proj_pr (CXV.prL_spec cs (P c))]
    exact CXV.pr_inc_off (fun x => hP.orth (Ne.symm hd) _ x) (e d)
  · intro h; exact absurd (Finset.mem_univ c) h

theorem simple_RR' {K : Set B} (cs' : CoxeterSystem (F13.restrictMatrix M K) (F13.parabolic cs K)) (i : K) : simpleRoot i ∈ RR cs' := (mem_RR _).2 ⟨1, i, by simp⟩

include hP hz in
/-- the roots of `W_Y` are the roots of the components -/
theorem root_Y {b : B →₀ ℝ} (hb : b ∈ RR cs) : pr M b z = 0 ↔ ∃ c, ∃ x ∈ RR (pcs cs (P c)), em (P c) x = b := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hP.one_comp ((mem_RR cs).1 hb) ((hz b hb).1 h)
    obtain ⟨x, hx, h2⟩ := FUSSLINK.root_descend (P j) ((mem_RR cs).1 hb) hj
    exact ⟨j, x, (mem_RR _).2 hx, h2⟩
  · rintro ⟨c, x, hx, rfl⟩
    refine (hz _ hb).2 fun i hi => FUSSLINK.em_off x fun h => (hP.cover i).2 ⟨c, h⟩ hi

include hP hz in
/-- `Y_ℂ` is the kernel of the projection -/
theorem YC_ker (x : B → ℂ) : x ∈ YC cs z ↔ PP cs P x = 0 := by
  constructor
  · intro h
    funext c
    refine CXV.nondeg (pcs cs (P c)) fun i => ?_
    show pr _ _ (CXV.prL cs (P c) x) = 0
    rw [CXV.proj_pr (CXV.prL_spec cs (P c))]
    have hb : em (P c) (simpleRoot i) ∈ RR cs := CXV.em_RR cs (simple_RR' _ i)
    exact h _ ((mem_RR cs).1 hb) ((root_Y hP hz hb).2 ⟨c, _, simple_RR' _ i, rfl⟩)
  · intro h b hb hbz
    obtain ⟨c, x', hx', rfl⟩ := (root_Y hP hz ((mem_RR cs).2 hb)).1 hbz
    rw [← CXV.proj_pr (CXV.prL_spec cs (P c))]
    have := congrFun h c
    rw [show CXV.prL cs (P c) x = 0 from this, map_zero]

include hP hz in
/-- `dim Y + ∑ |P c| = n` -/
theorem fin_Y : ∑ c, Fintype.card (P c) + Module.finrank ℂ (YC cs z) = Fintype.card B := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((PP cs P : (B → ℂ) →L[ℂ] VP P) : (B → ℂ) →ₗ[ℂ] VP P)
  have h2 : LinearMap.range ((PP cs P : (B → ℂ) →L[ℂ] VP P) : (B → ℂ) →ₗ[ℂ] VP P) = ⊤ := LinearMap.range_eq_top.2 fun e => ⟨JJ P e, PP_JJ hP e⟩
  have h3 : LinearMap.ker ((PP cs P : (B → ℂ) →L[ℂ] VP P) : (B → ℂ) →ₗ[ℂ] VP P) = YC cs z := by
    ext x; exact (YC_ker hP hz x).symm
  rw [h2, h3, finrank_top, Module.finrank_pi_fintype] at h1
  simpa using h1

/-- the facts on the maps `p c` in a neighbourhood of `z` -/
structure Gd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (P : Fin r → Set B) (p : ∀ c, (B → ℂ) → P c → ℂ) (x : B → ℂ) : Prop where
  an : ∀ c, AnalyticAt ℂ (p c) x
  sj : Function.Surjective (fderiv ℂ (fun x => (fun c => p c x : VP P)) x)
  reg : (∀ b ∈ roots cs, pr M b x ≠ 0) → ∀ c, ∀ b ∈ RR (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (p c x) ≠ 0
  fac : ∀ c, ∀ b ∈ RR (pcs cs (P c)), ∃ u : (B → ℂ) → ℂ, ContinuousAt u x ∧ u x ≠ 0 ∧ ∀ᶠ x' in 𝓝 x, pr (F13.restrictMatrix M (P c)) b (p c x') = pr M (em (P c) b) x' * u x'
  sol : (∀ b ∈ roots cs, pr M b x ≠ 0) → ∀ c f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (p c x) → IsSolm cs χ m (fun y => f (p c y)) x

theorem an_pi {p : ∀ c, (B → ℂ) → P c → ℂ} {x : B → ℂ} (h : ∀ c, AnalyticAt ℂ (p c) x) : AnalyticAt ℂ (fun x => (fun c => p c x : VP P)) x := AnalyticAt.pi h

include hP hM hm hz in
/-- **the factors `u_b`** -/
theorem fac_ex {p : ∀ c, (B → ℂ) → P c → ℂ} (hp : ∀ c, LF.LForm (CXV.aF cs m) (CXV.vF cs m) ((m : ℝ) * χ.order) (CXV.aF (pcs cs (P c)) m) (CXV.vF (pcs cs (P c)) m) ((m : ℝ) * (pchi χ (P c)).order) (CXV.jF cs m (P c)) (CXV.incL (P c)) (CXV.prL cs (P c)) z (p c))
    (c : Fin r) {b : P c →₀ ℝ} (hb : b ∈ RR (pcs cs (P c))) : ∃ u : (B → ℂ) → ℂ, AnalyticAt ℂ u z ∧ u z = 1 ∧ ∀ᶠ x in 𝓝 z, pr (F13.restrictMatrix M (P c)) b (p c x) = pr M (em (P c) b) x * u x := by
  have hb' : em (P c) b ∈ RR cs := CXV.em_RR cs hb
  have h1 : pr M (em (P c) b) (cv (em (P c) b)) = 1 := (CXV.rs cs m hM χ hm).one (⟨_, hb'⟩, ⟨0, hm⟩)
  obtain ⟨u, u1, u2, u3⟩ := div_lin (g := fun x => pr (F13.restrictMatrix M (P c)) b (p c x)) (l := pr M (em (P c) b)) (v := cv (em (P c) b))
    (((pr (F13.restrictMatrix M (P c)) b).analyticAt _).comp (hp c).an) h1 ((root_Y hP hz hb').2 ⟨c, b, hb, rfl⟩)
    ((hp c).mir.mono fun x hx h => (hx (⟨b, hb⟩, ⟨0, hm⟩)).2 h)
  refine ⟨u, u1, ?_, u3⟩
  rw [u2, show (fun x => pr (F13.restrictMatrix M (P c)) b (p c x)) = fun x => (pr (F13.restrictMatrix M (P c)) b) (p c x) from rfl, show fderiv ℂ (fun x => (pr (F13.restrictMatrix M (P c)) b) (p c x)) z = (pr (F13.restrictMatrix M (P c)) b).comp (CXV.prL cs (P c)) from ((pr (F13.restrictMatrix M (P c)) b).hasFDerivAt.comp z (hp c).der).fderiv]
  show pr (F13.restrictMatrix M (P c)) b (CXV.prL cs (P c) (cv (em (P c) b))) = 1
  rw [CXV.proj_pr (CXV.prL_spec cs (P c)), h1]

include hP hM hm hz in
theorem gd_near {p : ∀ c, (B → ℂ) → P c → ℂ} (hp : ∀ c, LF.LForm (CXV.aF cs m) (CXV.vF cs m) ((m : ℝ) * χ.order) (CXV.aF (pcs cs (P c)) m) (CXV.vF (pcs cs (P c)) m) ((m : ℝ) * (pchi χ (P c)).order) (CXV.jF cs m (P c)) (CXV.incL (P c)) (CXV.prL cs (P c)) z (p c)) :
    ∀ᶠ x in 𝓝 z, Gd cs χ m P p x := by
  have h0 := an_pi (P := P) fun c => (hp c).an
  have h1 : HasFDerivAt (fun x => (fun c => p c x : VP P)) (PP cs P) z := hasFDerivAt_pi.2 fun c => (hp c).der
  have hs : ∀ᶠ x in 𝓝 z, Function.Surjective (fderiv ℂ (fun x => (fun c => p c x : VP P)) x) := by
    have c1 : ContinuousAt (fun x => (fderiv ℂ (fun x => (fun c => p c x : VP P)) x).comp (JJ P)) z := h0.fderiv.continuousAt.clm_comp continuousAt_const
    have c2 : (fderiv ℂ (fun x => (fun c => p c x : VP P)) z).comp (JJ P) = 1 := by
      rw [h1.fderiv]; ext e : 1; exact PP_JJ hP e
    have c3 : ∀ᶠ T : VP P →L[ℂ] VP P in 𝓝 1, IsUnit T := Units.isOpen.mem_nhds isUnit_one
    have c4 := c1.eventually (p := fun T => IsUnit T) (by show ∀ᶠ T in 𝓝 ((fderiv ℂ (fun x => (fun c => p c x : VP P)) z).comp (JJ P)), IsUnit T; rw [c2]; exact c3)
    filter_upwards [c4] with x hx y
    obtain ⟨T, hT⟩ := hx
    refine ⟨JJ P ((↑T⁻¹ : VP P →L[ℂ] VP P) y), ?_⟩
    have : ((T : VP P →L[ℂ] VP P) * (↑T⁻¹ : VP P →L[ℂ] VP P)) y = y := by rw [Units.mul_inv]; rfl
    rw [hT] at this; exact this
  have hfa : ∀ᶠ x in 𝓝 z, ∀ c, ∀ b : {b // b ∈ RR (pcs cs (P c))}, ∃ u : (B → ℂ) → ℂ, ContinuousAt u x ∧ u x ≠ 0 ∧ ∀ᶠ x' in 𝓝 x, pr (F13.restrictMatrix M (P c)) b.1 (p c x') = pr M (em (P c) b.1) x' * u x' :=
    eventually_all.2 fun c => eventually_all.2 fun b => by
      obtain ⟨u, u1, u2, u3⟩ := fac_ex hM χ hm hP hz hp c b.2
      filter_upwards [u1.eventually_analyticAt, u1.continuousAt.eventually_ne (by rw [u2]; exact one_ne_zero), u3.eventually_nhds] with x a1 a2 a3 using ⟨u, a1.continuousAt, a2, a3⟩
  filter_upwards [hfa, eventually_all.2 fun c => (hp c).an.eventually_analyticAt, hs, eventually_all.2 fun c => (hp c).mir, eventually_all.2 fun c => (hp c).sol] with x a0 a1 a2 a3 a4
  refine ⟨a1, a2, fun hr c b hb h => ?_, fun c b hb => ?_, fun hr c f hf => ?_⟩
  · refine hr (em (P c) b) ((mem_RR cs).1 (CXV.em_RR cs hb)) ?_
    exact (a3 c (⟨b, hb⟩, ⟨0, hm⟩)).1 h
  · exact a0 c ⟨b, hb⟩
  · refine (CXV.sm_iff cs m χ _ x).2 (a4 c ((TAUG.rg_iff hm).2 fun b hb => hr b ((mem_RR cs).1 hb)) f ((CXV.sm_iff (pcs cs (P c)) m (pchi χ (P c)) f _).1 hf))

/-- a germ at `x` that is a sum of flat functions of the components of `W'` in the coordinates `p c` -/
def Cp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (P : Fin r → Set B) (p : ∀ c, (B → ℂ) → P c → ℂ) (x : B → ℂ) (F : (B → ℂ) → ℂ) : Prop :=
  ∃ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) ∧ F =ᶠ[𝓝 x] fun y => ∑ c, f' c (p c y)

theorem sum_sol {ι : Type} [Fintype ι] {f : ι → (B → ℂ) → ℂ} {x : B → ℂ} (hf : ∀ i, IsSolm cs χ m (f i) x) : IsSolm cs χ m (fun y => ∑ i, f i y) x := by
  have := Z3Sec.flat_sum (cs := cs) (χ := χ) (m := m) (S := {x}) (f := f) (fun i y hy => by rw [mem_singleton_iff.1 hy]; exact hf i) (fun _ => 1) x rfl
  simpa using this

variable {p : ∀ c, (B → ℂ) → P c → ℂ}

theorem cp_sol {x : B → ℂ} (G : Gd cs χ m P p x) (hr : ∀ b ∈ roots cs, pr M b x ≠ 0) {f' : ∀ c, (P c → ℂ) → ℂ} (hf : ∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) : IsSolm cs χ m (fun y => ∑ c, f' c (p c y)) x :=
  sum_sol χ fun c => G.sol hr c _ (hf c)

theorem cp_grad {x : B → ℂ} (G : Gd cs χ m P p x) {f' : ∀ c, (P c → ℂ) → ℂ} (hf : ∀ c, AnalyticAt ℂ (f' c) (p c x)) (ξ : B → ℂ) :
    fderiv ℂ (fun y => ∑ c, f' c (p c y)) x ξ = ∑ c, fderiv ℂ (f' c) (p c x) (fderiv ℂ (fun x => (fun c => p c x : VP P)) x ξ c) := by
  have h1 : ∀ c, HasFDerivAt (p c) ((ContinuousLinearMap.proj c).comp (fderiv ℂ (fun x => (fun c => p c x : VP P)) x)) x := fun c =>
    hasFDerivAt_pi'.1 (an_pi G.an).differentiableAt.hasFDerivAt c
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ => (hf c).differentiableAt.hasFDerivAt.comp x (h1 c)
  rw [show (fun y => ∑ c, f' c (p c y)) = fun y => ∑ c ∈ Finset.univ, (f' c ∘ p c) y from rfl, h2.fderiv]
  simp [ContinuousLinearMap.sum_apply]

/-- **injectivity**: the summands are determined by the sum -/
theorem cp_inj (hP : Comps M N P) {x : B → ℂ} (G : Gd cs χ m P p x) (hr : ∀ b ∈ roots cs, pr M b x ≠ 0) {f' g' : ∀ c, (P c → ℂ) → ℂ} (hf : ∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) (hg : ∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (g' c) (p c x))
    (h : (fun y => ∑ c, f' c (p c y)) =ᶠ[𝓝 x] fun y => ∑ c, g' c (p c y)) (c : Fin r) : f' c =ᶠ[𝓝 (p c x)] g' c := by
  have h1 : fderiv ℂ (f' c) (p c x) = fderiv ℂ (g' c) (p c x) := by
    ext v : 1
    obtain ⟨ξ, hξ⟩ := G.sj (Pi.single c v)
    have h2 := congrArg (fun T : (B → ℂ) →L[ℂ] ℂ => T ξ) h.fderiv_eq
    simp only [cp_grad χ G (fun c => (hf c).1), cp_grad χ G (fun c => (hg c).1), hξ] at h2
    rw [Finset.sum_eq_single c (fun d _ hd => by rw [Pi.single_eq_of_ne hd, map_zero]) fun h => absurd (Finset.mem_univ c) h,
      Finset.sum_eq_single c (fun d _ hd => by rw [Pi.single_eq_of_ne hd, map_zero]) fun h => absurd (Finset.mem_univ c) h, Pi.single_eq_same] at h2
    exact h2
  obtain ⟨h2, h3⟩ := SOLM.isSol_lin (pcs cs (P c)) (pchi χ (P c)) m (hf c) (hg c) 1 (-1)
  have h4 := SOLM.sol_zero (pcs cs (P c)) (pchi χ (P c)) m h2 ((nm_iff (cs := pcs cs (P c)) (S := {p c x})).2 (fun y hy b hb => by rw [mem_singleton_iff.1 hy]; exact G.reg hr c b ((mem_RR _).2 hb)) _ rfl) (by rw [h3, h1]; ext w; simp)
  exact h4.mono fun z hz => by linear_combination hz

/-- **the property `Cp` moves** in a connected open set of regular points -/
theorem cp_move (hM' : ∀ c, IsIrreducible (F13.restrictMatrix M (P c))) {Q : Set (B → ℂ)} (hQ : IsOpen Q) (hQc : IsPreconnected Q) (hG : ∀ x ∈ Q, Gd cs χ m P p x ∧ ∀ b ∈ roots cs, pr M b x ≠ 0) {F : (B → ℂ) → ℂ} (hF : ∀ x ∈ Q, IsSolm cs χ m F x)
    {x₀ : B → ℂ} (h0 : x₀ ∈ Q) (h : Cp cs χ m P p x₀ F) : ∀ x ∈ Q, Cp cs χ m P p x F := by
  refine TAU.lc hQ hQc (p := fun x => Cp cs χ m P p x F) (fun t ht => ?_) h0 h
  obtain ⟨G, hr⟩ := hG t ht
  have h1 : ∀ c, ∃ ρ > 0, ∀ w ∈ Metric.ball (p c t) ρ, ∀ b ∈ roots (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b w ≠ 0 := fun c => by
    obtain ⟨ρ, h1, h2⟩ := small_ex (pcs cs (P c)) (p c t)
    exact ⟨ρ, h1, fun w hw b hb => h2 w hw b hb (G.reg hr c b ((mem_RR _).2 hb))⟩
  choose ρ hρ hρr using h1
  have hN : ∀ c, Nice (pcs cs (P c)) (Metric.ball (p c t) (ρ c)) := fun c => ⟨Metric.isOpen_ball, convex_ball _ _, nm_iff.2 fun w hw b hb => hρr c w hw b hb⟩
  obtain ⟨δ, hδ, hδ2⟩ := Metric.eventually_nhds_iff_ball.1 ((hQ.eventually_mem ht).and (eventually_all.2 fun c => (G.an c).continuousAt.eventually (Metric.ball_mem_nhds _ (hρ c))))
  refine ⟨Metric.ball t δ, Metric.ball_mem_nhds _ hδ, fun t₁ h1 t₂ h2 ⟨f', f1, f2⟩ => ?_⟩
  choose F' g1 g2 using fun c => (SOLM.germ_ex (pcs cs (P c)) (pchi χ (P c)) m (hM' c) (hN c).1 (hN c).2.1 (hN c).2.2 ((hδ2 t₁ h1.1).2 c) (f1 c)).exists
  have hs : ∀ x ∈ Metric.ball t δ, IsSolm cs χ m (fun y => ∑ c, F' c (p c y)) x := fun x hx => cp_sol χ (hG x (hδ2 x hx).1).1 (hG x (hδ2 x hx).1).2 fun c => (g1 c).1 _ ((hδ2 x hx).2 c)
  have e1 : F =ᶠ[𝓝 t₁] fun y => ∑ c, F' c (p c y) := by
    filter_upwards [f2, eventually_all.2 fun c => ((hG t₁ h1.2).1.an c).continuousAt.eventually (g2 c)] with y a1 a2
    rw [a1]; exact Finset.sum_congr rfl fun c _ => (a2 c).symm
  have e2 : EqOn F (fun y => ∑ c, F' c (p c y)) (Metric.ball t δ) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun x hx => (hF x (hδ2 x hx).1).1) (fun x hx => (hs x hx).1) (convex_ball _ _).isPreconnected h1.1 e1
  exact ⟨F', fun c => (g1 c).1 _ ((hδ2 t₂ h2.1).2 c), by filter_upwards [Metric.isOpen_ball.mem_nhds h2.1] with y hy using e2 hy⟩

include hM hP hz in
/-- **the sums vanish on `Y_ℂ`**: limit at a point `y` of `Y_ℂ` -/
theorem cp_van {S O : Set (B → ℂ)} (hS : Nice cs S) (hO : IsOpen O) (hOc : Convex ℝ O) (hG : ∀ x ∈ O, Gd cs χ m P p x) (hp0 : ∀ y ∈ O, y ∈ YC cs z → ∀ c, p c y = 0) {F : (B → ℂ) → ℂ} (hF : ∀ x ∈ S, IsSolm cs χ m F x)
    {x : B → ℂ} (hx : x ∈ S) (hxO : x ∈ O) (h : Cp cs χ m P p x F) {y : B → ℂ} (hyO : y ∈ O) (hyS : y ∈ closure S) (hy : y ∈ YC cs z) : Tendsto F (𝓝[S] y) (𝓝 0) := by
  have hreg := nm_iff.1 hS.2.2
  set X : ℝ → B → ℂ := fun s => y + (s : ℂ) • (x - y) with hX
  have hXc : Continuous X := by fun_prop
  have hX0 : X 0 = y := by simp [hX]
  have hXS : ∀ s ∈ Ioc (0 : ℝ) 1, X s ∈ S ∩ O := fun s hs => ⟨seg_mem hS.1 hS.2.1 hx hyS hs.1 hs.2, by
    have := hOc hyO hxO (a := 1 - s) (b := s) (by linarith [hs.2]) hs.1.le (by ring)
    convert this using 1
    ext i; simp only [hX, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring⟩
  let v : ∀ c, P c → ℂ := fun c => fderiv ℂ (p c) y (x - y)
  have hq : ∀ c, Tendsto (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) • p c (X s)) (𝓝[>] 0) (𝓝 (v c)) := fun c => by
    have k1 : HasDerivAt X (x - y) 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const (x - y)).const_add y).congr_deriv (by simp)
    have k2 : HasDerivAt (fun s : ℝ => p c (X s)) (v c) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (f := X) 0 (((hG y hyO).an c).differentiableAt.hasFDerivAt.restrictScalars ℝ) k1 hX0.symm
    have k3 := (hasDerivAt_iff_tendsto_slope_zero.1 k2).mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))
    refine k3.congr fun s => ?_
    rw [zero_add, hX0, hp0 y hyO hy c, sub_zero]; ext i; simp
  have hv : ∀ c, ∀ b ∈ RR (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (v c) ≠ 0 := fun c b hb => by
    obtain ⟨u, u1, u2, u3⟩ := (hG y hyO).fac c b hb
    have hb' : em (P c) b ∈ RR cs := CXV.em_RR cs hb
    have k0 : pr M (em (P c) b) y = 0 := hy _ ((mem_RR cs).1 hb') ((root_Y hP hz hb').2 ⟨c, b, hb, rfl⟩)
    have k1 : Tendsto (fun s : ℝ => pr M (em (P c) b) x * u (X s)) (𝓝[>] 0) (𝓝 (pr M (em (P c) b) x * u y)) := by
      have : Tendsto X (𝓝[>] 0) (𝓝 y) := by have := hXc.tendsto 0; rw [hX0] at this; exact this.mono_left nhdsWithin_le_nhds
      exact (u1.tendsto.comp this).const_mul _
    have k2 := ((pr (F13.restrictMatrix M (P c)) b).continuous.tendsto _).comp (hq c)
    have k3 : Tendsto X (𝓝[>] 0) (𝓝 y) := by have := hXc.tendsto 0; rw [hX0] at this; exact this.mono_left nhdsWithin_le_nhds
    have k4 := tendsto_nhds_unique (k2.congr' (f₂ := fun s : ℝ => pr M (em (P c) b) x * u (X s)) (by
      filter_upwards [k3.eventually u3, self_mem_nhdsWithin] with s h1 h2
      have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h2 : s ≠ 0)
      show pr _ b (((s⁻¹ : ℝ) : ℂ) • p c (X s)) = _
      rw [map_smul, h1, smul_eq_mul, show pr M (em (P c) b) (X s) = s * pr M (em (P c) b) x by
        show pr M (em (P c) b) (y + (s : ℂ) • (x - y)) = _
        rw [map_add, map_smul, map_sub, k0, sub_zero, zero_add, smul_eq_mul]]
      push_cast; field_simp)) k1
    rw [k4]
    exact mul_ne_zero (hreg x hx _ ((mem_RR cs).1 hb')) u2
  let C : ∀ c, Set (P c → ℂ) := fun c => VEDGE.Cn (pcs cs (P c)) (v c)
  have hC : ∀ c, Nice (pcs cs (P c)) (C c) := fun c => ⟨VEDGE.cn_open _ _, VEDGE.cn_convex _ _, VEDGE.noM_of _ (VEDGE.cn_reg _ _)⟩
  have hCc : ∀ c, ∀ w ∈ C c, ∀ t : ℝ, 0 < t → (t : ℂ) • w ∈ C c := fun c w hw t ht b hb => by
    have := hw b hb
    rw [map_smul, smul_eq_mul, mul_div_assoc, Complex.re_ofReal_mul]; exact mul_pos ht this
  have hvC : ∀ c, v c ∈ C c := fun c b hb => by rw [div_self (hv c b hb)]; exact one_pos
  have e1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ c, ((s⁻¹ : ℝ) : ℂ) • p c (X s) ∈ C c := eventually_all.2 fun c => (hq c).eventually ((hC c).1.mem_nhds (hvC c))
  obtain ⟨s₁, hs₁, hs₁'⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (α := ℝ)).1 e1
  set s₀ := min s₁ 1 with hs₀
  have hs0 : 0 < s₀ := lt_min hs₁ one_pos
  have hsc : ∀ s : ℝ, 0 < s → ∀ c, p c (X s) = (s : ℂ) • ((s⁻¹ : ℝ) : ℂ) • p c (X s) := fun s hs c => by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
  have e2 : ∀ s ∈ Ioc 0 s₀, ∀ c, p c (X s) ∈ C c := fun s hs c => by
    rw [hsc s hs.1 c]
    exact hCc c _ (hs₁' ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ c) s hs.1
  have hI : ∀ s ∈ Ioc 0 s₀, X s ∈ S ∩ O := fun s hs => hXS s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  obtain ⟨f', f1, f2⟩ := cp_move χ hP.irr (hS.1.inter hO) (hS.2.1.inter hOc).isPreconnected (fun x hx => ⟨hG x hx.2, hreg x hx.1⟩) (fun x hx => hF x hx.1) ⟨hx, hxO⟩ h (X s₀) (hI s₀ ⟨hs0, le_rfl⟩)
  choose F' g1 g2 using fun c => (SOLM.germ_ex (pcs cs (P c)) (pchi χ (P c)) m (hP.irr c) (hC c).1 (hC c).2.1 (hC c).2.2 (e2 s₀ ⟨hs0, le_rfl⟩ c) (f1 c)).exists
  have e3 : F =ᶠ[𝓝 (X s₀)] fun y => ∑ c, F' c (p c y) := by
    filter_upwards [f2, eventually_all.2 fun c => ((hG _ (hI s₀ ⟨hs0, le_rfl⟩).2).an c).continuousAt.eventually (g2 c)] with y a1 a2
    rw [a1]; exact Finset.sum_congr rfl fun c _ => (a2 c).symm
  have e4 : EqOn F (fun y => ∑ c, F' c (p c y)) (X '' Ioc 0 s₀) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ (isPreconnected_Ioc.image _ hXc.continuousOn) ⟨s₀, ⟨hs0, le_rfl⟩, rfl⟩ e3
    · rintro _ ⟨s, hs, rfl⟩; exact (hF _ (hI s hs).1).1
    · rintro _ ⟨s, hs, rfl⟩
      exact (cp_sol χ (hG _ (hI s hs).2) (hreg _ (hI s hs).1) fun c => (g1 c).1 _ (e2 s hs c)).1
  have e5 : Tendsto (fun s => F (X s)) (𝓝[>] 0) (𝓝 0) := by
    have k1 : ∀ c, Tendsto (fun s : ℝ => ((s ^ (((m : ℝ) * (pchi χ (P c)).order + 2) / 2) : ℝ) : ℂ) * F' c (((s⁻¹ : ℝ) : ℂ) • p c (X s))) (𝓝[>] 0) (𝓝 0) := fun c => by
      have k2 := ((g1 c).1 _ (hvC c)).1.continuousAt.tendsto.comp (hq c)
      have hk : 0 < ((m : ℝ) * (pchi χ (P c)).order + 2) / 2 := by positivity
      have k3 : Tendsto (fun s : ℝ => ((s ^ (((m : ℝ) * (pchi χ (P c)).order + 2) / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_rpow_const hk.le).tendsto 0)
        rw [Real.zero_rpow hk.ne', Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := k3.mul k2
      rwa [zero_mul] at this
    have k4 := tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun c _ => k1 c
    rw [Finset.sum_const_zero] at k4
    refine k4.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hs0] with s hs
    rw [e4 ⟨s, hs, rfl⟩]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := hom_ray (cs := pcs cs (P c)) (χ := pchi χ (P c)) (m := m) (S := C c) (hCc c) (g1 c).1 (hs₁' ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ c) hs.1
    rw [← this, ← hsc s hs.1 c]
  obtain ⟨c, hc⟩ := lim_ex hM hS hF hyS
  have := tendsto_nhds_unique (hc.comp (seg_tend hS.1 hS.2.1 hx hyS)) e5
  rwa [this] at hc

include hM hm hP hz in
/-- **surjectivity**: a flat function on a sector `S` at `z` that vanishes on `Y_ℂ` near `z` is a sum of flat functions of the components, by the count of dimensions `∑ |P c| = codim Y` -/
theorem cp_surj {S O : Set (B → ℂ)} (hS : IsSector cs z S) (hO : IsOpen O) (hzO : z ∈ O) (hOc : Convex ℝ O) (hG : ∀ x ∈ O, Gd cs χ m P p x) (hp0 : ∀ y ∈ O, y ∈ YC cs z → ∀ c, p c y = 0)
    {x : B → ℂ} (hx : x ∈ S) (hxO : x ∈ O) {F : (B → ℂ) → ℂ} (hF : ∀ x ∈ S, IsSolm cs χ m F x) (h0 : Zr cs z S F) : Cp cs χ m P p x F := by
  have hN := Nr.of_sector hS
  have hreg := nm_iff.1 hN.nice.2.2
  have G := hG x hxO
  let Θ : (∀ c, (P c → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] ((B → ℂ) →L[ℂ] ℂ) :=
    { toFun := fun θ => ∑ c, (θ c).comp ((ContinuousLinearMap.proj c).comp (fderiv ℂ (fun x => (fun c => p c x : VP P)) x))
      map_add' := fun θ θ' => by simp only [Pi.add_apply, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]
      map_smul' := fun a θ => by simp only [Pi.smul_apply, ContinuousLinearMap.smul_comp, Finset.smul_sum, RingHom.id_apply] }
  have hΘ : ∀ θ ξ, Θ θ ξ = ∑ c, θ c (fderiv ℂ (fun x => (fun c => p c x : VP P)) x ξ c) := fun θ ξ => by
    show (∑ c, (θ c).comp ((ContinuousLinearMap.proj c).comp (fderiv ℂ (fun x => (fun c => p c x : VP P)) x))) ξ = _
    rw [ContinuousLinearMap.sum_apply]; rfl
  have hΘi : Function.Injective Θ := (injective_iff_map_eq_zero _).2 fun θ h => by
    funext c; ext v : 1
    obtain ⟨ξ, hξ⟩ := G.sj (Pi.single c v)
    have h2 := congrArg (fun T : (B → ℂ) →L[ℂ] ℂ => T ξ) h
    simp only [hΘ, hξ] at h2
    rw [Finset.sum_eq_single c (fun d _ hd => by rw [Pi.single_eq_of_ne hd, map_zero]) fun h => absurd (Finset.mem_univ c) h, Pi.single_eq_same] at h2
    exact h2
  have hsol : ∀ θ : ∀ c, (P c → ℂ) →L[ℂ] ℂ, ∃ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) ∧ fderiv ℂ (fun y => ∑ c, f' c (p c y)) x = Θ θ := fun θ => by
    have : ∀ c, ∃ f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (p c x) ∧ fderiv ℂ f (p c x) = θ c := fun c => by
      obtain ⟨f, h1, h2⟩ := TAU.sol_ex (CXV.rs (pcs cs (P c)) m (hP.irr c) (pchi χ (P c)) hm) ((TAUG.rg_iff hm).2 (G.reg (hreg x hx) c)) (θ c)
      exact ⟨f, (CXV.sm_iff _ m _ _ _).2 h1, h2⟩
    choose f' h1 h2 using this
    refine ⟨f', h1, ContinuousLinearMap.ext fun ξ => ?_⟩
    rw [cp_grad χ G fun c => (h1 c).1, hΘ]
    exact Finset.sum_congr rfl fun c _ => by rw [h2 c]
  have eqg : ∀ {F₁ F₂ : (B → ℂ) → ℂ}, IsSolm cs χ m F₁ x → IsSolm cs χ m F₂ x → fderiv ℂ F₁ x = fderiv ℂ F₂ x → F₁ =ᶠ[𝓝 x] F₂ := fun {F₁ F₂} a1 a2 a3 => by
    obtain ⟨h2, h3⟩ := SOLM.isSol_lin cs χ m a1 a2 1 (-1)
    have h4 := SOLM.sol_zero cs χ m h2 (hN.nice.2.2 x hx) (by rw [h3, a3]; ext w; simp)
    exact h4.mono fun z hz => by linear_combination hz
  have hbij := SOLM.gradL_bij cs χ m hM hN.nice.1 hN.nice.2.1 hN.nice.2.2 hx
  have hle : LinearMap.range Θ ≤ (Kz cs χ m z S).map (SOLM.gradL cs χ m hx) := by
    rintro _ ⟨θ, rfl⟩
    obtain ⟨f', h1, h2⟩ := hsol θ
    obtain ⟨F₁, hF₁⟩ := hbij.2 (Θ θ)
    have hF₁' : fderiv ℂ F₁.1 x = Θ θ := hF₁
    refine ⟨F₁, ?_, hF₁⟩
    have h3 : Cp cs χ m P p x F₁.1 := ⟨f', h1, eqg (F₁.2.1 x hx) (cp_sol χ G (hreg x hx) h1) (hF₁'.trans h2.symm)⟩
    show Zr cs z S F₁.1
    filter_upwards [hN.near, hO.mem_nhds hzO] with y h4 h5 h6
    exact cp_van hM χ hP hz hN.nice hO hOc hG hp0 F₁.2.1 hx hxO h3 h5 (h4 h6) h6
  have hfin : FiniteDimensional ℂ (SOLM.Sol cs χ m S) := (SOLM.gradE cs χ m hM hN.nice.1 hN.nice.2.1 hN.nice.2.2 hx).symm.finiteDimensional
  have d1 : Module.finrank ℂ (LinearMap.range Θ) = ∑ c, Fintype.card (P c) := by
    rw [LinearMap.finrank_range_of_inj hΘi, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := P c → ℂ) (F' := ℂ)).symm.finrank_eq, Module.finrank_linearMap, Module.finrank_self, mul_one, Module.finrank_fintype_fun_eq_card]
  have d2 : Module.finrank ℂ ((Kz cs χ m z S).map (SOLM.gradL cs χ m hx)) = ∑ c, Fintype.card (P c) := by
    rw [(Submodule.equivMapOfInjective _ hbij.1 (Kz cs χ m z S)).symm.finrank_eq]
    obtain ⟨-, ρ, -, -, -, -, -, -, k⟩ := Z3Sec.lem_sector (m := m) hM χ hm hS
    have := fin_Y (cs := cs) hP hz
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (d1.trans d2.symm)
  obtain ⟨F₁, a1, a2⟩ := Z3Sec.to_Sol (χ := χ) (m := m) hM hN.nice hN.ne hF
  have a3 : F₁ =ᶠ[𝓝 x] F := by filter_upwards [hN.nice.1.mem_nhds hx] with y hy using a2 hy
  have h5 : (SOLM.gradL cs χ m hx) ⟨F₁, a1⟩ ∈ LinearMap.range Θ := by
    rw [heq]
    refine ⟨⟨F₁, a1⟩, ?_, rfl⟩
    show Zr cs z S F₁
    filter_upwards [h0] with y b1 b2
    exact Z3Sec.eqOn_tend (fun w hw => (a2 hw).symm) (b1 b2)
  obtain ⟨θ, hθ⟩ := h5
  obtain ⟨f', h1, h2⟩ := hsol θ
  refine ⟨f', h1, a3.symm.trans (eqg (a1.1 x hx) (cp_sol χ G (hreg x hx) h1) ?_)⟩
  rw [h2, hθ]; rfl

/-- **the statement of `lem:normal`** at the point `z` for the components `P` of the group of `z` -/
def NormalAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (P : Fin r → Set B) (z : B → ℂ) : Prop :=
  ∃ (p : ∀ c, (B → ℂ) → P c → ℂ) (R : ℝ), 0 < R ∧
    (∀ c, AnalyticAt ℂ (p c) z ∧ p c z = 0 ∧ HasFDerivAt (p c) (CXV.prL cs (P c)) z) ∧
    (∀ (w : W) (u : ∀ c, F13.parabolic cs (P c)), wC cs w z = z → Pts cs w u → ∀ᶠ x in 𝓝 z, ∀ c, p c (wC cs w x) = wC (pcs cs (P c)) (u c) (p c x)) ∧
    (∀ y ∈ Metric.ball z R, y ∈ YC cs z → ∀ c, p c y = 0) ∧
    (∀ c, ∀ b ∈ RR (pcs cs (P c)), ∃ u : (B → ℂ) → ℂ, AnalyticAt ℂ u z ∧ u z = 1 ∧ ∀ᶠ x in 𝓝 z, u x ≠ 0 ∧ pr (F13.restrictMatrix M (P c)) b (p c x) = pr M (em (P c) b) x * u x) ∧
    (∀ S, IsSector cs z S → ∀ x ∈ S, x ∈ Metric.ball z R →
      (∀ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) →
        ∃ F, (∀ x ∈ S, IsSolm cs χ m F x) ∧ (F =ᶠ[𝓝 x] fun y => ∑ c, f' c (p c y)) ∧ Zr cs z S F) ∧
      (∀ f' g' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) → (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (g' c) (p c x)) →
        ((fun y => ∑ c, f' c (p c y)) =ᶠ[𝓝 x] fun y => ∑ c, g' c (p c y)) → ∀ c, f' c =ᶠ[𝓝 (p c x)] g' c) ∧
      ∀ F, (∀ x ∈ S, IsSolm cs χ m F x) → Zr cs z S F → ∃ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) ∧ F =ᶠ[𝓝 x] fun y => ∑ c, f' c (p c y)) ∧
    ∀ γ : ℝ → B → ℂ, ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball z R ∧ ∀ b ∈ roots cs, pr M b (γ t) ≠ 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ b ∈ roots (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (p c (γ t)) ≠ 0) ∧
      ∀ G' : ∀ c, ℝ → (P c → ℂ) → ℂ, (∀ c, IsCont (pcs cs (P c)) (pchi χ (P c)) m (fun t => p c (γ t)) (G' c)) → IsCont cs χ m γ fun t y => ∑ c, G' c t (p c y)

include hM hm hP hz in
/-- `lem:normal` at a point `z` whose mirrors are those of the standard parabolic subgroup of `I - N` -/
theorem normal_std : NormalAt cs χ m P z := by
  obtain ⟨p, hp⟩ := CXV.form_ex cs m hM χ hm hP hz
  have hy0 : ∀ᶠ y in 𝓝 z, y ∈ YC cs z → ∀ c, p c y = 0 := by
    filter_upwards [eventually_all.2 fun c => (hp c).mir] with y h1 h2 c
    refine CXV.nondeg (pcs cs (P c)) fun i => ?_
    have hb := simple_RR' (pcs cs (P c)) i
    refine (h1 c (⟨_, hb⟩, ⟨0, hm⟩)).2 ?_
    have hb' : em (P c) (simpleRoot i) ∈ RR cs := CXV.em_RR cs hb
    exact h2 _ ((mem_RR cs).1 hb') ((root_Y hP hz hb').2 ⟨c, _, hb, rfl⟩)
  obtain ⟨R, hR, hG⟩ := Metric.eventually_nhds_iff_ball.1 ((gd_near hM χ hm hP hz hp).and hy0)
  refine ⟨p, R, hR, fun c => ⟨(hp c).an, (hp c).zero, (hp c).der⟩, fun w u hw hu => eventually_all.2 fun c => (hp c).eqv _ _ _ (SEQU.eqv m hw hu c), fun y hy => (hG y hy).2, fun c b hb => ?_, fun S hS x hx hxO => ⟨fun f' hf => ?_, fun f' g' hf hg h => ?_, fun F hF h0 => ?_⟩, fun γ hγ hγO => ⟨fun t ht c b hb => ?_, fun G' hG' t ht => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨u, u1, u2, u3⟩ := fac_ex hM χ hm hP hz hp c hb
    exact ⟨u, u1, u2, (u1.continuousAt.eventually_ne (by rw [u2]; exact one_ne_zero)).and u3⟩
  · have hN := Nr.of_sector hS
    have hreg := nm_iff.1 hN.nice.2.2
    obtain ⟨F, hF, hFe⟩ := (SOLM.germ_ex cs χ m hM hN.nice.1 hN.nice.2.1 hN.nice.2.2 hx (cp_sol χ (hG x hxO).1 (hreg x hx) hf)).exists
    refine ⟨F, hF.1, hFe, ?_⟩
    filter_upwards [hN.near, Metric.ball_mem_nhds z hR] with y h4 h5 h6
    exact cp_van hM χ hP hz hN.nice Metric.isOpen_ball (convex_ball _ _) (fun x hx => (hG x hx).1) (fun x hx => (hG x hx).2) hF.1 hx hxO ⟨f', hf, hFe⟩ h5 (h4 h6) h6
  · exact cp_inj χ hP (hG x hxO).1 (nm_iff.1 (Nr.of_sector hS).nice.2.2 x hx) hf hg h
  · exact cp_surj hM χ hm hP hz hS Metric.isOpen_ball (Metric.mem_ball_self hR) (convex_ball _ _) (fun x hx => (hG x hx).1) (fun x hx => (hG x hx).2) hx hxO hF h0
  · exact (hG _ (hγO t ht).1).1.reg (hγO t ht).2 c b ((mem_RR _).2 hb)
  · exact cp_sol χ (hG _ (hγO t ht).1).1 (hγO t ht).2 fun c => (hG' c t ht).1
  · filter_upwards [eventually_all.2 fun c => (hG' c t ht).2, self_mem_nhdsWithin] with t' h1 ht'
    filter_upwards [eventually_all.2 fun c => ((hG _ (hγO t' ht').1).1.an c).continuousAt.eventually (h1 c)] with y h2
    exact Finset.sum_congr rfl fun c _ => h2 c

end Nf

end PLZ5
