/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AlPowSj
public import Library.MilnorTools.MemClTube
public import Library.MilnorTools.BoxCompact
public import Library.MilnorTools.LiftEqOfPreconnected

@[expose] public section

/-!
# Rank two at an odd level: a strip in the image of the quotient of the two edge functions

HAND PROOF. `W` has rank two with the Coxeter number `h`, `θ = π/h`, `m` is odd, and `p_w, p_b` is the edge basis of the solutions of level `m`. The theorem gives a continuous map `ν` from the strip `|Im σ| < (m + 1)π/2` to the tube `C + iV` with `p_w(ν(σ)) = e^σ p_b(ν(σ))` and `p_b(ν(σ)) ≠ 0`, which carries the real line to the chamber.
(1) Take the curve `z(f)` whose two simple root coordinates are sines, for `f` in the strip `0 < Re f < θ`; its points are in the tube. Let `H = p_b p_w/D^m`, where `D` is the product of the root forms along the curve. `H` is symmetric under `f ↦ θ - f` and under the conjugation.
(2) On the two sides of the strip the half turn gives `Re H ≥ 0` (`side_nonneg`, with `sign_const`). For large `|Im f|` the homogeneity of the solutions and the limit of the curve give a positive lower bound of the form `c e^(-2 Im f)` (`inf_pos`). By the maximum principle for `e^(-H)`, `Re H > 0` inside (`HH_nonneg`, `HH_pos`). So `p_w` and `p_b` have no zero on the curve.
(3) Let `l = log(p_w/p_b)`. The Wronskian of the two functions is known (`wron`), so `l' = c₁/H` with `c₁ > 0`. A function on a convex set whose derivative has positive real part is injective (`l_inj`).
(4) `l_corner`, `l_ray`, `l_deep`, `l_quarter`: near the boundary and at infinity `l` leaves each compact part of the strip `|Im σ| < (m + 1)π/2`. So the image, cut with this strip, is open and closed in it, and it is the whole strip (`l_range`). Take `ν = z ∘ l⁻¹`.

FIDELITY. This is a support file. It states no printed result of the paper. The rank is two and the level is odd.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLRANK2 (R2 cc eta order_ge)

open OBEDGE hiding order_ge IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open SOLM (IsSolm)

open BOUNDM (BVm)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsTurnm)

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self Dj mem_Dj wa wa_eq simple_PR re_pos ptt ptt_surj pr_ptt isOpen_Dj noM_Dj pr_sum gf_sum)

open CLBOUND (CJ CJ_apply CJ_CJ CJ_tube pr_conj)

open CLRK2HOL (Xc vec X_vec Y_vec vec_eq ext_XY pr_XY sum_B sg sg_apply sg_cv sg_sg pr_sg sg_vec X_sg Y_sg X_sw Y_sw dl dl_dl dl_PR sum_dl mem_tube mem_cl_tube sg_tube sg_cl th th_pos th_le th_lt sin_pos cos_pos re_star vec10 vec01 vec_smul)

open CLENDS (Kc Star al mem_Kc mem_Star isOpen_Star tube_Star ex_out Dj_of Rp Rp_ne prodF_split prod_PR cl_eq)

open ENDSM (NFm TDo half_o nf_ex)

section Sg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

variable (r : R2 χ w b)

include r

/-- the swap keeps the solutions -/
theorem sol_sg {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSolm cs χ m f (sg w b z₀)) : IsSolm cs χ m (fun z => f (sg w b z)) z₀ := by
  rw [HREALM.isSol_iff] at hf ⊢
  set L := sg w b with hLd
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨hf.1.comp (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    simp only [ContinuousLinearMap.comp_apply]
    have h8 := sum_dl r (fun b' => (m : ℂ) * (pr M b' ξ * pr M b' η / pr M b' z * fderiv ℂ f (L z) (L (cv b'))))
    rw [← h8]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hLd, pr_sg r, pr_sg r, pr_sg r, sg_cv, dl_dl]
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]

end Sg

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- half of `m h + 2`: the degree of the solutions -/
noncomputable def km {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2

theorem km_ne : km χ m ≠ 0 := div_ne_zero (BOUNDM.hh2 (cs := cs) χ m) two_ne_zero

/-- homogeneity along a path of scalings -/
theorem hom_path {f : (B → ℂ) → ℂ} {z : B → ℂ} {s : ℂ} (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSolm cs χ m f (Complex.exp ((τ : ℂ) * s) • z)) :
    f (Complex.exp s • z) = Complex.exp (km χ m * s) * f z := by
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => Complex.exp (-(km χ m * ((τ : ℂ) * s))) * f (Complex.exp ((τ : ℂ) * s) • z)) 0 τ := by
    intro t ht
    have hs := h t ht
    have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * s) s t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const s
    have a2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * s) • z) (s • Complex.exp ((t : ℂ) * s) • z) t := by
      have := a1.cexp.smul_const z
      rwa [mul_comm, ← smul_smul] at this
    have a4 : HasDerivAt (fun t : ℝ => f (Complex.exp ((t : ℂ) * s) • z)) (km χ m * s * f (Complex.exp ((t : ℂ) * s) • z)) t := by
      have b1 : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f (Complex.exp ((t : ℂ) * s) • z)).restrictScalars ℝ) (Complex.exp ((t : ℂ) * s) • z) := hs.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      have b2 : HasDerivAt (fun t : ℝ => f (Complex.exp ((t : ℂ) * s) • z)) _ t := b1.comp_hasDerivAt t a2
      convert b2 using 1
      show _ = fderiv ℂ f _ (s • _)
      rw [map_smul, hs.2.self_of_nhds.2, smul_eq_mul, km]; ring
    have a5 := (a1.const_mul (km χ m)).neg.cexp
    have a6 := a5.mul a4
    convert a6 using 1
    ring
  have h1 := constant_of_has_deriv_right_zero (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt) (fun τ hτ => (hd τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt) 1 (Set.right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h1
  rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- **HOM on the tube** -/
theorem hom_tube {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSolm cs χ m f z) {z : B → ℂ} {s : ℂ} (hz : z ∈ tube M) (hz' : Complex.exp s • z ∈ tube M) (hs : |s.im| < Real.pi) :
    f (Complex.exp s • z) = Complex.exp (km χ m * s) * f z := by
  refine hom_path fun τ hτ => hf _ fun j => ?_
  have h1 := hz' j
  rw [map_smul, smul_eq_mul] at h1 ⊢
  exact re_star (hz j) h1 hs hτ

end Gen

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

variable (r : R2 χ w b) (hm : 1 ≤ m)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p)

include r hm hω hp

/-- each solution on the tube in the edge basis -/
theorem expand2 {F : (B → ℂ) → ℂ} (hF : BVm cs χ m (tube M) F) {z : B → ℂ} (hz : z ∈ closure (tube M)) :
    F z = F (vec w b ω 1 0) * p b z + F (vec w b ω 0 1) * p w z := by
  rw [BOUNDM.expand cs χ m hm r.irr hω hp.1 hp.2 hF z hz, sum_B r, vec10, vec01]

/-- `p_w ∘ σ = p_b` -/
theorem p_sg {z : B → ℂ} (hz : z ∈ closure (tube M)) : p w (sg w b z) = p b z := by
  have h1 : BVm cs χ m (tube M) fun z => p w (sg w b z) :=
    ⟨fun z hz => sol_sg r ((hp.1 w).1 _ ((sg_tube r).2 hz)), (hp.1 w).2.comp (sg w b).continuous.continuousOn fun z hz => (sg_cl r).2 hz⟩
  rw [expand2 r hm hω hp h1 hz, sg_vec r hω, sg_vec r hω, vec01, vec10, hp.2, hp.2, ite_eq_left rfl, ite_eq_right r.ne.symm]; ring

theorem p_sg' {z : B → ℂ} (hz : z ∈ closure (tube M)) : p b (sg w b z) = p w z := by
  rw [← p_sg r hm hω hp ((sg_cl r).2 hz), sg_sg]

end Two

section Path

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

/-- the point at the complex angle `f`: `(α_b, z(f)) = sin(θ - f)/sin θ`, `(α_w, z(f)) = sin f/sin θ`, `θ = π/h` -/
noncomputable def zz {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (f : ℂ) : B → ℂ :=
  vec w b ω (Complex.sin ((th χ.order : ℂ) - f) / ((Real.sin (th χ.order) : ℝ) : ℂ)) (Complex.sin f / ((Real.sin (th χ.order) : ℝ) : ℂ))

variable {ω : B → B →₀ ℝ}

theorem zz_cont : Continuous (zz χ w b ω) := by
  unfold zz vec
  fun_prop

theorem zz_an (f : ℂ) : AnalyticAt ℂ (zz χ w b ω) f := by
  unfold zz vec
  have h1 : AnalyticAt ℂ (fun f : ℂ => Complex.sin ((th χ.order : ℂ) - f)) f := (Complex.analyticAt_sin).comp (analyticAt_const.sub analyticAt_id)
  exact ((h1.div_const).smul analyticAt_const).add ((Complex.analyticAt_sin.div_const).smul analyticAt_const)

variable (r : R2 χ w b)

include r

theorem s_pos : 0 < Real.sin ϑ := sin_pos (order_ge r)

theorem t_pos : 0 < ϑ := th_pos (order_ge r)

theorem t_le : ϑ ≤ Real.pi / 3 := th_le (order_ge r)

variable (hω : F8.IsFundamentalWeights M ω)

include hω

theorem X_zz (f : ℂ) : Xc M b (zz χ w b ω f) = Complex.sin ((ϑ : ℂ) - f) / ((Real.sin ϑ : ℝ) : ℂ) := X_vec r hω _ _

theorem Y_zz (f : ℂ) : Xc M w (zz χ w b ω f) = Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ) := Y_vec r hω _ _

omit r hω in
theorem sin_re (f : ℂ) : (Complex.sin f).re = Real.sin f.re * Real.cosh f.im := by
  rw [Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

omit r hω in
theorem sin_im (f : ℂ) : (Complex.sin f).im = Real.cos f.re * Real.sinh f.im := by
  rw [Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

theorem X_re (f : ℂ) : (Xc M b (zz χ w b ω f)).re = Real.sin (ϑ - f.re) * Real.cosh f.im / Real.sin ϑ := by
  rw [X_zz r hω, Complex.div_ofReal_re, sin_re]; simp

theorem Y_re (f : ℂ) : (Xc M w (zz χ w b ω f)).re = Real.sin f.re * Real.cosh f.im / Real.sin ϑ := by
  rw [Y_zz r hω, Complex.div_ofReal_re, sin_re]

/-- the points of the open strip are in the tube -/
theorem zz_tube {f : ℂ} (h0 : 0 < f.re) (h1 : f.re < ϑ) : zz χ w b ω f ∈ tube M := by
  have hs := s_pos r
  have ht := t_le r
  have hp := Real.pi_pos
  refine (mem_tube r).2 ⟨?_, ?_⟩
  · rw [X_re r hω]; exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (Real.cosh_pos _)) hs
  · rw [Y_re r hω]; exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)) (Real.cosh_pos _)) hs

theorem zz_cl {f : ℂ} (h0 : 0 ≤ f.re) (h1 : f.re ≤ ϑ) : zz χ w b ω f ∈ closure (tube M) := by
  have hs := s_pos r
  have ht := t_le r
  have hp := Real.pi_pos
  refine (mem_cl_tube r).2 ⟨?_, ?_⟩
  · rw [X_re r hω]; exact div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (Real.cosh_pos _).le) hs.le
  · rw [Y_re r hω]; exact div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) (Real.cosh_pos _).le) hs.le

theorem zz_sg (f : ℂ) : sg w b (zz χ w b ω f) = zz χ w b ω ((ϑ : ℂ) - f) := by
  unfold zz; rw [sg_vec r hω, sub_sub_cancel]

theorem zz_conj (f : ℂ) : CJ B (zz χ w b ω f) = zz χ w b ω ((starRingEnd ℂ) f) := by
  refine ext_XY r ?_ ?_
  · rw [X_zz r hω]; unfold Xc; rw [pr_conj]
    change (starRingEnd ℂ) (Xc M b (zz χ w b ω f)) = _
    rw [X_zz r hω, map_div₀, Complex.conj_ofReal, ← Complex.sin_conj, map_sub, Complex.conj_ofReal]
  · rw [Y_zz r hω]; unfold Xc; rw [pr_conj]
    change (starRingEnd ℂ) (Xc M w (zz χ w b ω f)) = _
    rw [Y_zz r hω, map_div₀, Complex.conj_ofReal, ← Complex.sin_conj]

/-- the reflection `s_w` is `f ↦ -f` -/
theorem zz_sw (f : ℂ) : wC cs (cs.simple w) (zz χ w b ω f) = zz χ w b ω (-f) := by
  have hs : ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (s_pos r).ne'
  refine ext_XY r ?_ ?_
  · rw [X_sw r, X_zz r hω, X_zz r hω, Y_zz r hω]
    have h1 : ((cc χ.order : ℝ) : ℂ) = 2 * Complex.cos (ϑ : ℂ) := by unfold cc th; push_cast; rfl
    rw [h1, sub_neg_eq_add, Complex.sin_add, Complex.sin_sub]; field_simp; ring
  · rw [Y_sw r, Y_zz r hω, Y_zz r hω, Complex.sin_neg, neg_div]

end Path

section Prod

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

theorem D_eq (z : B → ℂ) : CLSOL.prodF cs z = ∏ u ∈ PR cs, pr M u z := prod_PR cs fun u => pr M u z

theorem D_sg (r : R2 χ w b) (z : B → ℂ) : CLSOL.prodF cs (sg w b z) = CLSOL.prodF cs z := by
  rw [D_eq, D_eq]
  simp only [pr_sg r]
  exact Finset.prod_nbij' (dl w b) (dl w b) (fun _ h => dl_PR r h) (fun _ h => dl_PR r h) (fun _ _ => dl_dl _) (fun _ _ => dl_dl _) fun _ _ => rfl

theorem D_conj (z : B → ℂ) : CLSOL.prodF cs (CJ B z) = (starRingEnd ℂ) (CLSOL.prodF cs z) := by
  rw [D_eq, D_eq, map_prod]
  exact Finset.prod_congr rfl fun u _ => pr_conj u z

theorem D_smul (s : ℂ) (z : B → ℂ) : CLSOL.prodF cs (s • z) = s ^ (PR cs).card * CLSOL.prodF cs z := by
  rw [D_eq, D_eq]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem D_cont : Continuous (CLSOL.prodF cs) := (CLJOIN.prodF_diff cs).continuous

/-- the number of the positive roots in rank two is `h` -/
theorem card_PR (r : R2 χ w b) : (PR cs).card = χ.order := by
  have h1 : ∀ i : B, ∑ u ∈ CLSOL.RR cs, pr M u (cv (simpleRoot i)) * (u i : ℂ) = χ.order := fun i => by
    have h2 := congrFun (CLSOL.casimirC cs χ r.irr (cv (simpleRoot i))) i
    rw [Finset.sum_apply] at h2
    simp only [Pi.smul_apply, smul_eq_mul, cv] at h2
    rw [F16.Glue.simpleRoot_apply_self, Complex.ofReal_one, mul_one] at h2
    exact h2
  have h2 : ∑ u ∈ CLSOL.RR cs, (1 : ℂ) = 2 * χ.order := by
    have h3 := congrArg₂ (· + ·) (h1 b) (h1 w)
    simp only [← Finset.sum_add_distrib] at h3
    rw [two_mul, ← h3]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h4 := CLSOL.one_RR cs hu
    rw [gf_sum, sum_B r] at h4
    rw [CLHREAL.pr_cv, CLHREAL.pr_cv, F16.Glue.geometricForm_comm u, F16.Glue.geometricForm_comm u]
    have h5 : ((1 : ℝ) : ℂ) = _ := congrArg Complex.ofReal h4.symm
    rw [Complex.ofReal_one] at h5
    rw [h5]; push_cast; ring
  have h3 := CLFLOWR.half_sum cs (fun _ => (1 : ℂ)) fun _ => rfl
  rw [h2, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 : ((PR cs).card : ℂ) = χ.order := by rw [h3]; ring
  exact_mod_cast h4

end Prod

/-- a continuous real function without zeros on a connected set keeps its sign -/
theorem sign_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g : X → ℝ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) {a a' : X} (ha : a ∈ S) (ha' : a' ∈ S) (h : 0 < g a) : 0 < g a' := by
  by_contra h'
  push Not at h'
  obtain ⟨x, hx, h1⟩ := hS.intermediate_value ha' ha hg ⟨h', h.le⟩
  exact h0 x hx h1

section HH

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

/-- the open strip `0 < Re f < θ` -/
def As (χ : Bicolouring cs) : Set ℂ := {f | 0 < f.re ∧ f.re < th χ.order}

/-- the closed strip `0 ≤ Re f ≤ θ` -/
def Ac (χ : Bicolouring cs) : Set ℂ := {f | 0 ≤ f.re ∧ f.re ≤ th χ.order}

theorem As_Ac {f : ℂ} (h : f ∈ As χ) : f ∈ Ac χ := ⟨h.1.le, h.2.le⟩

theorem As_open : IsOpen (As χ) := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem As_convex : Convex ℝ (As χ) := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)

/-- `p_b p_w / D^m` -/
noncomputable def hh (cs : CoxeterSystem M W) (w b : B) (m : ℕ) (p : B → (B → ℂ) → ℂ) (z : B → ℂ) : ℂ := p b z * p w z / CLSOL.prodF cs z ^ m

/-- `H(f) = p_b p_w / D^m` at the point `z(f)` -/
noncomputable def HH (χ : Bicolouring cs) (w b : B) (m : ℕ) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (f : ℂ) : ℂ := hh cs w b m p (zz χ w b ω f)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ}

variable (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω)

include r hω

theorem Y_im (f : ℂ) : (Xc M w (zz χ w b ω f)).im = Real.cos f.re * Real.sinh f.im / Real.sin ϑ := by
  rw [Y_zz r hω, Complex.div_ofReal_im, sin_im]

theorem zz_Star {f : ℂ} (h0 : 0 ≤ f.re) (h1 : f.re < ϑ) : zz χ w b ω f ∈ Star cs χ false := by
  have hs := s_pos r
  have ht := t_le r
  have hp := Real.pi_pos
  refine (mem_Star cs χ false).2 fun u hu huk => ?_
  obtain ⟨i, hi, hi0⟩ := ex_out cs χ false hu huk
  have hib : i = b := (r.all i).resolve_left fun h => hi (by rw [h, mem_Kc]; exact r.hw)
  rw [hib] at hi0
  have h2 : 0 ≤ u w := ((mem_PR cs).1 hu).2 w
  have h3 : 0 < (Xc M b (zz χ w b ω f)).re := by
    rw [X_re r hω]; exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (Real.cosh_pos _)) hs
  have h4 : 0 ≤ (Xc M w (zz χ w b ω f)).re := by
    rw [Y_re r hω]; exact div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) (Real.cosh_pos _).le) hs.le
  rw [pr_XY r, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos hi0 h3) (mul_nonneg h2 h4)

theorem D_ne0 {f : ℂ} (h0 : 0 ≤ f.re) (h1 : f.re < ϑ) (hf : f ≠ 0) : CLSOL.prodF cs (zz χ w b ω f) ≠ 0 := by
  have hs := s_pos r
  have ht := t_le r
  have hp := Real.pi_pos
  rw [D_eq]
  refine Finset.prod_ne_zero_iff.2 fun u hu h => ?_
  by_cases huw : u = simpleRoot w
  · have h2 : Xc M w (zz χ w b ω f) = 0 := by rw [← h, huw]; rfl
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    rw [Y_re r hω, Complex.zero_re, div_eq_zero_iff] at h3
    rw [Y_im r hω, Complex.zero_im, div_eq_zero_iff] at h4
    have h5 : Real.sin f.re = 0 := by
      rcases h3 with h3 | h3
      · exact (mul_eq_zero.1 h3).resolve_right (Real.cosh_pos _).ne'
      · exact absurd h3 hs.ne'
    have h6 : f.re = 0 := by
      by_contra h7
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm h7)) (by linarith)).ne' h5
    rw [h6, Real.cos_zero, one_mul] at h4
    have h7 : f.im = 0 := Real.sinh_eq_zero.1 (h4.resolve_right hs.ne')
    exact hf (Complex.ext h6 h7)
  · have h2 := (mem_Star cs χ false).1 (zz_Star r hω h0 h1) u hu fun k hk hk' => huw (by
      rw [hk']; congr 1
      exact (r.all k).resolve_right fun h => by rw [h, mem_Kc, r.hb] at hk; exact Bool.noConfusion hk)
    rw [h] at h2; exact lt_irrefl _ h2

omit r hω in
theorem zz_zero (r : R2 χ w b) : zz χ w b ω 0 = cv (ω b) := by
  have hs : ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (s_pos r).ne'
  unfold zz
  rw [sub_zero, Complex.sin_zero, zero_div, ← Complex.ofReal_sin, div_self hs, vec10]

variable (hm : 1 ≤ m) (E : EBm cs χ m ω p q)

include hm E

theorem hp_of : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge cs hω⟩

omit hω hm r in
theorem P_cont (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω) (j : B) : ContinuousOn (fun f => p j (zz χ w b ω f)) (Ac χ) :=
  (E.bv j).2.comp zz_cont.continuousOn fun f hf => zz_cl r hω hf.1 hf.2

theorem P_conj {f : ℂ} (hf : f ∈ Ac χ) (j : B) : p j (zz χ w b ω ((starRingEnd ℂ) f)) = (starRingEnd ℂ) (p j (zz χ w b ω f)) := by
  have hc : ContinuousOn (fun z => (starRingEnd ℂ) (p j (CJ B z))) (closure (tube M)) :=
    Complex.continuous_conj.comp_continuousOn ((E.bv j).2.comp (CJ B).continuous.continuousOn fun z hz => by
      rw [CLBOUND.closure_tube cs χ r.irr] at hz ⊢; intro k; rw [pr_conj, Complex.conj_re]; exact hz k)
  have h1 := CLBOUND.eq_cl hc (E.bv j).2 (fun z hz => HREALM.EBm.conj cs hm r.irr hω E j z hz) (zz_cl r hω hf.1 hf.2)
  have h2 : (starRingEnd ℂ) (p j (CJ B (zz χ w b ω f))) = p j (zz χ w b ω f) := h1
  rw [← h2, Complex.conj_conj, zz_conj r hω]

theorem P_sw {f : ℂ} (hf : f ∈ Ac χ) : p w (zz χ w b ω ((ϑ : ℂ) - f)) = p b (zz χ w b ω f) := by
  rw [← zz_sg r hω, p_sg r hm hω (hp_of r hω hm E) (zz_cl r hω hf.1 hf.2)]

theorem P_sw' {f : ℂ} (hf : f ∈ Ac χ) : p b (zz χ w b ω ((ϑ : ℂ) - f)) = p w (zz χ w b ω f) := by
  rw [← zz_sg r hω, p_sg' r hm hω (hp_of r hω hm E) (zz_cl r hω hf.1 hf.2)]

theorem HH_conj {f : ℂ} (hf : f ∈ Ac χ) : HH χ w b m ω p ((starRingEnd ℂ) f) = (starRingEnd ℂ) (HH χ w b m ω p f) := by
  unfold HH hh
  rw [P_conj r hω hm E hf, P_conj r hω hm E hf, ← zz_conj r hω, D_conj, map_div₀, map_mul, map_pow]

theorem HH_sw {f : ℂ} (hf : f ∈ Ac χ) : HH χ w b m ω p ((ϑ : ℂ) - f) = HH χ w b m ω p f := by
  unfold HH hh
  rw [P_sw r hω hm E hf, P_sw' r hω hm E hf, ← zz_sg r hω, D_sg r, mul_comm]

variable (D : TDo cs χ m p d)

include D

/-- the half turn at the side `f = -it` -/
theorem side0 {t : ℝ} (ht : 0 < t) (k : B) : p k (zz χ w b ω (-(t : ℂ) * Complex.I)) = p k (zz χ w b ω ((t : ℂ) * Complex.I)) - Complex.I * d w k * p w (zz χ w b ω ((t : ℂ) * Complex.I)) := by
  have hs := s_pos r
  have htp := t_pos r
  obtain ⟨F, hF, hFT, hg⟩ := D.turn (-1) (Or.inr rfl) w k
  set f₀ : ℂ := -(t : ℂ) * Complex.I with hf₀
  have hre : f₀.re = 0 := by simp [hf₀]
  have him : f₀.im = -t := by simp [hf₀]
  have h0 : zz χ w b ω f₀ ∈ Dj cs (-1) w := by
    refine (mem_Dj cs).2 ⟨fun u hu huw => ?_, ?_⟩
    · exact (mem_Star cs χ false).1 (zz_Star r hω (by rw [hre]) (by rw [hre]; exact htp)) u hu fun j hj hj' => huw (by
        rw [hj']; congr 1
        exact (r.all j).resolve_right fun h => by rw [h, mem_Kc, r.hb] at hj; exact Bool.noConfusion hj)
    · have h1 := Y_im r hω f₀
      rw [hre, him, Real.cos_zero, one_mul, Real.sinh_neg] at h1
      show 0 < -1 * (Xc M w (zz χ w b ω f₀)).im
      rw [h1]
      have := div_pos (Real.sinh_pos_iff.2 ht) hs
      rw [neg_div]; linarith
  have hop := (isOpen_Dj cs (-1) w).mem_nhds h0
  have hFc : ContinuousAt F (zz χ w b ω f₀) := (hF _ h0).1.continuousAt
  have e1 : Tendsto (fun e : ℝ => f₀ + e) (𝓝[>] 0) (𝓝 f₀) := by
    have : Tendsto (fun e : ℝ => f₀ + e) (𝓝 0) (𝓝 (f₀ + (0 : ℝ))) := (continuous_const.add Complex.continuous_ofReal).tendsto 0
    rw [Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e2 : ∀ᶠ e : ℝ in 𝓝[>] 0, f₀ + e ∈ As χ := by
    filter_upwards [Ioo_mem_nhdsGT htp] with e he
    exact ⟨by simp [hre]; exact he.1, by simp [hre]; exact he.2⟩
  have e3 : Tendsto (fun e : ℝ => p k (zz χ w b ω (f₀ + e))) (𝓝[>] 0) (𝓝 (p k (zz χ w b ω f₀))) :=
    ((P_cont E r hω k) f₀ ⟨hre.ge, by rw [hre]; exact htp.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨e1, e2.mono fun e he => As_Ac he⟩)
  have e4 : Tendsto (fun e : ℝ => F (zz χ w b ω (f₀ + e))) (𝓝[>] 0) (𝓝 (F (zz χ w b ω f₀))) := hFc.tendsto.comp ((zz_cont.tendsto f₀).comp e1)
  have e5 : p k (zz χ w b ω f₀) = F (zz χ w b ω f₀) := by
    refine tendsto_nhds_unique e3 (e4.congr' ?_)
    filter_upwards [e2, ((zz_cont.tendsto f₀).comp e1).eventually hop] with e he he'
    exact hFT _ (zz_tube r hω he.1 he.2) he'
  have g1 : Tendsto (fun e : ℝ => -f₀ + e) (𝓝[>] 0) (𝓝 (-f₀)) := by
    have : Tendsto (fun e : ℝ => -f₀ + e) (𝓝 0) (𝓝 (-f₀ + (0 : ℝ))) := (continuous_const.add Complex.continuous_ofReal).tendsto 0
    rw [Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have g2 : ∀ᶠ e : ℝ in 𝓝[>] 0, -f₀ + e ∈ As χ := by
    filter_upwards [Ioo_mem_nhdsGT htp] with e he
    exact ⟨by simp [hre]; exact he.1, by simp [hre]; exact he.2⟩
  have g3 : ∀ j, Tendsto (fun e : ℝ => p j (zz χ w b ω (-f₀ + e))) (𝓝[>] 0) (𝓝 (p j (zz χ w b ω (-f₀)))) := fun j =>
    ((P_cont E r hω j) (-f₀) ⟨by simp [hre], by simp [hre]; exact htp.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨g1, g2.mono fun e he => As_Ac he⟩)
  have g4 : Tendsto (fun e : ℝ => zz χ w b ω (-(-f₀ + e))) (𝓝[>] 0) (𝓝 (zz χ w b ω f₀)) := by
    have := (zz_cont (χ := χ) (w := w) (b := b) (ω := ω)).continuousAt (x := f₀)
    refine this.tendsto.comp ?_
    have h2 := g1.neg
    rwa [neg_neg] at h2
  have g5 : p k (zz χ w b ω (-f₀)) + ((-1 : ℝ) : ℂ) * Complex.I * d w k * p w (zz χ w b ω (-f₀)) = F (zz χ w b ω f₀) := by
    refine tendsto_nhds_unique ((g3 k).add ((g3 w).const_mul (((-1 : ℝ) : ℂ) * Complex.I * d w k))) ((hFc.tendsto.comp g4).congr' ?_)
    filter_upwards [g2, g4.eventually hop] with e he he'
    have h2 := hg (zz χ w b ω (-f₀ + e)) (zz_tube r hω he.1 he.2) (by rw [wa_eq, zz_sw r hω]; exact he')
    rw [wa_eq, zz_sw r hω] at h2
    exact h2.symm
  have h3 : -f₀ = (t : ℂ) * Complex.I := by rw [hf₀]; ring
  rw [e5, ← g5, h3]; push_cast; ring

theorem side1 {t : ℝ} (ht : 0 < t) : (p w (zz χ w b ω (-(t : ℂ) * Complex.I))).im = 0 ∧
    (p b (zz χ w b ω (-(t : ℂ) * Complex.I))).im = -(d w b / 2) * (p w (zz χ w b ω (-(t : ℂ) * Complex.I))).re := by
  have htp := t_pos r
  have hf : (-(t : ℂ) * Complex.I) ∈ Ac χ := ⟨by simp, by simp; exact htp.le⟩
  have h1 : (t : ℂ) * Complex.I = (starRingEnd ℂ) (-(t : ℂ) * Complex.I) := by simp
  have h2 := side0 r hω hm E D ht w
  have h3 := side0 r hω hm E D ht b
  rw [D.col w w rfl, h1, P_conj r hω hm E hf] at h2
  rw [h1, P_conj r hω hm E hf, P_conj r hω hm E hf] at h3
  generalize p w (zz χ w b ω (-(t : ℂ) * Complex.I)) = Q at h2 h3 ⊢
  generalize p b (zz χ w b ω (-(t : ℂ) * Complex.I)) = P at h3 ⊢
  have h4 := congrArg Complex.im h2
  have h5 := congrArg Complex.im h3
  simp at h4 h5
  constructor <;> linarith

theorem D_side (t : ℝ) : (CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I))).re = 0 := by
  have h1 := HREALM.prodF_sj cs w (zz χ w b ω (-(t : ℂ) * Complex.I))
  have h2 : -(-(t : ℂ) * Complex.I) = (starRingEnd ℂ) (-(t : ℂ) * Complex.I) := by simp
  rw [zz_sw r hω, h2, ← zz_conj r hω, D_conj] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.conj_re, Complex.neg_re] at h3
  linarith

/-- the sign on the side `f = -it` does not depend on `t` -/
theorem side2 (ho : Odd m) : ∃ ρ : ℝ, ∀ t : ℝ, 0 < t → (CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I))).im ≠ 0 ∧
    (HH χ w b m ω p (-(t : ℂ) * Complex.I)).re = ρ * (p w (zz χ w b ω (-(t : ℂ) * Complex.I))).re ^ 2 / (CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I))).im ^ m := by
  obtain ⟨n, hn⟩ := ho
  refine ⟨-((-1) ^ n * (d w b / 2)), fun t ht => ?_⟩
  have htp := t_pos r
  obtain ⟨h1, h2⟩ := side1 r hω hm E D ht
  have h3 := D_side r hω hm E D t
  have h4 : CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I)) ≠ 0 := D_ne0 r hω (by simp) (by simp; exact htp) (by simp [ht.ne'])
  unfold HH hh
  set P := p b (zz χ w b ω (-(t : ℂ) * Complex.I))
  set Q := p w (zz χ w b ω (-(t : ℂ) * Complex.I))
  set Δ := CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I))
  have h5 : Δ = (Δ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h3]
  have h6 : Δ.im ≠ 0 := fun h => h4 (by rw [h5, h]; simp)
  have h7 : Q = (Q.re : ℂ) := by apply Complex.ext <;> simp [h1]
  refine ⟨h6, ?_⟩
  have h8 : Δ ^ m = ((Δ.im ^ m * (-1) ^ n : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [h5, mul_pow, hn, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
    rw [hn]; push_cast; ring
  have h9 : P * Q / Δ ^ m = ((Q.re / (Δ.im ^ m * (-1) ^ n) : ℝ) : ℂ) * (-(Complex.I * P)) := by
    rw [h8]
    conv_lhs => rw [h7]
    have h10 : (((Δ.im ^ m * (-1) ^ n : ℝ)) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero _ h6) (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)))
    push_cast at h10 ⊢
    rw [div_eq_iff (mul_ne_zero h10 Complex.I_ne_zero)]
    have h11 : ∀ a c : ℂ, c ≠ 0 → a / c * -(Complex.I * P) * (c * Complex.I) = P * a := fun a c hc => by
      field_simp
      rw [show -(a * Complex.I ^ 2 * P) = -(Complex.I ^ 2) * (a * P) by ring, Complex.I_sq]; ring
    exact (h11 _ _ h10).symm
  rw [h9, Complex.re_ofReal_mul]
  have h12 : (-(Complex.I * P)).re = P.im := by simp
  have h13 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h14 : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h12, h2]
  field_simp
  linear_combination (Q.re ^ 2 * d w b) * h13

end HH

section Inf

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ}

/-- the exponent of the scaling at infinity -/
noncomputable def se (χ : Bicolouring cs) (f : ℂ) : ℂ := -Complex.I * (f - ((th χ.order / 2 : ℝ) : ℂ))

/-- the scaled point `e^{-i(f - θ/2)} z(f)` -/
noncomputable def cf (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (f : ℂ) : B → ℂ := Complex.exp (se χ f) • zz χ w b ω f

/-- the limit point `c`: `(α_b, c) = i e^{-iθ/2}/(2 sin θ)`, `(α_w, c) = -i e^{iθ/2}/(2 sin θ)` -/
noncomputable def c0 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) : B → ℂ :=
  vec w b ω (Complex.I * Complex.exp (-(((th χ.order / 2 : ℝ) : ℂ) * Complex.I)) / ((2 * Real.sin (th χ.order) : ℝ) : ℂ))
    (-Complex.I * Complex.exp (((th χ.order / 2 : ℝ) : ℂ) * Complex.I) / ((2 * Real.sin (th χ.order) : ℝ) : ℂ))

theorem se_im (f : ℂ) : (se χ f).im = -(f.re - ϑ / 2) := by unfold se; simp

/-- the filter `Im f → -∞` -/
def dn : Filter ℂ := comap Complex.im atBot

theorem cf_eq (r : R2 χ w b) (f : ℂ) : cf χ w b ω f = c0 χ w b ω + Complex.exp (-(2 * Complex.I * f)) • vec w b ω (-Complex.I * Complex.exp (((3 * ϑ / 2 : ℝ) : ℂ) * Complex.I) / ((2 * Real.sin ϑ : ℝ) : ℂ)) (Complex.I * Complex.exp (((ϑ / 2 : ℝ) : ℂ) * Complex.I) / ((2 * Real.sin ϑ : ℝ) : ℂ)) := by
  have hs : ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (s_pos r).ne'
  unfold cf zz c0
  rw [vec_smul, vec_smul]
  unfold vec
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  have e1 : ∀ a c : ℂ, Complex.exp a * Complex.exp c = Complex.exp (a + c) := fun a c => (Complex.exp_add a c).symm
  congr 2
  · rw [Complex.sin, mul_div_assoc', Complex.ofReal_mul]
    rw [show ∀ x : ℂ, Complex.exp (se χ f) * ((x) * Complex.I / 2) = Complex.exp (se χ f) * x * Complex.I / 2 from fun x => by ring, mul_sub, e1, e1]
    rw [show ∀ x y : ℂ, Complex.exp (-(2 * Complex.I * f)) * (-Complex.I * x / y) = -Complex.I * (Complex.exp (-(2 * Complex.I * f)) * x) / y from fun x y => by ring, e1]
    rw [show se χ f + -((ϑ : ℂ) - f) * Complex.I = -(((ϑ / 2 : ℝ) : ℂ) * Complex.I) by unfold se; push_cast; ring,
      show se χ f + ((ϑ : ℂ) - f) * Complex.I = -(2 * Complex.I * f) + ((3 * ϑ / 2 : ℝ) : ℂ) * Complex.I by unfold se; push_cast; ring]
    push_cast; field_simp; ring
  · rw [Complex.sin, mul_div_assoc', Complex.ofReal_mul]
    rw [show ∀ x : ℂ, Complex.exp (se χ f) * ((x) * Complex.I / 2) = Complex.exp (se χ f) * x * Complex.I / 2 from fun x => by ring, mul_sub, e1, e1]
    rw [show ∀ x y : ℂ, Complex.exp (-(2 * Complex.I * f)) * (Complex.I * x / y) = Complex.I * (Complex.exp (-(2 * Complex.I * f)) * x) / y from fun x y => by ring, e1]
    rw [show se χ f + -f * Complex.I = -(2 * Complex.I * f) + ((ϑ / 2 : ℝ) : ℂ) * Complex.I by unfold se; push_cast; ring,
      show se χ f + f * Complex.I = ((ϑ / 2 : ℝ) : ℂ) * Complex.I by unfold se; push_cast; ring]
    push_cast; field_simp; ring

theorem exp_dn : Tendsto (fun f : ℂ => Complex.exp (-(2 * Complex.I * f))) dn (𝓝 0) := by
  rw [Complex.tendsto_exp_nhds_zero_iff]
  have h1 : (fun f : ℂ => (-(2 * Complex.I * f)).re) = fun f => 2 * f.im := by funext f; simp
  rw [h1]
  exact (tendsto_comap (f := Complex.im) (x := atBot)).const_mul_atBot (by norm_num)

theorem cf_tends (r : R2 χ w b) : Tendsto (cf χ w b ω) dn (𝓝 (c0 χ w b ω)) := by
  have h1 := (exp_dn.smul_const (vec w b ω (-Complex.I * Complex.exp (((3 * ϑ / 2 : ℝ) : ℂ) * Complex.I) / ((2 * Real.sin ϑ : ℝ) : ℂ)) (Complex.I * Complex.exp (((ϑ / 2 : ℝ) : ℂ) * Complex.I) / ((2 * Real.sin ϑ : ℝ) : ℂ)))).const_add (c0 χ w b ω)
  rw [zero_smul, add_zero] at h1
  exact h1.congr fun f => (cf_eq r f).symm

variable (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω)

include r hω

theorem c0_tube : c0 χ w b ω ∈ tube M := by
  have hs := s_pos r
  have ht := t_le r
  have ht0 := t_pos r
  have hp := Real.pi_pos
  have h1 : 0 < Real.sin (ϑ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine (mem_tube r).2 ⟨?_, ?_⟩
  · unfold c0; rw [X_vec r hω, Complex.div_ofReal_re]
    refine div_pos ?_ (by linarith)
    rw [show -(((ϑ / 2 : ℝ) : ℂ) * Complex.I) = ((-(ϑ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]; exact h1
  · unfold c0; rw [Y_vec r hω, Complex.div_ofReal_re]
    refine div_pos ?_ (by linarith)
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, neg_neg]; exact h1

theorem c0_sg : sg w b (c0 χ w b ω) = CJ B (c0 χ w b ω) := by
  have h1 : ∀ z : B → ℂ, Xc M b (CJ B z) = (starRingEnd ℂ) (Xc M b z) := fun z => pr_conj _ _
  have h2 : ∀ z : B → ℂ, Xc M w (CJ B z) = (starRingEnd ℂ) (Xc M w z) := fun z => pr_conj _ _
  have h3 : (starRingEnd ℂ) (Complex.exp (((ϑ / 2 : ℝ) : ℂ) * Complex.I)) = Complex.exp (-(((ϑ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  refine ext_XY r ?_ ?_
  · rw [X_sg r, h1]; unfold c0
    rw [X_vec r hω, Y_vec r hω, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, ← h3, Complex.conj_conj]
  · rw [Y_sg r, h2]; unfold c0
    rw [X_vec r hω, Y_vec r hω, map_div₀, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg, h3]

variable (hm : 1 ≤ m) (E : EBm cs χ m ω p q)

include hm E

/-- `p_b` and `p_w` have no common zero on the tube -/
theorem nz2 {z : B → ℂ} (hz : z ∈ tube M) (h0 : p b z = 0) : p w z ≠ 0 := fun h1 => by
  have h2 := HREALM.Jm_ne cs hm r.irr hω E hz
  have h3 : ∀ j, fderiv ℂ (p j) z z = 0 := fun j => by
    rw [((E.bv j).1 z hz).2.self_of_nhds.2]
    rcases r.all j with rfl | rfl
    · rw [h1, mul_zero]
    · rw [h0, mul_zero]
  have h4 : z = 0 := by
    obtain ⟨e, he⟩ := BOUNDM.frame_tube cs χ m r.irr E.bv (fun F hF => ⟨fun i => F (cv (ω i)), BOUNDM.expand cs χ m hm r.irr hω E.bv (E.edge cs hω) hF⟩) hz
    apply e.injective
    rw [map_zero]
    show (e : (B → ℂ) →L[ℂ] (B → ℂ)) z = 0
    rw [he]; funext j
    rw [fd_coord (G := fun y i => p i y) (fun i => ((E.bv i).1 z hz).1.differentiableAt) z j]; exact h3 j
  have h5 := ((mem_tube r).1 hz).1
  rw [h4, map_zero] at h5
  exact lt_irrefl _ h5

/-- `hh` is homogeneous of degree 2 -/
theorem hh_smul {z : B → ℂ} {s : ℂ} (hz : z ∈ tube M) (hz' : Complex.exp s • z ∈ tube M) (hs : |s.im| < Real.pi) :
    hh cs w b m p (Complex.exp s • z) = Complex.exp (2 * s) * hh cs w b m p z := by
  unfold hh
  rw [hom_tube (E.bv b).1 hz hz' hs, hom_tube (E.bv w).1 hz hz' hs, D_smul, card_PR r]
  have h1 : Complex.exp (km χ m * s) * Complex.exp (km χ m * s) = Complex.exp (2 * s) * (Complex.exp s ^ χ.order) ^ m := by
    rw [← Complex.exp_add, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; unfold km; push_cast; ring
  have h2 : (Complex.exp s ^ χ.order) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [mul_pow, show ∀ a c e : ℂ, e * a * (e * c) = (e * e) * (a * c) from fun a c e => by ring, h1, mul_div_assoc', mul_right_comm, mul_comm _ ((Complex.exp s ^ χ.order) ^ m), mul_div_mul_left _ _ h2]

theorem hh_an {z : B → ℂ} (hz : z ∈ tube M) : ContinuousAt (hh cs w b m p) z := by
  unfold hh
  have h1 : CLSOL.prodF cs z ≠ 0 := CLSOL.prodF_ne cs (((CLBOUND.good_tube cs χ r.irr).2.2.1) z hz)
  exact (((E.bv b).1 z hz).1.continuousAt.mul ((E.bv w).1 z hz).1.continuousAt).div ((D_cont.pow m).continuousAt) (pow_ne_zero _ h1)

theorem HH_cf {f : ℂ} (hf : f ∈ As χ) (hz : cf χ w b ω f ∈ tube M) : HH χ w b m ω p f = Complex.exp (-(2 * se χ f)) * hh cs w b m p (cf χ w b ω f) := by
  have ht := t_le r
  have hp := Real.pi_pos
  unfold cf at hz ⊢
  rw [hh_smul r hω hm E (zz_tube r hω hf.1 hf.2) hz (by rw [se_im, abs_lt]; constructor <;> linarith [hf.1, hf.2]), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]; rfl

/-- on the middle line `H` is real and not negative -/
theorem HH_mid (t : ℝ) : ∃ y : ℝ, 0 ≤ y ∧ HH χ w b m ω p (((ϑ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = y ∧ (t = 0 → 0 < y) := by
  have ht0 := t_pos r
  have hs := s_pos r
  have hle := t_le r
  have hpi := Real.pi_pos
  set g : ℝ → ℂ := fun t => ((ϑ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hg
  have hgs : ∀ t, g t ∈ As χ := fun t => ⟨by simp [hg]; exact ht0, by simp [hg]; exact ht0⟩
  have h1 : ∀ t, (ϑ : ℂ) - g t = (starRingEnd ℂ) (g t) := fun t => by
    simp only [hg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have h2 : ∀ t, (CLSOL.prodF cs (zz χ w b ω (g t))).im = 0 := fun t => by
    have h3 := D_sg r (zz χ w b ω (g t))
    rw [zz_sg r hω, h1, ← zz_conj r hω, D_conj] at h3
    exact Complex.conj_eq_iff_im.1 h3
  have h3 : ∀ t, CLSOL.prodF cs (zz χ w b ω (g t)) ≠ 0 := fun t => CLSOL.prodF_ne cs (((CLBOUND.good_tube cs χ r.irr).2.2.1) _ (zz_tube r hω (hgs t).1 (hgs t).2))
  have h4 : ∀ t, (CLSOL.prodF cs (zz χ w b ω (g t))).re ≠ 0 := fun t h => h3 t (Complex.ext h (h2 t))
  have h5 : 0 < (CLSOL.prodF cs (zz χ w b ω (g 0))).re := by
    have h6 : ∀ u ∈ PR cs, ∃ y : ℝ, 0 < y ∧ pr M u (zz χ w b ω (g 0)) = y := fun u hu => by
      have h7 := re_pos cs hu (zz_tube r hω (hgs 0).1 (hgs 0).2)
      refine ⟨_, h7, ?_⟩
      have h8 : (starRingEnd ℂ) (g 0) = g 0 := Complex.conj_eq_iff_im.2 (by simp [hg])
      have h9 : (starRingEnd ℂ) (pr M u (zz χ w b ω (g 0))) = pr M u (zz χ w b ω (g 0)) := by rw [← pr_conj, zz_conj r hω, h8]
      exact (Complex.conj_eq_iff_re.1 h9).symm
    choose! y hy hy' using h6
    rw [D_eq, Finset.prod_congr rfl hy', ← Complex.ofReal_prod, Complex.ofReal_re]
    exact Finset.prod_pos hy
  have h6 : 0 < (CLSOL.prodF cs (zz χ w b ω (g t))).re := by
    have hc : Continuous fun t : ℝ => (CLSOL.prodF cs (zz χ w b ω (g t))).re :=
      Complex.continuous_re.comp (D_cont.comp (zz_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
    exact sign_const isPreconnected_univ hc.continuousOn (fun t _ => h4 t) (Set.mem_univ 0) (Set.mem_univ t) h5
  have h7 : p w (zz χ w b ω (g t)) = (starRingEnd ℂ) (p b (zz χ w b ω (g t))) := by
    rw [← P_conj r hω hm E (As_Ac (hgs t)), ← h1, P_sw' r hω hm E (As_Ac (hgs t))]
  have h8 : CLSOL.prodF cs (zz χ w b ω (g t)) = ((CLSOL.prodF cs (zz χ w b ω (g t))).re : ℂ) := Complex.ext rfl (by rw [h2]; rfl)
  refine ⟨Complex.normSq (p b (zz χ w b ω (g t))) / (CLSOL.prodF cs (zz χ w b ω (g t))).re ^ m, div_nonneg (Complex.normSq_nonneg _) (pow_pos h6 m).le, ?_, fun _ => ?_⟩
  · show hh cs w b m p (zz χ w b ω (g t)) = _
    unfold hh
    rw [h7, Complex.mul_conj, h8, Complex.ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_div]
  · refine div_pos (Complex.normSq_pos.2 fun h0 => ?_) (pow_pos h6 m)
    refine nz2 r hω hm E (zz_tube r hω (hgs t).1 (hgs t).2) h0 ?_
    rw [h7, h0, map_zero]

/-- the value `h(c)` is real and positive -/
theorem hc_pos : ∃ h0 : ℝ, 0 < h0 ∧ hh cs w b m p (c0 χ w b ω) = h0 := by
  have hct := c0_tube r hω
  have h1 : hh cs w b m p (c0 χ w b ω) ≠ 0 := by
    have hw : p w (c0 χ w b ω) = (starRingEnd ℂ) (p b (c0 χ w b ω)) := by
      have h2 := p_sg' r hm hω (hp_of r hω hm E) (subset_closure hct)
      have h3 := HREALM.EBm.conj cs hm r.irr hω E b _ (CJ_tube hct)
      rw [CJ_CJ, ← c0_sg r hω, h2] at h3
      exact h3.symm
    have hb : p b (c0 χ w b ω) ≠ 0 := fun h0 => nz2 r hω hm E hct h0 (by rw [hw, h0, map_zero])
    unfold hh
    refine div_ne_zero (mul_ne_zero hb ?_) (pow_ne_zero _ (CLSOL.prodF_ne cs (((CLBOUND.good_tube cs χ r.irr).2.2.1) _ hct)))
    rw [hw]; exact fun h => hb ((map_eq_zero _).1 h)
  have h2 : Tendsto (fun t : ℝ => ((ϑ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) atBot dn := by
    unfold dn; rw [tendsto_comap_iff]
    exact tendsto_id.congr fun t => by simp
  have h3 : Tendsto (fun t : ℝ => hh cs w b m p (cf χ w b ω (((ϑ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) atBot (𝓝 (hh cs w b m p (c0 χ w b ω))) :=
    (hh_an r hω hm E hct).tendsto.comp ((cf_tends r).comp h2)
  have h4 : ∀ᶠ t : ℝ in atBot, ∃ y : ℝ, 0 ≤ y ∧ hh cs w b m p (cf χ w b ω (((ϑ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = y := by
    filter_upwards [((cf_tends r).comp h2).eventually ((CLBOUND.good_tube cs χ r.irr).1.mem_nhds hct)] with t ht
    obtain ⟨y, hy, h5, -⟩ := HH_mid r hω hm E t
    rw [HH_cf r hω hm E ⟨by simp; exact t_pos r, by simp; exact t_pos r⟩ ht] at h5
    refine ⟨Real.exp (2 * t) * y, mul_nonneg (Real.exp_pos _).le hy, ?_⟩
    have h6 : -(2 * se χ (((ϑ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = -((2 * t : ℝ) : ℂ) := by
      unfold se; push_cast; linear_combination (2 * (t : ℂ)) * Complex.I_mul_I
    rw [h6] at h5
    rw [Complex.ofReal_mul, ← h5, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have h5 : 0 ≤ (hh cs w b m p (c0 χ w b ω)).re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h3) (h4.mono fun t ⟨y, hy, h⟩ => by show (0 : ℝ) ≤ (hh cs w b m p _).re; rw [h]; exact hy)
  have h6 : (hh cs w b m p (c0 χ w b ω)).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h3) (tendsto_const_nhds.congr' (h4.mono fun t ⟨y, hy, h⟩ => by show (0 : ℝ) = (hh cs w b m p _).im; rw [h]; rfl))
  have h7 : hh cs w b m p (c0 χ w b ω) = ((hh cs w b m p (c0 χ w b ω)).re : ℂ) := Complex.ext rfl (by rw [h6]; rfl)
  exact ⟨_, lt_of_le_of_ne h5 fun h => h1 (by rw [h7, ← h]; rfl), h7⟩

/-- **INFINITY**: `Re H(f) ≥ c₁ e^{-2 Im f}` for `Im f ≤ -r₁` in the open strip -/
theorem inf_pos : ∃ r₁ c₁ : ℝ, 0 < r₁ ∧ 0 < c₁ ∧ ∀ f ∈ As χ, f.im ≤ -r₁ → c₁ * Real.exp (-(2 * f.im)) ≤ (HH χ w b m ω p f).re := by
  obtain ⟨h0, h1, h2⟩ := hc_pos r hω hm E
  have hct := c0_tube r hω
  have h3 := (cf_tends (ω := ω) r).eventually ((CLBOUND.good_tube cs χ r.irr).1.mem_nhds hct)
  have h4 := ((hh_an r hω hm E hct).tendsto.comp (cf_tends r)).eventually (Metric.ball_mem_nhds _ (show 0 < h0 / 4 by linarith))
  obtain ⟨S, hS, hS'⟩ := (h3.and h4).exists_mem
  obtain ⟨T, hT, hTS⟩ := mem_comap.1 hS
  obtain ⟨N, hN⟩ := mem_atBot_sets.1 hT
  refine ⟨max 1 (-N), h0 / 4, lt_max_of_lt_left one_pos, by linarith, fun f hf hfi => ?_⟩
  obtain ⟨h5, h6⟩ := hS' f (hTS (hN _ (by have := le_max_right 1 (-N); linarith)))
  rw [HH_cf r hω hm E hf h5]
  set v := hh cs w b m p (cf χ w b ω f)
  have h7 : ‖v - h0‖ < h0 / 4 := by rw [h2] at h6; exact mem_ball_iff_norm.1 h6
  have h8 : Complex.exp (-(2 * se χ f)) = ((Real.exp (-(2 * f.im)) : ℝ) : ℂ) * Complex.exp (((2 * f.re - ϑ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    apply Complex.ext
    · simp [se]
    · simp [se]; ring
  rw [h8, mul_assoc, Complex.re_ofReal_mul, mul_comm (h0 / 4)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  set e := Complex.exp (((2 * f.re - ϑ : ℝ) : ℂ) * Complex.I)
  have h9 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h10 : 1 / 2 ≤ e.re := by
    have ht := t_le r
    have hpi := Real.pi_pos
    show 1 / 2 ≤ (Complex.exp (((2 * f.re - ϑ : ℝ) : ℂ) * Complex.I)).re
    rw [Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three, ← Real.cos_abs (2 * f.re - ϑ)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]; constructor <;> linarith [hf.1, hf.2]
  have h11 : e * v = e * (v - h0) + (h0 : ℂ) * e := by ring
  have h12 : -(h0 / 4) ≤ (e * (v - h0)).re := by
    have h13 := (abs_le.1 (Complex.abs_re_le_norm (e * (v - h0)))).1
    rw [norm_mul, h9, one_mul] at h13; linarith
  rw [h11, Complex.add_re, Complex.re_ofReal_mul]
  nlinarith

end Inf

section Max

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {U H : B → (B → ℂ) → ℂ}

variable (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω)

include r

theorem Kc_w : Kc χ false = {w} := by
  ext k
  rw [mem_Kc, Finset.mem_singleton]
  constructor
  · intro h; exact (r.all k).resolve_right fun h' => by rw [h', r.hb] at h; exact Bool.noConfusion h
  · rintro rfl; exact r.hw

theorem D_split (z : B → ℂ) : CLSOL.prodF cs z = Xc M w z * Rp cs χ false z := by
  rw [prodF_split cs χ false, Kc_w r, Finset.prod_singleton]; rfl

theorem Rp_cont : Continuous (Rp cs χ false) := by
  classical
  unfold Rp; fun_prop

include hω

variable (hm : 1 ≤ m) (E : EBm cs χ m ω p q) (N : NFm cs χ m false p d U H)

include hm E N

/-- the white function near the corner -/
theorem pw_corner {f : ℂ} (hf : f ∈ Ac χ) (h1 : f.re < ϑ) : p w (zz χ w b ω f) = (Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ)) ^ (m + 1) * U w (zz χ w b ω f) := by
  have hw : w ∈ Kc χ false := (mem_Kc cs χ false).2 r.hw
  have h2 : zz χ w b ω f ∈ closure (tube M ∩ Star cs χ false) := by
    rw [Set.inter_eq_left.2 (tube_Star cs χ false)]; exact zz_cl r hω hf.1 hf.2
  have h3 : ∀ᶠ z in 𝓝[tube M] (zz χ w b ω f), p w z = Xc M w z ^ (m + 1) * U w z := by
    filter_upwards [self_mem_nhdsWithin] with z hz using N.pk w hw z hz
  have h4 : (𝓝[tube M] (zz χ w b ω f)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (zz_cl r hω hf.1 hf.2)
  have h5 : Tendsto (p w) (𝓝[tube M] (zz χ w b ω f)) (𝓝 (p w (zz χ w b ω f))) := ((E.bv w).2 _ (zz_cl r hω hf.1 hf.2)).mono_left (nhdsWithin_mono _ subset_closure)
  have h6 : Tendsto (fun z => Xc M w z ^ (m + 1) * U w z) (𝓝[tube M] (zz χ w b ω f)) (𝓝 (Xc M w (zz χ w b ω f) ^ (m + 1) * U w (zz χ w b ω f))) :=
    ((((Xc M w).continuous.tendsto _).pow _).mul (N.ua w hw _ (zz_Star r hω hf.1 h1)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [tendsto_nhds_unique (h5.congr' h3) h6, Y_zz r hω]

/-- `H` near the corner 0 -/
theorem HH_corner {f : ℂ} (hf : f ∈ Ac χ) (h1 : f.re < ϑ) : HH χ w b m ω p f = p b (zz χ w b ω f) * (Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ)) * U w (zz χ w b ω f) / Rp cs χ false (zz χ w b ω f) ^ m := by
  unfold HH hh
  rw [pw_corner r hω hm E N hf h1, D_split r, Y_zz r hω]
  set x := Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ)
  have h2 := Rp_ne cs χ false (zz_Star r hω hf.1 h1)
  by_cases hx : x = 0
  · rw [hx, zero_mul, zero_pow (by omega : m ≠ 0), div_zero, mul_zero, zero_mul, zero_div]
  · rw [mul_pow, pow_succ]; field_simp

theorem HH_cont0 {f : ℂ} (hf : f ∈ Ac χ) (h1 : f.re < ϑ) : ContinuousWithinAt (HH χ w b m ω p) (Ac χ) f := by
  have hw : w ∈ Kc χ false := (mem_Kc cs χ false).2 r.hw
  have h2 : ContinuousWithinAt (fun f => p b (zz χ w b ω f) * (Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ)) * U w (zz χ w b ω f) / Rp cs χ false (zz χ w b ω f) ^ m) (Ac χ) f := by
    refine ((((P_cont E r hω b) f hf).mul (Complex.continuous_sin.div_const _).continuousWithinAt).mul ?_).div (((Rp_cont r).comp zz_cont).pow m).continuousWithinAt (pow_ne_zero _ (Rp_ne cs χ false (zz_Star r hω hf.1 h1)))
    exact ((N.ua w hw _ (zz_Star r hω hf.1 h1)).continuousAt.comp zz_cont.continuousAt).continuousWithinAt
  refine h2.congr_of_eventuallyEq ?_ (HH_corner r hω hm E N hf h1)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds h1)] with f' h3 h4 using HH_corner r hω hm E N h3 h4

theorem HH_cont : ContinuousOn (HH χ w b m ω p) (Ac χ) := fun f hf => by
  rcases lt_or_eq_of_le hf.2 with h1 | h1
  · exact HH_cont0 r hω hm E N hf h1
  · have ht := t_pos r
    have h2 : ((ϑ : ℂ) - f) ∈ Ac χ := ⟨by simp [h1], by simp [h1]; exact ht.le⟩
    have h3 := HH_cont0 r hω hm E N h2 (by simp [h1]; exact ht)
    have h4 : ContinuousWithinAt (fun f => HH χ w b m ω p ((ϑ : ℂ) - f)) (Ac χ) f :=
      ContinuousWithinAt.comp (g := HH χ w b m ω p) (f := fun f => (ϑ : ℂ) - f) (t := Ac χ) h3 (continuous_const.sub continuous_id).continuousWithinAt fun f' h' => ⟨by simp; exact h'.2, by simp; exact h'.1⟩
    exact h4.congr (fun f' h' => (HH_sw r hω hm E h').symm) (HH_sw r hω hm E hf).symm

theorem HH_zero : HH χ w b m ω p 0 = 0 := by
  rw [HH_corner r hω hm E N ⟨le_rfl, (t_pos r).le⟩ (t_pos r), Complex.sin_zero]; simp

omit N in
theorem HH_an {f : ℂ} (hf : f ∈ As χ) : AnalyticAt ℂ (HH χ w b m ω p) f := by
  have hz := zz_tube r hω hf.1 hf.2
  have h1 : CLSOL.prodF cs (zz χ w b ω f) ≠ 0 := CLSOL.prodF_ne cs (((CLBOUND.good_tube cs χ r.irr).2.2.1) _ hz)
  have h2 : ∀ z, AnalyticAt ℂ (CLSOL.prodF cs) z := fun z => by
    rw [show CLSOL.prodF cs = fun z => ∏ u ∈ PR cs, pr M u z from funext D_eq]
    exact Finset.analyticAt_fun_prod _ fun u _ => (pr M u).analyticAt z
  exact ((((E.bv b).1 _ hz).1.comp (zz_an f)).mul (((E.bv w).1 _ hz).1.comp (zz_an f))).div (((h2 _).comp (zz_an f)).pow m) (pow_ne_zero _ h1)

variable (D : TDo cs χ m p d)

include D

/-- **THE SIDE**: `Re H ≥ 0` on `Re f = 0` -/
theorem side_nonneg (f : ℂ) (hf : f.re = 0) : 0 ≤ (HH χ w b m ω p f).re := by
  have htp := t_pos r
  obtain ⟨ρ, hρ⟩ := side2 r hω hm E D N.od
  obtain ⟨r₁, c₁, hr₁, hc₁, hi⟩ := inf_pos r hω hm E
  have h1 : 0 < (HH χ w b m ω p (-((r₁ + 1 : ℝ) : ℂ) * Complex.I)).re := by
    have hg : -((r₁ + 1 : ℝ) : ℂ) * Complex.I ∈ Ac χ := ⟨by simp, by simp; exact htp.le⟩
    have e1 : Tendsto (fun e : ℝ => -((r₁ + 1 : ℝ) : ℂ) * Complex.I + e) (𝓝[>] 0) (𝓝 (-((r₁ + 1 : ℝ) : ℂ) * Complex.I)) := by
      have : Tendsto (fun e : ℝ => -((r₁ + 1 : ℝ) : ℂ) * Complex.I + e) (𝓝 0) (𝓝 (-((r₁ + 1 : ℝ) : ℂ) * Complex.I + (0 : ℝ))) := (continuous_const.add Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have e2 : ∀ᶠ e : ℝ in 𝓝[>] 0, -((r₁ + 1 : ℝ) : ℂ) * Complex.I + e ∈ As χ := by
      filter_upwards [Ioo_mem_nhdsGT htp] with e he
      exact ⟨by simp; exact he.1, by simp; exact he.2⟩
    have e3 := (Complex.continuous_re.tendsto _).comp (((HH_cont r hω hm E N) _ hg).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨e1, e2.mono fun e he => As_Ac he⟩))
    refine lt_of_lt_of_le hc₁ (ge_of_tendsto e3 ?_)
    filter_upwards [e2] with e he
    have h2 := hi _ he (by simp)
    refine le_trans ?_ h2
    have h3 : 1 ≤ Real.exp (-(2 * (-((r₁ + 1 : ℝ) : ℂ) * Complex.I + e).im)) := Real.one_le_exp (by simp; linarith)
    nlinarith
  obtain ⟨h2, h3⟩ := hρ (r₁ + 1) (by linarith)
  have hc : Continuous fun t : ℝ => (CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I))).im :=
    Complex.continuous_im.comp (D_cont.comp (zz_cont.comp (Complex.continuous_ofReal.neg.mul continuous_const)))
  have h4 : ∀ t : ℝ, 0 < t → 0 ≤ (HH χ w b m ω p (-(t : ℂ) * Complex.I)).re := fun t ht => by
    obtain ⟨h5, h6⟩ := hρ t ht
    rw [h6]
    have h7 : 0 < ρ / (CLSOL.prodF cs (zz χ w b ω (-((r₁ + 1 : ℝ) : ℂ) * Complex.I))).im ^ m := by
      rw [h3, mul_div_right_comm] at h1
      exact pos_of_mul_pos_left h1 (sq_nonneg _)
    have h8 : 0 < ρ / (CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I))).im ^ m := by
      refine sign_const (S := Set.Ioi (0 : ℝ)) (g := fun t => ρ / (CLSOL.prodF cs (zz χ w b ω (-(t : ℂ) * Complex.I))).im ^ m) isPreconnected_Ioi ?_ ?_ (show r₁ + 1 ∈ Set.Ioi (0 : ℝ) from by show 0 < r₁ + 1; linarith) ht h7
      · exact continuousOn_const.div (hc.pow m).continuousOn fun t ht => pow_ne_zero _ (hρ t ht).1
      · intro t ht
        refine div_ne_zero (fun h0 => ?_) (pow_ne_zero _ (hρ t ht).1)
        rw [h0, zero_div] at h7; exact lt_irrefl _ h7
    rw [mul_div_right_comm]
    exact mul_nonneg h8.le (sq_nonneg _)
  have h5 : f = (f.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hf]
  rcases lt_trichotomy f.im 0 with h | h | h
  · have h6 := h4 (-f.im) (by linarith)
    rwa [Complex.ofReal_neg, neg_neg, ← h5] at h6
  · rw [h5, h]; simp [HH_zero r hω hm E N]
  · have h6 := h4 f.im h
    have hg : -(f.im : ℂ) * Complex.I ∈ Ac χ := ⟨by simp, by simp; exact htp.le⟩
    have h7 := HH_conj r hω hm E hg
    have h8 : (starRingEnd ℂ) (-(f.im : ℂ) * Complex.I) = f := by conv_rhs => rw [h5]
                                                                  simp
    rw [h8] at h7
    rw [h7, Complex.conj_re]; exact h6

theorem side_all (f : ℂ) (hf : f.re = 0 ∨ f.re = ϑ) : 0 ≤ (HH χ w b m ω p f).re := by
  rcases hf with h | h
  · exact side_nonneg r hω hm E N D f h
  · have hg : f ∈ Ac χ := ⟨by rw [h]; exact (t_pos r).le, h.le⟩
    rw [← HH_sw r hω hm E hg]
    exact side_nonneg r hω hm E N D _ (by simp [h])

/-- **`Re H ≥ 0`** on the open strip, by the maximum principle -/
theorem HH_nonneg {f : ℂ} (hf : f ∈ As χ) : 0 ≤ (HH χ w b m ω p f).re := by
  obtain ⟨r₁, c₁, hr₁, hc₁, hi⟩ := inf_pos r hω hm E
  have hi' : ∀ f ∈ As χ, r₁ ≤ |f.im| → 0 ≤ (HH χ w b m ω p f).re := fun f hf h => by
    rcases le_abs'.1 h with h | h
    · exact (mul_pos hc₁ (Real.exp_pos _)).le.trans (hi f hf h)
    · have h1 : (starRingEnd ℂ) f ∈ As χ := ⟨by rw [Complex.conj_re]; exact hf.1, by rw [Complex.conj_re]; exact hf.2⟩
      have h2 := hi _ h1 (by rw [Complex.conj_im]; linarith)
      rw [HH_conj r hω hm E (As_Ac hf), Complex.conj_re] at h2
      exact (mul_pos hc₁ (Real.exp_pos _)).le.trans h2
  by_cases hfi : r₁ ≤ |f.im|
  · exact hi' f hf hfi
  push Not at hfi
  set R : Set ℂ := {f | 0 < f.re ∧ f.re < ϑ} ∩ {f | |f.im| < r₁} with hR
  have hRo : IsOpen R := As_open.inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hRcl : closure R ⊆ Ac χ ∩ {f | |f.im| ≤ r₁} := closure_minimal (fun f h => ⟨As_Ac h.1, le_of_lt (show |f.im| < r₁ from h.2)⟩)
    (((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const)).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hRb : Bornology.IsBounded R := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨ϑ + r₁, fun f h => ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im f).trans (add_le_add ?_ (le_of_lt h.2))
    rw [abs_of_pos h.1.1]; exact h.1.2.le
  have hd : DiffContOnCl ℂ (fun f => Complex.exp (-HH χ w b m ω p f)) R :=
    ⟨fun f h => ((HH_an r hω hm E h.1).neg.cexp).differentiableAt.differentiableWithinAt, ((HH_cont r hω hm E N).mono fun f h => (hRcl h).1).neg.cexp⟩
  have hfr : ∀ f ∈ frontier R, ‖Complex.exp (-HH χ w b m ω p f)‖ ≤ 1 := fun g hg => by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff, neg_nonpos]
    have h1 := hRcl (frontier_subset_closure hg)
    have h2 : g ∉ R := by rw [frontier, hRo.interior_eq] at hg; exact hg.2
    by_cases h3 : g.re = 0 ∨ g.re = ϑ
    · exact side_all r hω hm E N D g h3
    · push Not at h3
      have h4 : g ∈ As χ := ⟨lt_of_le_of_ne h1.1.1 (Ne.symm h3.1), lt_of_le_of_ne h1.1.2 h3.2⟩
      refine hi' g h4 ?_
      by_contra h5
      exact h2 ⟨h4, not_le.1 h5⟩
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hRb hd hfr (subset_closure (show f ∈ R from ⟨hf, hfi⟩))
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff, neg_nonpos] at h1
  exact h1

/-- **`Re H > 0`** on the open strip -/
theorem HH_pos {f : ℂ} (hf : f ∈ As χ) : 0 < (HH χ w b m ω p f).re := by
  refine lt_of_le_of_ne (HH_nonneg r hω hm E N D hf) fun h0 => ?_
  have h1 : IsMaxOn (norm ∘ fun f => Complex.exp (-HH χ w b m ω p f)) (As χ) f := fun g hg => by
    show ‖Complex.exp (-HH χ w b m ω p g)‖ ≤ ‖Complex.exp (-HH χ w b m ω p f)‖
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re, ← h0, neg_zero, Real.exp_zero, Real.exp_le_one_iff, neg_nonpos]
    exact HH_nonneg r hω hm E N D hg
  have h2 := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm As_convex.isPreconnected As_open (fun f h => ((HH_an r hω hm E h).neg.cexp).differentiableAt.differentiableWithinAt) hf h1
  obtain ⟨y, -, h3, h4⟩ := HH_mid r hω hm E 0
  have ht := t_pos r
  have h5 := h2 (show ((ϑ / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ∈ As χ from ⟨by simp; exact ht, by simp; exact ht⟩)
  have h6 : ‖Complex.exp (-HH χ w b m ω p (((ϑ / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))‖ = ‖Complex.exp (-HH χ w b m ω p f)‖ := congrArg norm h5
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re, ← h0, h3, Complex.ofReal_re, neg_zero, Real.exp_zero, Real.exp_eq_one_iff, neg_eq_zero] at h6
  exact (h4 rfl).ne' h6

end Max

/-- a continuous function without zeros on a convex open set has a continuous logarithm -/
theorem log_exS {S : Set ℂ} (hS : Convex ℝ S) (ho : IsOpen S) {g : ℂ → ℂ} (hg : ContinuousOn g S) (h0 : ∀ u ∈ S, g u ≠ 0) {a l : ℂ} (ha : a ∈ S) (hl : Complex.exp l = g a) :
    ∃ La : ℂ → ℂ, ContinuousOn La S ∧ (∀ u ∈ S, Complex.exp (La u) = g u) ∧ La a = l := by
  classical
  have : ContractibleSpace S := hS.contractibleSpace ⟨a, ha⟩
  have : LocallyPathConnectedSpace S := ho.locallyPathConnectedSpace
  let f : C(S, {z : ℂ // z ≠ 0}) := ⟨fun u => ⟨g u.1, h0 u.1 u.2⟩, (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨a, ha⟩ l (Subtype.ext hl)
  have hd : ∀ u : S, (fun u : ℂ => if h : u ∈ S then F ⟨u, h⟩ else 0) u.1 = F u := fun u => dite_eq_left u.2
  refine ⟨fun u => if h : u ∈ S then F ⟨u, h⟩ else 0, ?_, fun u hu => ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun u => (hd u).symm)
  · rw [hd ⟨u, hu⟩]; exact congrArg Subtype.val (congrFun hF2 ⟨u, hu⟩)
  · rw [hd ⟨a, ha⟩]; exact hF1

/-- a continuous logarithm of a function with a derivative has the logarithmic derivative -/
theorem log_der {l G : ℂ → ℂ} {G' f : ℂ} (hl : ContinuousAt l f) (he : ∀ᶠ x in 𝓝 f, Complex.exp (l x) = G x) (hG : HasDerivAt G G' f) : HasDerivAt l (G' / G f) f := by
  have h0 : G f ≠ 0 := by rw [← he.self_of_nhds]; exact Complex.exp_ne_zero _
  have h1 : HasDerivAt (fun x => l f + Complex.log (G x / G f)) (G' / G f) f := by
    have h2 := ((hG.div_const (G f)).clog (by rw [div_self h0]; exact Complex.one_mem_slitPlane)).const_add (l f)
    rwa [div_self h0, div_one] at h2
  refine h1.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ x in 𝓝 f, |(l x - l f).im| < Real.pi := by
    have h4 : ContinuousAt (fun x => |(l x - l f).im|) f := (Complex.continuous_im.continuousAt.comp (hl.sub continuousAt_const)).abs
    have h5 : (fun x => |(l x - l f).im|) f < Real.pi := by simp [Real.pi_pos]
    exact h4.eventually (isOpen_Iio.mem_nhds h5)
  filter_upwards [he, h3] with x h4 h5
  rw [abs_lt] at h5
  rw [← h4, ← he.self_of_nhds, ← Complex.exp_sub, Complex.log_exp h5.1 h5.2.le]; ring

section Det

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

theorem det_bw (r : R2 χ w b) (A : Matrix B B ℂ) : A.det = A b b * A w w - A b w * A w b := by
  let e : Fin 2 ≃ B := Equiv.ofBijective (fun i : Fin 2 => if i = 0 then b else w) ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact r.ne h.symm | exact r.ne h, fun x => by
    rcases r.all x with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩⟩
  have e0 : e 0 = b := rfl
  have e1 : e 1 = w := rfl
  rw [← Matrix.det_submatrix_equiv_self e A, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, e0, e1]

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

/-- the derivative of the path -/
noncomputable def zz' {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (f : ℂ) : B → ℂ :=
  vec w b ω (-Complex.cos ((th χ.order : ℂ) - f) / ((Real.sin (th χ.order) : ℝ) : ℂ)) (Complex.cos f / ((Real.sin (th χ.order) : ℝ) : ℂ))

theorem zz_der (f : ℂ) : HasDerivAt (zz χ w b ω) (zz' χ w b ω f) f := by
  unfold zz zz' vec
  have h1 : HasDerivAt (fun f : ℂ => Complex.sin ((ϑ : ℂ) - f)) (-Complex.cos ((ϑ : ℂ) - f)) f := by
    have := (Complex.hasDerivAt_sin ((ϑ : ℂ) - f)).comp f ((hasDerivAt_id f).const_sub (ϑ : ℂ))
    exact this.congr_deriv (by ring)
  exact ((h1.div_const _).smul_const _).add (((Complex.hasDerivAt_sin f).div_const _).smul_const _)

variable (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω) (hm : 1 ≤ m) (E : EBm cs χ m ω p q)

include r hω hm E

/-- the Wronskian of `p_b`, `p_w` on the path is a constant times `D^m` -/
theorem wron : ∃ c : ℂ, ∀ f ∈ As χ, fderiv ℂ (p w) (zz χ w b ω f) (zz' χ w b ω f) * p b (zz χ w b ω f) - p w (zz χ w b ω f) * fderiv ℂ (p b) (zz χ w b ω f) (zz' χ w b ω f) = c * CLSOL.prodF cs (zz χ w b ω f) ^ m := by
  obtain ⟨hO, hc, hmi, hne⟩ := CLBOUND.good_tube cs χ r.irr
  obtain ⟨c, h1⟩ := SOLM.det_const cs χ m hO hc hmi (p := p) fun i z hz => (E.bv i).1 z hz
  have hs : ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (s_pos r).ne'
  have hk := km_ne (χ := χ) (m := m)
  let Ω : Matrix B B ℂ := Matrix.of fun i k => cv (ω k) i
  refine ⟨c * Ω.det / ((Real.sin ϑ : ℝ) : ℂ) / km χ m, fun f hf => ?_⟩
  have hz := zz_tube r hω hf.1 hf.2
  set z := zz χ w b ω f with hzd
  have h2 : (CLSOL.Jm p z * Ω).det = fderiv ℂ (p b) z (cv (ω b)) * fderiv ℂ (p w) z (cv (ω w)) - fderiv ℂ (p b) z (cv (ω w)) * fderiv ℂ (p w) z (cv (ω b)) := by
    have h3 : ∀ j k, (CLSOL.Jm p z * Ω) j k = fderiv ℂ (p j) z (cv (ω k)) := fun j k => by
      have h4 : (cv (ω k) : B → ℂ) = ∑ i, (cv (ω k) : B → ℂ) i • (Pi.single i 1 : B → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [h4, map_sum]
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [det_bw r, h3, h3, h3, h3]
  rw [Matrix.det_mul, h1 z hz] at h2
  have h3 : ∀ j, km χ m * p j z = fderiv ℂ (p j) z z := fun j => (((E.bv j).1 z hz).2.self_of_nhds.2).symm
  have h4 : ∀ j (x y : ℂ), fderiv ℂ (p j) z (vec w b ω x y) = x * fderiv ℂ (p j) z (cv (ω b)) + y * fderiv ℂ (p j) z (cv (ω w)) := fun j x y => by
    unfold vec; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h5 : ∀ j, km χ m * p j z = Complex.sin ((ϑ : ℂ) - f) / ((Real.sin ϑ : ℝ) : ℂ) * fderiv ℂ (p j) z (cv (ω b)) + Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ) * fderiv ℂ (p j) z (cv (ω w)) := fun j => by
    rw [h3 j, ← h4]; rfl
  have h6 : Complex.sin ((ϑ : ℂ) - f) * Complex.cos f + Complex.cos ((ϑ : ℂ) - f) * Complex.sin f = ((Real.sin ϑ : ℝ) : ℂ) := by
    rw [← Complex.sin_add, sub_add_cancel, Complex.ofReal_sin]
  rw [div_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hs hk)]
  unfold zz'
  rw [h4, h4]
  set ab := fderiv ℂ (p b) z (cv (ω b))
  set cb := fderiv ℂ (p b) z (cv (ω w))
  set aw := fderiv ℂ (p w) z (cv (ω b))
  set cw := fderiv ℂ (p w) z (cv (ω w))
  set S := ((Real.sin ϑ : ℝ) : ℂ)
  have h7 : ((-Complex.cos ((ϑ : ℂ) - f) / S * aw + Complex.cos f / S * cw) * p b z - p w z * (-Complex.cos ((ϑ : ℂ) - f) / S * ab + Complex.cos f / S * cb)) * (S * km χ m)
      = (-Complex.cos ((ϑ : ℂ) - f) * aw + Complex.cos f * cw) * (km χ m * p b z) - (km χ m * p w z) * (-Complex.cos ((ϑ : ℂ) - f) * ab + Complex.cos f * cb) := by
    field_simp
  rw [h7, h5 b, h5 w, mul_right_comm c, h2]
  have h8 : S⁻¹ * S = 1 := inv_mul_cancel₀ hs
  have h9 : (Complex.sin ((ϑ : ℂ) - f) * Complex.cos f + Complex.cos ((ϑ : ℂ) - f) * Complex.sin f) * S⁻¹ = 1 := by rw [h6]; exact mul_inv_cancel₀ hs
  simp only [div_eq_mul_inv]
  linear_combination (ab * cw - cb * aw) * h9

end Det

section Lg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

/-- `l` is the continuous logarithm of `p_w/p_b` on the open strip that is 0 at `θ/2`, and `l' = c₁/H`, `c₁ > 0` -/
structure LgD (χ : Bicolouring cs) (w b : B) (m : ℕ) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (l : ℂ → ℂ) (c₁ : ℝ) : Prop where
  nb : ∀ f ∈ As χ, p b (zz χ w b ω f) ≠ 0
  nw : ∀ f ∈ As χ, p w (zz χ w b ω f) ≠ 0
  ex : ∀ f ∈ As χ, Complex.exp (l f) = p w (zz χ w b ω f) / p b (zz χ w b ω f)
  der : ∀ f ∈ As χ, HasDerivAt l ((c₁ : ℂ) / HH χ w b m ω p f) f
  conj : ∀ f ∈ As χ, l ((starRingEnd ℂ) f) = (starRingEnd ℂ) (l f)
  sw : ∀ f ∈ As χ, l ((th χ.order : ℂ) - f) = -l f
  pos : 0 < c₁

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {U H : B → (B → ℂ) → ℂ}

theorem As_conj {f : ℂ} (hf : f ∈ As χ) : (starRingEnd ℂ) f ∈ As χ := ⟨by rw [Complex.conj_re]; exact hf.1, by rw [Complex.conj_re]; exact hf.2⟩

theorem As_sw {f : ℂ} (hf : f ∈ As χ) : (ϑ : ℂ) - f ∈ As χ := ⟨by simp; exact hf.2, by simp; exact hf.1⟩

variable (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω) (hm : 1 ≤ m) (E : EBm cs χ m ω p q) (N : NFm cs χ m false p d U H) (D : TDo cs χ m p d)

include r

theorem half_As : ((ϑ / 2 : ℝ) : ℂ) ∈ As χ := by
  have := t_pos r
  exact ⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_re]; linarith⟩

include hω hm E

theorem Pj_der {f : ℂ} (hf : f ∈ As χ) (j : B) : HasDerivAt (fun f => p j (zz χ w b ω f)) (fderiv ℂ (p j) (zz χ w b ω f) (zz' χ w b ω f)) f :=
  (((E.bv j).1 _ (zz_tube r hω hf.1 hf.2)).1.differentiableAt.hasFDerivAt).comp_hasDerivAt f (zz_der f)

include N D

theorem lg_ex : ∃ l c₁, LgD χ w b m ω p l c₁ := by
  have hH : ∀ f ∈ As χ, HH χ w b m ω p f ≠ 0 := fun f hf h => by
    have h1 := HH_pos r hω hm E N D hf
    rw [h] at h1; exact lt_irrefl _ h1
  have hPP : ∀ f ∈ As χ, p b (zz χ w b ω f) * p w (zz χ w b ω f) ≠ 0 := fun f hf h => hH f hf (by unfold HH hh; rw [h, zero_div])
  have hb : ∀ f ∈ As χ, p b (zz χ w b ω f) ≠ 0 := fun f hf => (mul_ne_zero_iff.1 (hPP f hf)).1
  have hw : ∀ f ∈ As χ, p w (zz χ w b ω f) ≠ 0 := fun f hf => (mul_ne_zero_iff.1 (hPP f hf)).2
  have hc : ∀ j, ContinuousOn (fun f => p j (zz χ w b ω f)) (As χ) := fun j => (P_cont E r hω j).mono fun f => As_Ac
  have hh2 : (ϑ : ℂ) - ((ϑ / 2 : ℝ) : ℂ) = ((ϑ / 2 : ℝ) : ℂ) := by push_cast; ring
  have hh3 : (starRingEnd ℂ) ((ϑ / 2 : ℝ) : ℂ) = ((ϑ / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have ha := half_As r
  have h1 : p w (zz χ w b ω ((ϑ / 2 : ℝ) : ℂ)) = p b (zz χ w b ω ((ϑ / 2 : ℝ) : ℂ)) := by
    have := P_sw r hω hm E (As_Ac ha); rwa [hh2] at this
  obtain ⟨l, l1, l2, l3⟩ := log_exS (g := fun f => p w (zz χ w b ω f) / p b (zz χ w b ω f)) As_convex As_open ((hc w).div (hc b) hb) (fun f hf => div_ne_zero (hw f hf) (hb f hf)) (l := 0) ha (by
    rw [Complex.exp_zero, h1, div_self (hb _ ha)])
  have hconj : ∀ f ∈ As χ, l ((starRingEnd ℂ) f) = (starRingEnd ℂ) (l f) := fun f hf => by
    have h2 : Set.EqOn (fun f => (starRingEnd ℂ) (l ((starRingEnd ℂ) f))) l (As χ) := by
      refine CLRK2HOL.log_uniq As_convex.isPreconnected ?_ l1 (fun f hf => ?_) ha (by show (starRingEnd ℂ) (l ((starRingEnd ℂ) _)) = _; rw [hh3, l3, map_zero])
      · exact Complex.continuous_conj.comp_continuousOn (l1.comp Complex.continuous_conj.continuousOn fun f hf => As_conj hf)
      · rw [Complex.exp_conj, l2 _ (As_conj hf), l2 f hf, P_conj r hω hm E (As_Ac hf), P_conj r hω hm E (As_Ac hf), ← map_div₀, Complex.conj_conj]
    have h3 := h2 (As_conj hf)
    simp only [Complex.conj_conj] at h3
    exact h3.symm
  have hsw : ∀ f ∈ As χ, l ((ϑ : ℂ) - f) = -l f := fun f hf => by
    have h2 : Set.EqOn (fun f => -l ((ϑ : ℂ) - f)) l (As χ) := by
      refine CLRK2HOL.log_uniq As_convex.isPreconnected ?_ l1 (fun f hf => ?_) ha (by show -l ((ϑ : ℂ) - _) = _; rw [hh2, l3, neg_zero])
      · exact (l1.comp (continuous_const.sub continuous_id).continuousOn fun f hf => As_sw hf).neg
      · rw [Complex.exp_neg, l2 _ (As_sw hf), l2 f hf, P_sw r hω hm E (As_Ac hf), P_sw' r hω hm E (As_Ac hf), inv_div]
    rw [← h2 hf]; simp
  obtain ⟨c, hcw⟩ := wron r hω hm E
  have hder : ∀ f ∈ As χ, HasDerivAt l (c / HH χ w b m ω p f) f := fun f hf => by
    have h2 := log_der (l1.continuousAt (As_open.mem_nhds hf)) (by filter_upwards [As_open.mem_nhds hf] with x hx using l2 x hx) ((Pj_der r hω hm E hf w).fun_div (Pj_der r hω hm E hf b) (hb f hf))
    rw [hcw f hf] at h2
    convert h2 using 1
    unfold HH hh
    have h3 := hb f hf
    have h4 := hw f hf
    field_simp
  have hreal : ∀ x ∈ Set.Ioo (0 : ℝ) ϑ, (x : ℂ) ∈ As χ ∧ (l x).im = 0 ∧ (HH χ w b m ω p x).im = 0 ∧ 0 < (HH χ w b m ω p x).re := fun x hx => by
    have hx' : (x : ℂ) ∈ As χ := ⟨by rw [Complex.ofReal_re]; exact hx.1, by rw [Complex.ofReal_re]; exact hx.2⟩
    refine ⟨hx', ?_, ?_, HH_pos r hω hm E N D hx'⟩
    · have := hconj _ hx'; rw [Complex.conj_ofReal] at this; exact Complex.conj_eq_iff_im.1 this.symm
    · have := HH_conj r hω hm E (As_Ac hx'); rw [Complex.conj_ofReal] at this; exact Complex.conj_eq_iff_im.1 this.symm
  have hdr : ∀ x ∈ Set.Ioo (0 : ℝ) ϑ, HasDerivAt (fun x : ℝ => (l x).re) (c / HH χ w b m ω p x).re x ∧ HasDerivAt (fun x : ℝ => (l x).im) (c / HH χ w b m ω p x).im x := fun x hx => by
    have h2 := (hder _ (hreal x hx).1).comp_ofReal
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2), (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h2)⟩
  have hHr : ∀ x ∈ Set.Ioo (0 : ℝ) ϑ, HH χ w b m ω p x = ((HH χ w b m ω p x).re : ℂ) := fun x hx => Complex.ext rfl (by rw [(hreal x hx).2.2.1]; rfl)
  have hci : c.im = 0 := by
    have ht := t_pos r
    have hx : ϑ / 2 ∈ Set.Ioo (0 : ℝ) ϑ := ⟨by linarith, by linarith⟩
    have h2 := (hdr _ hx).2
    have h3 : HasDerivAt (fun x : ℝ => (l x).im) 0 (ϑ / 2) := by
      refine (hasDerivAt_const (ϑ / 2) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x hx using (hreal x hx).2.1
    have h4 := h2.unique h3
    rw [hHr _ hx, Complex.div_ofReal_im, div_eq_zero_iff] at h4
    exact h4.resolve_right (hreal _ hx).2.2.2.ne'
  have hcr : c = (c.re : ℂ) := Complex.ext rfl (by rw [hci]; rfl)
  refine ⟨l, c.re, hb, hw, l2, fun f hf => by rw [← hcr]; exact hder f hf, hconj, hsw, ?_⟩
  by_contra hneg
  push Not at hneg
  have ht := t_pos r
  have hle : ∀ x ∈ Set.Ioc (0 : ℝ) (ϑ / 2), 0 ≤ (l x).re := fun x hx => by
    have h2 : AntitoneOn (fun x : ℝ => (l x).re) (Set.Icc x (ϑ / 2)) := by
      have hsub : ∀ y ∈ Set.Icc x (ϑ / 2), y ∈ Set.Ioo (0 : ℝ) ϑ := fun y hy => ⟨lt_of_lt_of_le hx.1 hy.1, by linarith [hy.2]⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y hy => ((hdr y (hsub y hy)).1).continuousAt.continuousWithinAt) (fun y hy => ((hdr y (hsub y (interior_subset hy))).1).differentiableAt.differentiableWithinAt) fun y hy => ?_
      have hy' := hsub y (interior_subset hy)
      rw [((hdr y hy').1).deriv, hHr y hy', Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg hneg (hreal y hy').2.2.2.le
    have h3 := h2 (Set.left_mem_Icc.2 hx.2) (Set.right_mem_Icc.2 hx.2) hx.2
    simp only [l3, Complex.zero_re] at h3
    exact h3
  have h2 : Tendsto (fun x : ℝ => ‖p w (zz χ w b ω x) / p b (zz χ w b ω x)‖) (𝓝[>] 0) (𝓝 0) := by
    have e0 : (0 : ℂ) ∈ Ac χ := ⟨le_rfl, ht.le⟩
    have e1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[Ac χ] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))); rwa [Complex.ofReal_zero] at this, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT ht] with x hx
      exact ⟨by rw [Complex.ofReal_re]; exact hx.1.le, by rw [Complex.ofReal_re]; exact hx.2.le⟩
    have e2 : ∀ j, Tendsto (fun x : ℝ => p j (zz χ w b ω x)) (𝓝[>] 0) (𝓝 (p j (cv (ω b)))) := fun j => by
      have := ((P_cont E r hω j) 0 e0).tendsto.comp e1
      rwa [zz_zero r] at this
    have e3 := ((e2 w).div (e2 b) (by rw [E.edge cs hω, ite_eq_left rfl]; exact one_ne_zero)).norm
    rw [E.edge cs hω, ite_eq_right r.ne.symm, zero_div, norm_zero] at e3
    exact e3
  have h3 : ∀ᶠ x : ℝ in 𝓝[>] 0, 1 ≤ ‖p w (zz χ w b ω x) / p b (zz χ w b ω x)‖ := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < ϑ / 2 by linarith)] with x hx
    have hx' : (x : ℂ) ∈ As χ := (hreal x ⟨hx.1, by linarith [hx.2]⟩).1
    have h4 : Complex.exp (l x) = p w (zz χ w b ω x) / p b (zz χ w b ω x) := l2 _ hx'
    rw [← h4, Complex.norm_exp]
    exact Real.one_le_exp (hle x hx)
  exact absurd (ge_of_tendsto h2 h3) (by norm_num)

end Lg

/-- the strip `|Im σ| < (m+1)π/2` -/
def Sig (m : ℕ) : Set ℂ := {s | |s.im| < (m + 1) * Real.pi / 2}

theorem Sig_open (m : ℕ) : IsOpen (Sig m) := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem Sig_convex (m : ℕ) : Convex ℝ (Sig m) := by
  have h : Sig m = {s : ℂ | -((m + 1) * Real.pi / 2) < s.im} ∩ {s : ℂ | s.im < (m + 1) * Real.pi / 2} := by
    ext s; show |s.im| < (m + 1) * Real.pi / 2 ↔ -((m + 1) * Real.pi / 2) < s.im ∧ s.im < (m + 1) * Real.pi / 2; exact abs_lt
  rw [h]; exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)

theorem real_Sig (m : ℕ) (x : ℝ) : (x : ℂ) ∈ Sig m := by
  show |((x : ℂ)).im| < _
  rw [Complex.ofReal_im, abs_zero]; have := Real.pi_pos; positivity

section Rg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {U H : B → (B → ℂ) → ℂ}

variable (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω) (hm : 1 ≤ m) (E : EBm cs χ m ω p q) (N : NFm cs χ m false p d U H) (D : TDo cs χ m p d)

variable {l : ℂ → ℂ} {c₁ : ℝ} (L : LgD χ w b m ω p l c₁)

include r hω hm E N D L

theorem lder_pos {f : ℂ} (hf : f ∈ As χ) : 0 < ((c₁ : ℂ) / HH χ w b m ω p f).re := by
  have h1 := HH_pos r hω hm E N D hf
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos L.pos (div_pos h1 (Complex.normSq_pos.2 fun h => by rw [h] at h1; exact lt_irrefl _ h1))

/-- `l` is one to one -/
theorem l_inj : Set.InjOn l (As χ) := fun f hf g hg h => by
  by_contra hne
  have hd : g - f ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, f + (t : ℂ) * (g - f) ∈ As χ := fun t ht => by
    have := As_convex (χ := χ) hf hg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (show (1 : ℝ) - t + t = 1 by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (l (f + (t : ℂ) * (g - f)) / (g - f)).re) ((c₁ : ℂ) / HH χ w b m ω p (f + (t : ℂ) * (g - f))).re t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℂ => f + t * (g - f)) (g - f) (t : ℂ) := by simpa using ((hasDerivAt_id (t : ℂ)).mul_const (g - f)).const_add f
    have h2 := ((L.der _ (hmem t ht)).comp (t : ℂ) h1).div_const (g - f)
    rw [mul_div_assoc, div_self hd, mul_one] at h2
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2.comp_ofReal
  have hmono : StrictMonoOn (fun t : ℝ => (l (f + (t : ℂ) * (g - f)) / (g - f)).re) (Set.Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => by
      have ht' := interior_subset ht
      rw [(hder t ht').deriv]; exact lder_pos r hω hm E N D L (hmem t ht')
  have h5 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) one_pos
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul, add_sub_cancel, h] at h5
  exact lt_irrefl _ h5

/-- `Im l` goes down on the vertical lines -/
theorem l_vert {x s t : ℝ} (hx : x ∈ Set.Ioo 0 ϑ) (hst : s ≤ t) : (l ((x : ℂ) - (t : ℂ) * Complex.I)).im ≤ (l ((x : ℂ) - (s : ℂ) * Complex.I)).im := by
  have hmem : ∀ t : ℝ, (x : ℂ) - (t : ℂ) * Complex.I ∈ As χ := fun t => ⟨by simp; exact hx.1, by simp; exact hx.2⟩
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (l ((x : ℂ) - (t : ℂ) * Complex.I)).im) (-((c₁ : ℂ) / HH χ w b m ω p ((x : ℂ) - (t : ℂ) * Complex.I)).re) t := fun t => by
    have h1 : HasDerivAt (fun t : ℂ => (x : ℂ) - t * Complex.I) (-Complex.I) (t : ℂ) := by simpa using ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).const_sub (x : ℂ)
    have h2 := ((L.der _ (hmem t)).comp (t : ℂ) h1).comp_ofReal
    have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
    refine h3.congr_deriv ?_
    show (((c₁ : ℂ) / HH χ w b m ω p ((x : ℂ) - (t : ℂ) * Complex.I)) * -Complex.I).im = _
    simp
  have h1 : Antitone (fun t : ℝ => (l ((x : ℂ) - (t : ℂ) * Complex.I)).im) :=
    antitone_of_deriv_nonpos (fun t => (hder t).differentiableAt) fun t => by rw [(hder t).deriv]; exact neg_nonpos.2 (lder_pos r hω hm E N D L (hmem t)).le
  exact h1 hst

omit hm N D L E in
theorem zz_real (x : ℝ) : zz χ w b ω x = re2c fun i => (zz χ w b ω x i).re := by
  funext i
  have h1 := congrFun (zz_conj r hω (x : ℂ)) i
  rw [Complex.conj_ofReal] at h1
  exact (Complex.conj_eq_iff_re.1 h1).symm

/-- the logarithm near the corner -/
theorem l_corner : ∃ δ : ℝ, 0 < δ ∧ δ < ϑ ∧ ∀ f : ℂ, 0 < f.re → ‖f‖ < δ → f ∈ As χ ∧
    l f = ((m + 1 : ℕ) : ℂ) * Complex.log (Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ)) + Complex.log (U w (zz χ w b ω f) / p b (zz χ w b ω f)) := by
  have ht := t_pos r
  have htl := t_le r
  have hs := s_pos r
  have hpi := Real.pi_pos
  have hw : w ∈ Kc χ false := (mem_Kc cs χ false).2 r.hw
  have h0c : (0 : ℂ) ∈ Ac χ := ⟨le_rfl, ht.le⟩
  have hF : (ω b : B → ℝ) ∈ CLENDS.Face χ false := ⟨CLHREAL.om_cCh hω b, fun j => by
    rw [prR_coe, CLBOUND.wt_val hω]
    rcases r.all j with rfl | rfl
    · rw [ite_eq_right r.ne]; simp [r.hw]
    · rw [ite_eq_left rfl]; simp [r.hb]⟩
  have hG := (ENDSM.face_Gd cs χ false N hm r.irr hω E hF).2 w hw
  have hU0 : zz χ w b ω 0 = re2c (ω b : B → ℝ) := zz_zero r
  have h1 : ContinuousWithinAt (fun f => U w (zz χ w b ω f) / p b (zz χ w b ω f)) (Ac χ) 0 := by
    refine ContinuousWithinAt.div ((N.ua w hw _ (zz_Star r hω le_rfl ht)).continuousAt.comp zz_cont.continuousAt).continuousWithinAt ((P_cont E r hω b) 0 h0c) ?_
    rw [zz_zero r, E.edge cs hω, ite_eq_left rfl]; exact one_ne_zero
  have h2 : ∀ᶠ f in 𝓝[Ac χ] 0, 0 < (U w (zz χ w b ω f) / p b (zz χ w b ω f)).re := by
    have h3 : 0 < (U w (zz χ w b ω 0) / p b (zz χ w b ω 0)).re := by
      have : p b (zz χ w b ω 0) = 1 := by rw [zz_zero r, E.edge cs hω, ite_eq_left rfl]
      rw [this, div_one, hU0]; exact hG
    exact ((Complex.continuous_re.continuousAt).comp_continuousWithinAt h1).eventually (isOpen_Ioi.mem_nhds h3)
  obtain ⟨δ₀, hδ₀, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set δ := min δ₀ (ϑ / 2) with hδ
  have hδp : 0 < δ := lt_min hδ₀ (by linarith)
  have hδt : δ < ϑ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set V : Set ℂ := {f | 0 < f.re} ∩ Metric.ball 0 δ with hV
  have hVc : Convex ℝ V := (convex_halfSpace_re_gt 0).inter (convex_ball _ _)
  have hVs : ∀ f ∈ V, f ∈ As χ := fun f hf => ⟨hf.1, lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_re_le_norm f)) (lt_trans (mem_ball_zero_iff.1 hf.2) hδt)⟩
  have hV2 : ∀ f ∈ V, 0 < (U w (zz χ w b ω f) / p b (zz χ w b ω f)).re := fun f hf => h3 ⟨Metric.ball_subset_ball (min_le_left _ _) hf.2, As_Ac (hVs f hf)⟩
  have hV1 : ∀ f ∈ V, 0 < (Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ)).re := fun f hf => by
    rw [Complex.div_ofReal_re, sin_re]
    exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hf.1 (by linarith [(hVs f hf).2])) (Real.cosh_pos _)) hs
  set lam : ℂ → ℂ := fun f => ((m + 1 : ℕ) : ℂ) * Complex.log (Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ)) + Complex.log (U w (zz χ w b ω f) / p b (zz χ w b ω f)) with hlam
  have hU : ∀ f ∈ V, U w (zz χ w b ω f) / p b (zz χ w b ω f) ≠ 0 := fun f hf h => by have := hV2 f hf; rw [h] at this; exact lt_irrefl _ this
  have hS : ∀ f ∈ V, Complex.sin f / ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := fun f hf h => by have := hV1 f hf; rw [h] at this; exact lt_irrefl _ this
  have hexp : ∀ f ∈ V, Complex.exp (l f) = Complex.exp (lam f) := fun f hf => by
    rw [L.ex f (hVs f hf), hlam]
    simp only
    rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log (hS f hf), Complex.exp_log (hU f hf), pw_corner r hω hm E N (As_Ac (hVs f hf)) (hVs f hf).2, mul_div_assoc]
  have hlc : ContinuousOn l V := fun f hf => (L.der f (hVs f hf)).continuousAt.continuousWithinAt
  have hmc : ContinuousOn lam V := by
    refine (continuousOn_const.mul (ContinuousOn.clog (Complex.continuous_sin.div_const _).continuousOn fun f hf => Or.inl (hV1 f hf))).add (ContinuousOn.clog ?_ fun f hf => Or.inl (hV2 f hf))
    refine ContinuousOn.div (fun f hf => ((N.ua w hw _ (zz_Star r hω (hVs f hf).1.le (hVs f hf).2)).continuousAt.comp zz_cont.continuousAt).continuousWithinAt) ((P_cont E r hω b).mono fun f hf => As_Ac (hVs f hf)) fun f hf => L.nb f (hVs f hf)
  have ha : ((δ / 2 : ℝ) : ℂ) ∈ V := ⟨by show 0 < ((δ / 2 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith, by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  have hla : l ((δ / 2 : ℝ) : ℂ) = lam ((δ / 2 : ℝ) : ℂ) := by
    have e1 : (l ((δ / 2 : ℝ) : ℂ)).im = 0 := by
      have := L.conj _ (hVs _ ha); rw [Complex.conj_ofReal] at this; exact Complex.conj_eq_iff_im.1 this.symm
    have e2 : (Complex.log (Complex.sin ((δ / 2 : ℝ) : ℂ) / ((Real.sin ϑ : ℝ) : ℂ))).im = 0 := by
      rw [Complex.log_im, Complex.arg_eq_zero_iff]
      exact ⟨(hV1 _ ha).le, by rw [← Complex.ofReal_sin, ← Complex.ofReal_div, Complex.ofReal_im]⟩
    have e3 : (U w (zz χ w b ω ((δ / 2 : ℝ) : ℂ))).im = 0 := by
      have h4 := zz_Star r hω (hVs _ ha).1.le (hVs _ ha).2
      rw [zz_real r hω] at h4 ⊢
      exact ENDSM.u_real cs χ false N E hw h4
    have e4 : (p b (zz χ w b ω ((δ / 2 : ℝ) : ℂ))).im = 0 := by
      have := P_conj r hω hm E (As_Ac (hVs _ ha)) b; rw [Complex.conj_ofReal] at this; exact Complex.conj_eq_iff_im.1 this.symm
    have e5 : (Complex.log (U w (zz χ w b ω ((δ / 2 : ℝ) : ℂ)) / p b (zz χ w b ω ((δ / 2 : ℝ) : ℂ)))).im = 0 := by
      rw [Complex.log_im, Complex.arg_eq_zero_iff]
      refine ⟨(hV2 _ ha).le, ?_⟩
      rw [Complex.div_im, e3, e4]; simp
    have e6 : (lam ((δ / 2 : ℝ) : ℂ)).im = 0 := by
      rw [hlam]; simp only
      rw [Complex.add_im, e5, add_zero, Complex.mul_im, e2]; simp
    have e7 := congrArg norm (hexp _ ha)
    rw [Complex.norm_exp, Complex.norm_exp] at e7
    exact Complex.ext (Real.exp_injective e7) (by rw [e1, e6])
  have h4 := CLRK2HOL.log_uniq hVc.isPreconnected hlc hmc hexp ha hla
  exact ⟨δ, hδp, hδt, fun f hf1 hf2 => ⟨hVs f ⟨hf1, mem_ball_zero_iff.2 hf2⟩, h4 ⟨hf1, mem_ball_zero_iff.2 hf2⟩⟩⟩

end Rg

section Rn

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "ϑ" => th (Bicolouring.order χ)

/-- the argument of `1 - iK` goes to `-π/2` -/
theorem arg_ray {e : ℝ} (he : 0 < e) : ∃ K : ℝ, 0 < K ∧ Complex.arg (1 - (K : ℂ) * Complex.I) < -(Real.pi / 2) + e := by
  have h1 : Tendsto (fun K : ℝ => Complex.arg (((K⁻¹ : ℝ) : ℂ) - Complex.I)) atTop (𝓝 (-(Real.pi / 2))) := by
    have h2 : ContinuousAt Complex.arg (-Complex.I) := Complex.continuousAt_arg (Or.inr (by simp))
    have h3 : Tendsto (fun K : ℝ => ((K⁻¹ : ℝ) : ℂ) - Complex.I) atTop (𝓝 (-Complex.I)) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).sub_const Complex.I
      rwa [Complex.ofReal_zero, zero_sub] at this
    have h4 := h2.tendsto.comp h3
    rw [Complex.arg_neg_I] at h4
    exact h4
  obtain ⟨K, h2, h3⟩ := ((h1.eventually (isOpen_Iio.mem_nhds (show -(Real.pi / 2) < -(Real.pi / 2) + e by linarith))).and (eventually_gt_atTop 0)).exists
  refine ⟨K, h3, ?_⟩
  have h4 : (1 - (K : ℂ) * Complex.I) = (K : ℂ) * (((K⁻¹ : ℝ) : ℂ) - Complex.I) := by
    have : (K : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    push_cast; field_simp
  rw [h4, Complex.arg_real_mul _ h3]; exact h2

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {U H : B → (B → ℂ) → ℂ}

variable (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω) (hm : 1 ≤ m) (E : EBm cs χ m ω p q) (N : NFm cs χ m false p d U H) (D : TDo cs χ m p d)

variable {l : ℂ → ℂ} {c₁ : ℝ} (L : LgD χ w b m ω p l c₁)

include r hω hm E N D L

/-- `Im l` on the rays at the corner -/
theorem l_ray {e : ℝ} (he : 0 < e) : ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ < ϑ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, (l ((x : ℂ) - ((K * x : ℝ) : ℂ) * Complex.I)).im < -((m + 1) * Real.pi / 2) + e := by
  have ht := t_pos r
  have hs := s_pos r
  have hw : w ∈ Kc χ false := (mem_Kc cs χ false).2 r.hw
  have h0c : (0 : ℂ) ∈ Ac χ := ⟨le_rfl, ht.le⟩
  obtain ⟨δ, hδ, hδt, h1⟩ := l_corner r hω hm E N D L
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨K, hK, hK'⟩ := arg_ray (show 0 < e / (4 * (m + 1)) by positivity)
  set g : ℝ → ℂ := fun x => (x : ℂ) - ((K * x : ℝ) : ℂ) * Complex.I with hg
  have hge : ∀ x : ℝ, g x = (x : ℂ) * (1 - (K : ℂ) * Complex.I) := fun x => by simp only [hg]; push_cast; ring
  have hgr : ∀ x : ℝ, (g x).re = x := fun x => by simp [hg]
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hg0 : g 0 = 0 := by simp [hg]
  have hgt : Tendsto g (𝓝[>] 0) (𝓝 0) := by have := (hgc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))); rwa [hg0] at this
  have hgs : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < (g x).re ∧ ‖g x‖ < δ := by
    filter_upwards [self_mem_nhdsWithin, hgt.eventually (Metric.ball_mem_nhds _ hδ)] with x h2 h3
    exact ⟨by rw [hgr]; exact h2, mem_ball_zero_iff.1 h3⟩
  have a1 : Tendsto (fun x : ℝ => Complex.arg (Complex.sin (g x) / ((Real.sin ϑ : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (Complex.arg (1 - (K : ℂ) * Complex.I))) := by
    have h2 : HasDerivAt (fun x : ℝ => Complex.sin (g x)) (1 - (K : ℂ) * Complex.I) 0 := by
      have h3 : HasDerivAt (fun x : ℂ => Complex.sin (x * (1 - (K : ℂ) * Complex.I))) (1 - (K : ℂ) * Complex.I) ((0 : ℝ) : ℂ) := by
        have h4 : HasDerivAt (fun x : ℂ => x * (1 - (K : ℂ) * Complex.I)) (1 - (K : ℂ) * Complex.I) ((0 : ℝ) : ℂ) := by simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (1 - (K : ℂ) * Complex.I)
        have h5 := (Complex.hasDerivAt_sin (((0 : ℝ) : ℂ) * (1 - (K : ℂ) * Complex.I))).comp ((0 : ℝ) : ℂ) h4
        refine h5.congr_deriv ?_
        simp
      have h6 := h3.comp_ofReal
      exact h6.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp only [hge])
    have h3 := h2.tendsto_slope_zero_right
    simp only [zero_add, hg0, Complex.sin_zero, sub_zero] at h3
    have h4 : (1 - (K : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inl (by simp)
    have h5 := (Complex.continuousAt_arg h4).tendsto.comp h3
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    show Complex.arg (x⁻¹ • Complex.sin (g x)) = _
    rw [Complex.real_smul, Complex.arg_real_mul _ (inv_pos.2 hx'), div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.2 hs)]
  have a2 : Tendsto (fun x : ℝ => Complex.arg (U w (zz χ w b ω (g x)) / p b (zz χ w b ω (g x)))) (𝓝[>] 0) (𝓝 0) := by
    have hF : (ω b : B → ℝ) ∈ CLENDS.Face χ false := ⟨CLHREAL.om_cCh hω b, fun j => by
      rw [prR_coe, CLBOUND.wt_val hω]
      rcases r.all j with rfl | rfl
      · rw [ite_eq_right r.ne]; simp [r.hw]
      · rw [ite_eq_left rfl]; simp [r.hb]⟩
    have hG := ENDSM.face_Gd cs χ false N hm r.irr hω E hF
    have hU0 : zz χ w b ω 0 = re2c (ω b : B → ℝ) := zz_zero r
    have h2 : ContinuousWithinAt (fun f => U w (zz χ w b ω f) / p b (zz χ w b ω f)) (Ac χ) 0 := by
      refine ContinuousWithinAt.div ((N.ua w hw _ (zz_Star r hω le_rfl ht)).continuousAt.comp zz_cont.continuousAt).continuousWithinAt ((P_cont E r hω b) 0 h0c) ?_
      rw [zz_zero r, E.edge cs hω, ite_eq_left rfl]; exact one_ne_zero
    have h3 : U w (zz χ w b ω 0) / p b (zz χ w b ω 0) = U w (re2c (ω b : B → ℝ)) := by
      have : p b (zz χ w b ω 0) = 1 := by rw [zz_zero r, E.edge cs hω, ite_eq_left rfl]
      rw [this, div_one, hU0]
    have h4 : Complex.arg (U w (re2c (ω b : B → ℝ))) = 0 := Complex.arg_eq_zero_iff.2 ⟨(hG.2 w hw).le, ENDSM.u_real cs χ false N E hw hG.1⟩
    have h5 : Tendsto g (𝓝[>] 0) (𝓝[Ac χ] 0) := tendsto_nhdsWithin_iff.2 ⟨hgt, hgs.mono fun x hx => As_Ac (h1 _ hx.1 hx.2).1⟩
    have h6 : ContinuousAt Complex.arg (U w (zz χ w b ω 0) / p b (zz χ w b ω 0)) := Complex.continuousAt_arg (by rw [h3]; exact Or.inl (hG.2 w hw))
    have h7 := h6.tendsto.comp (h2.tendsto.comp h5)
    rw [h3, h4] at h7
    exact h7
  have a3 := (a1.const_mul ((m : ℝ) + 1)).add a2
  have a4 : (m + 1) * Complex.arg (1 - (K : ℂ) * Complex.I) + 0 < -((m + 1) * Real.pi / 2) + e / 2 := by
    have h2 := mul_lt_mul_of_pos_left hK' hm1
    have h3 : (m + 1) * (-(Real.pi / 2) + e / (4 * (m + 1))) = -((m + 1) * Real.pi / 2) + e / 4 := by field_simp
    rw [h3] at h2; linarith
  have a5 := (a3.eventually (isOpen_Iio.mem_nhds a4)).and hgs
  obtain ⟨δ', hδ', h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 a5
  refine ⟨K, min δ' δ, hK, lt_min hδ' hδ, lt_of_le_of_lt (min_le_right _ _) hδt, fun x hx => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
  have h6 := (h1 _ h4 h5).2
  have h3' : (m + 1) * Complex.arg (Complex.sin (g x) / ((Real.sin ϑ : ℝ) : ℂ)) + Complex.arg (U w (zz χ w b ω (g x)) / p b (zz χ w b ω (g x))) < -((m + 1) * Real.pi / 2) + e / 2 := h3
  show (l (g x)).im < _
  rw [h6, Complex.add_im, Complex.log_im, show ∀ (n : ℕ) (z : ℂ), ((n : ℂ) * z).im = (n : ℝ) * z.im from fun n z => by simp, Complex.log_im]
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- `Im l` is at most `-(m+1)π/2 + e` near the lower side and near `Im f = -∞` -/
theorem l_deep {e : ℝ} (he : 0 < e) : ∃ K δ T : ℝ, 0 < K ∧ 0 < δ ∧ 0 < T ∧
    (∀ f ∈ As χ, f.re < δ → K * f.re ≤ -f.im → (l f).im < -((m + 1) * Real.pi / 2) + e) ∧ ∀ f ∈ As χ, T ≤ -f.im → (l f).im < -((m + 1) * Real.pi / 2) + e := by
  have ht := t_pos r
  obtain ⟨K, δ, hK, hδ, hδt, h1⟩ := l_ray r hω hm E N D L (show 0 < e / 2 by linarith)
  obtain ⟨r₁, c', hr₁, hc', hi⟩ := inf_pos r hω hm E
  have hc₁ := L.pos
  have hfe : ∀ f : ℂ, f = (f.re : ℂ) - ((-f.im : ℝ) : ℂ) * Complex.I := fun f => by apply Complex.ext <;> simp
  have h2 : ∀ f ∈ As χ, f.re < δ → K * f.re ≤ -f.im → (l f).im < -((m + 1) * Real.pi / 2) + e / 2 := fun f hf hfd hfi => by
    have h3 := l_vert r hω hm E N D L (x := f.re) hf hfi
    rw [← hfe f] at h3
    exact lt_of_le_of_lt h3 (h1 _ ⟨hf.1, hfd⟩)
  set T₁ := ϑ * c₁ / (c' * (e / 4)) with hT₁
  have hT₁p : 0 < T₁ := by positivity
  refine ⟨K, δ, max (max r₁ (K * (δ / 2))) T₁, hK, hδ, lt_max_of_lt_right hT₁p, fun f hf h3 h4 => lt_trans (h2 f hf h3 h4) (by linarith), fun f hf hT => ?_⟩
  have hT1 : r₁ ≤ -f.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : K * (δ / 2) ≤ -f.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₁ ≤ -f.im := le_trans (le_max_right _ _) hT
  set t := -f.im with htd
  set S : Set ℂ := As χ ∩ {g | g.im ≤ -t} with hS
  have hSc : Convex ℝ S := As_convex.inter (convex_halfSpace_im_le _)
  set C := c₁ / (c' * Real.exp (2 * t)) with hC
  have hCp : 0 < C := by positivity
  have hb : ∀ g ∈ S, ‖(c₁ : ℂ) / HH χ w b m ω p g‖ ≤ C := fun g hg => by
    have hg2 : g.im ≤ -t := hg.2
    have h3 := hi g hg.1 (by linarith)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc₁.le]
    refine div_le_div_of_nonneg_left hc₁.le (by positivity) ?_
    refine le_trans ?_ (h3.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc'.le
  set f₀ : ℂ := ((δ / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I with hf₀
  have hf₀r : f₀.re = δ / 2 := by simp [hf₀]
  have hf₀i : f₀.im = -t := by simp [hf₀]
  have hf₀s : f₀ ∈ As χ := ⟨by rw [hf₀r]; linarith, by rw [hf₀r]; linarith⟩
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := S) (f := l) (f' := fun g => (c₁ : ℂ) / HH χ w b m ω p g) (fun g (hg : g ∈ S) => (L.der g hg.1).hasDerivWithinAt) hb hSc
    (show f₀ ∈ S from ⟨hf₀s, by show f₀.im ≤ -t; rw [hf₀i]⟩) (show f ∈ S from ⟨hf, by show f.im ≤ -t; rw [htd, neg_neg]⟩)
  have h4 : ‖f - f₀‖ ≤ ϑ := by
    have h5 : f - f₀ = ((f.re - δ / 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hf₀, htd]
    rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hf.1, hf.2]
  have h5 : C * ϑ ≤ e / 4 := by
    have h6 : T₁ ≤ Real.exp (2 * t) := by
      have := Real.add_one_le_exp (2 * t)
      linarith
    rw [hC, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [hT₁, div_le_iff₀ (by positivity)] at h6
    nlinarith
  have h6 := h2 f₀ hf₀s (by rw [hf₀r]; linarith) (by rw [hf₀r, hf₀i, neg_neg]; exact hT2)
  have h7 := (abs_le.1 ((Complex.abs_im_le_norm (l f - l f₀)).trans (h3.trans ((mul_le_mul_of_nonneg_left h4 hCp.le).trans h5)))).2
  rw [Complex.sub_im] at h7
  linarith

/-- the points of a quarter of the strip with a value in a compact part of `Sig` stay away from the boundary -/
theorem l_quarter {A e : ℝ} (he : 0 < e) : ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧ ∀ f ∈ As χ, f.im ≤ 0 → -((m + 1) * Real.pi / 2 - e) ≤ (l f).im → -A ≤ (l f).re → δ ≤ f.re ∧ -T ≤ f.im := by
  have ht := t_pos r
  obtain ⟨K, δ, T, hK, hδ, hT, h1, h2⟩ := l_deep r hω hm E N D L he
  have h0c : (0 : ℂ) ∈ Ac χ := ⟨le_rfl, ht.le⟩
  have h3 : Tendsto (fun f => ‖p w (zz χ w b ω f) / p b (zz χ w b ω f)‖) (𝓝[Ac χ] 0) (𝓝 0) := by
    have h4 : p b (zz χ w b ω 0) = 1 := by rw [zz_zero r, E.edge cs hω, ite_eq_left rfl]
    have h5 : p w (zz χ w b ω 0) = 0 := by rw [zz_zero r, E.edge cs hω, ite_eq_right r.ne.symm]
    have h6 : Tendsto (fun f => ‖p w (zz χ w b ω f) / p b (zz χ w b ω f)‖) (𝓝[Ac χ] 0) (𝓝 ‖p w (zz χ w b ω 0) / p b (zz χ w b ω 0)‖) := (((P_cont E r hω w) 0 h0c).div ((P_cont E r hω b) 0 h0c) (by rw [h4]; exact one_ne_zero)).norm.tendsto
    rw [h5, zero_div, norm_zero] at h6
    exact h6
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3.eventually (isOpen_Iio.mem_nhds (Real.exp_pos (-A))))
  refine ⟨min δ (δ₂ / (2 * (1 + K))), T, lt_min hδ (by positivity), hT, fun f hf hfi h5 h6 => ⟨?_, ?_⟩⟩
  · by_contra h7
    push Not at h7
    have h8 := lt_of_lt_of_le h7 (min_le_left _ _)
    have h9 := lt_of_lt_of_le h7 (min_le_right _ _)
    by_cases h10 : K * f.re ≤ -f.im
    · linarith [h1 f hf h8 h10]
    · push Not at h10
      have h11 : ‖f‖ < δ₂ := by
        refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im f) ?_
        rw [abs_of_pos hf.1, abs_of_nonpos hfi]
        rw [lt_div_iff₀ (by positivity)] at h9
        have := hf.1
        nlinarith
      have h12 : ‖p w (zz χ w b ω f) / p b (zz χ w b ω f)‖ < Real.exp (-A) := h4 ⟨mem_ball_zero_iff.2 h11, As_Ac hf⟩
      rw [← L.ex f hf, Complex.norm_exp, Real.exp_lt_exp] at h12
      linarith
  · by_contra h7
    push Not at h7
    linarith [h2 f hf (by linarith)]

/-- **THE RANGE**: `l` takes each value of the strip `|Im σ| < (m+1)π/2` -/
theorem l_range : Sig m ⊆ l '' As χ := by
  have ht := t_pos r
  have hda : ∀ f ∈ As χ, map l (𝓝 f) = 𝓝 (l f) := fun f hf => by
    have h1 : AnalyticAt ℂ l f := DifferentiableOn.analyticAt (fun g hg => (L.der g hg).differentiableAt.differentiableWithinAt) (As_open.mem_nhds hf)
    refine h1.hasStrictDerivAt.map_nhds_eq ?_
    rw [(L.der f hf).deriv]
    intro h2
    have h3 := lder_pos r hω hm E N D L hf
    rw [h2] at h3; exact lt_irrefl _ h3
  have hop : IsOpen (l '' As χ) := isOpen_iff_mem_nhds.2 fun s ⟨f, hf, hs⟩ => by
    rw [← hs, ← hda f hf]
    exact mem_map.2 (mem_of_superset (As_open.mem_nhds hf) (Set.subset_preimage_image _ _))
  refine (Sig_convex m).isPreconnected.subset_of_closure_inter_subset hop ⟨0, by have := real_Sig m 0; rwa [Complex.ofReal_zero] at this, ((ϑ / 2 : ℝ) : ℂ), half_As r, ?_⟩ ?_
  · have h1 := L.sw _ (half_As r)
    rw [show (ϑ : ℂ) - ((ϑ / 2 : ℝ) : ℂ) = ((ϑ / 2 : ℝ) : ℂ) by push_cast; ring] at h1
    linear_combination h1 / 2
  rintro s ⟨hs, hsS⟩
  have hsS' : |s.im| < (m + 1) * Real.pi / 2 := hsS
  set e := ((m + 1) * Real.pi / 2 - |s.im|) / 2 with he
  have hep : 0 < e := by rw [he]; linarith
  set A := |s.re| + 1 with hA
  obtain ⟨δ, T, hδ, hT, h1⟩ := l_quarter r hω hm E N D L (A := A) hep
  have h2 : ∀ f ∈ As χ, |(l f).im| ≤ (m + 1) * Real.pi / 2 - e → |(l f).re| ≤ A → f ∈ Set.Icc δ (ϑ - δ) ×ℂ Set.Icc (-T) T := fun f hf h3 h4 => by
    have h3' := abs_le.1 h3
    have h4' := abs_le.1 h4
    have hsw := L.sw f hf
    have hcj := L.conj f hf
    have hcs := L.conj _ (As_sw hf)
    rw [hsw] at hcs
    have q1 : f.im ≤ 0 → δ ≤ f.re ∧ -T ≤ f.im := fun h => h1 f hf h (by linarith) (by linarith)
    have q2 : 0 ≤ f.im → δ ≤ f.re ∧ f.im ≤ T := fun h => by
      have := h1 _ (As_conj hf) (by rw [Complex.conj_im]; linarith) (by rw [hcj, Complex.conj_im]; linarith) (by rw [hcj, Complex.conj_re]; linarith)
      rw [Complex.conj_re, Complex.conj_im] at this; exact ⟨this.1, by linarith [this.2]⟩
    have q3 : 0 ≤ f.im → δ ≤ ϑ - f.re := fun h => by
      have := (h1 _ (As_sw hf) (by simp; exact h) (by rw [hsw, Complex.neg_im]; linarith) (by rw [hsw, Complex.neg_re]; linarith)).1
      simpa using this
    have q4 : f.im ≤ 0 → δ ≤ ϑ - f.re := fun h => by
      have := (h1 _ (As_conj (As_sw hf)) (by simp; exact h) (by rw [hcs, Complex.conj_im, Complex.neg_im]; linarith) (by rw [hcs, Complex.conj_re, Complex.neg_re]; linarith)).1
      simpa using this
    rw [Complex.mem_reProdIm]
    rcases le_total f.im 0 with h | h
    · exact ⟨⟨(q1 h).1, by linarith [q4 h]⟩, (q1 h).2, by linarith⟩
    · exact ⟨⟨(q2 h).1, by linarith [q3 h]⟩, by linarith, (q2 h).2⟩
  set 𝒦 : Set ℂ := Set.Icc δ (ϑ - δ) ×ℂ Set.Icc (-T) T with h𝒦
  have hKs : 𝒦 ⊆ As χ := fun f hf => by
    rw [h𝒦, Complex.mem_reProdIm] at hf
    exact ⟨lt_of_lt_of_le hδ hf.1.1, by linarith [hf.1.2]⟩
  have hKc : IsCompact 𝒦 := isCompact_Icc.reProdIm isCompact_Icc
  have hKi : IsClosed (l '' 𝒦) := (hKc.image_of_continuousOn fun f hf => (L.der f (hKs hf)).continuousAt.continuousWithinAt).isClosed
  suffices h3 : s ∈ l '' 𝒦 from Set.image_mono hKs h3
  by_contra h3
  obtain ⟨ρ, hρ, h4⟩ := Metric.mem_nhds_iff.1 (hKi.isOpen_compl.mem_nhds h3)
  obtain ⟨_, ⟨f, hf, rfl⟩, h5⟩ := Metric.mem_closure_iff.1 hs (min ρ (min e 1)) (lt_min hρ (lt_min hep one_pos))
  have h6 := lt_of_lt_of_le h5 (min_le_left _ _)
  have h7 : dist s (l f) < e := lt_of_lt_of_le h5 ((min_le_right _ _).trans (min_le_left _ _))
  have h8 : dist s (l f) < 1 := lt_of_lt_of_le h5 ((min_le_right _ _).trans (min_le_right _ _))
  rw [dist_comm, dist_eq_norm] at h7 h8
  have h9 := (Complex.abs_im_le_norm (l f - s)).trans h7.le
  have h10 := (Complex.abs_re_le_norm (l f - s)).trans h8.le
  rw [Complex.sub_im] at h9
  rw [Complex.sub_re] at h10
  refine h4 (Metric.mem_ball'.2 h6) ⟨f, h2 f hf ?_ ?_, rfl⟩
  · have := abs_sub_abs_le_abs_sub (l f).im s.im
    linarith
  · have := abs_sub_abs_le_abs_sub (l f).re s.re
    linarith

end Rn

section Nu

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

/-- **RANK TWO AT AN ODD LEVEL.** There is a continuous map `ν` from the strip `|Im σ| < (m+1)π/2` to the tube `C + iV` with `p_w(ν(σ)) = e^σ p_b(ν(σ))`, `p_b(ν(σ)) ≠ 0`, and `ν(σ) ∈ C` for real `σ`. -/
def UNIT_RK2M : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w b : B), R2 χ w b →
    ∀ m : ℕ, Odd m → ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∀ p : B → (B → ℂ) → ℂ, IsEdgeBasism cs χ m ω p →
      ∃ ν : ℂ → B → ℂ, ContinuousOn ν (Sig m) ∧ (∀ s ∈ Sig m, ν s ∈ tube M ∧ p b (ν s) ≠ 0 ∧ p w (ν s) = Complex.exp s * p b (ν s)) ∧ ∀ x : ℝ, ∃ y ∈ oCh M, ν x = re2c y

theorem unitProof_RK2M : UNIT_RK2M := by
  intro B W _ _ M _ _ cs χ w b r m ho ω hω p hp
  have hm : 1 ≤ m := ho.pos
  obtain ⟨q, d, E, D⟩ := half_o cs χ hm ho r.irr hω hp
  obtain ⟨U, H, N⟩ := nf_ex cs χ false ho r.irr hω E D
  obtain ⟨l, c₁, L⟩ := lg_ex r hω hm E N D
  have hr := l_range r hω hm E N D L
  have hi := l_inj r hω hm E N D L
  set g := Function.invFunOn l (As χ) with hg
  have g1 : ∀ s ∈ Sig m, g s ∈ As χ := fun s hs => Function.invFunOn_mem (hr hs)
  have g2 : ∀ s ∈ Sig m, l (g s) = s := fun s hs => Function.invFunOn_eq (hr hs)
  have g3 : ∀ f ∈ As χ, g (l f) = f := fun f hf => hi (Function.invFunOn_mem ⟨f, hf, rfl⟩) hf (Function.invFunOn_eq ⟨f, hf, rfl⟩)
  have g4 : ContinuousOn g (Sig m) := fun s hs => by
    have h1 : map l (𝓝 (g s)) = 𝓝 s := by
      have h2 : AnalyticAt ℂ l (g s) := DifferentiableOn.analyticAt (fun f hf => (L.der f hf).differentiableAt.differentiableWithinAt) (As_open.mem_nhds (g1 s hs))
      have h3 := h2.hasStrictDerivAt.map_nhds_eq (by
        rw [(L.der _ (g1 s hs)).deriv]
        intro h4
        have h5 := lder_pos r hω hm E N D L (g1 s hs)
        rw [h4] at h5; exact lt_irrefl _ h5)
      rwa [g2 s hs] at h3
    refine ContinuousAt.continuousWithinAt ?_
    show Tendsto g (𝓝 s) (𝓝 (g s))
    rw [← h1, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [As_open.mem_nhds (g1 s hs)] with f hf using (g3 f hf).symm
  refine ⟨fun s => zz χ w b ω (g s), zz_cont.comp_continuousOn g4, fun s hs => ⟨zz_tube r hω (g1 s hs).1 (g1 s hs).2, L.nb _ (g1 s hs), ?_⟩, fun x => ?_⟩
  · have h1 := L.ex _ (g1 s hs)
    rw [g2 s hs] at h1
    rw [h1, div_mul_cancel₀ _ (L.nb _ (g1 s hs))]
  · have hx := real_Sig m x
    have h1 : (starRingEnd ℂ) (g x) = g x := hi (As_conj (g1 _ hx)) (g1 _ hx) (by rw [L.conj _ (g1 _ hx), g2 _ hx, Complex.conj_ofReal])
    have h2 : g x = (((g x).re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 h1).symm
    refine ⟨fun i => (zz χ w b ω ((g x).re : ℂ) i).re, ?_, ?_⟩
    · have h3 := zz_tube r hω (g1 _ hx).1 (g1 _ hx).2
      rw [h2, zz_real r hω] at h3
      exact re2c_tube.1 h3
    · show zz χ w b ω (g x) = _
      conv_lhs => rw [h2]
      exact zz_real r hω _

end Nu

end RK2M
