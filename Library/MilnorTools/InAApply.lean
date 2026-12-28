/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.SmulRealNorm
import Library.MilnorTools.DenseRr
import Library.MilnorTools.SecOConvex
import Library.MilnorTools.SeedAt
import Library.MilnorTools.AtOfLnk
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The fibre coordinate at a point of a ray, with one number `K`

HAND PROOF. `z` is a point where exactly the roots without the node `i` vanish, `p = (p_c)` are the local forms of the components of the diagram without `i`, and `ξ` is a holomorphic section of `p` with `ξ(0) = z`. A solution is a solution of the flat equation of level `m`; near a regular point each covector is the derivative of a solution (`sol_ex`).
(1) Let `Y` be the inverse of the chart `(p, l)`, `l` a linear form with `l(z) = 1`. For a solution `f` let `D_f` be the derivative of `f ∘ Y` along the fibre. The functions `g ∘ p` that are solutions have `D = 0`, and they have enough derivatives to show that the vector in the derivative of `D_f` is tangent to the fibre. So `dD_f = D_f θ` with one form `θ` for all `f` (`dd_th`).
(2) `th_sym`, `lam_ex`: `θ` is closed at regular points, because the second derivative of a `D_f ≠ 0` is symmetric, and everywhere by continuity. On a convex set it has a primitive `Λ`, and `D_f = K e^Λ` near each regular point, `K` a number (`dd_lam`).
(3) `tau` is the integral of `e^Λ` along the fibre from the section. Its derivative along the fibre is `e^Λ ≠ 0`, so `(p, tau)` is a chart (`dtau`, `chart`). By (2), `f = K tau + f ∘ ξ ∘ p` near the section, and by analytic continuation along the connected fibre the right side stays in the real form (`cls`, `tube`).
(4) `TD.inv`: a symmetry of the data keeps `θ`, so it keeps `Λ` and `tau`. `td_ex`, `hyp`, `tests`, `reg_near`: the data exist near `z`, by the inverse function theorem and with sums of solutions of the components as test functions. `z_eq`, `stab`, `eqv`: `z` is a multiple of the weight of `i`, its stabilizer is the parabolic subgroup without `i`, and this subgroup acts on the components. `tau_ex` collects this.
(5) `eulerP`, `scale`, `pwF`: on the path where the component `c` of `u` is multiplied by `e^(s/κ_c)` the period maps are multiplied by `e^s`, and by `sclA` so is the term `t_A` of a facet.
(6) `oneK`: along this path the facet germ `φ = k + i t_A` satisfies `φ' = φ - K c D` with a number `K` that is locally constant, so constant. For `s → -∞`, `φ → 1` and `D → d ≠ 0`, so `φ'` has the limit `1 - K c d`, and this limit must be `0` (`lim0`). So `K = 1/(c d)` for all facets and all `u`. `unitProof_TAUK`: thus `g = K T + g ∘ ξ ∘ p` holds with one and the same `K`.
`conn` (an open convex set without finitely many complex hyperplanes is connected) and `est` (an estimate for the equation in (6)) are used by other files.

FIDELITY. This is a support file. It states no printed result.
-/

section Part_TAU1

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace TAU

open LF (RS Rg IsSl OP)

variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ}

/-- each covector is the derivative of a solution -/
theorem sol_ex (H : RS a v s h) {x : E} (hx : x ∈ Rg a) (θ₀ : E →L[ℂ] ℂ) : ∃ f, IsSl a v h f x ∧ fderiv ℂ f x = θ₀ := by
  have hU : LF.Cn a x ∈ 𝓝 x := (LF.Cn_open x).mem_nhds (LF.Cn_of hx fun i => by simpa using hx i)
  obtain ⟨θ, h1, h2⟩ := LF.fl_ex H (LF.Cn_open x) (LF.Cn_convex x) (LF.Cn_reg x) (mem_of_mem_nhds hU) θ₀
  refine ⟨_, LF.sl_of_fl H (θ := θ) (by filter_upwards [hU] with y hy using ⟨LF.Cn_reg x hy, h2 y hy⟩), ?_⟩
  rw [((h2 x (mem_of_mem_nhds hU)).prim H hx).fderiv, h1]

/-- **the fibre data**: `Y` = the inverse of `(P, ℓ)` on an open convex set `S`, `P` with the test functions: each covector of `U` is the derivative of a function `g` such that `g ∘ P` is a solution -/
structure YD (a : ι → E →L[ℂ] ℂ) (v : ι → E) (h : ℝ) (P : E → U) (l : E →L[ℂ] ℂ) (S : Set (U × ℂ)) (Y : U × ℂ → E) : Prop where
  op : IsOpen S
  cx : Convex ℝ S
  an : ∀ w ∈ S, AnalyticAt ℂ Y w
  aP : ∀ w ∈ S, AnalyticAt ℂ P (Y w)
  pY : ∀ w ∈ S, P (Y w) = w.1
  lY : ∀ w ∈ S, l (Y w) = w.2
  yX : ∀ w ∈ S, ∀ᶠ x in 𝓝 (Y w), Y (P x, l x) = x
  far : ∀ w ∈ S, ∀ i, l (v i) ≠ 0 → a i (Y w) ≠ 0
  tst : ∀ w ∈ S, Y w ∈ Rg a → ∀ θ₀ : U →L[ℂ] ℂ, ∃ g : U → ℂ, AnalyticAt ℂ g w.1 ∧ fderiv ℂ g w.1 = θ₀ ∧ IsSl a v h (fun y => g (P y)) (Y w)
  den : S ⊆ closure (S ∩ {w | Y w ∈ Rg a})

variable {P : E → U} {l : E →L[ℂ] ℂ} {S : Set (U × ℂ)} {Y : U × ℂ → E}

/-- the tangent vector of the fibre -/
noncomputable def ZZ (Y : U × ℂ → E) (w : U × ℂ) : E := fderiv ℂ Y w (0, 1)

/-- the form `θ` -/
noncomputable def th (a : ι → E →L[ℂ] ℂ) (v : ι → E) (l : E →L[ℂ] ℂ) (Y : U × ℂ → E) (w : U × ℂ) : U × ℂ →L[ℂ] ℂ :=
  ∑ i, ((1 / 2 : ℂ) * l (v i) * (a i (Y w))⁻¹ * a i (ZZ Y w)) • ((a i).comp (fderiv ℂ Y w))

/-- the derivative of `f` along the fibre -/
noncomputable def DD (Y : U × ℂ → E) (f : E → ℂ) (w : U × ℂ) : ℂ := fderiv ℂ (fun w => f (Y w)) w (0, 1)

section A

variable (D : YD a v h P l S Y)

include D

theorem YD.zan {w : U × ℂ} (hw : w ∈ S) : AnalyticAt ℂ (ZZ Y) w := (ContinuousLinearMap.apply ℂ E ((0, 1) : U × ℂ)).analyticAt _ |>.comp (D.an w hw).fderiv

theorem YD.lZ {w : U × ℂ} (hw : w ∈ S) : l (ZZ Y w) = 1 := by
  have h1 : (fun w => l (Y w)) =ᶠ[𝓝 w] fun w => w.2 := by filter_upwards [D.op.mem_nhds hw] with w hw using D.lY w hw
  have h2 : HasFDerivAt (fun w => l (Y w)) (l.comp (fderiv ℂ Y w)) w := l.hasFDerivAt.comp w (D.an w hw).differentiableAt.hasFDerivAt
  have h3 := (h2.congr_of_eventuallyEq h1.symm).unique (hasFDerivAt_snd (𝕜 := ℂ) (p := w))
  exact congrArg (fun L : U × ℂ →L[ℂ] ℂ => L (0, 1)) h3

theorem YD.dlZ {w : U × ℂ} (hw : w ∈ S) (η : U × ℂ) : l (fderiv ℂ (ZZ Y) w η) = 0 := by
  have h1 : (fun w => l (ZZ Y w)) =ᶠ[𝓝 w] fun _ => 1 := by filter_upwards [D.op.mem_nhds hw] with w hw using D.lZ hw
  have h2 : HasFDerivAt (fun w => l (ZZ Y w)) (l.comp (fderiv ℂ (ZZ Y) w)) w := l.hasFDerivAt.comp w (D.zan hw).differentiableAt.hasFDerivAt
  have h3 := (h2.congr_of_eventuallyEq h1.symm).unique (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) w)
  exact congrArg (fun L : U × ℂ →L[ℂ] ℂ => L η) h3

/-- a vector with `dP = 0` is a multiple of the tangent vector -/
theorem YD.ker {w : U × ℂ} (hw : w ∈ S) {N : E} (hN : fderiv ℂ P (Y w) N = 0) : N = l N • ZZ Y w := by
  have hP := (D.aP w hw).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun x => (P x, l x)) ((fderiv ℂ P (Y w)).prod l) (Y w) := hP.prodMk l.hasFDerivAt
  have e : ((P (Y w), l (Y w)) : U × ℂ) = w := by rw [D.pY w hw, D.lY w hw]
  have h2 : HasFDerivAt Y (fderiv ℂ Y w) (P (Y w), l (Y w)) := by rw [e]; exact (D.an w hw).differentiableAt.hasFDerivAt
  have h3 := (h2.comp (Y w) h1).congr_of_eventuallyEq (show (fun x : E => x) =ᶠ[𝓝 (Y w)] _ from (D.yX w hw).mono fun x hx => hx.symm)
  have h4 := congrArg (fun L : E →L[ℂ] E => L N) (h3.unique (hasFDerivAt_id (Y w)))
  have h5 : fderiv ℂ Y w (fderiv ℂ P (Y w) N, l N) = N := h4
  rw [hN] at h5
  rw [← h5, show ((0 : U), l N) = l N • ((0 : U), (1 : ℂ)) by simp, map_smul]
  have h6 : l (l N • fderiv ℂ Y w (0, 1)) = l N := by rw [map_smul, show l (fderiv ℂ Y w (0, 1)) = 1 from D.lZ hw, smul_eq_mul, mul_one]
  rw [h6]; rfl

theorem YD.dd_near {f : E → ℂ} {w : U × ℂ} (hw : w ∈ S) (hf : AnalyticAt ℂ f (Y w)) : ∀ᶠ w' in 𝓝 w, DD Y f w' = fderiv ℂ f (Y w') (ZZ Y w') := by
  filter_upwards [D.op.mem_nhds hw, (D.an w hw).continuousAt.eventually hf.eventually_analyticAt] with w' h1 h2
  have h3 := h2.differentiableAt.hasFDerivAt.comp w' (D.an w' h1).differentiableAt.hasFDerivAt
  unfold DD; rw [show (fun w => f (Y w)) = f ∘ Y from rfl, h3.fderiv]; rfl

theorem YD.dd_an {f : E → ℂ} {w : U × ℂ} (hw : w ∈ S) (hf : AnalyticAt ℂ f (Y w)) : AnalyticAt ℂ (DD Y f) w :=
  (ContinuousLinearMap.apply ℂ ℂ ((0, 1) : U × ℂ)).analyticAt _ |>.comp (AnalyticAt.comp (g := f) (f := Y) hf (D.an w hw)).fderiv

/-- the derivative of `D_f`, before the reduction -/
theorem YD.dd_der {f : E → ℂ} {w : U × ℂ} (hw : w ∈ S) (hf : IsSl a v h f (Y w)) (η : U × ℂ) :
    fderiv ℂ (DD Y f) w η = fderiv ℂ f (Y w) (OP a v Finset.univ (Y w) (fderiv ℂ Y w η) (ZZ Y w) + fderiv ℂ (ZZ Y) w η) := by
  have h1 : DD Y f =ᶠ[𝓝 w] fun w' => fderiv ℂ f (Y w') (ZZ Y w') := D.dd_near hw hf.1
  have h2 : HasFDerivAt (fun w' => fderiv ℂ f (Y w')) ((fderiv ℂ (fderiv ℂ f) (Y w)).comp (fderiv ℂ Y w)) w := hf.1.fderiv.differentiableAt.hasFDerivAt.comp w (D.an w hw).differentiableAt.hasFDerivAt
  have h3 := h2.clm_apply (D.zan hw).differentiableAt.hasFDerivAt
  rw [h1.fderiv_eq, h3.fderiv, map_add]
  have h4 := (hf.2.self_of_nhds.1 (fderiv ℂ Y w η) (ZZ Y w))
  have h5 : fderiv ℂ (fun x => fderiv ℂ f x (ZZ Y w)) (Y w) (fderiv ℂ Y w η) = fderiv ℂ (fderiv ℂ f) (Y w) (fderiv ℂ Y w η) (ZZ Y w) := by
    have := (hf.1.fderiv.differentiableAt.hasFDerivAt (x := Y w)).clm_apply (hasFDerivAt_const (ZZ Y w) (Y w))
    rw [this.fderiv]; simp
  rw [LF.OP_app, ← h4, h5]
  simp [add_comm]

/-- **`dD_f = D_f θ`** at the points of the fibres that are on no mirror -/
theorem YD.dd_th {f : E → ℂ} {w : U × ℂ} (hw : w ∈ S) (hr : Y w ∈ Rg a) (hf : IsSl a v h f (Y w)) : fderiv ℂ (DD Y f) w = DD Y f w • th a v l Y w := by
  refine ContinuousLinearMap.ext fun η => ?_
  set N : E := OP a v Finset.univ (Y w) (fderiv ℂ Y w η) (ZZ Y w) + fderiv ℂ (ZZ Y) w η with hN
  have h1 : fderiv ℂ P (Y w) N = 0 := by
    by_contra hne
    obtain ⟨θ₀, h2⟩ : ∃ θ₀ : U →L[ℂ] ℂ, θ₀ (fderiv ℂ P (Y w) N) ≠ 0 := by
      obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.2 hne)
      exact ⟨g, fun h => hne (norm_eq_zero.1 (RCLike.ofReal_eq_zero.1 (hg.symm.trans h)))⟩
    obtain ⟨g, g1, g2, g3⟩ := D.tst w hw hr θ₀
    have h3 := D.dd_der hw g3 η
    have h4 : DD Y (fun y => g (P y)) =ᶠ[𝓝 w] fun _ => 0 := by
      have h5 : ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ g w'.1 := (continuous_fst.tendsto w).eventually g1.eventually_analyticAt
      filter_upwards [D.op.eventually_mem hw, h5] with w' h6 h7
      have h8 : (fun w => g (P (Y w))) =ᶠ[𝓝 w'] fun w => g w.1 := by filter_upwards [D.op.mem_nhds h6] with w'' h'' using by rw [D.pY w'' h'']
      unfold DD; rw [h8.fderiv_eq]
      have h9 := h7.differentiableAt.hasFDerivAt.comp w' (hasFDerivAt_fst (𝕜 := ℂ) (p := w'))
      rw [show (fun w : U × ℂ => g w.1) = g ∘ Prod.fst from rfl, h9.fderiv]; simp
    rw [h4.fderiv_eq] at h3
    have h10 : fderiv ℂ (fun y => g (P y)) (Y w) = θ₀.comp (fderiv ℂ P (Y w)) := by
      have k1 : HasFDerivAt g θ₀ (P (Y w)) := by rw [D.pY w hw, ← g2]; exact g1.differentiableAt.hasFDerivAt
      exact (k1.comp (Y w) (D.aP w hw).differentiableAt.hasFDerivAt).fderiv
    rw [h10] at h3
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at h3
    exact h2 h3.symm
  have h2 := D.ker hw h1
  have h3 : l N = th a v l Y w η := by
    rw [hN, map_add, D.dlZ hw, add_zero, LF.OP_app, Finset.mul_sum]
    unfold th
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring
  rw [D.dd_der hw hf, ← hN, h2, map_smul, h3, ← (D.dd_near hw hf.1).self_of_nhds]
  simp [mul_comm]

theorem YD.th_an {w : U × ℂ} (hw : w ∈ S) : AnalyticAt ℂ (th a v l Y) w := by
  unfold th
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  by_cases hi : l (v i) = 0
  · rw [show (fun w => ((1 / 2 : ℂ) * l (v i) * (a i (Y w))⁻¹ * a i (ZZ Y w)) • ((a i).comp (fderiv ℂ Y w))) = fun _ => 0 from funext fun w => by rw [hi, mul_zero, zero_mul, zero_mul]; exact ContinuousLinearMap.ext fun η => zero_mul (a i (fderiv ℂ Y w η))]; exact analyticAt_const
  · have h1 : AnalyticAt ℂ (fun w => a i (Y w)) w := ((a i).analyticAt _).comp (D.an w hw)
    have h2 : AnalyticAt ℂ (fun w => a i (ZZ Y w)) w := ((a i).analyticAt _).comp (D.zan hw)
    have h3 : AnalyticAt ℂ (fun w => (a i).comp (fderiv ℂ Y w)) w := ((ContinuousLinearMap.compL ℂ (U × ℂ) E ℂ (a i)).analyticAt _).comp (D.an w hw).fderiv
    exact ((analyticAt_const.mul (h1.inv (D.far w hw i hi))).mul h2).smul h3

/-- **`θ` is closed** -/
theorem YD.th_sym (H : RS a v s h) {w : U × ℂ} (hw : w ∈ S) (η η' : U × ℂ) : fderiv ℂ (th a v l Y) w η η' = fderiv ℂ (th a v l Y) w η' η := by
  have key : ∀ w ∈ S ∩ {w | Y w ∈ Rg a}, fderiv ℂ (th a v l Y) w η η' = fderiv ℂ (th a v l Y) w η' η := by
    rintro w ⟨hw, hr⟩
    obtain ⟨f, hf, hf2⟩ := sol_ex H hr l
    have h0 : DD Y f w ≠ 0 := by rw [(D.dd_near hw hf.1).self_of_nhds, hf2, D.lZ hw]; exact one_ne_zero
    have hda := D.dd_an hw hf.1
    have h1 : fderiv ℂ (DD Y f) =ᶠ[𝓝 w] fun w' => DD Y f w' • th a v l Y w' := by
      have k1 : ∀ᶠ y in 𝓝 (Y w), IsSl a v h f y := by
        filter_upwards [hf.1.eventually_analyticAt, hf.2.eventually_nhds] with y y1 y2 using ⟨y1, y2⟩
      filter_upwards [D.op.mem_nhds hw, (D.an w hw).continuousAt.eventually k1, (D.an w hw).continuousAt.eventually (LF.Rg_open.mem_nhds hr)] with w' a1 a2 a3 using D.dd_th a1 a3 a2
    have h2 : fderiv ℂ (fun w' => DD Y f w' • th a v l Y w') w = _ := ((hda.differentiableAt.hasFDerivAt).smul (D.th_an hw).differentiableAt.hasFDerivAt).fderiv
    have h3 : IsSymmSndFDerivAt ℂ (DD Y f) w := hda.contDiffAt.isSymmSndFDerivAt_of_omega
    have h4 := h3 η η'
    rw [h1.fderiv_eq, h2, D.dd_th hw hr hf] at h4
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at h4
    exact mul_left_cancel₀ h0 (by linear_combination h4)
  have hc : ∀ η η', ContinuousAt (fun w => fderiv ℂ (th a v l Y) w η η') w := fun η η' =>
    ((D.th_an hw).fderiv.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have h1 : (0 : ℂ) = fderiv ℂ (th a v l Y) w η η' - fderiv ℂ (th a v l Y) w η' η := by
    have k1 : ContinuousWithinAt (fun w => fderiv ℂ (th a v l Y) w η η' - fderiv ℂ (th a v l Y) w η' η) (S ∩ {w | Y w ∈ Rg a}) w := ((hc η η').sub (hc η' η)).continuousWithinAt
    have k2 := k1.mem_closure (t := {0}) (D.den hw) fun w' h' => sub_eq_zero.2 (key w' h')
    rw [closure_singleton] at k2; exact (mem_singleton_iff.1 k2).symm
  exact sub_eq_zero.1 h1.symm

/-- the primitive `Λ` of `θ` -/
theorem YD.lam_ex (H : RS a v s h) {w₀ : U × ℂ} (hw₀ : w₀ ∈ S) : ∃ Λ : U × ℂ → ℂ, Λ w₀ = 0 ∧ ∀ w ∈ S, HasFDerivAt Λ (th a v l Y w) w := by
  obtain ⟨f, hf⟩ := D.cx.exists_forall_hasFDerivAt_of_fderiv_symmetric (𝕜 := ℂ) D.op (ω := th a v l Y) (fun w hw => ((D.th_an hw).differentiableAt.restrictScalars ℝ).differentiableWithinAt) (fun w hw x y => by
    rw [((D.th_an hw).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]; exact D.th_sym H hw x y)
  exact ⟨fun w => f w - f w₀, sub_self _, fun w hw => (hf w hw).sub_const _⟩

/-- `D_f = K e^Λ` near a regular point -/
theorem YD.dd_lam {Λ : U × ℂ → ℂ} (hΛ : ∀ w ∈ S, HasFDerivAt Λ (th a v l Y w) w) {f : E → ℂ} {w : U × ℂ} (hw : w ∈ S) (hr : Y w ∈ Rg a) (hf : IsSl a v h f (Y w)) : ∃ K : ℂ, ∀ᶠ w' in 𝓝 w, DD Y f w' = K * Complex.exp (Λ w') := by
  have k1 : ∀ᶠ y in 𝓝 (Y w), IsSl a v h f y := by
    filter_upwards [hf.1.eventually_analyticAt, hf.2.eventually_nhds] with y y1 y2 using ⟨y1, y2⟩
  have k2 : ∀ᶠ w' in 𝓝 w, w' ∈ S ∧ IsSl a v h f (Y w') ∧ Y w' ∈ Rg a := by
    filter_upwards [D.op.mem_nhds hw, (D.an w hw).continuousAt.eventually k1, (D.an w hw).continuousAt.eventually (LF.Rg_open.mem_nhds hr)] with w' a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨r, hr0, hb⟩ := Metric.eventually_nhds_iff_ball.1 k2
  have k3 : ∀ w' ∈ Metric.ball w r, HasFDerivWithinAt (fun w' => DD Y f w' * Complex.exp (-Λ w')) (0 : U × ℂ →L[ℂ] ℂ) (Metric.ball w r) w' := fun w' h' => by
    obtain ⟨a1, a2, a3⟩ := hb w' h'
    have b1 := (D.dd_an a1 a2.1).differentiableAt.hasFDerivAt
    rw [D.dd_th a1 a3 a2] at b1
    refine ((b1.mul (hΛ w' a1).neg.cexp).congr_fderiv ?_).hasFDerivWithinAt
    refine ContinuousLinearMap.ext fun η => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, smul_eq_mul]
    ring
  refine ⟨DD Y f w * Complex.exp (-Λ w), ?_⟩
  filter_upwards [Metric.ball_mem_nhds w hr0] with w' h'
  have k4 := (convex_ball w r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (fun w' h' => (k3 w' h').differentiableWithinAt) (fun w' h' => (k3 w' h').fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt h')) (Metric.mem_ball_self hr0) h'
  have k5 : DD Y f w' * Complex.exp (-Λ w') = DD Y f w * Complex.exp (-Λ w) := k4.symm
  rw [← k5, mul_assoc, ← Complex.exp_add]; simp

end A

end TAU

end Part_TAU1

section Part_TAU2

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace TAU

open LF (RS Rg IsSl OP)

/-- a property that is locally constant on an open connected set -/
theorem lc {X : Type} [TopologicalSpace X] {Q : Set X} (hQ : IsOpen Q) (hc : IsPreconnected Q) {p : X → Prop} (h : ∀ t ∈ Q, ∃ N ∈ 𝓝 t, ∀ t₁ ∈ N ∩ Q, ∀ t₂ ∈ N ∩ Q, p t₁ → p t₂) {t₀ : X} (h₀ : t₀ ∈ Q) (hp : p t₀) :
    ∀ t ∈ Q, p t := by
  have key : ∀ t ∈ Q, ∃ N ∈ 𝓝 t, N ⊆ Q ∧ ∀ t₁ ∈ N, ∀ t₂ ∈ N, p t₁ → p t₂ := fun t ht => by
    obtain ⟨N, h1, h2⟩ := h t ht
    exact ⟨N ∩ Q, inter_mem h1 (hQ.mem_nhds ht), inter_subset_right, h2⟩
  by_contra hne; push Not at hne
  obtain ⟨t₁, h1, h2⟩ := hne
  obtain ⟨t, ht, ⟨-, a1⟩, -, a2⟩ := hc {t | t ∈ Q ∧ p t} {t | t ∈ Q ∧ ¬ p t} (isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨N, n1, n2, n3⟩ := key t ht.1
      filter_upwards [n1] with t' h' using ⟨n2 h', n3 t (mem_of_mem_nhds n1) t' h' ht.2⟩) (isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨N, n1, n2, n3⟩ := key t ht.1
      filter_upwards [n1] with t' h' using ⟨n2 h', fun h => ht.2 (n3 t' h' t (mem_of_mem_nhds n1) h)⟩)
    (fun t ht => by by_cases hh : p t; exacts [Or.inl ⟨ht, hh⟩, Or.inr ⟨ht, hh⟩]) ⟨t₀, h₀, h₀, hp⟩ ⟨t₁, h1, h1, h2⟩
  exact a2 a1

section T

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

/-- the primitive along the second factor -/
noncomputable def TT (g : U × ℂ → ℂ) (w : U × ℂ) : ℂ := ∫ r in (0 : ℝ)..1, (w.2 - 1) * g (w.1, 1 + (r : ℂ) * (w.2 - 1))

theorem seg {Q : Set ℂ} (hc : Convex ℝ Q) (h1 : (1 : ℂ) ∈ Q) {t : ℂ} (ht : t ∈ Q) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 1 + (r : ℂ) * (t - 1) ∈ Q := by
  have := hc h1 ht (a := 1 - r) (b := r) (by linarith [hr.2]) hr.1 (by ring)
  convert this using 1
  simp only [Complex.real_smul]; push_cast; ring

theorem TT_diff {V : Set U} {Q : Set ℂ} (hV : IsOpen V) (hQ : IsOpen Q) (hc : Convex ℝ Q) (h1 : (1 : ℂ) ∈ Q) {g : U × ℂ → ℂ} (hg : DifferentiableOn ℂ g (V ×ˢ Q)) {C : ℝ} (hC : ∀ w ∈ V ×ˢ Q, ‖g w‖ ≤ C) (hb : Bornology.IsBounded Q) :
    DifferentiableOn ℂ (TT g) (V ×ˢ Q) := by
  obtain ⟨A, hA⟩ := hb.exists_norm_le
  have hC0 : 0 ≤ C ∨ V = ∅ := by
    rcases V.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · exact Or.inr h
    · exact Or.inl ((norm_nonneg _).trans (hC (u, 1) ⟨hu, h1⟩))
  rcases hC0 with hC0 | rfl
  swap
  · intro w hw; exact absurd hw.1 (by simp)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 1 h1)
  have hm : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ w ∈ V ×ˢ Q, (w.1, 1 + (r : ℂ) * (w.2 - 1)) ∈ V ×ˢ Q := fun r hr w hw => ⟨hw.1, seg hc h1 hw.2 ⟨hr.1.le, hr.2⟩⟩
  refine (HOLX.int_hol (F := ℂ) (P := U × ℂ) (S := V ×ˢ Q) (D := {(0 : ℝ)}) (h := fun _ r w => (w.2 - 1) * g (w.1, 1 + (r : ℂ) * (w.2 - 1))) (C := (A + 1) * C) (hV.prod hQ) ?_ ?_ ?_).2 0 rfl
  · refine ContinuousOn.mul (by fun_prop) ?_
    exact hg.continuousOn.comp (f := fun q : ℝ × ℝ × U × ℂ => (q.2.2.1, 1 + (q.2.1 : ℂ) * (q.2.2.2 - 1))) (by fun_prop) fun q hq => hm q.2.1 hq.2.1 q.2.2 hq.2.2
  · intro _ _ r hr
    refine DifferentiableOn.mul (by fun_prop) ?_
    exact hg.comp (f := fun w : U × ℂ => (w.1, 1 + (r : ℂ) * (w.2 - 1))) (by fun_prop) fun w hw => hm r hr w hw
  · intro _ _ r hr w hw
    rw [norm_mul]
    refine mul_le_mul ?_ (hC _ (hm r hr w hw)) (norm_nonneg _) (by linarith)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hA w.2 hw.2])

theorem TT_der {V : Set U} {Q : Set ℂ} (hQ : IsOpen Q) (hc : Convex ℝ Q) (h1 : (1 : ℂ) ∈ Q) {g : U × ℂ → ℂ} (hg : DifferentiableOn ℂ g (V ×ˢ Q)) {w : U × ℂ} (hw : w ∈ V ×ˢ Q) :
    HasDerivAt (fun t => TT g (w.1, t)) (g w) w.2 := by
  have hd : DifferentiableOn ℂ (fun t => g (w.1, t)) Q := hg.comp (f := fun t : ℂ => (w.1, t)) (by fun_prop) fun t ht => ⟨hw.1, ht⟩
  obtain ⟨G, hG⟩ := hc.exists_forall_hasDerivWithinAt (𝕜 := ℂ) hd
  have hG' : ∀ t ∈ Q, HasDerivAt G (g (w.1, t)) t := fun t ht => (hG t ht).hasDerivAt (hQ.mem_nhds ht)
  have key : ∀ t ∈ Q, TT g (w.1, t) = G t - G 1 := fun t ht => by
    have k1 : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => G (1 + (r : ℂ) * (t - 1))) ((t - 1) * g (w.1, 1 + (r : ℂ) * (t - 1))) r := fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      have k2 := hG' _ (seg hc h1 ht hr)
      have k3 : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * (t - 1)) (t - 1) r := by
        have := ((hasDerivAt_id r).ofReal_comp.mul_const (t - 1)).const_add 1
        simpa using this
      have k4 := k2.comp_of_eq r k3 rfl
      rw [mul_comm]; exact k4
    have k5 : IntervalIntegrable (fun r : ℝ => (t - 1) * g (w.1, 1 + (r : ℂ) * (t - 1))) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hd.continuousOn.comp (f := fun r : ℝ => 1 + (r : ℂ) * (t - 1)) (by fun_prop) fun r hr => seg hc h1 ht hr)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt k1 k5
    unfold TT; rw [this]; simp
  refine ((hG' w.2 hw.2).sub_const (G 1)).congr_of_eventuallyEq ?_
  filter_upwards [hQ.mem_nhds hw.2] with t ht using key t ht

end T

end TAU

end Part_TAU2

section Part_TAU3

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace TAU

open LF (RS Rg IsSl OP)

variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {P : E → U} {l : E →L[ℂ] ℂ} {V : Set U} {Q : Set ℂ} {Y : U × ℂ → E} {Λ : U × ℂ → ℂ} {ξ : U → E}

/-- the fibre coordinate -/
noncomputable def tau (P : E → U) (l : E →L[ℂ] ℂ) (Λ : U × ℂ → ℂ) (ξ : U → E) (x : E) : ℂ := TT (fun w => Complex.exp (Λ w)) (P x, l x) - TT (fun w => Complex.exp (Λ w)) (P x, l (ξ (P x)))

/-- the data on a product `V × Q` with a primitive `Λ` of `θ` and the section `ξ` -/
structure TD (a : ι → E →L[ℂ] ℂ) (v : ι → E) (h : ℝ) (P : E → U) (l : E →L[ℂ] ℂ) (V : Set U) (Q : Set ℂ) (Y : U × ℂ → E) (Λ : U × ℂ → ℂ) (ξ : U → E) : Prop where
  D : YD a v h P l (V ×ˢ Q) Y
  oV : IsOpen V
  oQ : IsOpen Q
  cQ : Convex ℝ Q
  bQ : Bornology.IsBounded Q
  oneQ : (1 : ℂ) ∈ Q
  zV : (0 : U) ∈ V
  lam : ∀ w ∈ V ×ˢ Q, HasFDerivAt Λ (th a v l Y w) w
  bd : ∃ C : ℝ, ∀ w ∈ V ×ˢ Q, ‖Complex.exp (Λ w)‖ ≤ C
  xan : ∀ u ∈ V, AnalyticAt ℂ ξ u
  xQ : ∀ u ∈ V, l (ξ u) ∈ Q
  xY : ∀ u ∈ V, Y (u, l (ξ u)) = ξ u
  x0 : l (ξ 0) = 1
  rg : ∀ u ∈ V, ∀ t ∈ Q, ∀ t' ∈ Q, Y (u, t) ∈ Rg a → Y (u, t') ∈ Rg a

section A

variable (X : TD a v h P l V Q Y Λ ξ)

include X

theorem TD.xP {u : U} (hu : u ∈ V) : P (ξ u) = u := by rw [← X.xY u hu, X.D.pY _ ⟨hu, X.xQ u hu⟩]

theorem TD.gd : DifferentiableOn ℂ (fun w => Complex.exp (Λ w)) (V ×ˢ Q) := fun w hw => ((X.lam w hw).cexp).differentiableAt.differentiableWithinAt

theorem TD.Tan {w : U × ℂ} (hw : w ∈ V ×ˢ Q) : AnalyticAt ℂ (TT fun w => Complex.exp (Λ w)) w := by
  obtain ⟨C, hC⟩ := X.bd
  exact CLSOL.AN.analyticAt_fd (TT_diff X.oV X.oQ X.cQ X.oneQ X.gd hC X.bQ) ((X.oV.prod X.oQ).mem_nhds hw)

/-- `T(u, l ξ(u))` -/
theorem TD.Txan {u : U} (hu : u ∈ V) : AnalyticAt ℂ (fun u => TT (fun w => Complex.exp (Λ w)) (u, l (ξ u))) u :=
  AnalyticAt.comp (f := fun u => (u, l (ξ u))) (X.Tan ⟨hu, X.xQ u hu⟩) (AnalyticAt.prod analyticAt_id ((l.analyticAt _).comp (X.xan u hu)))

theorem TD.tauY {w : U × ℂ} (hw : w ∈ V ×ˢ Q) : tau P l Λ ξ (Y w) = TT (fun w => Complex.exp (Λ w)) w - TT (fun w => Complex.exp (Λ w)) (w.1, l (ξ w.1)) := by
  unfold tau; rw [X.D.pY w hw, X.D.lY w hw]

theorem TD.tau_an {w : U × ℂ} (hw : w ∈ V ×ˢ Q) : AnalyticAt ℂ (tau P l Λ ξ) (Y w) := by
  have hP := X.D.aP w hw
  have e1 := X.D.pY w hw
  have e2 := X.D.lY w hw
  refine AnalyticAt.sub ?_ ?_
  · exact AnalyticAt.comp (f := fun x => (P x, l x)) (by rw [e1, e2]; exact X.Tan hw) (AnalyticAt.prod hP (l.analyticAt _))
  · exact AnalyticAt.comp (g := fun u => TT (fun w => Complex.exp (Λ w)) (u, l (ξ u))) (f := P) (by rw [e1]; exact X.Txan hw.1) hP

theorem TD.tau_x {u : U} (hu : u ∈ V) : tau P l Λ ξ (ξ u) = 0 := by unfold tau; rw [X.xP hu, sub_self]

/-- `dτ(Z) = e^Λ` -/
theorem TD.dtau {w : U × ℂ} (hw : w ∈ V ×ˢ Q) : fderiv ℂ (tau P l Λ ξ) (Y w) (ZZ Y w) = Complex.exp (Λ w) := by
  have h1 := (X.tau_an hw).differentiableAt.hasFDerivAt.comp w (X.D.an w hw).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => ((w.1, t) : U × ℂ)) (0, 1) w.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h3 : HasDerivAt (fun t : ℂ => tau P l Λ ξ (Y (w.1, t))) (fderiv ℂ (tau P l Λ ξ) (Y w) (ZZ Y w)) w.2 := h1.comp_hasDerivAt (x := w.2) (f := fun t => (w.1, t)) h2
  have h4 : HasDerivAt (fun t : ℂ => tau P l Λ ξ (Y (w.1, t))) (Complex.exp (Λ w)) w.2 := by
    refine ((TT_der X.oQ X.cQ X.oneQ X.gd hw).sub_const (TT (fun w => Complex.exp (Λ w)) (w.1, l (ξ w.1)))).congr_of_eventuallyEq ?_
    filter_upwards [X.oQ.mem_nhds hw.2] with t ht using X.tauY (w := (w.1, t)) ⟨hw.1, ht⟩
  exact h3.unique h4

/-- **`(P, τ)` is a chart** -/
theorem TD.chart {w : U × ℂ} (hw : w ∈ V ×ˢ Q) : ∃ L : E ≃L[ℂ] U × ℂ, HasStrictFDerivAt (fun x => (P x, tau P l Λ ξ x)) (L : E →L[ℂ] U × ℂ) (Y w) := by
  have hP := X.D.aP w hw
  have hτ := X.tau_an hw
  set M : E →L[ℂ] U × ℂ := (fderiv ℂ P (Y w)).prod (fderiv ℂ (tau P l Λ ξ) (Y w)) with hM
  have hd : HasStrictFDerivAt (fun x => (P x, tau P l Λ ξ x)) M (Y w) := hP.hasStrictFDerivAt.prodMk hτ.hasStrictFDerivAt
  have hPY : ∀ η, fderiv ℂ P (Y w) (fderiv ℂ Y w η) = η.1 := fun η => by
    have k1 := hP.differentiableAt.hasFDerivAt.comp w (X.D.an w hw).differentiableAt.hasFDerivAt
    have k2 : (P ∘ Y) =ᶠ[𝓝 w] Prod.fst := by filter_upwards [X.D.op.mem_nhds hw] with w' h' using X.D.pY w' h'
    exact congrArg (fun L : U × ℂ →L[ℂ] U => L η) ((k1.congr_of_eventuallyEq k2.symm).unique hasFDerivAt_fst)
  have hbij : Function.Bijective (M : E →ₗ[ℂ] U × ℂ) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun N hN => ?_
      have n1 : fderiv ℂ P (Y w) N = 0 := congrArg Prod.fst hN
      have n2 : fderiv ℂ (tau P l Λ ξ) (Y w) N = 0 := congrArg Prod.snd hN
      have n3 := X.D.ker hw n1
      rw [n3, map_smul, X.dtau hw, smul_eq_mul] at n2
      rw [n3, (mul_eq_zero.1 n2).resolve_right (Complex.exp_ne_zero _), zero_smul]
    · rintro ⟨η, δ⟩
      let δ' : ℂ := (δ - fderiv ℂ (tau P l Λ ξ) (Y w) (fderiv ℂ Y w (η, 0))) * (Complex.exp (Λ w))⁻¹
      refine ⟨fderiv ℂ Y w (η, 0) + δ' • ZZ Y w, Prod.ext ?_ ?_⟩
      · show fderiv ℂ P (Y w) _ = η
        rw [map_add, map_smul, hPY, show ZZ Y w = fderiv ℂ Y w (0, 1) from rfl, hPY]; simp
      · show fderiv ℂ (tau P l Λ ξ) (Y w) _ = δ
        rw [map_add, map_smul, X.dtau hw, smul_eq_mul]
        simp only [δ']; rw [mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _)]; ring
  refine ⟨(LinearEquiv.ofBijective (M : E →ₗ[ℂ] U × ℂ) hbij).toContinuousLinearEquiv, ?_⟩
  have e : (((LinearEquiv.ofBijective (M : E →ₗ[ℂ] U × ℂ) hbij).toContinuousLinearEquiv : E ≃L[ℂ] U × ℂ) : E →L[ℂ] U × ℂ) = M := ContinuousLinearMap.ext fun x => rfl
  rw [e]; exact hd

/-- the class: solutions, closed under change of the germ, with extensions to neighbourhoods (a real form is such a class) -/
structure RC (a : ι → E →L[ℂ] ℂ) (v : ι → E) (h : ℝ) (R : E → (E → ℂ) → Prop) : Prop where
  sl : ∀ x ∈ Rg a, ∀ f, R x f → IsSl a v h f x
  ger : ∀ x f g, R x f → g =ᶠ[𝓝 x] f → R x g
  loc : ∀ x ∈ Rg a, ∃ N ∈ 𝓝 x, ∀ x' ∈ N, ∀ f, R x' f → ∃ g, AnalyticOnNhd ℂ g N ∧ g =ᶠ[𝓝 x'] f ∧ ∀ x'' ∈ N, R x'' g

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ U] X in
theorem RC.opn {R : E → (E → ℂ) → Prop} (C : RC a v h R) {x : E} (hx : x ∈ Rg a) {f : E → ℂ} (hf : R x f) : ∀ᶠ x' in 𝓝 x, R x' f := by
  obtain ⟨N, n1, n2⟩ := C.loc x hx
  obtain ⟨g, -, g2, g3⟩ := n2 x (mem_of_mem_nhds n1) f hf
  filter_upwards [n1, g2.eventuallyEq_nhds] with x' h1 h2 using C.ger x' g f (g3 x' h1) h2.symm

/-- the continued germ -/
noncomputable def FF (P : E → U) (l : E →L[ℂ] ℂ) (Λ : U × ℂ → ℂ) (ξ : U → E) (K : ℂ) (f : E → ℂ) (x : E) : ℂ := K * tau P l Λ ξ x + f (ξ (P x))

/-- **the continuation along one fibre** -/
theorem TD.cls {R : E → (E → ℂ) → Prop} (C : RC a v h R) {u : U} (hu : u ∈ V) (hr : ξ u ∈ Rg a) {f : E → ℂ} (hf : R (ξ u) f) : ∃ K : ℂ, f =ᶠ[𝓝 (ξ u)] FF P l Λ ξ K f ∧ ∀ t ∈ Q, R (Y (u, t)) (FF P l Λ ξ K f) := by
  have hsl := C.sl _ hr f hf
  have hw₀ : (u, l (ξ u)) ∈ V ×ˢ Q := ⟨hu, X.xQ u hu⟩
  have hY₀ := X.xY u hu
  have hrg : ∀ t ∈ Q, Y (u, t) ∈ Rg a := fun t ht => X.rg u hu _ (X.xQ u hu) t ht (by rw [hY₀]; exact hr)
  obtain ⟨K, hK⟩ := X.D.dd_lam X.lam hw₀ (by rw [hY₀]; exact hr) (by rw [hY₀]; exact hsl)
  refine ⟨K, ?_⟩
  have hfx : AnalyticAt ℂ (fun u => f (ξ u)) u := AnalyticAt.comp (g := f) (f := ξ) hsl.1 (X.xan u hu)
  obtain ⟨N₀, hN1, hN2⟩ := (hfx.eventually_analyticAt.and (X.oV.eventually_mem hu)).exists_mem
  have hFY : ∀ w : U × ℂ, w.1 ∈ N₀ → w.2 ∈ Q → AnalyticAt ℂ (fun w => FF P l Λ ξ K f (Y w)) w := fun w h1 h2 => by
    have hw : w ∈ V ×ˢ Q := ⟨(hN2 _ h1).2, h2⟩
    have k1 : AnalyticAt ℂ (fun w : U × ℂ => tau P l Λ ξ (Y w)) w := AnalyticAt.comp (g := tau P l Λ ξ) (f := Y) (X.tau_an hw) (X.D.an w hw)
    have k2 : AnalyticAt ℂ (fun w : U × ℂ => f (ξ w.1)) w := AnalyticAt.comp (g := fun u => f (ξ u)) (f := Prod.fst) (hN2 _ h1).1 analyticAt_fst
    have k3 := (analyticAt_const (v := K)).mul k1 |>.add k2
    refine k3.congr ?_
    filter_upwards [X.D.op.mem_nhds hw] with w' h'
    show _ = K * tau P l Λ ξ (Y w') + f (ξ (P (Y w')))
    rw [X.D.pY w' h']; rfl
  have trans : ∀ (g g' : E → ℂ) (w : U × ℂ), w ∈ V ×ˢ Q → (fun w => g (Y w)) =ᶠ[𝓝 w] (fun w => g' (Y w)) → g =ᶠ[𝓝 (Y w)] g' := fun g g' w hw e => by
    have k1 : ContinuousAt (fun x => (P x, l x)) (Y w) := (X.D.aP w hw).continuousAt.prodMk l.continuous.continuousAt
    have k2 : (P (Y w), l (Y w)) = w := by rw [X.D.pY w hw, X.D.lY w hw]
    have k3 : ∀ᶠ x in 𝓝 (Y w), g (Y (P x, l x)) = g' (Y (P x, l x)) := k1.eventually (p := fun w => g (Y w) = g' (Y w)) (by show ∀ᶠ w in 𝓝 (P (Y w), l (Y w)), g (Y w) = g' (Y w); rw [k2]; exact e)
    filter_upwards [k3, X.D.yX w hw] with x h1 h2
    rwa [h2] at h1
  have start0 : FF P l Λ ξ K f =ᶠ[𝓝 (ξ u)] f := by
    rw [← hY₀]
    refine trans _ _ _ hw₀ ?_
    have hYf : ∀ᶠ w in 𝓝 (u, l (ξ u)), AnalyticAt ℂ (fun w => f (Y w)) w :=
      (AnalyticAt.comp (g := f) (f := Y) (by rw [hY₀]; exact hsl.1) (X.D.an _ hw₀)).eventually_analyticAt
    obtain ⟨r, r0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hK.and (hYf.and (X.D.op.eventually_mem hw₀)))
    have hball : ∀ᶠ u' in 𝓝 u, l (ξ u') ∈ Metric.ball (l (ξ u)) r := (l.continuous.continuousAt.comp (X.xan u hu).continuousAt).eventually (Metric.ball_mem_nhds _ r0)
    have hprod : Metric.ball ((u, l (ξ u)) : U × ℂ) r = Metric.ball u r ×ˢ Metric.ball (l (ξ u)) r := (ball_prod_same _ _ _).symm
    have e1 : ∀ᶠ w : U × ℂ in 𝓝 (u, l (ξ u)), l (ξ w.1) ∈ Metric.ball (l (ξ u)) r := (continuous_fst.tendsto (u, l (ξ u))).eventually hball
    filter_upwards [Metric.ball_mem_nhds _ r0, e1] with w hw1 hw2
    have hwS := (hb w hw1).2.2
    rw [hprod] at hw1
    have hc : ∀ t ∈ Metric.ball (l (ξ u)) r, HasDerivWithinAt (fun t => f (Y (w.1, t)) - K * TT (fun w => Complex.exp (Λ w)) (w.1, t)) 0 (Metric.ball (l (ξ u)) r) t := fun t ht => by
      obtain ⟨b1, b2, b3⟩ := hb (w.1, t) (by rw [hprod]; exact ⟨hw1.1, ht⟩)
      have c1 : HasDerivAt (fun t : ℂ => ((w.1, t) : U × ℂ)) (0, 1) t := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have c2 : HasDerivAt (fun t => f (Y (w.1, t))) (DD Y f (w.1, t)) t := b2.differentiableAt.hasFDerivAt.comp_hasDerivAt (x := t) (f := fun t => (w.1, t)) c1
      have c3 := (TT_der X.oQ X.cQ X.oneQ X.gd b3).const_mul K
      refine ((c2.sub c3).congr_deriv ?_).hasDerivWithinAt
      rw [b1, sub_self]
    have hcc := (convex_ball (l (ξ u)) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun t => f (Y (w.1, t)) - K * TT (fun w => Complex.exp (Λ w)) (w.1, t)) (fun t ht => (hc t ht).differentiableWithinAt)
      (fun t ht => by rw [((hc t ht).hasFDerivWithinAt).fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt ht)]; ext; simp) hw1.2 hw2
    have hcc' : f (Y w) - K * TT (fun w => Complex.exp (Λ w)) w = f (Y (w.1, l (ξ w.1))) - K * TT (fun w => Complex.exp (Λ w)) (w.1, l (ξ w.1)) := hcc
    show K * tau P l Λ ξ (Y w) + f (ξ (P (Y w))) = f (Y w)
    rw [X.tauY hwS, X.D.pY w hwS, ← X.xY w.1 hwS.1]
    rw [← X.xY w.1 hwS.1] at hcc'
    simp only [X.xY w.1 hwS.1] at hcc' ⊢
    linear_combination -hcc'
  have start : R (Y (u, l (ξ u))) (FF P l Λ ξ K f) := by rw [hY₀]; exact C.ger _ f _ hf start0
  refine ⟨start0.symm, ?_⟩
  refine lc X.oQ X.cQ.isPreconnected (p := fun t => R (Y (u, t)) (FF P l Λ ξ K f)) (fun t₁ ht₁ => ?_) (X.xQ u hu) start
  obtain ⟨N, n1, n2⟩ := C.loc _ (hrg t₁ ht₁)
  have hw₁ : (u, t₁) ∈ V ×ˢ Q := ⟨hu, ht₁⟩
  have m1 : ∀ᶠ w in 𝓝 (u, t₁), Y w ∈ N ∧ w.1 ∈ N₀ ∧ w.2 ∈ Q := by
    filter_upwards [(X.D.an _ hw₁).continuousAt.eventually n1, (continuous_fst.tendsto (u, t₁)).eventually hN1, (continuous_snd.tendsto (u, t₁)).eventually (X.oQ.mem_nhds ht₁)] with w b1 b2 b3 using ⟨b1, b2, b3⟩
  obtain ⟨r, r0, hb⟩ := Metric.eventually_nhds_iff_ball.1 m1
  have hin : ∀ t ∈ Metric.ball t₁ r, (u, t) ∈ Metric.ball ((u, t₁) : U × ℂ) r := fun t ht => by rw [← ball_prod_same]; exact ⟨Metric.mem_ball_self r0, ht⟩
  refine ⟨Metric.ball t₁ r, Metric.ball_mem_nhds _ r0, fun t ht t' ht' hR => ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := n2 _ (hb _ (hin t ht.1)).1 _ hR
  have k1 : AnalyticOnNhd ℂ (fun w => g (Y w)) (Metric.ball (u, t₁) r) := fun w hw => AnalyticAt.comp (g := g) (f := Y) (g1 _ (hb w hw).1) (X.D.an w ⟨(hN2 _ (hb w hw).2.1).2, (hb w hw).2.2⟩)
  have k2 : AnalyticOnNhd ℂ (fun w => FF P l Λ ξ K f (Y w)) (Metric.ball (u, t₁) r) := fun w hw => hFY w (hb w hw).2.1 (hb w hw).2.2
  have k3 := k1.eqOn_of_preconnected_of_eventuallyEq k2 (convex_ball _ _).isPreconnected (hin t ht.1) ((X.D.an _ ⟨hu, ht.2⟩).continuousAt.eventually g2)
  refine C.ger _ g _ (g3 _ (hb _ (hin t' ht'.1)).1) (trans _ _ _ ⟨hu, ht'.2⟩ ?_)
  filter_upwards [Metric.isOpen_ball.mem_nhds (hin t' ht'.1)] with w hw using (k3 hw).symm

end A

end TAU

end Part_TAU3

section Part_TAU4

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace TAU

open LF (RS Rg IsSl OP)

variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {P : E → U} {l : E →L[ℂ] ℂ} {V : Set U} {Q : Set ℂ} {Y : U × ℂ → E} {Λ : U × ℂ → ℂ} {ξ : U → E}

variable (X : TD a v h P l V Q Y Λ ξ)

include X

/-- **the continuation along all fibres near one fibre** -/
theorem TD.tube {R : E → (E → ℂ) → Prop} (C : RC a v h R) {K' : Set ℂ} (hK : IsCompact K') (hKQ : K' ⊆ Q) {u : U} (hu : u ∈ V) (hr : ξ u ∈ Rg a) {f : E → ℂ} (hf : R (ξ u) f) :
    ∃ K : ℂ, f =ᶠ[𝓝 (ξ u)] FF P l Λ ξ K f ∧ ∀ᶠ u' in 𝓝 u, ∀ t ∈ K', R (Y (u', t)) (FF P l Λ ξ K f) := by
  obtain ⟨K, hK0, hK1⟩ := X.cls C hu hr hf
  refine ⟨K, hK0, ?_⟩
  let G : Set (U × ℂ) := {w | w ∈ V ×ˢ Q ∧ Y w ∈ Rg a ∧ R (Y w) (FF P l Λ ξ K f)}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun w hw => by
    have hc := (X.D.an w hw.1).continuousAt
    filter_upwards [X.D.op.mem_nhds hw.1, hc.eventually (LF.Rg_open.mem_nhds hw.2.1), hc.eventually (C.opn hw.2.1 hw.2.2)] with w' a1 a2 a3 using ⟨a1, a2, a3⟩
  have hsub : ({u} : Set U) ×ˢ K' ⊆ G := by
    rintro ⟨u', t⟩ ⟨h1, h2⟩
    obtain rfl : u' = u := h1
    exact ⟨⟨hu, hKQ h2⟩, X.rg u' hu _ (X.xQ u' hu) t (hKQ h2) (by rw [X.xY u' hu]; exact hr), hK1 t (hKQ h2)⟩
  obtain ⟨u₁, v₁, o1, -, b1, b2, b3⟩ := generalized_tube_lemma isCompact_singleton hK hG hsub
  filter_upwards [o1.mem_nhds (b1 rfl)] with u' h' t ht using (b3 (show (u', t) ∈ u₁ ×ˢ v₁ from ⟨h', b2 ht⟩)).2.2

/-- **`τ` is invariant** under a symmetry `g` that acts as `g'` on the base -/
theorem TD.inv (H : RS a v s h) {g : E →L[ℂ] E} {g' : U →L[ℂ] U} {V' : Set U} (o : IsOpen V') (cx : Convex ℝ V') (z' : (0 : U) ∈ V') (sub : V' ⊆ V) (gV : ∀ u ∈ V', g' u ∈ V) (gY : ∀ u ∈ V', ∀ t ∈ Q, Y (g' u, t) = g (Y (u, t)))
    (gx : ∀ u ∈ V', ξ (g' u) = g (ξ u)) (gl : ∀ x, l (g x) = l x) (gr : ∀ x ∈ Rg a, g x ∈ Rg a) (gs : ∀ x ∈ Rg a, ∀ f, IsSl a v h f (g x) → IsSl a v h (fun y => f (g y)) x) :
    ∀ w ∈ V' ×ˢ Q, tau P l Λ ξ (g (Y w)) = tau P l Λ ξ (Y w) := by
  let G : U × ℂ →L[ℂ] U × ℂ := (g'.comp (ContinuousLinearMap.fst ℂ U ℂ)).prod (ContinuousLinearMap.snd ℂ U ℂ)
  have hG : ∀ w, G w = (g' w.1, w.2) := fun w => rfl
  have hGS : ∀ w ∈ V' ×ˢ Q, G w ∈ V ×ˢ Q := fun w hw => ⟨gV _ hw.1, hw.2⟩
  have hS : ∀ w ∈ V' ×ˢ Q, w ∈ V ×ˢ Q := fun w hw => ⟨sub hw.1, hw.2⟩
  have op : IsOpen (V' ×ˢ Q) := o.prod X.oQ
  have hYG : ∀ w ∈ V' ×ˢ Q, Y (G w) = g (Y w) := fun w hw => gY w.1 hw.1 w.2 hw.2
  have key : ∀ w ∈ V' ×ˢ Q, Y w ∈ Rg a → (th a v l Y (G w)).comp G = th a v l Y w := fun w hw hr => by
    obtain ⟨f, hf, hf2⟩ := sol_ex H (gr _ hr) l
    have hfG : IsSl a v h f (Y (G w)) := by rw [hYG w hw]; exact hf
    have h0 : DD Y f (G w) ≠ 0 := by rw [(X.D.dd_near (hGS w hw) hfG.1).self_of_nhds, hYG w hw, hf2, X.D.lZ (hGS w hw)]; exact one_ne_zero
    have h1 : DD Y (fun y => f (g y)) =ᶠ[𝓝 w] fun w' => DD Y f (G w') := by
      have k1 : ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ (fun w => f (Y w)) (G w') :=
        G.continuous.continuousAt.eventually (AnalyticAt.comp (g := f) (f := Y) hfG.1 (X.D.an _ (hGS w hw))).eventually_analyticAt
      filter_upwards [op.mem_nhds hw, k1] with w' b1 b2
      have k2 : (fun w => f (g (Y w))) =ᶠ[𝓝 w'] (fun w => f (Y w)) ∘ G := by filter_upwards [op.mem_nhds b1] with w'' h'' using by show f (g (Y w'')) = f (Y (G w'')); rw [hYG w'' h'']
      unfold DD
      rw [k2.fderiv_eq, (b2.differentiableAt.hasFDerivAt.comp w' G.hasFDerivAt).fderiv]
      show fderiv ℂ (fun w => f (Y w)) (G w') (G (0, 1)) = _
      rw [show G (0, 1) = (0, 1) by rw [hG]; simp]
    have h2 := X.D.dd_th (hS w hw) hr (gs _ hr f hf)
    have h3 := X.D.dd_th (hGS w hw) (by rw [hYG w hw]; exact gr _ hr) hfG
    have h4 : fderiv ℂ (fun w' => DD Y f (G w')) w = (fderiv ℂ (DD Y f) (G w)).comp G := ((X.D.dd_an (hGS w hw) hfG.1).differentiableAt.hasFDerivAt.comp w G.hasFDerivAt).fderiv
    rw [h1.fderiv_eq, h4, h3, h1.self_of_nhds] at h2
    refine ContinuousLinearMap.ext fun η => mul_left_cancel₀ h0 ?_
    exact congrArg (fun L : U × ℂ →L[ℂ] ℂ => L η) h2
  have key2 : ∀ w ∈ V' ×ˢ Q, (th a v l Y (G w)).comp G = th a v l Y w := fun w hw => by
    refine ContinuousLinearMap.ext fun η => sub_eq_zero.1 ?_
    have c1 : ContinuousAt (fun w => th a v l Y (G w) (G η) - th a v l Y w η) w :=
      (((X.D.th_an (hGS w hw)).continuousAt.comp (f := G) G.continuous.continuousAt).clm_apply continuousAt_const).sub ((X.D.th_an (hS w hw)).continuousAt.clm_apply continuousAt_const)
    have c2 : w ∈ closure ((V' ×ˢ Q) ∩ {w | Y w ∈ Rg a}) := by
      have c0 : (V' ×ˢ Q) ∩ ((V ×ˢ Q) ∩ {w | Y w ∈ Rg a}) ⊆ (V' ×ˢ Q) ∩ {w | Y w ∈ Rg a} := by rintro x ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      exact closure_mono c0 (op.inter_closure ⟨hw, X.D.den (hS w hw)⟩)
    have c3 := c1.continuousWithinAt.mem_closure (t := {0}) c2 fun w' h' => sub_eq_zero.2 (congrArg (fun L : U × ℂ →L[ℂ] ℂ => L η) (key w' h'.1 h'.2))
    rwa [closure_singleton] at c3
  have hΛ : ∀ w ∈ V' ×ˢ Q, Λ (G w) = Λ w := fun w hw => by
    have d1 : ∀ w ∈ V' ×ˢ Q, HasFDerivWithinAt (fun w => Λ (G w) - Λ w) (0 : U × ℂ →L[ℂ] ℂ) (V' ×ˢ Q) w := fun w hw => by
      refine ((((X.lam _ (hGS w hw)).comp w G.hasFDerivAt).sub (X.lam w (hS w hw))).congr_fderiv ?_).hasFDerivWithinAt
      rw [key2 w hw, sub_self]
    have h1 : ((0 : U), (1 : ℂ)) ∈ V' ×ˢ Q := ⟨z', X.oneQ⟩
    have h2 := (cx.prod X.cQ).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun w => Λ (G w) - Λ w) (fun w hw => (d1 w hw).differentiableWithinAt) (fun w hw => (d1 w hw).fderivWithin (op.uniqueDiffWithinAt hw)) hw h1
    have h3 : Λ (G w) - Λ w = Λ (G (0, 1)) - Λ (0, 1) := h2
    rw [show G (0, 1) = (0, 1) by rw [hG]; simp, sub_self] at h3
    exact sub_eq_zero.1 h3
  have hT : ∀ w ∈ V' ×ˢ Q, TT (fun w => Complex.exp (Λ w)) (G w) = TT (fun w => Complex.exp (Λ w)) w := fun w hw => by
    unfold TT
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    have := hΛ (w.1, 1 + (r : ℂ) * (w.2 - 1)) ⟨hw.1, seg X.cQ X.oneQ hw.2 hr⟩
    show (w.2 - 1) * Complex.exp (Λ (g' w.1, 1 + (r : ℂ) * (w.2 - 1))) = _
    rw [show (g' w.1, 1 + (r : ℂ) * (w.2 - 1)) = G (w.1, 1 + (r : ℂ) * (w.2 - 1)) from rfl, this]
  intro w hw
  rw [← hYG w hw, X.tauY (hGS w hw), X.tauY (hS w hw), hT w hw]
  congr 1
  have h1 : l (ξ (g' w.1)) = l (ξ w.1) := by rw [gx _ hw.1, gl]
  show TT _ (g' w.1, l (ξ (g' w.1))) = _
  rw [h1]
  exact hT (w.1, l (ξ w.1)) ⟨hw.1, X.xQ _ (sub hw.1)⟩

end TAU

end Part_TAU4

section Part_TAU5

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace TAU

open LF (RS Rg IsSl OP)

variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {P : E → U} {l : E →L[ℂ] ℂ} {z : E} {ξ : U → E}

theorem YD.mono {S S' : Set (U × ℂ)} {Y : U × ℂ → E} (D : YD a v h P l S Y) (hs : S' ⊆ S) (o : IsOpen S') (c : Convex ℝ S') : YD a v h P l S' Y where
  op := o
  cx := c
  an w hw := D.an w (hs hw)
  aP w hw := D.aP w (hs hw)
  pY w hw := D.pY w (hs hw)
  lY w hw := D.lY w (hs hw)
  yX w hw := D.yX w (hs hw)
  far w hw := D.far w (hs hw)
  tst w hw := D.tst w (hs hw)
  den w hw := by
    have c0 : S' ∩ (S ∩ {w | Y w ∈ Rg a}) ⊆ S' ∩ {w | Y w ∈ Rg a} := by rintro x ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    exact closure_mono c0 (o.inter_closure ⟨hw, D.den (hs hw)⟩)

/-- the local hypotheses at `z` -/
structure Hyp (a : ι → E →L[ℂ] ℂ) (v : ι → E) (h : ℝ) (P : E → U) (l : E →L[ℂ] ℂ) (z : E) (G : U → Prop) : Prop where
  an : AnalyticAt ℂ P z
  zero : P z = 0
  bij : Function.Bijective ((fderiv ℂ P z).prod l)
  lz : l z = 1
  lv : ∀ i, a i z = 0 → l (v i) = 0
  tst : ∀ᶠ x in 𝓝 z, x ∈ Rg a → ∀ θ₀ : U →L[ℂ] ℂ, ∃ g : U → ℂ, AnalyticAt ℂ g (P x) ∧ fderiv ℂ g (P x) = θ₀ ∧ IsSl a v h (fun y => g (P y)) x
  rg : ∀ᶠ x in 𝓝 z, x ∈ Rg a ↔ G (P x)

/-- **the fibre coordinate exists**: `Y` is the inverse of `(P, l)` near `z`; for each neighbourhood `N` of `z` there are the data on a product `V × Q` with `Y(V × Q)` in `N` -/
theorem td_ex (H : RS a v s h) {G : U → Prop} (hP : Hyp a v h P l z G) (hx : AnalyticAt ℂ ξ 0) (hx0 : ξ 0 = z) (hxP : ∀ᶠ u in 𝓝 (0 : U), P (ξ u) = u) :
    ∃ Y : U × ℂ → E, ∃ N₁ ∈ 𝓝 z, (∀ x ∈ N₁, Y (P x, l x) = x) ∧ ∀ N ∈ 𝓝 z, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ V Q Λ, TD a v h P l V Q Y Λ ξ ∧ Convex ℝ V ∧ Metric.closedBall 1 r ⊆ Q ∧ ∀ w ∈ V ×ˢ Q, Y w ∈ N := by
  let L : E ≃L[ℂ] U × ℂ := (LinearEquiv.ofBijective ((fderiv ℂ P z).prod l : E →ₗ[ℂ] U × ℂ) hP.bij).toContinuousLinearEquiv
  let X₀ : E → U × ℂ := fun x => (P x, l x)
  have hXan : AnalyticAt ℂ X₀ z := AnalyticAt.prod hP.an (l.analyticAt _)
  have hXc : ContDiffAt ℂ ⊤ X₀ z := hXan.contDiffAt
  have hXd : HasFDerivAt X₀ (L : E →L[ℂ] U × ℂ) z := hP.an.differentiableAt.hasFDerivAt.prodMk l.hasFDerivAt
  let T := hXc.toOpenPartialHomeomorph X₀ hXd (by simp)
  have hTz : z ∈ T.source := hXc.mem_toOpenPartialHomeomorph_source hXd (by simp)
  have hTX : ∀ x, T x = X₀ x := fun x => rfl
  have e0 : X₀ z = (0, 1) := by show (P z, l z) = _; rw [hP.zero, hP.lz]
  have hT1 : ((0 : U), (1 : ℂ)) ∈ T.target := by rw [← e0, ← hTX]; exact T.map_source hTz
  have hYz : T.symm (0, 1) = z := by rw [← e0, ← hTX]; exact T.left_inv hTz
  have hYan : AnalyticAt ℂ T.symm (0, 1) := by
    have : ContDiffAt ℂ ⊤ (hXc.localInverse hXd (by simp)) (X₀ z) := hXc.to_localInverse hXd (by simp)
    rw [e0] at this
    exact ContDiffAt.analyticAt this
  refine ⟨T.symm, T.source, T.open_source.mem_nhds hTz, fun x hx => T.left_inv hx, fun N hN => ?_⟩
  have hfar : ∀ᶠ x in 𝓝 z, ∀ i, l (v i) ≠ 0 → a i x ≠ 0 := eventually_all.2 fun i => by
    by_cases hi : a i z = 0
    · exact Eventually.of_forall fun x h => absurd (hP.lv i hi) h
    · exact ((a i).continuous.continuousAt.eventually_ne hi).mono fun x hx _ => hx
  have hz : ∀ᶠ x in 𝓝 z, x ∈ N ∧ x ∈ T.source ∧ AnalyticAt ℂ P x ∧ (∀ i, l (v i) ≠ 0 → a i x ≠ 0) ∧ (x ∈ Rg a → ∀ θ₀ : U →L[ℂ] ℂ, ∃ g : U → ℂ, AnalyticAt ℂ g (P x) ∧ fderiv ℂ g (P x) = θ₀ ∧ IsSl a v h (fun y => g (P y)) x) ∧ (x ∈ Rg a ↔ G (P x)) := by
    filter_upwards [hN, T.open_source.mem_nhds hTz, hP.an.eventually_analyticAt, hfar, hP.tst, hP.rg] with x h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  have hw : ∀ᶠ w in 𝓝 ((0 : U), (1 : ℂ)), w ∈ T.target ∧ AnalyticAt ℂ T.symm w ∧ _ := (T.open_target.eventually_mem hT1).and (hYan.eventually_analyticAt.and (hYan.continuousAt.eventually (by rw [hYz]; exact hz)))
  obtain ⟨r₀, r0, hb⟩ := Metric.eventually_nhds_iff_ball.1 hw
  have pY : ∀ w ∈ Metric.ball ((0 : U), (1 : ℂ)) r₀, X₀ (T.symm w) = w := fun w hw => T.right_inv (hb w hw).1
  have D₀ : YD a v h P l (Metric.ball ((0 : U), (1 : ℂ)) r₀) T.symm :=
    { op := Metric.isOpen_ball
      cx := convex_ball _ _
      an := fun w hw => (hb w hw).2.1
      aP := fun w hw => (hb w hw).2.2.2.2.1
      pY := fun w hw => congrArg Prod.fst (pY w hw)
      lY := fun w hw => congrArg Prod.snd (pY w hw)
      yX := fun w hw => by filter_upwards [T.open_source.mem_nhds (hb w hw).2.2.2.1] with x hx using T.left_inv hx
      far := fun w hw => (hb w hw).2.2.2.2.2.1
      tst := fun w hw hr θ₀ => by
        have := (hb w hw).2.2.2.2.2.2.1 hr θ₀
        rwa [show P (T.symm w) = w.1 from congrArg Prod.fst (pY w hw)] at this
      den := fun w hw => by
        have hd : Dense (Rg a) := HART.dense_Rr a fun i h => by have := H.one i; rw [h] at this; simp at this
        rw [mem_closure_iff_nhds]
        intro t ht
        have c1 : ContinuousAt X₀ (T.symm w) := ((hb w hw).2.2.2.2.1.continuousAt).prodMk l.continuous.continuousAt
        have c2 : ∀ᶠ x in 𝓝 (T.symm w), X₀ x ∈ t ∩ Metric.ball ((0 : U), (1 : ℂ)) r₀ ∧ T.symm (X₀ x) = x :=
          (c1.eventually (by rw [pY w hw]; exact inter_mem ht (Metric.isOpen_ball.mem_nhds hw))).and (by filter_upwards [T.open_source.mem_nhds (hb w hw).2.2.2.1] with x hx using T.left_inv hx)
        obtain ⟨x, hx2, hx1⟩ := mem_closure_iff_nhds.1 (hd (T.symm w)) _ c2
        exact ⟨X₀ x, hx2.1.1, hx2.1.2, by show T.symm (X₀ x) ∈ Rg a; rw [hx2.2]; exact hx1⟩ }
  have h01 : ((0 : U), (1 : ℂ)) ∈ Metric.ball ((0 : U), (1 : ℂ)) r₀ := Metric.mem_ball_self r0
  obtain ⟨Λ, hΛ0, hΛ⟩ := D₀.lam_ex H h01
  have hbd : ∀ᶠ w in 𝓝 ((0 : U), (1 : ℂ)), ‖Complex.exp (Λ w)‖ < 2 := by
    have c1 : ContinuousAt (fun w => ‖Complex.exp (Λ w)‖) ((0 : U), (1 : ℂ)) := ((hΛ _ h01).continuousAt.cexp).norm
    refine c1.eventually (gt_mem_nhds ?_)
    show ‖Complex.exp (Λ (0, 1))‖ < 2
    rw [hΛ0]; simp
  obtain ⟨r₁, r1, hb1⟩ := Metric.eventually_nhds_iff_ball.1 (hbd.and (Metric.isOpen_ball.eventually_mem h01))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r₁ / 2 by linarith)] with r hr
  have hr2 : 0 < 2 * r := by linarith [hr.1]
  have hV : ∀ᶠ u in 𝓝 (0 : U), AnalyticAt ℂ ξ u ∧ l (ξ u) ∈ Metric.ball (1 : ℂ) (2 * r) ∧ P (ξ u) = u ∧ ξ u ∈ T.source := by
    have c1 : ContinuousAt (fun u => l (ξ u)) 0 := l.continuous.continuousAt.comp hx.continuousAt
    filter_upwards [hx.eventually_analyticAt, c1.eventually (by show Metric.ball (1 : ℂ) (2 * r) ∈ 𝓝 (l (ξ 0)); rw [hx0, hP.lz]; exact Metric.ball_mem_nhds _ hr2), hxP, hx.continuousAt.eventually (by rw [hx0]; exact T.open_source.mem_nhds hTz)] with u a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  obtain ⟨ρ, ρ0, hb2⟩ := Metric.eventually_nhds_iff_ball.1 hV
  have sub : Metric.ball (0 : U) (min ρ r₁) ×ˢ Metric.ball (1 : ℂ) (2 * r) ⊆ Metric.ball ((0 : U), (1 : ℂ)) r₁ := by
    rw [← ball_prod_same]
    exact prod_mono (Metric.ball_subset_ball (min_le_right _ _)) (Metric.ball_subset_ball (by linarith [hr.2]))
  have sub0 : Metric.ball (0 : U) (min ρ r₁) ×ˢ Metric.ball (1 : ℂ) (2 * r) ⊆ Metric.ball ((0 : U), (1 : ℂ)) r₀ := fun w hw => (hb1 w (sub hw)).2
  have hm : ∀ u ∈ Metric.ball (0 : U) (min ρ r₁), u ∈ Metric.ball (0 : U) ρ := fun u hu => Metric.ball_subset_ball (min_le_left _ _) hu
  have ρ1 : 0 < min ρ r₁ := lt_min ρ0 r1
  refine ⟨Metric.ball 0 (min ρ r₁), Metric.ball 1 (2 * r), Λ, ?_, convex_ball _ _, Metric.closedBall_subset_ball (by linarith [hr.1]), fun w hw => (hb w (sub0 hw)).2.2.1⟩
  exact
    { D := D₀.mono sub0 (Metric.isOpen_ball.prod Metric.isOpen_ball) ((convex_ball _ _).prod (convex_ball _ _))
      oV := Metric.isOpen_ball
      oQ := Metric.isOpen_ball
      cQ := convex_ball _ _
      bQ := Metric.isBounded_ball
      oneQ := Metric.mem_ball_self hr2
      zV := Metric.mem_ball_self ρ1
      lam := fun w hw => hΛ w (sub0 hw)
      bd := ⟨2, fun w hw => (hb1 w (sub hw)).1.le⟩
      xan := fun u hu => (hb2 u (hm u hu)).1
      xQ := fun u hu => (hb2 u (hm u hu)).2.1
      xY := fun u hu => by
        obtain ⟨-, -, a3, a4⟩ := hb2 u (hm u hu)
        have := T.left_inv a4
        rw [hTX] at this
        rw [show ((u, l (ξ u)) : U × ℂ) = X₀ (ξ u) from Prod.ext a3.symm rfl]; exact this
      x0 := by rw [hx0, hP.lz]
      rg := fun u hu t ht t' ht' h => by
        have k : ∀ t ∈ Metric.ball (1 : ℂ) (2 * r), (T.symm (u, t) ∈ Rg a ↔ G u) := fun t ht => by
          have hw := sub0 (show (u, t) ∈ Metric.ball (0 : U) (min ρ r₁) ×ˢ Metric.ball (1 : ℂ) (2 * r) from ⟨hu, ht⟩)
          have := (hb _ hw).2.2.2.2.2.2.2
          rwa [show P (T.symm (u, t)) = u from congrArg Prod.fst (pY _ hw)] at this
        exact (k t' ht').2 ((k t ht).1 h) }

end TAU

end Part_TAU5

section Part_TAUV

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace TAUV

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR)

open CLHREAL (wa wa_eq wC wC_cv pr_wC)

open FUSSLINK (pcs pchi Comps em)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}

local notation "gf" => F16.CoxeterMatrix.geometricForm

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

/-- the sum of the inclusions of the spaces of the components -/
noncomputable def inA (P : Fin r → Set B) : (∀ c, P c → ℂ) →L[ℂ] (B → ℂ) := ∑ c, (CXV.incL (P c)).comp (ContinuousLinearMap.proj c)

theorem inA_apply (u : ∀ c, P c → ℂ) : inA P u = ∑ c, CXV.inc (P c) (u c) := by
  simp [inA, CXV.incL_apply]

theorem inA_at (hP : Comps M {i} P) (u : ∀ c, P c → ℂ) (c : Fin r) (k : P c) : inA P u k.1 = u c k := by
  rw [inA_apply, Finset.sum_apply, Finset.sum_eq_single c]
  · exact CXV.inc_at _ _
  · intro d _ hd
    exact CXV.inc_off _ fun h => Set.disjoint_left.1 (hP.disj d c hd) h k.2
  · intro h; exact absurd (Finset.mem_univ c) h

theorem inA_i (hP : Comps M {i} P) (u : ∀ c, P c → ℂ) : inA P u i = 0 := by
  rw [inA_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun c _ => CXV.inc_off _ fun h => (hP.cover i).2 ⟨c, h⟩ (Finset.mem_singleton_self i)

/-- the restriction to the components -/
noncomputable def reA (P : Fin r → Set B) : (B → ℂ) →L[ℂ] (∀ c, P c → ℂ) := ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.1

theorem inA_reA (hP : Comps M {i} P) {x : B → ℂ} (h : x i = 0) : inA P (reA P x) = x := by
  funext k
  by_cases hk : k = i
  · rw [hk, inA_i hP, h]
  · obtain ⟨c, hc⟩ := (hP.cover k).1 (by simpa using hk)
    exact inA_at hP _ c ⟨k, hc⟩

/-- the projection on one component of the sum of the inclusions -/
theorem prL_inA (cs : CoxeterSystem M W) (hP : Comps M {i} P) (u : ∀ c, P c → ℂ) (c : Fin r) : CXV.prL cs (P c) (inA P u) = u c := by
  rw [inA_apply, map_sum, Finset.sum_eq_single c]
  · exact CXV.proj_inc cs (CXV.prL_spec cs _) _
  · intro d _ hd
    refine CXV.nondeg (pcs cs (P c)) fun k => ?_
    rw [CXV.proj_pr (CXV.prL_spec cs _)]
    exact CXV.pr_inc_off (fun x => hP.orth (Ne.symm hd) _ x) _
  · intro h; exact absurd (Finset.mem_univ c) h

/-- a symmetry that fixes `z` keeps the span of the simple roots that are `0` at `z` -/
theorem keep {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ b i = 0) {g : W} (hg : wC cs g z = z) {x : B → ℂ} (hx : x i = 0) : wC cs g x i = 0 := by
  have h1 : wC cs g x i = ∑ k, x k * ((σ cs g (simpleRoot k) i : ℝ) : ℂ) := by
    simp only [wC, cv, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · rw [hk, hx, zero_mul]
  · have h2 : pr M (simpleRoot k) z = 0 := (hz _ (simple_RR cs k)).2 (by simp [simpleRoot, Finsupp.single_apply, hk])
    have h3 : pr M (σ cs g (simpleRoot k)) z = 0 := by
      conv_lhs => rw [← hg]
      rw [pr_wC, F16.Glue.geometricRepresentation_inv_apply_apply, h2]
    rw [(hz _ ((mem_RR cs).2 ⟨g, k, rfl⟩)).1 h3]; simp

end A

end TAUV

end Part_TAUV

section Part_SEQ1

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEQU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR one_RR)

open CLHREAL (wa wa_eq wC wC_cv pr_wC ptt ptt_surj wC_ptt)

open FUSSLINK (pcs pchi Comps em)

open VTX LINKM

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}

local notation "gf" => F16.CoxeterMatrix.geometricForm

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

theorem ac_eq (cs : CoxeterSystem M W) (g : W) (x : B → ℂ) : ac cs g x = wC cs g x := wa_eq cs g x

theorem cv_inj {x y : B →₀ ℝ} (h : (cv x : B → ℂ) = cv y) : x = y := by
  ext k; have := congrFun h k; simpa [cv] using this

/-- the point is a multiple of the weight -/
theorem z_eq (hM : IsIrreducible M) (χ : Bicolouring cs) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ b i = 0) : ∃ c : ℂ, c ≠ 0 ∧ z = c • cv (TWM.fundW M i) := by
  have h1 : pr M (simpleRoot i) z ≠ 0 := fun h => by have := (hz _ (simple_RR cs i)).1 h; simp [simpleRoot] at this
  refine ⟨2 * pr M (simpleRoot i) z, mul_ne_zero two_ne_zero h1, ?_⟩
  refine sub_eq_zero.1 (CXV.nondeg cs fun k => ?_)
  have h2 : 2 * gf M (simpleRoot k) (TWM.fundW M i) = if k = i then 1 else 0 := ip_om hM χ i k
  have h3 : gf M (simpleRoot k) (TWM.fundW M i) = if k = i then 1 / 2 else 0 := by split_ifs at h2 ⊢ <;> linarith
  rw [map_sub, map_smul, CLHREAL.pr_cv, h3, smul_eq_mul]
  by_cases hk : k = i
  · subst hk; simp; ring
  · rw [(hz _ (simple_RR cs k)).2 (by simp [simpleRoot, Finsupp.single_apply, hk])]; simp [hk]

/-- **the stabilizer** -/
theorem stab (hM : IsIrreducible M) (χ : Bicolouring cs) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ b i = 0) (g : W) : wC cs g z = z ↔ g ∈ F16.parabolic cs {j | j ≠ i} := by
  obtain ⟨c, h0, rfl⟩ := z_eq hM χ hz
  rw [← fix_om hM χ i g, map_smul, wC_cv]
  exact ⟨fun h => cv_inj (smul_right_injective _ h0 h), fun h => by rw [h]⟩

/-- the parts of the inverse -/
theorem pts_inv {g : W} {u : ∀ c, F13.parabolic cs (P c)} (h : Pts cs g u) (c : Fin r) (x : P c →₀ ℝ) : σ cs g⁻¹ (em (P c) x) = em (P c) (σ (pcs cs (P c)) (u c)⁻¹ x) := by
  have h1 := h c (σ (pcs cs (P c)) (u c)⁻¹ x)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h1
  rw [← h1, F16.Glue.geometricRepresentation_inv_apply_apply]

/-- the symmetry of the component -/
theorem eqv (m : ℕ) {z : B → ℂ} {g : W} (hg : wC cs g z = z) {u : ∀ c, F13.parabolic cs (P c)} (h : Pts cs g u) (c : Fin r) :
    LF.Eqv (CXV.aF cs m) (CXV.vF cs m) (CXV.incL (P c)) (CXV.prL cs (P c)) z (wC cs g) (wC (pcs cs (P c)) (u c)) (fun j => (⟨σ cs g j.1.1, by obtain ⟨w, k, hk⟩ := (mem_RR cs).1 j.1.2; exact (mem_RR cs).2 ⟨g * w, k, by rw [F16.Glue.geometricRepresentation_mul_apply, hk]⟩⟩, j.2)) where
  bij := by
    refine Finite.injective_iff_bijective.1 fun j k hjk => ?_
    have h1 : σ cs g j.1.1 = σ cs g k.1.1 := congrArg (fun q => q.1.1) hjk
    have h2 := congrArg (σ cs g⁻¹) h1
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h2
    exact Prod.ext (Subtype.ext h2) (congrArg (fun q => q.2) hjk)
  ga j x := by show pr M (σ cs g j.1.1) (wC cs g x) = pr M j.1.1 x; rw [pr_wC, F16.Glue.geometricRepresentation_inv_apply_apply]
  gv j := (wC_cv cs g _).symm
  gz := hg
  gp x := by
    refine sub_eq_zero.1 (CXV.nondeg (pcs cs (P c)) fun k => ?_)
    rw [map_sub, sub_eq_zero, pr_wC, CXV.proj_pr (CXV.prL_spec cs (P c)), CXV.proj_pr (CXV.prL_spec cs (P c)), pr_wC, pts_inv h]
  ge e := by
    obtain ⟨x, y, rfl⟩ := ptt_surj e
    rw [CXV.incL_apply, CXV.incL_apply, CXV.inc_ptt, wC_ptt, wC_ptt, CXV.inc_ptt, h c, h c]

theorem unitProof_SEQ : UNIT_SEQ := fun B W _ _ M _ _ cs hM χ m hm R i r P hP R' z t p L g => by
  refine ⟨by rw [ac_eq]; exact stab hM χ L.mir g, fun hg => ?_⟩
  obtain ⟨u, hu⟩ := split_ex' hP hg
  refine ⟨u, hu, eventually_all.2 fun c => ?_⟩
  filter_upwards [(L.loc c).eqv _ _ _ (eqv m ((stab hM χ L.mir g).2 hg) hu c)] with x hx
  rw [ac_eq, ac_eq]; exact hx

end SEQU

end Part_SEQ1

section Part_TAU6

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace TAUG

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR one_RR)

open CLHREAL (wa wa_eq wC wC_cv pr_wC ptt ptt_surj wC_ptt)

open FUSSLINK (pcs pchi Comps em)

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open LF (RS Rg IsSl)

open TAU

open VTX LINKM

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}

local notation "gf" => F16.CoxeterMatrix.geometricForm

theorem rg_iff (hm : 1 ≤ m) {x : B → ℂ} : x ∈ Rg (CXV.aF cs m) ↔ ∀ b ∈ RR cs, pr M b x ≠ 0 :=
  ⟨fun h b hb => h (⟨b, hb⟩, ⟨0, hm⟩), fun h j => h j.1.1 j.1.2⟩

/-- the class of the germs of a real form -/
def Cl (R : Reg cs → Set ((B → ℂ) → ℂ)) (x : B → ℂ) (f : (B → ℂ) → ℂ) : Prop := ∃ e : Reg cs, vc cs e.1 = x ∧ f ∈ R e

theorem vc_inj {e e' : Reg cs} (h : vc cs e.1 = vc cs e'.1) : e = e' := CLFLOW.vc_ext cs h

theorem cl_mem {R : Reg cs → Set ((B → ℂ) → ℂ)} {e : Reg cs} {f : (B → ℂ) → ℂ} (h : Cl R (vc cs e.1) f) : f ∈ R e := by
  obtain ⟨e', h1, h2⟩ := h; rwa [vc_inj h1] at h2

theorem reg_ex {z : B → ℂ} (h : ∀ b ∈ RR cs, pr M b z ≠ 0) : ∃ e : Reg cs, vc cs e.1 = z := CLRFUNIQ.reg_of cs fun b hb => h b ((mem_RR cs).2 ((CLHREAL.mem_PR cs).1 hb).1)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ}

theorem rclass (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) : RC (CXV.aF cs m) (CXV.vF cs m) ((m : ℝ) * χ.order) (Cl R) where
  sl x _ f h := by
    obtain ⟨e, rfl, hf⟩ := h
    obtain ⟨q, h1, h2⟩ := hR.1 e
    obtain ⟨c, hc⟩ := (h2.self_of_nhds f).1 hf
    exact ((CXV.sm_iff cs m χ _ _).1 (HREALM.sol_sum cs χ m Finset.univ (fun k => h1.1 k) fun k => (c k : ℂ))).congr hc
  ger x f g h hg := by
    obtain ⟨e, rfl, hf⟩ := h
    obtain ⟨q, h1, h2⟩ := hR.1 e
    obtain ⟨c, hc⟩ := (h2.self_of_nhds f).1 hf
    exact ⟨e, rfl, (h2.self_of_nhds g).2 ⟨c, hg.trans hc⟩⟩
  loc x hx := by
    obtain ⟨e, rfl⟩ := reg_ex (cs := cs) ((rg_iff hm).1 hx)
    obtain ⟨q, h1, h2⟩ := hR.1 e
    have h3 := CLRFUNIQ.vc_nhds cs e h2
    have h4 : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ k, AnalyticAt ℂ (fun z => q z k) z := eventually_all.2 fun k => (h1.1 k).1.eventually_analyticAt
    have h5 : ∀ᶠ z in 𝓝 (vc cs e.1), z ∈ Rg (CXV.aF cs m) := LF.Rg_open.mem_nhds hx
    refine ⟨_, h3.and (h4.and h5), fun x' hx' f hf => ?_⟩
    obtain ⟨e', rfl, hf⟩ := hf
    obtain ⟨c, hc⟩ := (hx'.1 e' rfl f).1 hf
    refine ⟨fun z => ∑ k, (c k : ℂ) * q z k, fun z hz => ?_, EventuallyEq.symm hc, fun x'' hx'' => ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (hz.2.1 k)
    · obtain ⟨e'', rfl⟩ := reg_ex (cs := cs) ((rg_iff hm).1 hx''.2.2)
      exact ⟨e'', rfl, (hx''.1 e'' rfl _).2 ⟨c, Eventually.of_forall fun z => rfl⟩⟩

/-- the regular points near `z` are the points with regular images -/
theorem reg_near (hP : Comps M {i} P) (L : Loc cs χ m R R' i z t p) (hm : 1 ≤ m) : ∀ᶠ x in 𝓝 z, x ∈ Rg (CXV.aF cs m) ↔ URg cs (fun c => p c x) := by
  have h1 : ∀ᶠ x in 𝓝 z, ∀ b ∈ RR cs, b i ≠ 0 → pr M b x ≠ 0 := by
    have : ∀ᶠ x in 𝓝 z, ∀ b : {b // b ∈ RR cs}, b.1 i ≠ 0 → pr M b.1 x ≠ 0 := eventually_all.2 fun b => by
      by_cases hb : b.1 i = 0
      · exact Eventually.of_forall fun x h => absurd hb h
      · exact ((pr M b.1).continuous.continuousAt.eventually_ne fun h => hb ((L.mir _ b.2).1 h)).mono fun x hx _ => hx
    exact this.mono fun x hx b hb => hx ⟨b, hb⟩
  filter_upwards [h1, eventually_all.2 fun c => (L.loc c).mir] with x h2 h3
  rw [rg_iff hm]
  constructor
  · intro h c b hb h0
    exact h _ (CXV.em_RR cs hb) ((h3 c b hb).1 h0)
  · intro h b hb
    by_cases hbi : b i = 0
    swap
    · exact h2 b hb hbi
    by_cases hc : ∃ c, ∃ y ∈ RR (pcs cs (P c)), em (P c) y = b
    · obtain ⟨c, y, hy, rfl⟩ := hc
      exact fun h0 => h c y hy ((h3 c y hy).2 h0)
    · exfalso
      push Not at hc
      have h5 : ∀ k, k ≠ i → gf M (simpleRoot k) b = 0 := fun k hk => by
        obtain ⟨c, hc'⟩ := (hP.cover k).1 (by simpa using hk)
        rcases CXV.orth_or cs hP c hb (by simpa using hbi) with ⟨y, hy, e⟩ | h6
        · exact absurd e (hc c y hy)
        · have := h6 (simpleRoot ⟨k, hc'⟩)
          rwa [FUSSLINK.em_simple, F16.Glue.geometricForm_comm] at this
      have h7 := one_RR cs hb
      rw [CLHREAL.gf_sum] at h7
      refine zero_ne_one (Eq.trans (Eq.symm (Finset.sum_eq_zero fun k _ => ?_)) h7)
      by_cases hk : k = i
      · rw [hk, hbi]; simp
      · rw [h5 k hk]; simp

/-- the test functions -/
theorem tests (hP : Comps M {i} P) (L : Loc cs χ m R R' i z t p) (hm : 1 ≤ m) : ∀ᶠ x in 𝓝 z, x ∈ Rg (CXV.aF cs m) → ∀ θ₀ : US P →L[ℂ] ℂ, ∃ g : US P → ℂ, AnalyticAt ℂ g (fun c => p c x) ∧ fderiv ℂ g (fun c => p c x) = θ₀ ∧
    IsSl (CXV.aF cs m) (CXV.vF cs m) ((m : ℝ) * χ.order) (fun y => g fun c => p c y) x := by
  filter_upwards [reg_near hP L hm, eventually_all.2 fun c => (L.loc c).sol] with x h1 h2 hx θ₀
  have h3 := h1.1 hx
  have h4 : ∀ c, ∃ f, IsSl (CXV.aF (pcs cs (P c)) m) (CXV.vF (pcs cs (P c)) m) ((m : ℝ) * (pchi χ (P c)).order) f (p c x) ∧ fderiv ℂ f (p c x) = θ₀.comp (ContinuousLinearMap.single ℂ (fun c => P c → ℂ) c) := fun c =>
    sol_ex (CXV.rs (pcs cs (P c)) m (hP.irr c) (pchi χ (P c)) hm) ((rg_iff hm).2 (h3 c)) _
  choose f h5 h6 using h4
  have hd : HasFDerivAt (fun u : US P => ∑ c, f c (u c)) (∑ c, (θ₀.comp (ContinuousLinearMap.single ℂ (fun c => P c → ℂ) c)).comp (ContinuousLinearMap.proj c)) (fun c => p c x) := by
    refine HasFDerivAt.fun_sum fun c _ => ?_
    have h7 := (h5 c).1.differentiableAt.hasFDerivAt
    rw [h6] at h7
    exact HasFDerivAt.comp (g := f c) (f := fun u : US P => u c) (fun c => p c x) h7 (ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c).hasFDerivAt
  refine ⟨fun u => ∑ c, f c (u c), ?_, ?_, ?_⟩
  · refine Finset.analyticAt_fun_sum _ fun c _ => ?_
    exact AnalyticAt.comp (g := f c) (f := fun u : US P => u c) (h5 c).1 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c).analyticAt _)
  · rw [hd.fderiv]
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [← map_sum]
    congr 1
    exact Finset.univ_sum_single u
  · have h8 := HREALM.sol_sum cs χ m Finset.univ (fun c => h2 c ((rg_iff hm).1 hx) (f c) ((CXV.sm_iff _ m _ _ _).2 (h5 c))) fun _ => 1
    refine (CXV.sm_iff cs m χ _ _).1 ?_
    simpa only [one_mul] using h8

end TAUG

end Part_TAU6

section Part_TAU7

set_option linter.all false

set_option maxHeartbeats 2000000

open Topology Filter Set

namespace TAUG

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR one_RR)

open CLHREAL (wa wa_eq wC wC_cv pr_wC ptt ptt_surj wC_ptt)

open FUSSLINK (pcs pchi Comps em)

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open LF (RS Rg IsSl)

open TAU

open VTX LINKM

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ}

/-- the coordinate at `i`, with the value `1` at `z` -/
noncomputable def ll (i : B) (z : B → ℂ) : (B → ℂ) →L[ℂ] ℂ := (z i)⁻¹ • ContinuousLinearMap.proj i

theorem ll_apply (x : B → ℂ) : ll i z x = (z i)⁻¹ * x i := rfl

theorem pz0 (hP : Comps M {i} P) (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ b i = 0) (c : Fin r) : CXV.prL cs (P c) z = 0 := CXV.nondeg (pcs cs (P c)) fun k => by
  rw [CXV.prL_spec cs (P c) k]
  refine (hz _ (simple_RR cs k.1)).2 ?_
  have : k.1 ≠ i := fun h => ((hP.cover k.1).2 ⟨c, k.2⟩) (by simpa using h)
  simp [simpleRoot, Finsupp.single_apply, this]

theorem inA_inj (hP : Comps M {i} P) {x : B → ℂ} (h0 : x i = 0) (h : ∀ c, CXV.prL cs (P c) x = 0) : x = 0 := by
  have h1 := TAUV.inA_reA hP h0
  have h2 : TAUV.reA P x = 0 := funext fun c => by rw [← TAUV.prL_inA cs hP (TAUV.reA P x) c, h1, h c]; rfl
  rw [← h1, h2, map_zero]

theorem zi (hP : Comps M {i} P) (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ b i = 0) : z i ≠ 0 := fun h => by
  have h1 := inA_inj (cs := cs) hP h (pz0 hP hz)
  have := (hz _ (simple_RR cs i)).1 (by rw [h1, map_zero])
  simp [simpleRoot] at this

theorem hyp (hP : Comps M {i} P) (L : Loc cs χ m R R' i z t p) (hm : 1 ≤ m) : Hyp (CXV.aF cs m) (CXV.vF cs m) ((m : ℝ) * χ.order) (fun x => (fun c => p c x : US P)) (ll i z) z (URg cs) := by
  have hd : HasFDerivAt (fun x => (fun c => p c x : US P)) (ContinuousLinearMap.pi fun c => (t c) • CXV.prL cs (P c)) z := hasFDerivAt_pi.2 fun c => (L.loc c).der
  have ht : ∀ c, (t c) ≠ 0 := fun c => (L.loc c).ne
  have h0 := zi hP L.mir
  refine ⟨AnalyticAt.pi fun c => (L.loc c).an, funext fun c => (L.loc c).zero, ?_, by rw [ll_apply, inv_mul_cancel₀ h0], fun j hj => ?_, tests hP L hm, reg_near hP L hm⟩
  · rw [hd.fderiv]
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h1 : ∀ c, CXV.prL cs (P c) x = 0 := fun c => by
        have h2 : (t c) • CXV.prL cs (P c) x = 0 := congrFun (congrArg Prod.fst hx) c
        exact (smul_eq_zero.1 h2).resolve_left (ht c)
      have h3 : (z i)⁻¹ * x i = 0 := congrArg Prod.snd hx
      exact inA_inj hP ((mul_eq_zero.1 h3).resolve_left (inv_ne_zero h0)) h1
    · rintro ⟨η, δ⟩
      refine ⟨TAUV.inA P (fun c => (t c)⁻¹ • η c) + δ • z, Prod.ext (funext fun c => ?_) ?_⟩
      · show (t c) • CXV.prL cs (P c) (TAUV.inA P (fun c => (t c)⁻¹ • η c) + δ • z) = η c
        rw [map_add, map_smul, pz0 hP L.mir, smul_zero, add_zero, TAUV.prL_inA cs hP, smul_inv_smul₀ (ht c)]
      · show (z i)⁻¹ * (TAUV.inA P (fun c => (t c)⁻¹ • η c) i + δ * z i) = δ
        rw [TAUV.inA_i hP, zero_add]; field_simp
  · show (z i)⁻¹ * ((j.1.1 i : ℝ) : ℂ) = 0
    rw [(L.mir _ j.1.2).1 hj]; simp

/-- **the fibre coordinate**, with the equality `f = K τ + f ∘ ξ ∘ p` near `ξ(u)` -/
theorem tau_ex (hM : IsIrreducible M) (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hP : Comps M {i} P) (L : Loc cs χ m R R' i z t p) {ξ : US P → B → ℂ} (hξ : IsSec cs z p ξ) :
    ∃ τ : (B → ℂ) → ℂ, AnalyticAt ℂ τ z ∧ (∀ᶠ u in 𝓝 (0 : US P), τ (ξ u) = 0) ∧ (∃ L : (B → ℂ) ≃L[ℂ] US P × ℂ, HasStrictFDerivAt (fun x => (fun c => p c x, τ x)) (L : (B → ℂ) →L[ℂ] US P × ℂ) z) ∧
      (∀ g : W, ac cs g z = z → ∀ᶠ x in 𝓝 z, τ (ac cs g x) = τ x) ∧
      ∃ O ∈ 𝓝 z, ∀ᶠ u in 𝓝 (0 : US P), AnalyticAt ℂ τ (ξ u) ∧ ∀ e : Reg cs, vc cs e.1 = ξ u → ∀ f ∈ R e, ∃ K : ℂ, (∀ᶠ y in 𝓝 (ξ u), f y = K * τ y + f (ξ fun c => p c y)) ∧
        ∀ᶠ u' in 𝓝 u, ∀ x ∈ O, (∀ c, p c x = u' c) → ∀ e' : Reg cs, vc cs e'.1 = x → (fun y => K * τ y + f (ξ fun c => p c y)) ∈ R e' := by
  classical
  have H := CXV.rs cs m hM χ hm
  have C := rclass hm hR
  have hh := hyp hP L hm
  obtain ⟨Y, N₁, hN₁, hY, key⟩ := td_ex H hh hξ.an hξ.zero (hξ.sec.mono fun u hu => funext hu)
  have act : ∀ g : W, wC cs g z = z → ∃ g' : US P →L[ℂ] US P, ∀ᶠ x in 𝓝 z, (fun c => p c (wC cs g x) : US P) = g' fun c => p c x := fun g hg => by
    obtain ⟨u, -, h2⟩ := (SEQU.unitProof_SEQ B W M cs hM χ m hm R i r P hP R' z t p L g).2 ((SEQU.stab hM χ L.mir g).1 hg)
    refine ⟨ContinuousLinearMap.pi fun c => (wC (pcs cs (P c)) (u c)).comp (ContinuousLinearMap.proj c), h2.mono fun x hx => funext fun c => ?_⟩
    have := hx c
    rwa [SEQU.ac_eq, SEQU.ac_eq] at this
  choose! g' hg' using act
  have hN : ∀ᶠ x in 𝓝 z, x ∈ N₁ ∧ ∀ g : W, wC cs g z = z → wC cs g x ∈ N₁ ∧ (fun c => p c (wC cs g x) : US P) = g' g fun c => p c x := by
    refine Filter.Eventually.and hN₁ (eventually_all.2 fun g => ?_)
    by_cases hg : wC cs g z = z
    · filter_upwards [hg' g hg, (wC cs g).continuous.continuousAt.eventually (show N₁ ∈ 𝓝 (wC cs g z) by rw [hg]; exact hN₁)] with x h1 h2 _ using ⟨h2, h1⟩
    · exact Eventually.of_forall fun x h => absurd h hg
  obtain ⟨r₀, ⟨V, Q, Λ, X, cV, hQ, hVN⟩, hr₀⟩ := ((key _ hN).and self_mem_nhdsWithin).exists
  have h1 : ((0 : US P), (1 : ℂ)) ∈ V ×ˢ Q := ⟨X.zV, X.oneQ⟩
  have hY1 : Y (0, 1) = z := by have := X.xY 0 X.zV; rwa [X.x0, hξ.zero] at this
  have hXc : ContinuousAt (fun x => ((fun c => p c x : US P), ll i z x)) z := hh.an.continuousAt.prodMk (ll i z).continuous.continuousAt
  have hX1 : ((fun c => p c z : US P), ll i z z) = (0, 1) := Prod.ext hh.zero hh.lz
  refine ⟨tau (fun x => (fun c => p c x : US P)) (ll i z) Λ ξ, ?_, ?_, ?_, fun g hg => ?_, {x | x ∈ N₁ ∧ ll i z x ∈ Metric.closedBall 1 r₀}, ?_, ?_⟩
  · have := X.tau_an h1; rwa [hY1] at this
  · filter_upwards [X.oV.mem_nhds X.zV] with u hu using X.tau_x hu
  · have := X.chart h1; rwa [hY1] at this
  · rw [SEQU.ac_eq] at hg
    have hgc : Tendsto (g' g) (𝓝 0) (𝓝 0) := by have := (g' g).continuous.tendsto 0; rwa [map_zero] at this
    have e1 : ∀ᶠ u in 𝓝 (0 : US P), u ∈ V ∧ g' g u ∈ V ∧ ξ (g' g u) = wC cs g (ξ u) := by
      have k1 : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
      filter_upwards [X.oV.mem_nhds X.zV, hgc.eventually (X.oV.mem_nhds X.zV), hξ.eqv g (by rw [SEQU.ac_eq]; exact hg), k1.eventually (hg' g hg)] with u a1 a2 a3 a4
      refine ⟨a1, a2, ?_⟩
      simp only [SEQU.ac_eq] at a3
      rw [a4] at a3
      rwa [show (fun c => p c (ξ u) : US P) = u from X.xP a1] at a3
    obtain ⟨ρ, ρ0, hb⟩ := Metric.eventually_nhds_iff_ball.1 e1
    have hl : ∀ x, ll i z (wC cs g x) = ll i z x := fun x => by
      have k0 := zi hP L.mir
      have k1 : (x - (ll i z x) • z) i = 0 := by show x i - ((z i)⁻¹ * x i) * z i = 0; field_simp; ring
      have k2 := TAUV.keep L.mir hg k1
      rw [map_sub, map_smul, hg] at k2
      have k3 : wC cs g x i - ((z i)⁻¹ * x i) * z i = 0 := k2
      rw [ll_apply, ll_apply, sub_eq_zero.1 k3]; field_simp
    have hinv := X.inv H (g := wC cs g) (g' := g' g) (V' := Metric.ball 0 ρ) Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self ρ0) (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2.1)
      (fun u hu s hs => by
        have hw : (u, s) ∈ V ×ˢ Q := ⟨(hb u hu).1, hs⟩
        obtain ⟨-, k1⟩ := hVN _ hw
        obtain ⟨k2, k3⟩ := k1 g hg
        have k4 := hY _ k2
        rw [show (fun c => p c (wC cs g (Y (u, s))) : US P) = g' g u by rw [k3]; exact congrArg (g' g) (X.D.pY _ hw), hl, X.D.lY _ hw] at k4
        exact k4)
      (fun u hu => (hb u hu).2.2) hl
      (fun x hx => (rg_iff hm).2 fun b hb => by
        rw [pr_wC]
        obtain ⟨w, k, hk⟩ := (mem_RR cs).1 hb
        exact (rg_iff hm).1 hx _ ((mem_RR cs).2 ⟨g⁻¹ * w, k, by rw [F16.Glue.geometricRepresentation_mul_apply, hk]⟩))
      (fun x hx f hf => (CXV.sm_iff cs m χ _ _).1 (HREALM.sol_act cs χ m g ((CXV.sm_iff cs m χ _ _).2 hf)))
    have k1 : ∀ᶠ x in 𝓝 z, ((fun c => p c x : US P), ll i z x) ∈ Metric.ball 0 ρ ×ˢ Q := hXc.eventually (by show Metric.ball 0 ρ ×ˢ Q ∈ 𝓝 ((fun c => p c z : US P), ll i z z); rw [hX1]; exact (Metric.isOpen_ball.prod X.oQ).mem_nhds ⟨Metric.mem_ball_self ρ0, X.oneQ⟩)
    filter_upwards [k1, hN₁] with x k2 k3
    have := hinv _ k2
    rw [hY x k3] at this
    rw [SEQU.ac_eq]; exact this
  · have k1 : ∀ᶠ x in 𝓝 z, ll i z x ∈ Metric.closedBall 1 r₀ := (ll i z).continuous.continuousAt.eventually (show Metric.closedBall (1 : ℂ) r₀ ∈ 𝓝 (ll i z z) by rw [hh.lz]; exact Metric.closedBall_mem_nhds _ hr₀)
    filter_upwards [hN₁, k1] with x a1 a2 using ⟨a1, a2⟩
  · have e1 : ∀ᶠ u in 𝓝 (0 : US P), u ∈ V := X.oV.mem_nhds X.zV
    filter_upwards [e1] with u hu
    refine ⟨by have := X.tau_an (w := (u, ll i z (ξ u))) ⟨hu, X.xQ u hu⟩; rwa [X.xY u hu] at this, fun e he f hf => ?_⟩
    have hrg : ξ u ∈ Rg (CXV.aF cs m) := (rg_iff hm).2 fun b hb => by
      rw [← he]; exact pr_ne cs (CLSOL.mem_RR cs |>.1 hb) e.2
    obtain ⟨K, hK0, hK⟩ := X.tube C (isCompact_closedBall 1 r₀) hQ hu hrg ⟨e, he, hf⟩
    refine ⟨K, hK0, hK.mono fun u' h x hx hxu e' he' => ?_⟩
    have := h _ hx.2
    rw [show ((u', ll i z x) : US P × ℂ) = ((fun c => p c x : US P), ll i z x) from Prod.ext (funext hxu).symm rfl, hY x hx.1, ← he'] at this
    exact cl_mem this

end TAUG

end Part_TAU7

section Part_TAUK1

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace TAUG

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR one_RR)

open FUSSLINK (pcs pchi Comps em)

open SOLM (IsSolm)

open LF (RS Rg IsSl)

open TAU VTX LINKM

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Ode

/-- `φ' → L` and `φ` has a limit, at `-∞`: so `L = 0` -/
theorem lim0 {φ φ' : ℝ → ℂ} {δ : ℝ} {a L : ℂ} (h : ∀ s < δ, HasDerivAt φ (φ' s) s) (h1 : Tendsto φ atBot (𝓝 a)) (h2 : Tendsto φ' atBot (𝓝 L)) : L = 0 := by
  have h3 : Tendsto (fun s => φ (s + 1) - φ s) atBot (𝓝 0) := by
    have := (h1.comp (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id)).sub h1
    simpa using this
  have h4 : Tendsto (fun s => φ (s + 1) - φ s - L) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h2 (ε / 2) (by linarith))
    filter_upwards [eventually_le_atBot (s₀ - 1), eventually_lt_atBot (δ - 1)] with s hs hs'
    have k1 : ∀ x ∈ Icc s (s + 1), HasDerivWithinAt (fun x => φ x - (x : ℂ) * L) (φ' x - L) (Icc s (s + 1)) x := fun x hx => by
      have k2 := (h x (by linarith [hx.2])).sub ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const L)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at k2
      exact k2.hasDerivWithinAt
    have k3 := (convex_Icc s (s + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε / 2) k1 (fun x hx => by
      have := hs₀ x (by linarith [hx.2]); rw [dist_eq_norm] at this; exact this.le) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    have k4 : φ (s + 1) - ((s + 1 : ℝ) : ℂ) * L - (φ s - (s : ℂ) * L) = φ (s + 1) - φ s - L := by push_cast; ring
    rw [k4] at k3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have k5 : ‖(s + 1 : ℝ) - s‖ = 1 := by norm_num
    rw [k5] at k3; linarith
  have h5 := h3.sub h4
  have h6 : Tendsto (fun _ : ℝ => L) atBot (𝓝 0) := by simpa using h5
  exact tendsto_nhds_unique tendsto_const_nhds h6

/-- **one number**: `φ' = φ - K c D` near each point with a number `K` that can depend on the point, `φ → 1`, `D → d`: all the numbers are `1 / (c d)` -/
theorem oneK {φ D : ℝ → ℂ} {δ : ℝ} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hD0 : ∀ s < δ, D s ≠ 0) (hD : Tendsto D atBot (𝓝 d)) (hφ : Tendsto φ atBot (𝓝 1))
    (h : ∀ s < δ, ∃ K : ℂ, ∀ᶠ s' in 𝓝 s, HasDerivAt φ (φ s' - K * c * D s') s') {s₁ : ℝ} (hs₁ : s₁ < δ) {K₁ : ℂ} (hK₁ : ∀ᶠ s' in 𝓝 s₁, HasDerivAt φ (φ s' - K₁ * c * D s') s') : K₁ = (c * d)⁻¹ := by
  have uq : ∀ s < δ, ∀ K K' : ℂ, HasDerivAt φ (φ s - K * c * D s) s → HasDerivAt φ (φ s - K' * c * D s) s → K = K' := fun s hs K K' h1 h2 => by
    have h3 := sub_right_injective (h1.unique h2)
    exact mul_right_cancel₀ hc (mul_right_cancel₀ (hD0 s hs) h3)
  have key : ∀ s ∈ Iio δ, ∀ K : ℂ, HasDerivAt φ (φ s - K * c * D s) s → K = K₁ := by
    refine lc isOpen_Iio isPreconnected_Iio (p := fun s => ∀ K : ℂ, HasDerivAt φ (φ s - K * c * D s) s → K = K₁) (fun s hs => ?_) hs₁ fun K hK => uq _ hs₁ _ _ hK hK₁.self_of_nhds
    obtain ⟨K, hK⟩ := h s hs
    refine ⟨_, hK, fun t₁ h1 t₂ h2 p1 K' hK' => ?_⟩
    rw [uq _ h2.2 _ _ hK' h2.1]; exact p1 K h1.1
  have h1 : ∀ s < δ, HasDerivAt φ (φ s - K₁ * c * D s) s := fun s hs => by
    obtain ⟨K, hK⟩ := h s hs
    have := hK.self_of_nhds
    rwa [key s hs K this] at this
  have h2 := lim0 h1 hφ (hφ.sub (hD.const_mul (K₁ * c)))
  have h3 : K₁ * (c * d) = 1 := by linear_combination -h2
  exact eq_inv_of_mul_eq_one_left h3

end Ode

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}

local notation "ka" => EXTENDM.ka

theorem ka_eq (χ : Bicolouring cs) (m : ℕ) : ((ka χ m : ℝ) : ℂ) = (((m : ℝ) * χ.order : ℝ) : ℂ) / 2 + 1 := by unfold EXTENDM.ka; push_cast; ring

/-- Euler for a solution -/
theorem euler {f : (B → ℂ) → ℂ} {x : B → ℂ} (h : IsSolm cs χ m f x) : fderiv ℂ f x x = (ka χ m : ℂ) * f x := by
  rw [ka_eq]; exact (((CXV.sm_iff cs m χ f x).1 h).2.self_of_nhds).2

/-- **Euler for a local form** at a regular point: `dP_c(x) x = (κ / κ_c) P_c(x)` -/
theorem eulerP {K : Set B} (hK : IsIrreducible (F13.restrictMatrix M K)) (hm : 1 ≤ m) {p : (B → ℂ) → K → ℂ} {x : B → ℂ} (hp : AnalyticAt ℂ p x) (hr : ∀ b ∈ RR (pcs cs K), pr (F13.restrictMatrix M K) b (p x) ≠ 0)
    (hs : ∀ f, IsSolm (pcs cs K) (pchi χ K) m f (p x) → IsSolm cs χ m (fun y => f (p y)) x) : fderiv ℂ p x x = ((ka χ m / ka (pchi χ K) m : ℝ) : ℂ) • p x := by
  funext k
  obtain ⟨f, h1, h2⟩ := sol_ex (CXV.rs (pcs cs K) m hK (pchi χ K) hm) ((rg_iff hm).2 hr) (ContinuousLinearMap.proj k)
  have h3 := (CXV.sm_iff _ m _ _ _).2 h1
  have e1 := euler h3
  have e2 := euler (hs f h3)
  have h4 : fderiv ℂ (fun y => f (p y)) x = (fderiv ℂ f (p x)).comp (fderiv ℂ p x) := (h1.1.differentiableAt.hasFDerivAt.comp x hp.differentiableAt.hasFDerivAt).fderiv
  rw [h4, ContinuousLinearMap.comp_apply] at e2
  rw [h2] at e1 e2
  have e3 : p x k = (ka (pchi χ K) m : ℂ) * f (p x) := e1
  have e4 : fderiv ℂ p x x k = (ka χ m : ℂ) * f (p x) := e2
  have h0 : ((ka (pchi χ K) m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (EXTENDM.ka_pos _ m).ne'
  rw [Pi.smul_apply, smul_eq_mul, e4, e3]; push_cast; field_simp

/-- **the scaling of a period map** -/
theorem scale {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (hM : IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B} (hst : ODDPLAN.IsSt cs χ st) {Φ : VC cs ≃ₜ VC cs} (h : EXTENDM.IsHolForm cs χ st m Φ) (e : Reg cs) (s : ℝ) :
    (toVC cs).symm (Φ ((vcH cs).symm (((Real.exp (s / ka χ m) : ℝ) : ℂ) • vc cs e.1))) = Real.exp s • (toVC cs).symm (Φ e.1) := by
  obtain ⟨Φr, h1, h2, -⟩ := EXTENDM.restr h
  have h3 := EXTENDM.dil χ hM hm2 hst h2 e (s / ka χ m)
  rw [mul_div_cancel₀ _ (EXTENDM.ka_pos χ m).ne'] at h3
  have h4 : (vcH cs).symm (((Real.exp (s / ka χ m) : ℝ) : ℂ) • vc cs e.1) = (EXTENDM.ex ((s / ka χ m : ℝ) : ℂ) e).1 := by
    refine (vcH cs).injective ?_
    rw [Homeomorph.apply_symm_apply]
    have := EXTENDM.ex_rv ((s / ka χ m : ℝ) : ℂ) e
    rw [← Complex.ofReal_exp] at this
    exact this.symm
  have h5 : ∀ e : Reg cs, ENDN.TT Φr 1 e = (toVC cs).symm (Φ e.1) := fun e => by
    rw [h1]; unfold ENDN.TT; rw [one_smul]; rfl
  rw [h4, ← h5, ← h5]; exact h3

end TAUG

end Part_TAUK1

section Part_SCA

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter Set

namespace SCAL

theorem conn {V J : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite J] (α : J → V →L[ℂ] ℂ) {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) : IsPreconnected (U ∩ {x | ∀ j, α j x ≠ 0}) := by
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  let f : ℂ → V := fun z => u + z • (v - u)
  have hf : Continuous f := by fun_prop
  have f0 : f 0 = u := by simp [f]
  have f1 : f 1 = v := by simp [f]
  let bad : Set ℂ := ⋃ b : J, {z | α b (f z) = 0}
  have hbad : bad.Finite := Set.finite_iUnion fun b => Set.Subsingleton.finite fun z hz w hw => by
    have h1 : α b u + z * α b (v - u) = 0 := by have : α b (f z) = 0 := hz; rwa [map_add, map_smul, smul_eq_mul] at this
    have h2 : α b u + w * α b (v - u) = 0 := by have : α b (f w) = 0 := hw; rwa [map_add, map_smul, smul_eq_mul] at this
    have h3 : (z - w) * α b (v - u) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · rw [h, mul_zero, add_zero] at h1; exact absurd h1 (hu.2 b)
  have hg : ∀ z, z ∉ bad ↔ ∀ j, α j (f z) ≠ 0 := fun z => by
    simp only [bad, Set.mem_iUnion, not_exists]; exact Iff.rfl
  let pt : ℝ → ℝ → ℂ := fun η t => ⟨t, η * (t * (1 - t))⟩
  have cpt : Continuous fun v : ℝ × ℝ => pt v.1 v.2 := by
    have : (fun v : ℝ × ℝ => pt v.1 v.2) = fun v => Complex.equivRealProdCLM.symm (v.2, v.1 * (v.2 * (1 - v.2))) := by funext v; apply Complex.ext <;> simp [pt]
    rw [this]; fun_prop
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, f (pt η t) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hf.comp cpt).continuousAt.eventually (hU.mem_nhds ?_)
    show f (pt 0 t) ∈ U
    have h2 := hc hu.1 hv.1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h3 : f (pt 0 t) = (1 - t) • u + t • v := by
      have : pt 0 t = (t : ℂ) := by apply Complex.ext <;> simp [pt]
      rw [this]; show u + ((t : ℝ) : ℂ) • (v - u) = _
      rw [Complex.coe_smul]; module
    rw [h3]; exact h2
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η, ⟨e1, e2⟩, e3⟩ := ((Set.Ioo_infinite hδ).diff (hbad.image fun b : ℂ => b.im / (b.re * (1 - b.re)))).nonempty
  have h3 := h2 (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)
  refine ⟨(fun t => f (pt η t)) '' Set.Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (hf.comp (cpt.comp (by fun_prop : Continuous fun t : ℝ => (η, t)))).continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨h3 t ht, (hg _).1 fun hb => ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · have : pt η t = 0 := by rw [← h]; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 0).2 (by rw [f0]; exact hu.2) hb
    rcases ht.2.eq_or_lt with h' | h'
    · have : pt η t = 1 := by rw [h']; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 1).2 (by rw [f1]; exact hv.2) hb
    · refine e3 ⟨_, hb, ?_⟩
      show η * (t * (1 - t)) / (t * (1 - t)) = η
      have : t * (1 - t) ≠ 0 := (mul_pos h (by linarith)).ne'
      field_simp
  · show f (pt η 0) = u
    have : pt η 0 = 0 := by apply Complex.ext <;> simp [pt]
    rw [this, f0]
  · show f (pt η 1) = v
    have : pt η 1 = 1 := by apply Complex.ext <;> simp [pt]
    rw [this, f1]

/-- **the estimate**: `φ' = φ - c D` for `s ≤ 0`, `|c (D - d)| ≤ C₁ e^(α s)`, `α < 1` -/
theorem est {φ D : ℝ → ℂ} {c d : ℂ} {α C₁ : ℝ} (hα : α < 1) (hC : 0 ≤ C₁) (h : ∀ s ≤ 0, HasDerivAt φ (φ s - c * D s) s) (hD : ∀ s ≤ 0, ‖c * (D s - d)‖ ≤ C₁ * Real.exp (α * s)) :
    ∀ s ≤ 0, ‖(φ s - c * d) - Real.exp s * (φ 0 - c * d)‖ ≤ C₁ / (1 - α) * Real.exp (α * s) := by
  intro s hs
  have hα' : 0 < 1 - α := by linarith
  let f : ℝ → ℂ := fun x => ((Real.exp x : ℝ) : ℂ) * (φ (-x) - c * d) - (φ 0 - c * d)
  have hf : ∀ x, 0 ≤ x → HasDerivAt f (((Real.exp x : ℝ) : ℂ) * (c * (D (-x) - d))) x := fun x hx => by
    have h1 : HasDerivAt (fun x => φ (-x)) (-(φ (-x) - c * D (-x))) x := by
      have h0 : HasDerivAt (φ ∘ Neg.neg) ((-1 : ℝ) • (φ (-x) - c * D (-x))) x := (h (-x) (by linarith)).scomp x (hasDerivAt_neg x)
      rw [neg_one_smul] at h0; exact h0
    have h2 := ((Real.hasDerivAt_exp x).ofReal_comp.mul (h1.sub_const (c * d))).sub_const (φ 0 - c * d)
    refine h2.congr_deriv ?_
    ring
  let B : ℝ → ℝ := fun x => C₁ / (1 - α) * Real.exp ((1 - α) * x)
  have hB : ∀ x, HasDerivAt B (C₁ * Real.exp ((1 - α) * x)) x := fun x => by
    have h1 : HasDerivAt (fun x => Real.exp ((1 - α) * x)) (Real.exp ((1 - α) * x) * (1 - α)) x := by
      have := ((hasDerivAt_id x).const_mul (1 - α)).exp
      simpa using this
    refine (h1.const_mul (C₁ / (1 - α))).congr_deriv ?_
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := fun x => ((Real.exp x : ℝ) : ℂ) * (c * (D (-x) - d))) (a := 0) (b := -s) (B := B) (B' := fun x => C₁ * Real.exp ((1 - α) * x))
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt) (fun x hx => (hf x hx.1).hasDerivWithinAt)
    (by show ‖((Real.exp 0 : ℝ) : ℂ) * (φ (-0) - c * d) - (φ 0 - c * d)‖ ≤ _
        rw [Real.exp_zero, neg_zero]; simp [B]; positivity)
    hB (fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (hD (-x) (by linarith [hx.1])) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring) (x := -s) ⟨by linarith, le_rfl⟩
  have e1 : (φ s - c * d) - Real.exp s * (φ 0 - c * d) = ((Real.exp s : ℝ) : ℂ) * f (-s) := by
    have h9 : ((Real.exp s : ℝ) : ℂ) * ((Real.exp (-s) : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    show _ = ((Real.exp s : ℝ) : ℂ) * (((Real.exp (-s) : ℝ) : ℂ) * (φ (- -s) - c * d) - (φ 0 - c * d))
    rw [neg_neg]
    linear_combination -(φ s - c * d) * h9
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left key (Real.exp_pos _).le).trans (le_of_eq ?_)
  show Real.exp s * (C₁ / (1 - α) * Real.exp ((1 - α) * -s)) = _
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

end SCAL

end Part_SCA

section Part_TAUK2

set_option linter.all false

set_option maxHeartbeats 4000000

open Topology Filter Set

namespace TAUG

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR one_RR)

open FUSSLINK (pcs pchi Comps em)

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open LF (RS Rg IsSl)

open TAU VTX LINKM

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

local notation "ka" => EXTENDM.ka

theorem sol_open {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {f : (B → ℂ) → ℂ} {x : B → ℂ} (h : IsSolm cs χ m f x) : ∀ᶠ y in 𝓝 x, IsSolm cs χ m f y := by
  have h1 := (CXV.sm_iff cs m χ f x).1 h
  filter_upwards [h1.1.eventually_analyticAt, h1.2.eventually_nhds] with y a1 a2 using (CXV.sm_iff cs m χ f y).2 ⟨a1, a2⟩

theorem alg {G dg K D κ c₀ : ℂ} (h9 : c₀ * κ = 1) (e3 : K * D + κ * dg = κ * G) : dg = G - K * c₀ * D := by linear_combination c₀ * e3 + (G - dg) * h9

section Path

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {r : ℕ} {P : Fin r → Set B}

/-- the numbers `κ_c` -/
noncomputable def kc (χ : Bicolouring cs) (m : ℕ) (P : Fin r → Set B) (c : Fin r) : ℝ := ka (pchi χ (P c)) m

theorem kc_one (χ : Bicolouring cs) (m : ℕ) (c : Fin r) : 1 ≤ kc χ m P c := by
  show 1 ≤ ((m : ℝ) * ((pchi χ (P c)).order : ℝ) + 2) / 2
  have : (0 : ℝ) ≤ (m : ℝ) * ((pchi χ (P c)).order : ℝ) := by positivity
  linarith

/-- the path -/
noncomputable def pw (χ : Bicolouring cs) (m : ℕ) (P : Fin r → Set B) (u : US P) (s : ℝ) : US P := fun c => ((Real.exp (s / kc χ m P c) : ℝ) : ℂ) • u c

variable {χ : Bicolouring cs} {m : ℕ}

theorem pw0 (u : US P) : pw χ m P u 0 = u := funext fun c => by show ((Real.exp (0 / kc χ m P c) : ℝ) : ℂ) • u c = u c; rw [zero_div, Real.exp_zero]; simp

theorem pwN {u : US P} {s a : ℝ} (ha : 0 ≤ a) (h : ∀ c, Real.exp (s / kc χ m P c) ≤ a) : ‖pw χ m P u s‖ ≤ a * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  show ‖((Real.exp (s / kc χ m P c) : ℝ) : ℂ) • u c‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (h c) (norm_le_pi_norm u c) (norm_nonneg _) ha

theorem pw2 (u : US P) {s : ℝ} (hs : s < Real.log 2) : ‖pw χ m P u s‖ ≤ 2 * ‖u‖ := pwN (by norm_num) fun c => by
  rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  refine Real.exp_le_exp.2 ?_
  have k0 := kc_one (P := P) χ m c
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

theorem pwR {u : US P} (hur : URg cs u) (s : ℝ) : URg cs (pw χ m P u s) := fun c b hb' h => by
  have h1 : ((Real.exp (s / kc χ m P c) : ℝ) : ℂ) * pr (F13.restrictMatrix M (P c)) b (u c) = 0 := by rw [← smul_eq_mul, ← map_smul]; exact h
  exact (mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (hur c b hb')) h1

theorem pwD (u : US P) (s : ℝ) : HasDerivAt (pw χ m P u) (fun c => (((kc χ m P c)⁻¹ : ℝ) : ℂ) • pw χ m P u s c) s := hasDerivAt_pi.2 fun c => by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (s / kc χ m P c)) (Real.exp (s / kc χ m P c) * (kc χ m P c)⁻¹) s := by
    have := ((hasDerivAt_id s).div_const (kc χ m P c)).exp
    simpa [div_eq_mul_inv] using this
  have h2 := h1.ofReal_comp.smul_const (u c)
  refine h2.congr_deriv ?_
  show _ = (((kc χ m P c)⁻¹ : ℝ) : ℂ) • (((Real.exp (s / kc χ m P c) : ℝ) : ℂ) • u c)
  rw [smul_smul]; push_cast; rw [mul_comm]

theorem pwL (u : US P) : Tendsto (pw χ m P u) atBot (𝓝 0) := tendsto_pi_nhds.2 fun c => by
  have k1 : 0 < kc χ m P c := lt_of_lt_of_le one_pos (kc_one χ m c)
  have h1 : Tendsto (fun s : ℝ => Real.exp (s / kc χ m P c)) atBot (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const k1)
  have h2 : Tendsto (fun s : ℝ => ((Real.exp (s / kc χ m P c) : ℝ) : ℂ)) atBot (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp h1
  have h3 := h2.smul_const (u c)
  rw [Complex.ofReal_zero, zero_smul] at h3
  exact h3

theorem pwF {st : B → B} {s' : ∀ c, P c → P c} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {i : B} (hP : Comps M {i} P) (hm2 : 2 ≤ m) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c))
    (hS : Small cs χ m st s' R' Φ) {u : US P} (hur : URg cs u) (s : ℝ) : fp cs Φ (pw χ m P u s) = Real.exp s • fp cs Φ u := funext fun c => by
  obtain ⟨e, he⟩ := reg_ex (cs := pcs cs (P c)) (hur c)
  have h1 := scale (hP.irr c) hm2 (hs c) (hS.hol c) e s
  have h2 : (vcH (pcs cs (P c))).symm (u c) = e.1 := by rw [← he]; exact (vcH (pcs cs (P c))).symm_apply_apply e.1
  show (toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (((Real.exp (s / kc χ m P c) : ℝ) : ℂ) • u c))) = Real.exp s • (toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (u c)))
  rw [h2, ← he]; exact h1

theorem fp_inj {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {u u' : US P} (h : fp cs Φ u = fp cs Φ u') : u = u' := funext fun c =>
  (vcH (pcs cs (P c))).symm.injective ((Φ c).injective ((toVC (pcs cs (P c))).symm.injective (congrFun h c)))

end Path

end TAUG

end Part_TAUK2

section Part_TAUK3

set_option linter.all false

set_option maxHeartbeats 4000000

open Topology Filter Set

namespace TAUG

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR one_RR)

open FUSSLINK (pcs pchi Comps em)

open FUSSPL (Fw)

open VIII11M FLATCHARTS

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open LF (RS Rg IsSl)

open TAU VTX LINKM

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

local notation "ka" => EXTENDM.ka

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- `g` is a germ of `k + i t_A` at `u` -/
def Gm (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (k : US P → ℂ) (u : US P) (A : Finset Cl) (g : (B → ℂ) → ℂ) : Prop :=
  ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → k u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g (ξ u')

/-- `g = K T + g ∘ ξ ∘ p` near `ξ(u)` -/
def Eqq (p : ∀ c, (B → ℂ) → P c → ℂ) (ξ : US P → B → ℂ) (T g : (B → ℂ) → ℂ) (K : ℂ) (u : US P) : Prop := ∀ᶠ y in 𝓝 (ξ u), g y = K * T y + g (ξ fun c => p c y)

/-- `k + i t_A` along the path of `u` -/
noncomputable def ph (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (k : US P → ℂ) (A : Finset Cl) (u : US P) (s : ℝ) : ℂ :=
  k (pw χ m P u s) + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ (pw χ m P u s))

/-- the data on the ball of radius `ρ` -/
structure PD (R : Reg cs → Set ((B → ℂ) → ℂ)) (p : ∀ c, (B → ℂ) → P c → ℂ) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (k : US P → ℂ) (T : (B → ℂ) → ℂ) (D : US P → ℂ) (O : Set (B → ℂ)) (ρ : ℝ) : Prop where
  rp : 0 < ρ
  d0 : D 0 ≠ 0
  dd : DifferentiableAt ℂ D 0
  dn : ∀ u ∈ Metric.ball (0 : US P) ρ, D u ≠ 0
  ev : ∀ u ∈ Metric.ball (0 : US P) ρ, URg cs u → ∃ x : Reg cs, vc cs x.1 = ξ u ∧ ∀ A ∈ (MP hM χ hm2 hst).F, vt χ st m i 1 ∈ A → AtL χ hm2 hP hs κ τ A (fp cs Φ u) → ∃ g ∈ R x, Gm hM χ hm2 hst hP hs κ τ Φ ξ k u A g
  ks : ∀ u ∈ Metric.ball (0 : US P) ρ, ∀ x : Reg cs, vc cs x.1 = ξ u → ∀ g ∈ R x, ∃ K, Eqq p ξ T g K u ∧ ∀ y ∈ O, (fun c => p c y) = u → ∀ e' : Reg cs, vc cs e'.1 = y → (fun y => K * T y + g (ξ fun c => p c y)) ∈ R e'
  op : ∀ u ∈ Metric.ball (0 : US P) ρ, ∀ x : Reg cs, vc cs x.1 = ξ u → ∀ g ∈ R x, ∀ᶠ u' in 𝓝 u, ∀ x' : Reg cs, vc cs x'.1 = ξ u' → g ∈ R x'
  xc : ∀ u ∈ Metric.ball (0 : US P) ρ, ContinuousAt ξ u
  de : ∀ u, URg cs u → ∀ A, AtL χ hm2 hP hs κ τ A (fp cs Φ u) → ∀ s, pw χ m P u s ∈ Metric.ball (0 : US P) ρ → ∀ x' : Reg cs, vc cs x'.1 = ξ (pw χ m P u s) → ∀ g ∈ R x', Gm hM χ hm2 hst hP hs κ τ Φ ξ k (pw χ m P u s) A g → ∀ K, Eqq p ξ T g K (pw χ m P u s) →
    ∀ᶠ s' in 𝓝 s, HasDerivAt (ph hM χ hm2 hst hP hs κ τ Φ k A u) (ph hM χ hm2 hst hP hs κ τ Φ k A u s' - K * ((ka χ m : ℝ) : ℂ)⁻¹ * D (pw χ m P u s')) s'

end Def

/-- the scaling of the facets and of `t_A` -/
theorem sclA {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} (hst : ODDPLAN.IsSt cs χ st)
    {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (hP : Comps M {i} P) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (v : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) {s : ℝ} (h0 : 0 < s) (h : AtL χ hm2 hP hs κ τ A v) :
    AtL χ hm2 hP hs κ τ A (s • v) ∧ tt hM χ hm2 hst hP hs κ τ A (s • v) = s * tt hM χ hm2 hst hP hs κ τ A v := by
  obtain ⟨-, -, -, -, -, -, sc⟩ := unitProof_DATM B W M cs hM χ m hm2 st hst i r P hP s' hs κ τ
  let q : ∀ c, (P c → ℝ) × (P c → ℝ) := fun c => toVC (pcs cs (P c)) (v c)
  have hq : (fun c => (toVC (pcs cs (P c))).symm (q c)) = v := funext fun c => (toVC (pcs cs (P c))).symm_apply_apply _
  have hq2 : (fun c => (toVC (pcs cs (P c))).symm ((s • q) c)) = s • v := funext fun c => by
    show (toVC (pcs cs (P c))).symm (s • q c) = s • v c
    exact ((toVC (pcs cs (P c))).symm.map_smul s (q c)).trans (congrArg (s • ·) (congrFun hq c))
  have h1 : AtL χ hm2 hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm ((s • q) c)) ↔ AtL χ hm2 hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm (q c)) := (sc A q s h0).1
  have h2 : AtL χ hm2 hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm (q c)) → tt hM χ hm2 hst hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm ((s • q) c)) = s * tt hM χ hm2 hst hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm (q c)) := (sc A q s h0).2
  rw [hq2, hq] at h1 h2
  exact ⟨h1.2 h, h2 h⟩

theorem pd_ex {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} (hst : ODDPLAN.IsSt cs χ st)
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R)
    {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (hP : Comps M {i} P) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
    {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} (hS : Small cs χ m st s' R' Φ) (hL : Loc cs χ m R R' i z t p)
    {ξ : US P → B → ℂ} (hξ : IsSec cs z p ξ) {k : US P → ℂ} (hk : RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k) :
    ∃ T D O ρ, (∀ᶠ u in 𝓝 (0 : US P), T (ξ u) = 0) ∧ (∃ L : (B → ℂ) ≃L[ℂ] US P × ℂ, HasStrictFDerivAt (fun x => ((fun c => p c x : US P), T x)) (L : (B → ℂ) →L[ℂ] US P × ℂ) z) ∧
      (∀ g : W, ac cs g z = z → ∀ᶠ x in 𝓝 z, T (ac cs g x) = T x) ∧ O ∈ 𝓝 z ∧ PD hM χ hm2 hst hP hs κ τ R p Φ ξ k T D O ρ := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨T, T1, T2, ⟨LL, T3⟩, T4, O, hO, T5⟩ := tau_ex hM hm hR hP hL hξ
  let D : US P → ℂ := fun u => fderiv ℂ T (ξ u) (ξ u)
  have hξc : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have hD0 : D 0 ≠ 0 := fun h => by
    have e1 : (LL z).2 = 0 := by
      have k1 : HasFDerivAt T ((ContinuousLinearMap.snd ℂ (US P) ℂ).comp (LL : (B → ℂ) →L[ℂ] US P × ℂ)) z := (ContinuousLinearMap.snd ℂ (US P) ℂ).hasFDerivAt.comp z T3.hasFDerivAt
      have k2 := congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L z) (k1.unique T1.differentiableAt.hasFDerivAt)
      have k3 : (LL z).2 = fderiv ℂ T z z := k2
      rw [k3]; have : fderiv ℂ T (ξ 0) (ξ 0) = 0 := h
      rwa [hξ.zero] at this
    have e2 : (LL z).1 = 0 := funext fun c => by
      have k1 : HasFDerivAt (fun x => (fun c => p c x : US P)) ((ContinuousLinearMap.fst ℂ (US P) ℂ).comp (LL : (B → ℂ) →L[ℂ] US P × ℂ)) z := (ContinuousLinearMap.fst ℂ (US P) ℂ).hasFDerivAt.comp z T3.hasFDerivAt
      have hd : HasFDerivAt (fun x => (fun c => p c x : US P)) (ContinuousLinearMap.pi fun c => (t c) • CXV.prL cs (P c)) z := hasFDerivAt_pi.2 fun c => (hL.loc c).der
      have k2 := congrFun (congrArg (fun L : (B → ℂ) →L[ℂ] US P => L z) (k1.unique hd)) c
      have k3 : (LL z).1 c = (t c) • CXV.prL cs (P c) z := k2
      rw [k3, pz0 hP hL.mir, smul_zero]; rfl
    have e3 : z = 0 := LL.injective (by rw [map_zero]; exact Prod.ext e2 e1)
    exact zi hP hL.mir (by rw [e3]; rfl)
  have hDd : DifferentiableAt ℂ D 0 := by
    have k1 : DifferentiableAt ℂ (fun u => fderiv ℂ T (ξ u)) 0 := DifferentiableAt.comp (g := fderiv ℂ T) (f := ξ) (0 : US P) (by rw [hξ.zero]; exact T1.fderiv.differentiableAt) hξ.an.differentiableAt
    exact k1.clm_apply hξ.an.differentiableAt
  have hκ : ((ka χ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (EXTENDM.ka_pos χ m).ne'
  have hreg : ∀ᶠ x in 𝓝 z, x ∈ Rg (CXV.aF cs m) ↔ URg cs (fun c => p c x) := reg_near hP hL hm
  have hloc : ∀ᶠ x in 𝓝 z, ∀ c, AnalyticAt ℂ (p c) x ∧ ((∀ b ∈ RR cs, pr M b x ≠ 0) → ∀ f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (p c x) → IsSolm cs χ m (fun y => f (p c y)) x) :=
    eventually_all.2 fun c => (hL.loc c).an.eventually_analyticAt.and (hL.loc c).sol
  obtain ⟨ρ, ρ0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hk.ev.and (T5.and ((hDd.continuousAt.eventually_ne hD0).and (hξ.an.eventually_analyticAt.and (hξ.sec.and (hξc.eventually (hreg.and hloc)))))))
  have hsl : ∀ u, ∀ x' : Reg cs, vc cs x'.1 = ξ u → ∀ g ∈ R x', IsSolm cs χ m g (ξ u) := fun u x' hx' g hg => by
    have := (rclass hm hR).sl (vc cs x'.1) ((rg_iff hm).2 fun b hb' => pr_ne cs ((mem_RR cs).1 hb') x'.2) g ⟨x', rfl, hg⟩
    rw [← hx']; exact (CXV.sm_iff cs m χ _ _).2 this
  refine ⟨T, D, O, ρ, T2, ⟨LL, T3⟩, T4, hO, ρ0, hD0, hDd, fun u hu => (hb u hu).2.2.1, fun u hu hur => ((hb u hu).1 hur).2, fun u hu x hx g hg => ?_, fun u hu x hx g hg => ?_, fun u hu => (hb u hu).2.2.2.1.continuousAt, ?_⟩
  · obtain ⟨K, h1, h2⟩ := (hb u hu).2.1.2 x hx g hg
    exact ⟨K, h1, fun y hy hyu e' he' => h2.self_of_nhds y hy (fun c => congrFun hyu c) e' he'⟩
  · have h1 := (rclass hm hR).opn (x := ξ u) (by rw [← hx]; exact (rg_iff hm).2 fun b hb' => pr_ne cs ((mem_RR cs).1 hb') x.2) (f := g) ⟨x, hx, hg⟩
    filter_upwards [(hb u hu).2.2.2.1.continuousAt.eventually h1] with u' h2 x' hx'
    rw [← hx'] at h2; exact cl_mem h2
  · intro u hur A hAu s hsb x' hx' g hg hgk K hK
    have hAw : ∀ s, AtL χ hm2 hP hs κ τ A (fp cs Φ (pw χ m P u s)) := fun s => by
      rw [pwF hP hm2 hs hS hur]; exact (sclA hM χ hm2 hst hP hs κ τ A _ (Real.exp_pos s) hAu).1
    have hsol := hsl _ x' hx' g hg
    have cw : ContinuousAt (pw χ m P u) s := (pwD u s).continuousAt
    have cξ : ContinuousAt (fun s => ξ (pw χ m P u s)) s := ContinuousAt.comp (g := ξ) (f := pw χ m P u) (hb _ hsb).2.2.2.1.continuousAt cw
    have E1 : ∀ᶠ s' in 𝓝 s, ph hM χ hm2 hst hP hs κ τ Φ k A u s' = g (ξ (pw χ m P u s')) := (cw.eventually hgk).mono fun s' h => h (hAw s')
    filter_upwards [E1.eventually_nhds, cξ.eventually hK.eventually_nhds, cξ.eventually (sol_open hsol), cw.eventually (Metric.isOpen_ball.mem_nhds hsb)] with s' a1 a2 a3 a4
    obtain ⟨-, b2, -, b5, b6, b7, b8⟩ := hb _ a4
    set u₀ := pw χ m P u s' with hu₀
    set y₀ := ξ u₀ with hy₀
    have hpy : (fun c => p c y₀ : US P) = u₀ := funext b6
    have hyr : y₀ ∈ Rg (CXV.aF cs m) := b7.2 (by rw [hpy]; exact pwR hur s')
    have dgξ : DifferentiableAt ℂ (fun u => g (ξ u)) u₀ := (AnalyticAt.comp (g := g) (f := ξ) a3.1 b5).differentiableAt
    have dP : HasFDerivAt (fun y => (fun c => p c y : US P)) (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀) y₀ := hasFDerivAt_pi.2 fun c => (b8 c).1.differentiableAt.hasFDerivAt
    have d1 : HasFDerivAt g (K • fderiv ℂ T y₀ + (fderiv ℂ (fun u => g (ξ u)) u₀).comp (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀)) y₀ := by
      have k1 : HasFDerivAt (fun y => g (ξ fun c => p c y)) ((fderiv ℂ (fun u => g (ξ u)) u₀).comp (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀)) y₀ := by
        have k2 : HasFDerivAt (fun u => g (ξ u)) (fderiv ℂ (fun u => g (ξ u)) u₀) (fun c => p c y₀ : US P) := by rw [hpy]; exact dgξ.hasFDerivAt
        exact HasFDerivAt.comp (g := fun u => g (ξ u)) (f := fun y => (fun c => p c y : US P)) y₀ k2 dP
      exact ((b2.1.differentiableAt.hasFDerivAt.const_mul K).add k1).congr_of_eventuallyEq a2
    have e1 := euler a3
    rw [d1.fderiv] at e1
    have e2 : (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀ : (B → ℂ) →L[ℂ] US P) y₀ = ((ka χ m : ℝ) : ℂ) • fun c => (((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c := funext fun c => by
      show fderiv ℂ (p c) y₀ y₀ = ((ka χ m : ℝ) : ℂ) • ((((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c)
      rw [eulerP (hP.irr c) hm (b8 c).1 (by rw [b6 c]; exact pwR hur s' c) ((b8 c).2 ((rg_iff hm).1 hyr)), b6 c]
      refine Eq.trans ?_ (smul_smul ((ka χ m : ℝ) : ℂ) (((kc χ m P c)⁻¹ : ℝ) : ℂ) (u₀ c)).symm
      refine congrArg (fun a : ℂ => a • u₀ c) ?_
      show ((ka χ m / kc χ m P c : ℝ) : ℂ) = _
      push_cast; rw [div_eq_mul_inv]
    have e3 : K * D u₀ + ((ka χ m : ℝ) : ℂ) * fderiv ℂ (fun u => g (ξ u)) u₀ (fun c => (((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c) = ((ka χ m : ℝ) : ℂ) * g y₀ := by
      rw [← e1]
      show _ = K * fderiv ℂ T y₀ y₀ + fderiv ℂ (fun u => g (ξ u)) u₀ ((ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀ : (B → ℂ) →L[ℂ] US P) y₀)
      rw [e2, map_smul, smul_eq_mul]
    have d2 : HasDerivAt (fun s => g (ξ (pw χ m P u s))) (fderiv ℂ (fun u => g (ξ u)) u₀ (fun c => (((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c)) s' :=
      HasFDerivAt.comp_hasDerivAt (l := fun u => g (ξ u)) (l' := (fderiv ℂ (fun u => g (ξ u)) u₀).restrictScalars ℝ) (f := pw χ m P u) s' (dgξ.hasFDerivAt.restrictScalars ℝ) (pwD u s')
    refine (d2.congr_of_eventuallyEq a1).congr_deriv ?_
    rw [a1.self_of_nhds]
    exact alg (inv_mul_cancel₀ hκ) e3

end TAUG

end Part_TAUK3

section Part_TAUK4

set_option linter.all false

set_option maxHeartbeats 4000000

open Topology Filter Set

namespace TAUG

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSLINK (pcs pchi Comps em)

open VIII11M FLATCHARTS

open HREALM (IsRealFormm)

open TAU VTX LINKM

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

local notation "ka" => EXTENDM.ka

theorem unitProof_TAUK : UNIT_TAUK := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hk hk'
  obtain ⟨N, hN, k', hk1, hk2, hk3⟩ := hk'
  obtain ⟨T, D, O, ρ, T2, T3, T4, hO, X⟩ := pd_ex hM χ hm2 hst hR hP hs κ τ hS hL hξ hk
  have hκ : ((ka χ m : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (EXTENDM.ka_pos χ m).ne')
  refine ⟨T, (((ka χ m : ℝ) : ℂ)⁻¹ * D 0)⁻¹, inv_ne_zero (mul_ne_zero hκ X.d0), T2, T3, T4, O, hO, ?_⟩
  have ρ0 := X.rp
  filter_upwards [Metric.ball_mem_nhds (0 : US P) (show (0 : ℝ) < ρ / 2 by linarith)] with u hu hur x hx A hA hvA hAu g hg hgk
  have hub : u ∈ Metric.ball (0 : US P) ρ := Metric.ball_subset_ball (by linarith) hu
  have wb : ∀ s < Real.log 2, pw χ m P u s ∈ Metric.ball (0 : US P) ρ := fun s hs' => by
    rw [mem_ball_zero_iff] at hu ⊢; linarith [pw2 (χ := χ) (m := m) u hs']
  have hAw : ∀ s, AtL χ hm2 hP hs κ τ A (fp cs Φ (pw χ m P u s)) := fun s => by
    rw [pwF hP hm2 hs hS hur]; exact (sclA hM χ hm2 hst hP hs κ τ A _ (Real.exp_pos s) hAu).1
  have φl : Tendsto (ph hM χ hm2 hst hP hs κ τ Φ k A u) atBot (𝓝 1) := by
    have h1 : Tendsto (fun s => k (pw χ m P u s)) atBot (𝓝 1) := by
      have h2 : Tendsto (fun s => k' (pw χ m P u s)) atBot (𝓝 1) := by rw [← hk3]; exact (hk1.continuousAt hN).tendsto.comp (pwL u)
      exact h2.congr' (((pwL u).eventually hN).mono fun s h => hk2 _ h (pwR hur s))
    have h3 : Tendsto (fun s => Complex.I * ((tt hM χ hm2 hst hP hs κ τ A (fp cs Φ (pw χ m P u s)) : ℝ) : ℂ)) atBot (𝓝 0) := by
      have h4 : Tendsto (fun s => Complex.I * ((Real.exp s * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) : ℝ) : ℂ)) atBot (𝓝 (Complex.I * ((0 * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_atBot.mul_const _)).const_mul _
      rw [zero_mul, Complex.ofReal_zero, mul_zero] at h4
      exact h4.congr fun s => by rw [pwF hP hm2 hs hS hur, (sclA hM χ hm2 hst hP hs κ τ A _ (Real.exp_pos s) hAu).2]
    have h5 := h1.add h3
    rw [add_zero] at h5; exact h5
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK1, hK2⟩ := X.ks u hub x hx g hg
  have hKK : K = (((ka χ m : ℝ) : ℂ)⁻¹ * D 0)⁻¹ := by
    refine oneK (φ := ph hM χ hm2 hst hP hs κ τ Φ k A u) (D := fun s => D (pw χ m P u s)) hκ X.d0 (fun s hsl => X.dn _ (wb s hsl)) (X.dd.continuousAt.tendsto.comp (pwL u)) φl (fun s hsl => ?_) l2
      (X.de u hur A hAu 0 (wb 0 l2) x (by rw [pw0]; exact hx) g hg (by rw [pw0]; exact hgk) K (by rw [pw0]; exact hK1))
    obtain ⟨x', b1, b2⟩ := X.ev _ (wb s hsl) (pwR hur s)
    obtain ⟨g', b4, b5⟩ := b2 A hA hvA (hAw s)
    obtain ⟨K', b6, -⟩ := X.ks _ (wb s hsl) x' b1 g' b4
    exact ⟨K', X.de u hur A hAu s (wb s hsl) x' b1 g' b4 b5 K' b6⟩
  rw [← hKK]
  exact ⟨hK1, hK2⟩

end TAUG

end Part_TAUK4
