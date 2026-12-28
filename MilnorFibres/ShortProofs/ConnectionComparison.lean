/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.FrameSymm
import Library.MilnorTools.DenseRr
import Library.MilnorTools.PerRegOfHolFormm

/-!
# Proposition A.13, third step: the comparison of the connections

HAND PROOF

Let `Ω_x(ξ, η) = m ∑_b b(ξ) b(η) / b(x) b`, the sum over the positive roots (`Om`); a flat function `f` of level `m` satisfies `d_ξ d_η f = d_(Ω(ξ, η)) f` and `d_x f = κ f`. A flat coordinate map `g` near a regular point `x`, in the coordinate `x = Ψ(z)`, is holomorphic with an invertible derivative. By the local models two such maps differ by an affine map. So the vector `Θ_x(ξ, η)` with
`d_ξ d_η g = d_(Θ(ξ, η)) g` does not depend on `g` (`Th`, `th_uq`). We prove `Θ = Ω`.

1. THE CHAIN RULE. Let `Y` be the local isomorphism of Proposition A.16 near `x₀ ≠ 0`: `g = L G(Y) + c`, `G` a frame of flat functions. Then `dY(Θ_x(ξ, η)) = Ω_(Y(x))(dY ξ, dY η) + d_ξ d_η Y` at each regular `x` near `x₀` (`two_comp`, `fl_loc`). So `Θ - Ω` is holomorphic on the regular part (`th_cd`).
2. ONE MIRROR. Let `b(x₀) = 0`. The reflection `s_b` fixes `x₀`, so `Y` commutes with it near `x₀`. At a point `p` of the mirror `b(Y(p)) = 0`, `dY b = μ b` and `b(dY ξ) = μ b(ξ)`, with `μ ≠ 0`. So the two products `b(x) b(dY ξ) b(dY η) b` and `b(ξ) b(η) b(Y(x)) dY b` vanish on the mirror and have the same first derivative in the direction `b` there. Their difference is at most a constant times `|b(x)|²`, by the mean value theorem (`quad`).
In the same way `|b(Y(x))| ≥ c |b(x)|`, `c > 0`. The quotient by `b(x) b(Y(x))` says that `b(dY ξ) b(dY η)/b(Y(x)) b - b(ξ) b(η)/b(x) dY b` is bounded (`term_bd`). This is the equality of the residues: `m J π_b' J⁻¹ = m π_b`.
3. THE EXTENSION. A root `b` with `b(x₀) ≠ 0` has `b(Y(x₀)) ≠ 0`, since `Y(x₀)` has no larger stabiliser. So `Θ - Ω` is bounded near each point `x₀ ≠ 0` (`th_bd`). If the rank is at least two, `0` is on two different mirrors, so `Θ - Ω` is bounded near each point that is on exactly one mirror. By the theorem of Hartogs it extends to a holomorphic function on `V_ℂ`.
4. THE DEGREE. `g(e^t x) = e^(κt) g(x)` for small real `t`. So `Θ`, as `Ω`, has the degree `-1` (`th_scale`, `om_scale`). A holomorphic function `f` on `V_ℂ` of degree `-1` is `0`: the derivative of `t f(tx)` is `0`. So `Θ = Ω` (`agree`).
5. RANK ONE. Here `0` is the only point on a mirror, and there is no local isomorphism at `0`. The equality follows from the degree: from `d_x g = κ g` it follows that `d_ξ d_x g = (κ - 1) d_ξ g`, and the same for a frame `G` gives `Ω_x(ξ, x) = (κ - 1) ξ` (`euler_two`, `om_id`). All vectors are multiples of `x`, so `Θ = Ω` (`agree_one`).
6. So `g` satisfies the equations of the flat functions of level `m` and has degree `κ`. Its components are flat functions, and all flat functions near `x` are combinations of them, since the derivative of `g` is invertible (`om_fr`, `flat_frame`).

DIFFERENCE TO THE TEXT. The printed text gives steps 1-4 with the residue of a logarithmic form. Rank one is apart, as in the print: the argument with a single mirror and Hartogs does not apply there, since Proposition A.16 has no local model at `0`. Step 5 is the printed sentence for `n = 1`.

FIDELITY STATEMENT

`FlatData` lists what is used of the flat coordinates in the coordinate `x`: each regular point has one, they are local, they are homogeneous of degree `κ` under small real dilations, and at each point `x₀ ≠ 0` there is the local isomorphism `Y` of Proposition A.16.
`flat_frame`: under these conditions, with `κ ≠ 1`, each flat coordinate map near a regular point is a frame of the flat functions of level `m` there: its components are flat functions, its derivative is invertible, and each flat function near the point is a linear combination of the components.
This is the second paragraph of the printed proof. The theorem of Hartogs is used in the proved form of the library. No theorem is cited.
-/

namespace MilnorFibres.ConnectionComparison
set_option linter.all false
open Topology Filter

section Gen
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **the second order estimate at a mirror**: two products that agree to the first order at each point of a hyperplane differ by a multiple of the square of the linear form -/
theorem quad (b : E →L[ℂ] ℂ) (v x₀ : E) (hv : b v = 1) (hx : b x₀ = 0) {f₁ f₂ : E → ℂ} {A Z : E → F} (h1 : AnalyticAt ℂ f₁ x₀) (h2 : AnalyticAt ℂ f₂ x₀) (hA : AnalyticAt ℂ A x₀) (hZ : AnalyticAt ℂ Z x₀)
    (hp : ∀ᶠ p in 𝓝 x₀, b p = 0 → f₁ p = 0 ∧ f₂ p = 0 ∧ fderiv ℂ f₁ p v • A p = fderiv ℂ f₂ p v • Z p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, ‖f₁ x • A x - f₂ x • Z x‖ ≤ C * ‖b x‖ ^ 2 := by
  set H : E → F := fun x => f₁ x • A x - f₂ x • Z x with hH
  have aH : AnalyticAt ℂ H x₀ := (h1.smul hA).sub (h2.smul hZ)
  obtain ⟨K, t, ht, hK⟩ := ((aH.fderiv.contDiffAt (n := 1))).exists_lipschitzOnWith
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht (aH.eventually_analyticAt)) (inter_mem (h1.eventually_analyticAt.and h2.eventually_analyticAt) (inter_mem (hA.eventually_analyticAt.and hZ.eventually_analyticAt) hp)))
  refine ⟨K * ‖v‖ * ‖v‖, by positivity, ?_⟩
  have pc : Tendsto (fun x => x - b x • v) (𝓝 x₀) (𝓝 x₀) := by
    have : Continuous fun x => x - b x • v := by fun_prop
    have := this.tendsto x₀; rwa [hx, zero_smul, sub_zero] at this
  filter_upwards [Metric.ball_mem_nhds x₀ r0, pc (Metric.ball_mem_nhds x₀ r0)] with x hx1 hx2
  set p := x - b x • v with hpd
  have bp : b p = 0 := by rw [hpd, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  obtain ⟨⟨t1, -⟩, ⟨t2, t3⟩, ⟨t4, t5⟩, t6⟩ := hr hx2
  obtain ⟨z1, z2, z3⟩ := t6 bp
  have Hp : H p = 0 := by rw [hH]; simp only; rw [z1, z2, zero_smul, zero_smul, sub_zero]
  have Dp : fderiv ℂ H p v = 0 := by
    have k1 := t2.differentiableAt.hasFDerivAt.smul t4.differentiableAt.hasFDerivAt
    have k2 := t3.differentiableAt.hasFDerivAt.smul t5.differentiableAt.hasFDerivAt
    have k3 : fderiv ℂ H p = _ := (k1.sub k2).fderiv
    rw [k3]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, z1, z2, zero_smul, zero_add, z3, sub_self]
  have seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, p + (s * b x : ℂ) • v ∈ Metric.ball x₀ r := fun s hs => by
    have h3 := (convex_ball x₀ r) hx2 hx1 (sub_nonneg.2 hs.2) hs.1 (by ring)
    have h4 : (1 - s) • p + s • x = p + (s * b x : ℂ) • v := by
      rw [show x = p + b x • v by rw [hpd]; abel]
      rw [show b (p + b x • v) = b x by rw [map_add, bp, map_smul, hv]; simp]
      rw [mul_smul, ← Complex.coe_smul s (p + b x • v)]
      simp only [Complex.coe_smul]; module
    rwa [h4] at h3
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => H (p + (s * b x : ℂ) • v)) (f' := fun s => fderiv ℂ H (p + (s * b x : ℂ) • v) (b x • v)) (C := K * ‖v‖ * ‖v‖ * ‖b x‖ ^ 2) (fun s hs => by
      have h3 := ((hr (seg s hs)).1.2 : AnalyticAt ℂ H _).differentiableAt.hasFDerivAt
      have h4 : HasDerivAt (fun s : ℝ => p + (s * b x : ℂ) • v) (b x • v) s := by
        have h5 : HasDerivAt (fun s : ℝ => (s * b x : ℂ)) (1 * b x) s := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (b x)
        rw [one_mul] at h5
        exact (h5.smul_const v).const_add p
      exact ((h3.restrictScalars ℝ).comp_hasDerivAt s h4).hasDerivWithinAt) (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have h3 := hK.dist_le_mul _ (hr (seg s hs')).1.1 _ t1
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul] at h3
      have h4 : ‖((s : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2.le
      have h5 : fderiv ℂ H (p + (s * b x : ℂ) • v) (b x • v) = b x • ((fderiv ℂ H (p + (s * b x : ℂ) • v) - fderiv ℂ H p) v) := by
        rw [map_smul, ContinuousLinearMap.sub_apply, Dp, sub_zero]
      rw [h5, norm_smul]
      have h6 := ContinuousLinearMap.le_opNorm (fderiv ℂ H (p + (s * b x : ℂ) • v) - fderiv ℂ H p) v
      have h7 : ‖fderiv ℂ H (p + (s * b x : ℂ) • v) - fderiv ℂ H p‖ ≤ K * (1 * ‖b x‖ * ‖v‖) := h3.trans (by gcongr)
      calc ‖b x‖ * _ ≤ ‖b x‖ * (K * (1 * ‖b x‖ * ‖v‖) * ‖v‖) := by gcongr; exact h6.trans (by gcongr)
        _ = _ := by ring)
  have e1 : p + ((1 : ℝ) * b x : ℂ) • v = x := by rw [Complex.ofReal_one, one_mul, hpd]; abel
  have e0 : p + ((0 : ℝ) * b x : ℂ) • v = p := by rw [Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
  simp only [e1, e0, Hp, sub_zero] at key
  exact key

/-- a singular term near a mirror. `Y` is a change of the coordinate that commutes with the reflection `x ↦ x - 2 b(x) v`; then the terms of the two connections at this mirror differ by a bounded function -/
theorem term_bd (b : E →L[ℂ] ℂ) (v x₀ : E) (hv : b v = 1) (hx : b x₀ = 0) {Y : E → E} (hY : AnalyticAt ℂ Y x₀) (hi : ∀ w, fderiv ℂ Y x₀ w = 0 → w = 0)
    (hs : ∀ᶠ x in 𝓝 x₀, Y (x - (2 * b x) • v) = Y x - (2 * b (Y x)) • v) (ξ η : E) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, b x ≠ 0 → ‖(b (fderiv ℂ Y x ξ) * b (fderiv ℂ Y x η) / b (Y x)) • v - (b ξ * b η / b x) • fderiv ℂ Y x v‖ ≤ C := by
  have hDY : ∀ w, AnalyticAt ℂ (fun x => fderiv ℂ Y x w) x₀ := fun w => ((ContinuousLinearMap.apply ℂ E w).analyticAt _).comp hY.fderiv
  have hbD : ∀ w, AnalyticAt ℂ (fun x => b (fderiv ℂ Y x w)) x₀ := fun w => (b.analyticAt _).comp (hDY w)
  have hbY : AnalyticAt ℂ (fun x => b (Y x)) x₀ := (b.analyticAt _).comp hY
  -- the points on the mirror
  have mir : ∀ᶠ p in 𝓝 x₀, b p = 0 → b (Y p) = 0 ∧ fderiv ℂ Y p v = b (fderiv ℂ Y p v) • v ∧ ∀ w, b (fderiv ℂ Y p w) = b w * b (fderiv ℂ Y p v) := by
    filter_upwards [hs.eventually_nhds, hY.eventually_analyticAt] with p h1 h2 h3
    have g1 := h1.self_of_nhds
    rw [h3, mul_zero, zero_smul, sub_zero] at g1
    have v0 : v ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
    have g2 : (2 * b (Y p)) • v = 0 := by rw [eq_comm, sub_eq_self] at g1; exact g1
    have g3 : b (Y p) = 0 := (mul_eq_zero.1 ((smul_eq_zero.1 g2).resolve_right v0)).resolve_left two_ne_zero
    let S : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - ((2 : ℂ) • b).smulRight v
    have hS : ∀ x, S x = x - (2 * b x) • v := fun x => rfl
    have Sp : S p = p := by rw [hS, h3, mul_zero, zero_smul, sub_zero]
    have d1 : HasFDerivAt (fun x => Y (S x)) ((fderiv ℂ Y p).comp S) p := by
      have : HasFDerivAt Y (fderiv ℂ Y p) (S p) := by rw [Sp]; exact h2.differentiableAt.hasFDerivAt
      exact this.comp p S.hasFDerivAt
    have d2 : HasFDerivAt (fun x => S (Y x)) (S.comp (fderiv ℂ Y p)) p := S.hasFDerivAt.comp p h2.differentiableAt.hasFDerivAt
    have d3 := d1.unique (d2.congr_of_eventuallyEq h1)
    have d4 : ∀ w, b w • fderiv ℂ Y p v = b (fderiv ℂ Y p w) • v := fun w => by
      have := DFunLike.congr_fun d3 w
      simp only [ContinuousLinearMap.comp_apply, hS, map_sub, map_smul] at this
      have := sub_right_injective this
      rw [mul_smul, mul_smul] at this
      exact smul_right_injective _ (two_ne_zero (α := ℂ)) this
    have d5 : fderiv ℂ Y p v = b (fderiv ℂ Y p v) • v := by have := d4 v; rwa [hv, one_smul] at this
    refine ⟨g3, d5, fun w => ?_⟩
    have := congrArg b (d4 w)
    rw [map_smul, map_smul, hv, smul_eq_mul, smul_eq_mul, mul_one] at this; exact this.symm
  have dY : ∀ᶠ p in 𝓝 x₀, ∀ w, fderiv ℂ (fun x => b (Y x)) p w = b (fderiv ℂ Y p w) := by
    filter_upwards [hY.eventually_analyticAt] with p h2 w
    have : HasFDerivAt (fun x => b (Y x)) (b.comp (fderiv ℂ Y p)) p := b.hasFDerivAt.comp p h2.differentiableAt.hasFDerivAt
    rw [this.fderiv]; rfl
  have db : ∀ p w, fderiv ℂ (fun x => b x) p w = b w := fun p w => by rw [show (fun x => b x) = b from rfl, b.fderiv]
  obtain ⟨C₁, c1, H1⟩ := quad (F := E) b v x₀ hv hx (f₁ := fun x => b x) (f₂ := fun x => b (Y x)) (A := fun x => (b (fderiv ℂ Y x ξ) * b (fderiv ℂ Y x η)) • v) (Z := fun x => (b ξ * b η) • fderiv ℂ Y x v)
    (b.analyticAt _) hbY (((hbD ξ).mul (hbD η)).smul analyticAt_const) (analyticAt_const.smul (hDY v)) (by
      filter_upwards [mir, dY] with p h1 h2 h3
      obtain ⟨k1, k2, k3⟩ := h1 h3
      refine ⟨h3, k1, ?_⟩
      rw [db, h2, hv, one_smul, k3 ξ, k3 η]
      conv_rhs => rw [k2]
      simp only [smul_smul]
      congr 1; simp only [map_smul, hv, smul_eq_mul, mul_one]; ring)
  obtain ⟨C₂, c2, H2⟩ := quad (F := ℂ) b v x₀ hv hx (f₁ := fun x => b (Y x)) (f₂ := fun x => b x) (A := fun _ => (1 : ℂ)) (Z := fun x => b (fderiv ℂ Y x v))
    hbY (b.analyticAt _) analyticAt_const (hbD v) (by
      filter_upwards [mir, dY] with p h1 h2 h3
      refine ⟨(h1 h3).1, h3, ?_⟩
      rw [db, h2, hv, smul_eq_mul, mul_one, one_smul])
  have mu0 : b (fderiv ℂ Y x₀ v) ≠ 0 := fun h => by
    have := (mir.self_of_nhds hx).2.1
    rw [h, zero_smul] at this
    have := hi _ this
    rw [this, map_zero] at hv; exact zero_ne_one hv
  set c := ‖b (fderiv ℂ Y x₀ v)‖ with hc
  have c0 : 0 < c := norm_pos_iff.2 mu0
  have e1 : ∀ᶠ x in 𝓝 x₀, c / 2 < ‖b (fderiv ℂ Y x v)‖ := (hbD v).continuousAt.norm.eventually (lt_mem_nhds (half_lt_self c0))
  have e2 : ∀ᶠ x in 𝓝 x₀, C₂ * ‖b x‖ < c / 4 := by
    have : Continuous fun x => C₂ * ‖b x‖ := by fun_prop
    refine this.continuousAt.eventually (gt_mem_nhds ?_)
    show C₂ * ‖b x₀‖ < c / 4
    rw [hx, norm_zero, mul_zero]; positivity
  refine ⟨C₁ / (c / 4), ?_⟩
  filter_upwards [H1, H2, e1, e2] with x h1 h2 h3 h4 h5
  have b0 : 0 < ‖b x‖ := norm_pos_iff.2 h5
  have h6 : c / 4 * ‖b x‖ ≤ ‖b (Y x)‖ := by
    simp only [smul_eq_mul, mul_one] at h2
    have h7 := norm_sub_norm_le (b x * b (fderiv ℂ Y x v)) (b (Y x))
    rw [norm_sub_rev, norm_mul] at h7
    nlinarith [norm_nonneg (b (Y x))]
  have n0 : b (Y x) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h6)
  have h8 : (b (fderiv ℂ Y x ξ) * b (fderiv ℂ Y x η) / b (Y x)) • v - (b ξ * b η / b x) • fderiv ℂ Y x v
      = (b x * b (Y x))⁻¹ • (b x • ((b (fderiv ℂ Y x ξ) * b (fderiv ℂ Y x η)) • v) - b (Y x) • ((b ξ * b η) • fderiv ℂ Y x v)) := by
    rw [smul_sub]; simp only [smul_smul]
    congr 2 <;> field_simp
  rw [h8, norm_smul, norm_inv, norm_mul]
  calc _ ≤ (‖b x‖ * ‖b (Y x)‖)⁻¹ * (C₁ * ‖b x‖ ^ 2) := by gcongr
    _ ≤ (‖b x‖ * (c / 4 * ‖b x‖))⁻¹ * (C₁ * ‖b x‖ ^ 2) := by gcongr
    _ = _ := by field_simp

theorem dscale {f : E → F} {x : E} {c d : ℂ} (hf : DifferentiableAt ℂ f (c • x)) (hf' : DifferentiableAt ℂ f x) (h : ∀ᶠ y in 𝓝 x, f (c • y) = d • f y) (ξ : E) : c • fderiv ℂ f (c • x) ξ = d • fderiv ℂ f x ξ := by
  have h1 : HasFDerivAt (fun y => f (c • y)) ((fderiv ℂ f (c • x)).comp (c • ContinuousLinearMap.id ℂ E)) x :=
    hf.hasFDerivAt.comp x (c • ContinuousLinearMap.id ℂ E).hasFDerivAt
  have h2 := h1.unique ((hf'.hasFDerivAt.const_smul d).congr_of_eventuallyEq h)
  have h3 := DFunLike.congr_fun h2 ξ
  simpa using h3

theorem dir {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (ξ η : E) : fderiv ℂ (fun w => fderiv ℂ f w η) x ξ = fderiv ℂ (fderiv ℂ f) x ξ η := by
  have h1 : HasFDerivAt (fun w => fderiv ℂ f w η) ((ContinuousLinearMap.apply ℂ F η).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
    (ContinuousLinearMap.apply ℂ F η).hasFDerivAt.comp x hf.fderiv.differentiableAt.hasFDerivAt
  rw [h1.fderiv]; rfl

theorem andir {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (η : E) : AnalyticAt ℂ (fun w => fderiv ℂ f w η) x := ((ContinuousLinearMap.apply ℂ F η).analyticAt _).comp hf.fderiv

/-- the second derivative of a composition -/
theorem two_comp {g G : E → E} {Y : E → E} {x : E} (L : E →L[ℂ] E) (b : E) (hY : AnalyticAt ℂ Y x) (hG : AnalyticAt ℂ G (Y x)) (h : ∀ᶠ y in 𝓝 x, g y = L (G (Y y)) + b) :
    (∀ ξ, fderiv ℂ g x ξ = L (fderiv ℂ G (Y x) (fderiv ℂ Y x ξ))) ∧
    ∀ ξ η, fderiv ℂ (fun w => fderiv ℂ g w η) x ξ = L (fderiv ℂ (fun w => fderiv ℂ G w (fderiv ℂ Y x η)) (Y x) (fderiv ℂ Y x ξ) + fderiv ℂ G (Y x) (fderiv ℂ (fun w => fderiv ℂ Y w η) x ξ)) := by
  have one : ∀ᶠ z in 𝓝 x, ∀ ξ, fderiv ℂ g z ξ = L (fderiv ℂ G (Y z) (fderiv ℂ Y z ξ)) := by
    filter_upwards [h.eventually_nhds, hY.eventually_analyticAt, hY.continuousAt.eventually hG.eventually_analyticAt] with z h1 h2 h3 ξ
    have h4 : HasFDerivAt (fun y => L (G (Y y)) + b) (L.comp ((fderiv ℂ G (Y z)).comp (fderiv ℂ Y z))) z :=
      (L.hasFDerivAt.comp z (h3.differentiableAt.hasFDerivAt.comp z h2.differentiableAt.hasFDerivAt)).add_const b
    rw [(h4.congr_of_eventuallyEq h1).fderiv]; rfl
  refine ⟨one.self_of_nhds, fun ξ η => ?_⟩
  have h1 : HasFDerivAt (fun z => fderiv ℂ G (Y z)) ((fderiv ℂ (fderiv ℂ G) (Y x)).comp (fderiv ℂ Y x)) x := hG.fderiv.differentiableAt.hasFDerivAt.comp x hY.differentiableAt.hasFDerivAt
  have h2 := (andir hY η).differentiableAt.hasFDerivAt
  have h3 := L.hasFDerivAt.comp x (h1.clm_apply h2)
  have h4 : (fun w => fderiv ℂ g w η) =ᶠ[𝓝 x] (L ∘ fun z => fderiv ℂ G (Y z) (fderiv ℂ Y z η)) := one.mono fun z hz => hz η
  rw [(h3.congr_of_eventuallyEq h4).fderiv, dir hG]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]
end Gen

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM
open EXTENDM (Rr Rr_open)
open HART (One)

section Cox
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
local notation "E" => (B → ℂ)

/-- the connection of the system of rank one hyperplanes: `Ω_x(ξ, η) = m ∑_u (u, ξ)(u, η)/(u, x) u` -/
noncomputable def Om (cs : CoxeterSystem M W) (m : ℕ) (x ξ η : E) : E := ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then ((m : ℂ) * (al cs u ξ * al cs u η / al cs u x)) • cv u.1 else 0

/-- the weight -/
noncomputable def kp (χ : Bicolouring cs) (m : ℕ) : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2

/-- **THE FLAT COORDINATES OF THE FAN IN THE COORDINATE `x`**: `Fl x g` says that `g` is a flat coordinate map near the regular point `x`. The local model of Lemma A.16 is `loc`: at each point other than `0` there is a holomorphic coordinate `Y`
that commutes with the stabiliser, and in which the flat coordinates are affine functions of a frame of flat functions. -/
structure FlatData (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Fl : E → (E → E) → Prop) : Prop where
  reg : ∀ {x g}, Fl x g → x ∈ Rr (al cs) ∧ x ≠ 0
  ex : ∀ x ∈ Rr (al cs), ∃ g, Fl x g
  op : ∀ {x g}, Fl x g → ∀ᶠ y in 𝓝 x, Fl y g
  hom : ∀ {x g}, Fl x g → ∀ᶠ p : ℝ × E in 𝓝 (0, x), g (((Real.exp p.1 : ℝ) : ℂ) • p.2) = Complex.exp (kp χ m * p.1) • g p.2
  loc : ∀ x₀, x₀ ≠ 0 → ∃ Y : E → E, AnalyticAt ℂ Y x₀ ∧ (∀ w, fderiv ℂ Y x₀ w = 0 → w = 0) ∧ (∀ w : W, LINEZ.gC cs w x₀ = x₀ → ∀ᶠ x in 𝓝 x₀, Y (LINEZ.gC cs w x) = LINEZ.gC cs w (Y x)) ∧
    (∀ w : W, LINEZ.gC cs w (Y x₀) = Y x₀ → LINEZ.gC cs w x₀ = x₀) ∧
    ∀ᶠ x in 𝓝 x₀, ∀ g, Fl x g → ∃ G, IsFramem cs χ m G (Y x) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : E), (∀ᶠ y in 𝓝 x, g y = L.mulVec (G (Y y)) + b) ∧ ∀ᶠ y in 𝓝 x, G (Y y) = L'.mulVec (g y) + b'

theorem al_cv {u : Lbl cs} (hu : IsNonneg u.1) : al cs u (cv u.1) = 1 := by
  show pr M u.1 (cv u.1) = 1
  rw [LINEZ.pr_cv, LINEZ.root_one cs (LINEZ.pos_root cs hu), Complex.ofReal_one]

/-- the frames in terms of the connection -/
theorem fr_om {G : E → E} {y : E} (h : IsFramem cs χ m G y) : ∀ᶠ z in 𝓝 y, (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ G w η) z ξ = fderiv ℂ G z (Om cs m z ξ η)) ∧ fderiv ℂ G z z = kp χ m • G z := by
  classical
  have hG := frame_an h
  have h1 : ∀ᶠ z in 𝓝 y, ∀ i, _ := eventually_all.2 fun i => (h.1 i).2
  filter_upwards [h1, hG.eventually_analyticAt.eventually_nhds] with z hz ha
  have cmp : ∀ {w}, AnalyticAt ℂ G w → ∀ i ξ, fderiv ℂ (fun z => G z i) w ξ = fderiv ℂ G w ξ i := fun {w} hw i ξ => by
    rw [((hasFDerivAt_pi'.1 hw.differentiableAt.hasFDerivAt) i).fderiv]; rfl
  refine ⟨fun ξ η => funext fun i => ?_, funext fun i => ?_⟩
  · have a1 := andir ha.self_of_nhds η
    have e1 : (fun w => fderiv ℂ (fun z => G z i) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ G w η i := ha.mono fun w hw => cmp hw i η
    have e2 : fderiv ℂ (fun w => fderiv ℂ G w η i) z ξ = fderiv ℂ (fun w => fderiv ℂ G w η) z ξ i := by
      rw [((hasFDerivAt_pi'.1 a1.differentiableAt.hasFDerivAt) i).fderiv]; rfl
    have h2 := (hz i).1 ξ η
    rw [e1.fderiv_eq, e2] at h2
    rw [h2, Om, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, cmp ha.self_of_nhds, mul_assoc]; rfl
    · simp
  · have h2 := (hz i).2
    rw [cmp ha.self_of_nhds] at h2
    rw [h2]; rfl

/-- the converse -/
theorem om_fr {g : E → E} {x : E} (hx : x ∈ Rr (al cs)) (ha : AnalyticAt ℂ g x) (hi : ∀ w, fderiv ℂ g x w = 0 → w = 0)
    (h : ∀ᶠ z in 𝓝 x, (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ g w η) z ξ = fderiv ℂ g z (Om cs m z ξ η)) ∧ fderiv ℂ g z z = kp χ m • g z) : IsFramem cs χ m g x := by
  classical
  have cmp : ∀ {w}, AnalyticAt ℂ g w → ∀ i ξ, fderiv ℂ (fun z => g z i) w ξ = fderiv ℂ g w ξ i := fun {w} hw i ξ => by
    rw [((hasFDerivAt_pi'.1 hw.differentiableAt.hasFDerivAt) i).fderiv]; rfl
  have hs : ∀ i, SOLM.IsSolm cs χ m (fun z => g z i) x := fun i => by
    refine ⟨((ContinuousLinearMap.proj i : E →L[ℂ] ℂ).analyticAt _).comp ha, ?_⟩
    filter_upwards [h, ha.eventually_analyticAt.eventually_nhds] with z hz ha
    refine ⟨fun ξ η => ?_, ?_⟩
    · have a1 := andir ha.self_of_nhds η
      have e1 : (fun w => fderiv ℂ (fun z => g z i) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ g w η i := ha.mono fun w hw => cmp hw i η
      have e2 : fderiv ℂ (fun w => fderiv ℂ g w η i) z ξ = fderiv ℂ (fun w => fderiv ℂ g w η) z ξ i := by
        rw [((hasFDerivAt_pi'.1 a1.differentiableAt.hasFDerivAt) i).fderiv]; rfl
      rw [e1.fderiv_eq, e2, hz.1 ξ η, Om, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [map_smul, Pi.smul_apply, smul_eq_mul, cmp ha.self_of_nhds, mul_assoc]; rfl
      · simp
    · rw [cmp ha.self_of_nhds, hz.2]; rfl
  have hinv : (fderiv ℂ g x).IsInvertible := by
    have h1 : Function.Injective (fderiv ℂ g x : E →ₗ[ℂ] E) := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hi)
    exact ⟨(LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv, by ext v; rfl⟩
  exact ⟨hs, hinv, fun f hf => SOLM.sol_span cs χ m (fun u _ => hx u) hf hs hinv⟩

theorem mvL (L : Matrix B B ℂ) : ∃ Λ : E →L[ℂ] E, ∀ x, Λ x = L.mulVec x := ⟨LinearMap.toContinuousLinearMap L.mulVecLin, fun x => rfl⟩

theorem fl_an {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) {x : E} {g : E → E} (h : Fl x g) : AnalyticAt ℂ g x ∧ ∀ w, fderiv ℂ g x w = 0 → w = 0 := by
  obtain ⟨Y, hY, hi, -, -, h1⟩ := D.loc x (D.reg h).2
  obtain ⟨G, hG, L, L', b, b', h2, h3⟩ := h1.self_of_nhds g h
  obtain ⟨Λ, hΛ⟩ := mvL L
  obtain ⟨Λ', hΛ'⟩ := mvL L'
  have ga := frame_an hG
  have ha : AnalyticAt ℂ g x := by
    refine AnalyticAt.congr ?_ (h2.mono fun y hy => hy.symm)
    have := ((Λ.analyticAt _).comp (ga.comp hY)).add (analyticAt_const (v := b))
    exact this.congr (Eventually.of_forall fun y => by simp [hΛ])
  refine ⟨ha, fun w hw => hi w ?_⟩
  have e1 : HasFDerivAt (fun y => G (Y y)) ((fderiv ℂ G (Y x)).comp (fderiv ℂ Y x)) x := ga.differentiableAt.hasFDerivAt.comp x hY.differentiableAt.hasFDerivAt
  have e2 : HasFDerivAt (fun y => Λ' (g y) + b') (Λ'.comp (fderiv ℂ g x)) x := (Λ'.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt).add_const b'
  have e3 := DFunLike.congr_fun (e1.unique (e2.congr_of_eventuallyEq (h3.mono fun y hy => by show G (Y y) = Λ' (g y) + b'; rw [hy, hΛ']))) w
  simp only [ContinuousLinearMap.comp_apply, hw, map_zero] at e3
  obtain ⟨N, hN⟩ := hG.2.1
  rw [← hN] at e3
  exact N.map_eq_zero_iff.1 e3

/-- the right side of the transformation rule of the connections -/
noncomputable def RR (cs : CoxeterSystem M W) (m : ℕ) (Y : E → E) (ξ η x : E) : E := Om cs m (Y x) (fderiv ℂ Y x ξ) (fderiv ℂ Y x η) + fderiv ℂ (fun w => fderiv ℂ Y w η) x ξ

theorem fl_loc {Fl : E → (E → E) → Prop} {Y : E → E} {x₀ : E} (hY : AnalyticAt ℂ Y x₀)
    (h : ∀ᶠ x in 𝓝 x₀, ∀ g, Fl x g → ∃ G, IsFramem cs χ m G (Y x) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : E), (∀ᶠ y in 𝓝 x, g y = L.mulVec (G (Y y)) + b) ∧ ∀ᶠ y in 𝓝 x, G (Y y) = L'.mulVec (g y) + b') :
    ∀ᶠ x in 𝓝 x₀, ∀ g, Fl x g → ∀ ξ η v, fderiv ℂ Y x v = RR cs m Y ξ η x → fderiv ℂ (fun w => fderiv ℂ g w η) x ξ = fderiv ℂ g x v := by
  filter_upwards [h, hY.eventually_analyticAt] with x h1 h2 g hg ξ η v hv
  obtain ⟨G, hG, L, L', b, b', h3, -⟩ := h1 g hg
  obtain ⟨Λ, hΛ⟩ := mvL L
  obtain ⟨k1, k2⟩ := two_comp (g := g) Λ b h2 (frame_an hG) (h3.mono fun y hy => by rw [hy, hΛ])
  rw [k2, k1, hv, RR, (fr_om hG).self_of_nhds.1, map_add (fderiv ℂ G (Y x))]

theorem hDE {Y : E → E} {x₀ : E} (hY : AnalyticAt ℂ Y x₀) (hi : ∀ w, fderiv ℂ Y x₀ w = 0 → w = 0) : ∃ e₀ : E ≃L[ℂ] E, (e₀ : E →L[ℂ] E) = fderiv ℂ Y x₀ := by
  have h1 : Function.Injective (fderiv ℂ Y x₀ : E →ₗ[ℂ] E) := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hi)
  exact ⟨(LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv, by ext v; rfl⟩

theorem hinvC {Y : E → E} {x₀ : E} (hY : AnalyticAt ℂ Y x₀) (hi : ∀ w, fderiv ℂ Y x₀ w = 0 → w = 0) :
    ContDiffAt ℂ 1 (fun x => (fderiv ℂ Y x).inverse) x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, fderiv ℂ Y x ((fderiv ℂ Y x).inverse v) = v ∧ (fderiv ℂ Y x).inverse (fderiv ℂ Y x v) = v := by
  obtain ⟨e₀, he⟩ := hDE hY hi
  refine ⟨?_, ?_⟩
  · have h1 := contDiffAt_map_inverse (𝕜 := ℂ) (n := 1) e₀
    rw [he] at h1
    exact h1.comp x₀ hY.fderiv.contDiffAt
  · have h1 := e₀.nhds
    rw [he] at h1
    filter_upwards [hY.fderiv.continuousAt h1] with x hx v
    obtain ⟨e', h2⟩ := hx
    rw [← h2, ContinuousLinearMap.inverse_equiv]
    exact ⟨e'.apply_symm_apply v, e'.symm_apply_apply v⟩

theorem th_ex {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) (x ξ η : E) : ∃ v, x ∈ Rr (al cs) → ∀ g, Fl x g → fderiv ℂ (fun w => fderiv ℂ g w η) x ξ = fderiv ℂ g x v := by
  by_cases hx : x ∈ Rr (al cs)
  · obtain ⟨g, hg⟩ := D.ex x hx
    obtain ⟨Y, hY, hi, -, -, h1⟩ := D.loc x (D.reg hg).2
    exact ⟨_, fun _ g hg => (fl_loc hY h1).self_of_nhds g hg ξ η _ ((hinvC hY hi).2.self_of_nhds (RR cs m Y ξ η x)).1⟩
  · exact ⟨0, fun h => absurd h hx⟩

/-- the connection of the fan -/
noncomputable def Th {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) (x ξ η : E) : E := (th_ex D x ξ η).choose

theorem th_spec {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) {x : E} {g : E → E} (hg : Fl x g) (ξ η : E) : fderiv ℂ (fun w => fderiv ℂ g w η) x ξ = fderiv ℂ g x (Th D x ξ η) :=
  (th_ex D x ξ η).choose_spec (D.reg hg).1 g hg

theorem th_uq {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) {x : E} {g : E → E} (hg : Fl x g) {ξ η v : E} (h : fderiv ℂ (fun w => fderiv ℂ g w η) x ξ = fderiv ℂ g x v) : Th D x ξ η = v := by
  rw [← sub_eq_zero]
  refine (fl_an D hg).2 _ ?_
  rw [map_sub, ← th_spec D hg, h, sub_self]

/-- the Euler relations -/
theorem euler {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) {x : E} {g : E → E} (hg : Fl x g) : fderiv ℂ g x x = kp χ m • g x := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, g (((Real.exp t : ℝ) : ℂ) • x) = Complex.exp (kp χ m * t) • g x := by
    have h2 := D.hom hg
    rw [nhds_prod_eq] at h2
    exact h2.curry.mono fun t ht => ht.self_of_nhds
  have h3 : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) • x) (((1 : ℝ) : ℂ) • x) 0 := by
    have : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) 0 := by
      have := (Real.hasDerivAt_exp 0).ofReal_comp; rwa [Real.exp_zero] at this
    exact this.smul_const x
  have h4 : HasDerivAt (fun t : ℝ => g (((Real.exp t : ℝ) : ℂ) • x)) (fderiv ℂ g x (((1 : ℝ) : ℂ) • x)) 0 := by
    have h5 : HasFDerivAt g ((fderiv ℂ g x).restrictScalars ℝ) (((Real.exp 0 : ℝ) : ℂ) • x) := by
      rw [Real.exp_zero, Complex.ofReal_one, one_smul]; exact (fl_an D hg).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact h5.comp_hasDerivAt 0 h3
  have h6 : HasDerivAt (fun t : ℝ => Complex.exp (kp χ m * t) • g x) (kp χ m • g x) 0 := by
    have h7 : HasDerivAt (fun t : ℝ => Complex.exp (kp χ m * t)) (Complex.exp (kp χ m * (0 : ℝ)) * (kp χ m * 1)) 0 :=
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (kp χ m)).cexp
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one] at h7
    exact h7.smul_const _
  have h8 := (h4.congr_of_eventuallyEq (h1.mono fun t h => h.symm)).unique h6
  rwa [Complex.ofReal_one, one_smul] at h8

theorem th_scale {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) {x : E} (hx : x ∈ Rr (al cs)) (ξ η : E) : ∀ᶠ t : ℝ in 𝓝 0, Th D (((Real.exp t : ℝ) : ℂ) • x) ξ η = ((Real.exp t : ℝ) : ℂ)⁻¹ • Th D x ξ η := by
  obtain ⟨g, hg⟩ := D.ex x hx
  have h2 := D.hom hg
  rw [nhds_prod_eq] at h2
  have h3 : Tendsto (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) • x) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => ((Real.exp t : ℝ) : ℂ) • x := by fun_prop
    have := this.tendsto 0; rwa [Real.exp_zero, Complex.ofReal_one, one_smul] at this
  filter_upwards [h2.curry, h3.eventually (D.op hg)] with t h4 h5
  set c : ℂ := ((Real.exp t : ℝ) : ℂ) with hc
  set d : ℂ := Complex.exp (kp χ m * t) with hd
  have c0 : c ≠ 0 := by rw [hc]; exact_mod_cast (Real.exp_pos t).ne'
  have d0 : d ≠ 0 := Complex.exp_ne_zero _
  have a1 := (fl_an D h5).1
  have a2 := (fl_an D hg).1
  have a3 : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ g (c • y) := by
    have : Continuous fun y : E => c • y := by fun_prop
    exact this.continuousAt.eventually a1.eventually_analyticAt
  have s1 : ∀ᶠ y in 𝓝 x, ∀ η, fderiv ℂ g (c • y) η = (d / c) • fderiv ℂ g y η := by
    filter_upwards [h4.eventually_nhds, a3, a2.eventually_analyticAt] with y k1 k2 k3 η
    have := dscale k2.differentiableAt k3.differentiableAt k1 η
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have s2 := dscale (andir a1 η).differentiableAt (andir a2 η).differentiableAt (s1.mono fun y hy => hy η) ξ
  refine th_uq D h5 ?_
  have s3 : fderiv ℂ (fun w => fderiv ℂ g w η) (c • x) ξ = c⁻¹ • c • fderiv ℂ (fun w => fderiv ℂ g w η) (c • x) ξ := by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
  rw [s3, s2, th_spec D hg, map_smul, s1.self_of_nhds]

theorem om_scale (c : ℂ) (x ξ η : E) : Om cs m (c • x) ξ η = c⁻¹ • Om cs m x ξ η := by
  classical
  rw [Om, Om, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [map_smul, smul_smul, smul_eq_mul, div_mul_eq_div_div, div_right_comm]; congr 1; ring
  · rw [smul_zero]

theorem om_an {α : E → E} {β γ : E → E} {x₀ : E} (h1 : AnalyticAt ℂ α x₀) (h2 : AnalyticAt ℂ β x₀) (h3 : AnalyticAt ℂ γ x₀) (h : ∀ u : Lbl cs, al cs u (α x₀) ≠ 0) : AnalyticAt ℂ (fun x => Om cs m (α x) (β x) (γ x)) x₀ := by
  classical
  have : (fun x => Om cs m (α x) (β x) (γ x)) = ∑ u : Lbl cs, fun x => if IsNonneg u.1 then ((m : ℂ) * (al cs u (β x) * al cs u (γ x) / al cs u (α x))) • cv u.1 else 0 := by
    funext x; rw [Finset.sum_apply]; rfl
  rw [this]
  refine Finset.analyticAt_sum _ fun u _ => ?_
  have k : ∀ {f : E → E}, AnalyticAt ℂ f x₀ → AnalyticAt ℂ (fun x => al cs u (f x)) x₀ := fun {f} hf => ((al cs u).analyticAt _).comp hf
  split_ifs
  · exact (analyticAt_const.mul (((k h2).mul (k h3)).div (k h1) (h u))).smul analyticAt_const
  · exact analyticAt_const

/-- the stabiliser of `Y x₀` controls the mirrors through `Y x₀` -/
theorem al_Y {Y : E → E} {x₀ : E} (h : ∀ w : W, LINEZ.gC cs w (Y x₀) = Y x₀ → LINEZ.gC cs w x₀ = x₀) (u : Lbl cs) (hu : IsNonneg u.1) (h0 : al cs u x₀ ≠ 0) : al cs u (Y x₀) ≠ 0 := fun h1 => by
  obtain ⟨t, -, ht⟩ := LINEZ.refl_gC cs (LINEZ.pos_root cs hu)
  have h2 := h t (by rw [ht, show pr M u.1 (Y x₀) = 0 from h1, mul_zero, zero_smul, sub_zero])
  rw [ht, sub_eq_self] at h2
  have := congrArg (al cs u) h2
  rw [map_smul, al_cv hu, map_zero, smul_eq_mul, mul_one] at this
  exact h0 ((mul_eq_zero.1 this).resolve_left two_ne_zero)

/-- the sign: every root form is up to the sign one of a positive root -/
theorem al_ne {x : E} (h : ∀ u : Lbl cs, IsNonneg u.1 → al cs u x ≠ 0) (u : Lbl cs) : al cs u x ≠ 0 := by
  have h1 : x ∈ LINEZ.RegC cs := fun u hu => h u hu
  obtain ⟨e, rfl⟩ := (vcH cs).surjective x
  exact (reg_Rr.2 ⟨⟨e, (LINEZ.regC_iff cs e).1 h1⟩, rfl⟩ : vc cs e ∈ Rr (al cs)) u

/-- `Θ - Ω` is holomorphic on the regular part -/
theorem th_cd {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) (ξ η : E) {x₀ : E} (hx : x₀ ∈ Rr (al cs)) (hO : IsOpen (Rr (al cs))) : ContDiffAt ℂ 1 (fun x => Th D x ξ η - Om cs m x ξ η) x₀ := by
  obtain ⟨g, hg⟩ := D.ex x₀ hx
  obtain ⟨Y, hY, hi, -, hs, h1⟩ := D.loc x₀ (D.reg hg).2
  obtain ⟨c1, c2⟩ := hinvC hY hi
  have e1 : (fun x => Th D x ξ η) =ᶠ[𝓝 x₀] fun x => (fderiv ℂ Y x).inverse (RR cs m Y ξ η x) := by
    filter_upwards [hO.mem_nhds hx, fl_loc hY h1, c2] with x h2 h3 h4
    obtain ⟨g, hg⟩ := D.ex x h2
    exact th_uq D hg (h3 g hg ξ η _ (h4 _).1)
  have a1 : AnalyticAt ℂ (RR cs m Y ξ η) x₀ := (om_an hY (andir hY ξ) (andir hY η) (al_ne fun u hu => al_Y hs u hu (hx u))).add (andir (andir hY η) ξ)
  have a2 : ContDiffAt ℂ 1 (fun x => (fderiv ℂ Y x).inverse (RR cs m Y ξ η x)) x₀ := c1.clm_apply a1.contDiffAt
  exact (a2.congr_of_eventuallyEq e1).sub (om_an analyticAt_id analyticAt_const analyticAt_const hx).contDiffAt

/-- `Θ - Ω` is bounded near each point other than `0` -/
theorem th_bd {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) (ξ η : E) {x₀ : E} (hx : x₀ ≠ 0) : ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, x ∈ Rr (al cs) → ‖Th D x ξ η - Om cs m x ξ η‖ ≤ C := by
  classical
  obtain ⟨Y, hY, hi, hw, hs, h1⟩ := D.loc x₀ hx
  obtain ⟨c1, c2⟩ := hinvC hY hi
  have t1 : ∀ u : Lbl cs, IsNonneg u.1 → ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, al cs u x ≠ 0 → ‖(al cs u (fderiv ℂ Y x ξ) * al cs u (fderiv ℂ Y x η) / al cs u (Y x)) • cv u.1 - (al cs u ξ * al cs u η / al cs u x) • fderiv ℂ Y x (cv u.1)‖ ≤ C := fun u hu => by
    by_cases h0 : al cs u x₀ = 0
    · obtain ⟨t, -, ht⟩ := LINEZ.refl_gC cs (LINEZ.pos_root cs hu)
      refine term_bd (al cs u) (cv u.1) x₀ (al_cv hu) h0 hY hi ?_ ξ η
      have h2 := hw t (by rw [ht, show pr M u.1 x₀ = 0 from h0, mul_zero, zero_smul, sub_zero])
      filter_upwards [h2] with x hx
      rw [ht, ht] at hx; exact hx
    · have k : ∀ {f : E → E}, AnalyticAt ℂ f x₀ → AnalyticAt ℂ (fun x => al cs u (f x)) x₀ := fun {f} hf => ((al cs u).analyticAt _).comp hf
      have a1 : AnalyticAt ℂ (fun x => (al cs u (fderiv ℂ Y x ξ) * al cs u (fderiv ℂ Y x η) / al cs u (Y x)) • cv u.1 - (al cs u ξ * al cs u η / al cs u x) • fderiv ℂ Y x (cv u.1)) x₀ :=
        ((((k (andir hY ξ)).mul (k (andir hY η))).div (k hY) (al_Y hs u hu h0)).smul analyticAt_const).sub ((analyticAt_const.div (k analyticAt_id) h0).smul (andir hY _))
      refine ⟨_, (a1.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun x hx _ => hx.le⟩
  have t1' : ∀ u : Lbl cs, ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, IsNonneg u.1 → al cs u x ≠ 0 → ‖(al cs u (fderiv ℂ Y x ξ) * al cs u (fderiv ℂ Y x η) / al cs u (Y x)) • cv u.1 - (al cs u ξ * al cs u η / al cs u x) • fderiv ℂ Y x (cv u.1)‖ ≤ C := fun u => by
    by_cases hu : IsNonneg u.1
    · obtain ⟨C, h⟩ := t1 u hu; exact ⟨C, h.mono fun x hx _ => hx⟩
    · exact ⟨0, Eventually.of_forall fun x h => absurd h hu⟩
  choose C hC using t1'
  have a2 := (andir (andir hY η) ξ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have a3 := c1.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(‖(fderiv ℂ Y x₀).inverse‖ + 1) * (∑ u : Lbl cs, ‖(m : ℂ)‖ * |C u| + (‖fderiv ℂ (fun w => fderiv ℂ Y w η) x₀ ξ‖ + 1)), ?_⟩
  filter_upwards [fl_loc hY h1, c2, eventually_all.2 hC, a2, a3] with x h3 h4 h5 h6 h7 hxr
  obtain ⟨g, hg⟩ := D.ex x hxr
  have e1 : fderiv ℂ Y x (Th D x ξ η) = RR cs m Y ξ η x := by rw [th_uq D hg (h3 g hg ξ η _ (h4 _).1), (h4 _).1]
  have e2 : Th D x ξ η - Om cs m x ξ η = (fderiv ℂ Y x).inverse (RR cs m Y ξ η x - fderiv ℂ Y x (Om cs m x ξ η)) := by rw [← e1, ← map_sub, (h4 _).2]
  have e3 : RR cs m Y ξ η x - fderiv ℂ Y x (Om cs m x ξ η) = ∑ u : Lbl cs, (if IsNonneg u.1 then (m : ℂ) • ((al cs u (fderiv ℂ Y x ξ) * al cs u (fderiv ℂ Y x η) / al cs u (Y x)) • cv u.1 - (al cs u ξ * al cs u η / al cs u x) • fderiv ℂ Y x (cv u.1)) else 0)
      + fderiv ℂ (fun w => fderiv ℂ Y w η) x ξ := by
    rw [RR, Om, Om, map_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · rw [map_smul, smul_sub, smul_smul, smul_smul]
    · rw [map_zero, sub_zero]
  rw [e2, e3]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h7.le ((norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)) h6.le)) (norm_nonneg _) (by positivity))
  split_ifs with hu
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left ((h5 u hu (hxr u)).trans (le_abs_self _)) (norm_nonneg _)
  · rw [norm_zero]; positivity

theorem al_nz (u : Lbl cs) (hd : (Rr (al cs)).Nonempty) : al cs u ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := hd; exact hx u (by rw [h]; rfl)

/-- **the two connections agree**, when `0` is not on exactly one mirror (rank at least two): the difference extends over the mirrors, and it has the degree `-1` -/
theorem agree {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) (hO : IsOpen (Rr (al cs))) (hd : (Rr (al cs)).Nonempty) (h0 : ∀ j, ¬ One (al cs) 0 j) (ξ η : E) {x : E} (hx : x ∈ Rr (al cs)) : Th D x ξ η = Om cs m x ξ η := by
  let k : E → E := fun x => Th D x ξ η - Om cs m x ξ η
  have kc : ContDiffOn ℂ 1 k (Rr (al cs)) := fun x hx => (th_cd D ξ η hx hO).contDiffWithinAt
  obtain ⟨k', h1, h2⟩ := HART.ext (S := Unit) (al cs) (fun j => al_nz j hd) (D := Set.univ) (fun q _ => ⟨Set.univ, Set.univ, trivial, trivial, isOpen_univ, Set.subset_univ _, by rw [Set.univ_prod_univ]; exact univ_mem⟩) (k := fun q => k q.2)
    ((kc.continuousOn.comp continuousOn_snd fun q hq => hq.2)) (fun _ U _ _ => kc.mono Set.inter_subset_right) (fun q _ j hj => th_bd D ξ η fun h => h0 j (h ▸ hj))
  let f : E → E := fun x => k' ((), x)
  have fc : Continuous f := (continuousOn_univ.1 h1).comp (Continuous.prodMk_right ())
  have fk : ∀ x ∈ Rr (al cs), f x = k x := fun x hx => h2 ((), x) trivial hx
  have fd : ContDiff ℂ 1 f := contDiffOn_univ.1 (HART.cd (al cs) (fun j => al_nz j hd) isOpen_univ fc.continuousOn ((kc.congr fk).mono Set.inter_subset_right))
  have e1 : ∀ x ∈ Rr (al cs), fderiv ℂ f x x = -f x := fun x hx => by
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, f (((Real.exp t : ℝ) : ℂ) • x) = ((Real.exp (-t) : ℝ) : ℂ) • f x := by
      have h4 : Tendsto (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) • x) (𝓝 0) (𝓝 x) := by
        have : Continuous fun t : ℝ => ((Real.exp t : ℝ) : ℂ) • x := by fun_prop
        have := this.tendsto 0; rwa [Real.exp_zero, Complex.ofReal_one, one_smul] at this
      filter_upwards [th_scale D hx ξ η, h4.eventually (hO.mem_nhds hx)] with t h5 h6
      rw [fk _ h6, fk _ hx]
      show Th D _ ξ η - Om cs m _ ξ η = _ • (Th D x ξ η - Om cs m x ξ η)
      rw [h5, om_scale, ← smul_sub, Real.exp_neg, Complex.ofReal_inv]
    have h7 : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) • x) (((1 : ℝ) : ℂ) • x) 0 := by
      have : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) 0 := by
        have := (Real.hasDerivAt_exp 0).ofReal_comp; rwa [Real.exp_zero] at this
      exact this.smul_const x
    have h8 : HasDerivAt (fun t : ℝ => f (((Real.exp t : ℝ) : ℂ) • x)) (fderiv ℂ f x (((1 : ℝ) : ℂ) • x)) 0 := by
      have h5 : HasFDerivAt f ((fderiv ℂ f x).restrictScalars ℝ) (((Real.exp 0 : ℝ) : ℂ) • x) := by
        rw [Real.exp_zero, Complex.ofReal_one, one_smul]; exact (fd.differentiable one_ne_zero x).hasFDerivAt.restrictScalars ℝ
      exact h5.comp_hasDerivAt 0 h7
    have h9 : HasDerivAt (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) • f x) (((-1 : ℝ) : ℂ) • f x) 0 := by
      have : HasDerivAt (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) 0 := by
        have h5 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-0) * (-1)) 0 := (hasDerivAt_neg (0 : ℝ)).exp
        rw [neg_zero, Real.exp_zero, one_mul] at h5
        exact h5.ofReal_comp
      exact this.smul_const _
    have := (h8.congr_of_eventuallyEq (h3.mono fun t h => h.symm)).unique h9
    rw [Complex.ofReal_one, one_smul] at this
    rw [this]; simp
  have e2 : ∀ x, fderiv ℂ f x x = -f x := fun x => by
    have h3 : Continuous fun x => fderiv ℂ f x x := (fd.continuous_fderiv one_ne_zero).clm_apply continuous_id
    exact congrFun (Continuous.ext_on (HART.dense_Rr (al cs) fun j => al_nz j hd) h3 fc.neg e1) x
  have e3 : f x = 0 := by
    have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) • f ((t : ℂ) • x)) 0 t := fun t => by
      have h4 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
      have h5 : HasDerivAt (fun t : ℝ => f ((t : ℂ) • x)) (fderiv ℂ f ((t : ℂ) • x) ((1 : ℂ) • x)) t :=
        ((fd.differentiable one_ne_zero _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (h4.smul_const x)
      have h6 := h4.smul h5
      have h7 : (t : ℂ) • fderiv ℂ f ((t : ℂ) • x) ((1 : ℂ) • x) + (1 : ℂ) • f ((t : ℂ) • x) = 0 := by
        rw [one_smul, one_smul, ← map_smul, e2, neg_add_cancel]
      rw [← h7]; exact h6
    have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) 1 0
    simpa using h4
  rw [fk x hx] at e3
  exact sub_eq_zero.1 e3

theorem euler_two {F : E → E} {y : E} {κ : ℂ} (hF : AnalyticAt ℂ F y) (h : ∀ᶠ z in 𝓝 y, fderiv ℂ F z z = κ • F z) (ξ : E) : fderiv ℂ (fun w => fderiv ℂ F w y) y ξ = (κ - 1) • fderiv ℂ F y ξ := by
  have h1 := hF.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_id y)
  have h2 := h1.unique ((hF.differentiableAt.hasFDerivAt.const_smul κ).congr_of_eventuallyEq h)
  have h3 := DFunLike.congr_fun h2 ξ
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply, id, ContinuousLinearMap.id_apply] at h3
  rw [dir hF, sub_smul, one_smul, ← h3]; abel

/-- `Ω_x(ξ, x) = (κ - 1) ξ` -/
theorem om_id {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) {x : E} (hx : x ∈ Rr (al cs)) (ξ : E) : Om cs m x ξ x = (kp χ m - 1) • ξ := by
  classical
  obtain ⟨g, hg⟩ := D.ex x hx
  obtain ⟨Y, hY, hi, -, hs, h1⟩ := D.loc x (D.reg hg).2
  obtain ⟨G, hG, -⟩ := h1.self_of_nhds g hg
  have h2 := euler_two (frame_an hG) ((fr_om hG).mono fun z h => h.2) ξ
  rw [(fr_om hG).self_of_nhds.1, ← map_smul] at h2
  obtain ⟨N, hN⟩ := hG.2.1
  rw [← hN] at h2
  rw [← N.injective h2, Om, Om]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rw [mul_div_assoc, mul_div_assoc, div_self (hx u), div_self (al_Y hs u hu (hx u))]
  · rfl

/-- the case of one mirror (rank one), by the homogeneity alone -/
theorem agree_one {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) (hk : kp χ m - 1 ≠ 0) {j : Lbl cs} (h0 : One (al cs) 0 j) (ξ η : E) {x : E} (hx : x ∈ Rr (al cs)) : Th D x ξ η = Om cs m x ξ η := by
  classical
  obtain ⟨g, hg⟩ := D.ex x hx
  set c := al cs j η / al cs j x with hc
  have h1 : ∀ i, al cs i (η - c • x) = 0 := fun i => by
    obtain ⟨d, hd⟩ := h0.2 i (map_zero _)
    rw [hd, ContinuousLinearMap.smul_apply, map_sub, map_smul, hc, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ (hx j), sub_self, mul_zero]
  have h2 : η - c • x = 0 := by
    have h3 := om_id D hx (η - c • x)
    have h4 : Om cs m x (η - c • x) x = 0 := by
      rw [Om]; refine Finset.sum_eq_zero fun u _ => ?_
      rw [h1, zero_mul, zero_div, mul_zero, zero_smul, ite_self]
    rw [h4, eq_comm, smul_eq_zero] at h3
    exact h3.resolve_left hk
  have h3 : η = c • x := sub_eq_zero.1 h2
  have h4 : Om cs m x ξ η = (c * (kp χ m - 1)) • ξ := by
    rw [mul_smul, ← om_id D hx ξ, h3, Om, Om, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · rw [map_smul, smul_smul, smul_eq_mul]; congr 1; ring
    · rw [smul_zero]
  refine th_uq D hg ?_
  have h5 := euler_two (fl_an D hg).1 ((D.op hg).mono fun z h => euler D h) ξ
  rw [h4, map_smul, mul_smul, ← h5, dir (fl_an D hg).1, dir (fl_an D hg).1, h3, map_smul]

/-- **THE FLAT COORDINATES OF THE FAN ARE FRAMES OF FLAT FUNCTIONS** in the coordinate `x` -/
theorem flat_frame {Fl : E → (E → E) → Prop} (D : FlatData cs χ m Fl) (hk : kp χ m - 1 ≠ 0) {x : E} {g : E → E} (hg : Fl x g) : IsFramem cs χ m g x := by
  have hd : (Rr (al cs)).Nonempty := ⟨x, (D.reg hg).1⟩
  have ag : ∀ z ∈ Rr (al cs), ∀ ξ η, Th D z ξ η = Om cs m z ξ η := fun z hz ξ η => by
    by_cases h0 : ∃ j, One (al cs) 0 j
    · obtain ⟨j, hj⟩ := h0; exact agree_one D hk hj ξ η hz
    · push Not at h0; exact agree D (Rr_open _) hd h0 ξ η hz
  obtain ⟨h1, h2⟩ := fl_an D hg
  refine om_fr (D.reg hg).1 h1 h2 ((D.op hg).mono fun z hz => ⟨fun ξ η => ?_, euler D hz⟩)
  rw [th_spec D hz, ag z (D.reg hz).1]
end Cox
end MilnorFibres.ConnectionComparison

#print axioms MilnorFibres.ConnectionComparison.flat_frame
