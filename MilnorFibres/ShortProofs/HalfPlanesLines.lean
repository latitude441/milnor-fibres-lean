/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.HalfPlanesFlow

@[expose] public section

/-!
# Lemma 8.8, part B: the lines at a pole

HAND PROOF. Let `f` be holomorphic in a punctured disc at `0`, with `|f| → ∞` at `0`.

(1) `coord`: `1/f`, with the value `0` at `0`, is continuous at `0` and differentiable near `0`, so
it is analytic. It is not `0` near `0` except at `0`. So `1/f = x^d g(x)` with `d ≥ 1` and `g(0) ≠
0`. The function `g` has an analytic `d`-th root `k` near `0`, by the logarithm of `g/g(0)`. Put `z
= x k(x)`. Then `1/f = z^d`, `z(0) = 0` and `z'(0) ≠ 0`.

(2) `pole_lines`: by the inverse function theorem `z` has a holomorphic inverse near `0`. For `v` in
the upper half-plane and a sign `e = ±1` the `d` numbers `y = ω^k exp(-log(e v)/d)`, `ω =
exp(2πi/d)`, `0 ≤ k < d`, are the solutions of `y^d = 1/(e v)`. The number `e v` is not real, so the
logarithm is holomorphic there. If `|v|` is large, `y` is small. The branches are `μ_(k, e)(v) =
z⁻¹(y)`: they are holomorphic, `f(μ(v)) = e v`, and `μ(v) → 0` for `|v| → ∞`.

(3) The images are disjoint and the branches are injective: if `μ_(k, e)(v) = μ_(k', e')(v')`, then
`e v = e' v'`. As `v`, `v'` have positive imaginary parts, `e = e'` and `v = v'` (`sgn_im`), and
then `ω^k = ω^k'` gives `k = k'`.

(4) Each `x ≠ 0` near `0` with `Im f(x) ≠ 0` is on a branch: choose the sign `e` such that `v = e
f(x)` is in the upper half-plane. Then `z(x)^d = 1/(e v)`, so `z(x)` is one of the numbers `y`.

FIDELITY. This is a support file for the proof of Lemma 8.8. It does not state the lemma.

Lemma 8.8, part B: the coordinate at a pole and the lines that end there.
-/
namespace MilnorFibres.HalfPlanes
open Complex Set Filter Topology Metric

/-- a `d`-th root of `1 / F` is a local coordinate -/
theorem coord {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : ∀ x, x ≠ 0 → ‖x‖ < r → DifferentiableAt ℂ f x) (ht : Tendsto (fun x => ‖f x‖) (𝓝[≠] (0:ℂ)) atTop) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : ℂ → ℂ, z 0 = 0 ∧ AnalyticAt ℂ z 0 ∧ deriv z 0 ≠ 0 ∧ ∀ᶠ x in 𝓝[≠] (0:ℂ), f x ≠ 0 ∧ (f x)⁻¹ = z x ^ d := by
  let K : ℂ → ℂ := Function.update (fun x => (f x)⁻¹) 0 0
  have hK0 : K 0 = 0 := by simp [K]
  have hKx : ∀ x, x ≠ 0 → K x = (f x)⁻¹ := fun x hx => by simp [K, hx]
  have hne : ∀ᶠ x in 𝓝[≠] (0:ℂ), f x ≠ 0 := (ht.eventually (eventually_gt_atTop 0)).mono fun x hx => norm_pos_iff.1 hx
  have hball : ∀ᶠ x in 𝓝[≠] (0:ℂ), x ≠ 0 ∧ ‖x‖ < r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr)] with x h1 h2
    exact ⟨h1, by simpa using h2⟩
  have hKd : ∀ᶠ x in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ K x := by
    filter_upwards [hne, hball] with x h1 h2
    refine ((hd x h2.1 h2.2).inv h1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h2.1] with y hy using hKx y hy
  have hKc : ContinuousAt K 0 := by
    rw [continuousAt_iff_punctured_nhds, hK0]
    have h1 : Tendsto (fun x => (f x)⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact ht.inv_tendsto_atTop.congr fun x => (norm_inv _).symm
    exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (hKx x hx).symm)
  have hKa : AnalyticAt ℂ K 0 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hKd hKc
  have hKn : ¬ ∀ᶠ x in 𝓝 (0:ℂ), K x = 0 := fun h => by
    obtain ⟨x, h1, h2, h3⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (hne.and (self_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ)))).exists
    rw [hKx x h3] at h1; exact inv_ne_zero h2 h1
  obtain ⟨d, g, hg, hg0, hKg⟩ := hKa.exists_eventuallyEq_pow_smul_nonzero_iff.2 hKn
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · have h1 := hKg.self_of_nhds
      rw [h, hK0] at h1; simp at h1; exact absurd h1.symm hg0
    · exact h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) hd0
  have hc0 : c ≠ 0 := fun h => hg0 (by rw [← hc, h, zero_pow hd0.ne'])
  let k : ℂ → ℂ := fun x => c * exp (log (g x / g 0) / d)
  have hq : AnalyticAt ℂ (fun x => g x / g 0) 0 := hg.div analyticAt_const hg0
  have hq1 : g 0 / g 0 ∈ slitPlane := by rw [div_self hg0]; exact one_mem_slitPlane
  have hk : AnalyticAt ℂ k 0 := analyticAt_const.mul ((hq.clog hq1).div analyticAt_const (by exact_mod_cast hd0.ne')).cexp
  have hk0 : k 0 = c := by simp [k, div_self hg0]
  have hkd : ∀ᶠ x in 𝓝 (0:ℂ), k x ^ d = g x := by
    filter_upwards [hq.continuousAt.eventually_ne (div_ne_zero hg0 hg0)] with x hx
    have : (d:ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    show (c * exp _) ^ d = _
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ this, Complex.exp_log hx, hc, mul_div_cancel₀ _ hg0]
  refine ⟨d, hd0, fun x => x * k x, by simp, analyticAt_id.mul hk, ?_, ?_⟩
  · have := ((hasDerivAt_id (0:ℂ)).mul hk.differentiableAt.hasDerivAt).deriv
    rw [show deriv (fun x => x * k x) 0 = _ from this]; simp [hk0, hc0]
  · filter_upwards [hne, self_mem_nhdsWithin, hKg.filter_mono nhdsWithin_le_nhds, hkd.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3 h4
    refine ⟨h1, ?_⟩
    rw [← hKx x h2, h3, mul_pow, h4, sub_zero, smul_eq_mul]

theorem sgn_im {e e' : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) {v v' : ℂ} (hv : 0 < v.im) (hv' : 0 < v'.im) (h : (e:ℂ) * v = e' * v') : e = e' ∧ v = v' := by
  have h1 := congrArg Complex.im h
  rw [im_ofReal_mul, im_ofReal_mul] at h1
  have h2 : e = e' := by
    rcases he with h3 | h3 <;> rcases he' with h4 | h4 <;> rw [h3, h4] at h1 ⊢ <;> linarith
  refine ⟨h2, ?_⟩
  rw [h2] at h
  exact mul_left_cancel₀ (by rcases he' with h4 | h4 <;> rw [h4] <;> norm_num) h

/-- **the lines at a pole**: finitely many branches `mu i` with `f (mu i v) = ± v`; they cover the points near the pole with `Im f ≠ 0`, and run into the pole -/
theorem pole_lines {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : ∀ x, x ≠ 0 → ‖x‖ < r → DifferentiableAt ℂ f x) (ht : Tendsto (fun x => ‖f x‖) (𝓝[≠] (0:ℂ)) atTop) :
    ∃ (I₀ : Type) (_ : Fintype I₀) (sg : I₀ → ℝ) (mu : I₀ → ℂ → ℂ) (R : ℝ), 0 < R ∧ Nonempty I₀ ∧ (∀ i, sg i = 1 ∨ sg i = -1) ∧
      (∀ i v, 0 < v.im → R < ‖v‖ → mu i v ≠ 0 ∧ ‖mu i v‖ < r ∧ f (mu i v) = sg i * v ∧ DifferentiableAt ℂ (mu i) v) ∧
      (∀ i j v v', 0 < v.im → R < ‖v‖ → 0 < v'.im → R < ‖v'‖ → mu i v = mu j v' → i = j ∧ v = v') ∧
      (∀ R' : ℝ, ∃ r' > 0, ∀ x, x ≠ 0 → ‖x‖ < r' → (f x).im ≠ 0 → ∃ i v, 0 < v.im ∧ R < ‖v‖ ∧ R' < ‖v‖ ∧ mu i v = x) ∧
      (∀ i, ∀ r' > 0, ∃ T : ℝ, ∀ v : ℂ, 0 < v.im → T < ‖v‖ → ‖mu i v‖ < r') := by
  obtain ⟨d, hd0, z, hz0, hza, hz', hzf⟩ := coord hr hd ht
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  haveI : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨r₁, hr₁, h1⟩ := PLZ1.pun_iff.1 hzf
  let r₂ := min r r₁
  have hr₂ : 0 < r₂ := lt_min hr hr₁
  -- the inverse of the coordinate
  let e := (hza.hasStrictDerivAt.hasStrictFDerivAt_equiv hz').toOpenPartialHomeomorph z
  have hes : (0:ℂ) ∈ e.source := (hza.hasStrictDerivAt.hasStrictFDerivAt_equiv hz').mem_toOpenPartialHomeomorph_source
  have hez : ∀ x, e x = z x := fun x => rfl
  have he0 : e.symm 0 = 0 := by have := e.left_inv hes; rwa [hez, hz0] at this
  have h0t : (0:ℂ) ∈ e.target := by have := e.map_source hes; rwa [hez, hz0] at this
  obtain ⟨r₃, hr₃, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hza.eventually_analyticAt.and (hza.deriv.continuousAt.eventually_ne hz'))
  -- small discs in the coordinate go to small discs
  have small : ∀ s > 0, ∃ ρ > 0, ∀ y ∈ ball (0:ℂ) ρ, y ∈ e.target ∧ ‖e.symm y‖ < s := fun s hs => by
    have h : ∀ᶠ y in 𝓝 (0:ℂ), y ∈ e.target ∧ e.symm y ∈ ball (0:ℂ) s := by
      refine Filter.Eventually.and (e.open_target.mem_nhds h0t) ?_
      have := e.continuousAt_symm h0t
      rw [ContinuousAt, he0] at this
      exact this (ball_mem_nhds _ hs)
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 h
    exact ⟨ρ, hρ, fun y hy => ⟨(h y hy).1, by simpa using (h y hy).2⟩⟩
  obtain ⟨ρ, hρ, h4⟩ := small (min r₂ r₃) (lt_min hr₂ hr₃)
  -- the points of the disc
  have hy : ∀ y : ℂ, y ≠ 0 → ‖y‖ < ρ → e.symm y ≠ 0 ∧ ‖e.symm y‖ < r₂ ∧ z (e.symm y) = y ∧ f (e.symm y) = (y ^ d)⁻¹ ∧ DifferentiableAt ℂ e.symm y := fun y h0 hyρ => by
    obtain ⟨a1, a2⟩ := h4 y (by simpa using hyρ)
    have a3 : z (e.symm y) = y := e.right_inv a1
    have a4 : e.symm y ≠ 0 := fun h => h0 (by rw [← a3, h, hz0])
    have a5 := h1 _ a4 (a2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    refine ⟨a4, a2.trans_le (min_le_left _ _), a3, by rw [a3] at a5; rw [← a5.2, inv_inv], ?_⟩
    have a6' := h3 (e.symm y) (by simpa using a2.trans_le (min_le_right _ _))
    have a6 : AnalyticAt ℂ z (e.symm y) := a6'.1
    have a7 : deriv z (e.symm y) ≠ 0 := a6'.2
    exact (e.hasDerivAt_symm a1 a7 a6.differentiableAt.hasDerivAt).differentiableAt
  let ω : ℂ := exp (2 * Real.pi * I / d)
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd0.ne'
  have hω0 : ω ≠ 0 := exp_ne_zero _
  let y : Fin d × Bool → ℂ → ℂ := fun i v => ω ^ (i.1 : ℕ) * exp (-(log ((bif i.2 then (1:ℝ) else -1 : ℝ) * v)) / d)
  let sg : Fin d × Bool → ℝ := fun i => bif i.2 then (1:ℝ) else -1
  have hsg : ∀ i, sg i = 1 ∨ sg i = -1 := fun i => by rcases i with ⟨i, _ | _⟩ <;> simp [sg]
  have hsg0 : ∀ i, (sg i : ℂ) ≠ 0 := fun i => by rcases hsg i with h | h <;> rw [h] <;> norm_num
  have hsn : ∀ i (v : ℂ), ‖(sg i : ℂ) * v‖ = ‖v‖ := fun i v => by rw [norm_mul, Complex.norm_real]; rcases hsg i with h | h <;> rw [h] <;> simp
  have hy0 : ∀ i v, y i v ≠ 0 := fun i v => mul_ne_zero (pow_ne_zero _ hω0) (exp_ne_zero _)
  have hyd : ∀ i v, v ≠ 0 → y i v ^ d = ((sg i : ℂ) * v)⁻¹ := fun i v hv => by
    show (ω ^ (i.1 : ℕ) * exp (-(log ((sg i : ℂ) * v)) / d)) ^ d = _
    rw [mul_pow, ← pow_mul, mul_comm (i.1 : ℕ) d, pow_mul, hω.pow_eq_one, one_pow, one_mul, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hdc, Complex.exp_neg, Complex.exp_log (mul_ne_zero (hsg0 i) hv)]
  have hynorm : ∀ s > 0, ∀ i v, (1 / s) ^ d < ‖v‖ → ‖y i v‖ < s := fun s hs i v hv => by
    have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact absurd hv (not_lt.2 (by positivity))
    refine lt_of_pow_lt_pow_left₀ d hs.le ?_
    rw [← norm_pow, hyd i v hv0, norm_inv, hsn]
    rw [one_div, inv_pow] at hv
    exact (inv_lt_comm₀ (norm_pos_iff.2 hv0) (by positivity)).2 hv
  have hvs : ∀ i (v : ℂ), 0 < v.im → (sg i : ℂ) * v ∈ slitPlane := fun i v hv => by
    rw [mem_slitPlane_iff]; right; rw [im_ofReal_mul]
    rcases hsg i with h | h <;> rw [h] <;> simp [hv.ne']
  let R := (1 / ρ) ^ d
  have hR : 0 < R := by positivity
  have hvne : ∀ v : ℂ, 0 < v.im → v ≠ 0 := fun v hv h => by rw [h] at hv; simp at hv
  refine ⟨Fin d × Bool, inferInstance, sg, fun i v => e.symm (y i v), R, hR, ⟨(⟨0, hd0⟩, true)⟩, hsg, fun i v hv hvR => ?_, fun i j v v' hv hvR hv' hvR' h => ?_, fun R' => ?_, fun i r' hr' => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hy _ (hy0 i v) (hynorm ρ hρ i v hvR)
    refine ⟨a1, a2.trans_le (min_le_left _ _), by rw [a4, hyd i v (hvne v hv), inv_inv], ?_⟩
    refine a5.comp v (f := y i) ?_
    have b1 : DifferentiableAt ℂ (fun v : ℂ => log ((sg i : ℂ) * v)) v := (differentiableAt_id.const_mul _).clog (hvs i v hv)
    exact ((b1.neg.div_const _).cexp).const_mul _
  · obtain ⟨-, -, a3, a4, -⟩ := hy _ (hy0 i v) (hynorm ρ hρ i v hvR)
    obtain ⟨-, -, b3, b4, -⟩ := hy _ (hy0 j v') (hynorm ρ hρ j v' hvR')
    have h : e.symm (y i v) = e.symm (y j v') := h
    have c1 : y i v = y j v' := by rw [← a3, h, b3]
    have c2 : (sg i : ℂ) * v = sg j * v' := by rw [← inv_inj, ← hyd i v (hvne v hv), ← hyd j v' (hvne v' hv'), c1]
    obtain ⟨c3, c4⟩ := sgn_im (hsg i) (hsg j) hv hv' c2
    have c5 : i.2 = j.2 := by
      rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;> simp [sg] at c3 ⊢ <;> norm_num at c3
    have c6 : ω ^ (i.1 : ℕ) = ω ^ (j.1 : ℕ) := by
      have : ω ^ (i.1 : ℕ) * exp (-(log ((sg i : ℂ) * v)) / d) = ω ^ (j.1 : ℕ) * exp (-(log ((sg j : ℂ) * v')) / d) := c1
      rw [c2] at this
      exact mul_right_cancel₀ (exp_ne_zero _) this
    exact ⟨Prod.ext (Fin.ext (hω.pow_inj i.1.2 j.1.2 c6)) c5, c4⟩
  · have h5 : ∀ᶠ x in 𝓝[≠] (0:ℂ), x ∈ e.source ∧ ‖z x‖ < ρ ∧ max R R' < ‖f x‖ ∧ ‖x‖ < r₁ := by
      have g1 : ∀ᶠ x in 𝓝 (0:ℂ), ‖z x‖ < ρ := by
        have := hza.continuousAt.norm
        rw [ContinuousAt, hz0, norm_zero] at this
        exact this.eventually (gt_mem_nhds hρ)
      have g2 : ∀ᶠ x in 𝓝 (0:ℂ), ‖x‖ < r₁ := by
        filter_upwards [ball_mem_nhds (0:ℂ) hr₁] with x hx; simpa using hx
      have g0 : ∀ᶠ x in 𝓝 (0:ℂ), x ∈ e.source := e.open_source.mem_nhds hes
      filter_upwards [g0.filter_mono nhdsWithin_le_nhds, g1.filter_mono nhdsWithin_le_nhds, ht.eventually (eventually_gt_atTop (max R R')), g2.filter_mono nhdsWithin_le_nhds] with x a b c d using ⟨a, b, c, d⟩
    obtain ⟨r', hr', h6⟩ := PLZ1.pun_iff.1 h5
    refine ⟨r', hr', fun x hx hxr him => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := h6 x hx hxr
    obtain ⟨a5, a6⟩ := h1 x hx a4
    obtain ⟨b, hb1, hb2⟩ : ∃ b : Bool, 0 < (((bif b then (1:ℝ) else -1 : ℝ):ℂ) * f x).im ∧ ((bif b then (1:ℝ) else -1 : ℝ):ℂ) * (((bif b then (1:ℝ) else -1 : ℝ):ℂ) * f x) = f x := by
      rcases lt_or_gt_of_ne him with h | h
      · exact ⟨false, by simp; exact h, by simp⟩
      · exact ⟨true, by simpa using h, by simp⟩
    let v : ℂ := ((bif b then (1:ℝ) else -1 : ℝ):ℂ) * f x
    have hvn : ‖v‖ = ‖f x‖ := by
      show ‖((bif b then (1:ℝ) else -1 : ℝ):ℂ) * f x‖ = _
      rw [norm_mul, Complex.norm_real]; cases b <;> simp
    have h7 : (z x / exp (-(log (((bif b then (1:ℝ) else -1 : ℝ):ℂ) * v)) / d)) ^ d = 1 := by
      rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hdc, Complex.exp_neg, hb2, Complex.exp_log a5, ← a6, div_self (inv_ne_zero a5)]
    obtain ⟨k, hk, hk2⟩ := hω.eq_pow_of_pow_eq_one h7
    refine ⟨(⟨k, hk⟩, b), v, hb1, by rw [hvn]; exact (le_max_left _ _).trans_lt a3, by rw [hvn]; exact (le_max_right _ _).trans_lt a3, ?_⟩
    have h8 : y (⟨k, hk⟩, b) v = z x := by
      show ω ^ k * exp (-(log (((bif b then (1:ℝ) else -1 : ℝ):ℂ) * v)) / d) = _
      rw [hk2, div_mul_cancel₀ _ (exp_ne_zero _)]
    show e.symm (y _ v) = x
    rw [h8, ← hez, e.left_inv a1]
  · obtain ⟨s, hs, h5⟩ := small r' hr'
    exact ⟨(1 / s) ^ d, fun v _ hv => (h5 _ (by simpa using hynorm s hs i v hv)).2⟩
end MilnorFibres.HalfPlanes
