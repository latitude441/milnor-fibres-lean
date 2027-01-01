/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NatDegreeAddCLe

@[expose] public section

/-!
# The energy inequality for one end

Setting. A height function `h` for a polynomial `F` is a continuous function on the plane that is `0` where `F = 0` and is locally `|Im w|` with `w'² = F`. The coefficients of a square root of `F` near infinity give a polynomial `A` (the growing part of the primitive `w`) and a polynomial `B` in `1/p` (the decaying part); `esum K A B` is the real part of the sum of the products of their coefficients with weights.

HAND PROOF.
1. (`exists_height_ne`) Near a point with `F ≠ 0` the height is not constantly `0`: if `Im w = 0` on an open set, then `w` is constant there and `w' = 0`.
2. (`root_sq_of_abs`) Let `t` be a signed height, that is, `|t| = h` and `t = Im w` locally for a choice of `w`. Then the derivatives `w'` agree on common sets by step 1, and they are one function (`root t`) with the square `F`, off the zeros of `t`.
3. (`one_end`, near infinity) `F(e^z) e^(2z) = (c e^(κz))² E(e^(-z))`, and the coefficient of the residue is `0`. So for large `|p|` one choice of `w` is `A(p) + B(1/p) + ir` plus a term of order `|p|^(-K-1)`. As `|F| → ∞`, the height has one sign function there, so there is a global signed height `t` with this expansion.
4. (`one_end`, the flux) In the variable `z` with `p = e^z` compare the field of `t` with the field of the polynomial `Im A(e^z)`. The flux of the comparison field through a vertical segment of length `2π` tends to `2π esum K A B` for `Re z → +∞` by step 3. It tends to `0` for `Re z → -∞`, because all terms are bounded by a constant times `e^(Re z)`.
5. The difference of the two fluxes is the integral of the energy of the comparison, and this is `≥ 0`. So `esum K A B ≥ 0`. If it is `0`, the energy is `0`, so `w' = A'` and `A'² = F`.
The convergence and the energy identity of steps 4 and 5 for general signed heights are theorems of other files.

FIDELITY. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology Polynomial

namespace DNPOS

theorem exists_height_ne {f : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn univ f h) {O : Set ℂ} (hO : IsOpen O) {z₀ : ℂ} (hz : z₀ ∈ O) (hf : f z₀ ≠ 0) :
    ∃ z ∈ O, h z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hq⟩ := H.loc z₀ (mem_univ _) hf
  have h3 : ∀ᶠ z : ℂ in 𝓝 z₀, (w z).im = 0 := by
    filter_upwards [hq, hO.mem_nhds hz] with z h4 h5
    rw [hcon z h5] at h4; exact abs_eq_zero.1 h4.1.symm
  have h4 := (fderiv_im_comp hw.differentiableAt).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (h3.mono fun z hz => hz.symm)
  have h5 := h4.unique (hasFDerivAt_const _ _)
  have h9 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h5
  have h10 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h5
  simp [ContinuousLinearMap.toSpanSingleton_apply] at h9 h10
  have h11 : deriv w z₀ = 0 := Complex.ext (by simpa using h10) (by simpa using h9)
  have h12 := hq.self_of_nhds.2
  rw [h11] at h12
  exact hf (by rw [← h12]; simp)

theorem root_sq_of_abs {f : ℂ → ℂ} {h s : ℂ → ℝ} (H : HeightOn univ f h) (hs : IsSigned s) (ha : ∀ z, |s z| = h z) {z : ℂ} (hz : s z ≠ 0) :
    root s z ^ 2 = f z := by
  obtain ⟨w, hw, hq⟩ := H.isHeight.loc z (by rw [← ha]; exact abs_pos.2 hz)
  rcases lt_or_gt_of_ne hz with h1 | h1
  · have h2 : root s z = -deriv w z := by
      refine root_eq hw.differentiableAt.hasDerivAt.neg ?_
      filter_upwards [hq, hs.cont.continuousAt.eventually (gt_mem_nhds h1)] with q h3 h4
      have := ha q
      rw [abs_of_neg h4, h3.1] at this
      simp only [Pi.neg_apply, Complex.neg_im]; linarith
    rw [h2, neg_sq]; exact hq.self_of_nhds.2
  · have h2 : root s z = deriv w z := by
      refine root_eq hw.differentiableAt.hasDerivAt ?_
      filter_upwards [hq, hs.cont.continuousAt.eventually (lt_mem_nhds h1)] with q h3 h4
      have := ha q
      rw [abs_of_pos h4, h3.1] at this
      exact this
    rw [h2]; exact hq.self_of_nhds.2

set_option maxHeartbeats 1600000 in
/-- **The energy inequality for one end**, with its equality case. -/
theorem one_end {F : ℂ[X]} {h : ℂ → ℝ} (H : HeightOn univ (fun p => F.eval p) h) {K κ : ℕ} (hκ : 2 ≤ κ) (hK : κ ≤ K) {c : ℂ} (hc : c ≠ 0)
    {E P R : ℂ[X]} (hP : P ^ 2 = E + X ^ (κ + K + 1) * R) (h0 : P.coeff 0 ≠ 0) (hd : P.natDegree ≤ κ + K) (hres : P.coeff κ = 0)
    (hf : ∀ z, F.eval (Complex.exp z) * Complex.exp z ^ 2 = (c * Complex.exp z ^ κ) ^ 2 * E.eval (Complex.exp (-z))) :
    0 ≤ esum K (endA c κ P) (endB c κ K P) ∧ (esum K (endA c κ P) (endB c κ K P) = 0 → derivative (endA c κ P) ^ 2 = F) := by
  have hpi := Real.pi_pos
  set A := endA c κ P with hA
  set B := endB c κ K P with hB
  have dA : A.natDegree ≤ K := (endA_natDegree _ _ _).trans hK
  have dB : B.natDegree ≤ K := endB_natDegree _ _ _ _
  have Hx := HeightOn.exp (U := univ) (fun p _ => mem_univ p) H
  obtain ⟨G, hG, r, X₀, h1⟩ := end_data hc hP h0 hd hres hf (fun z hz => Hx.loc z (mem_univ z) hz)
  obtain ⟨X₁, h2⟩ := eventually_exp_neg hG.eventually_analyticAt
  have hE0 : E.eval 0 ≠ 0 := by
    have := congrArg (fun Q : ℂ[X] => Q.eval 0) hP
    simp only [eval_pow, eval_add, eval_mul, eval_X] at this
    rw [← coeff_zero_eq_eval_zero] at this
    rw [show E.eval 0 = P.coeff 0 ^ 2 by rw [this]; ring]
    exact pow_ne_zero 2 h0
  have hgr : ∀ M : ℝ, ∃ Y : ℝ, ∀ z : ℂ, Y < z.re → M < ‖F.eval (Complex.exp z)‖ := by
    intro M
    obtain ⟨Y, h3⟩ := end_growth hc (show 0 < κ - 1 by omega) hE0 M
    refine ⟨Y, fun z hz => ?_⟩
    have h4 := hf z
    have h5 : F.eval (Complex.exp z) = (c * Complex.exp z ^ (κ - 1)) ^ 2 * E.eval (Complex.exp (-z)) := by
      refine mul_right_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero z)) ?_
      rw [h4]
      have : Complex.exp z ^ κ = Complex.exp z ^ (κ - 1) * Complex.exp z := by rw [← pow_succ]; congr 1; omega
      rw [this]; ring
    rw [h5]; exact h3 z hz
  have hlog : ∀ (Y : ℝ) (p : ℂ), Real.exp Y < ‖p‖ → p ≠ 0 ∧ Y < (Complex.log p).re ∧ Complex.exp (Complex.log p) = p ∧ Complex.exp (-Complex.log p) = p⁻¹ := by
    intro Y p hp
    have hp0 : p ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hp)
    refine ⟨hp0, ?_, Complex.exp_log hp0, by rw [Complex.exp_neg, Complex.exp_log hp0]⟩
    rw [Complex.log_re, Real.lt_log_iff_exp_lt (norm_pos_iff.2 hp0)]; exact hp
  let T : ℂ → ℝ := fun p => (A.eval p + (B + C (r * Complex.I)).eval p⁻¹ + p⁻¹ ^ (K + 1) * G p⁻¹).im
  obtain ⟨s, s1, s2, ⟨X₂, s3⟩, -⟩ := exists_signed (T := T) (X := Real.exp (max X₀ X₁)) H.isHeight F.continuous (N := fun z => ‖z‖) (fun p q => by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le q p]) (fun p hp => by
      obtain ⟨p0, p1, p2, p3⟩ := hlog _ p hp
      constructor
      · have e0 : ContinuousAt (fun p : ℂ => p⁻¹) p := continuousAt_inv₀ p0
        have e1 : ContinuousAt (fun z => G z⁻¹) p := by
          have := h2 _ ((le_max_right _ _).trans_lt p1)
          rw [p3] at this
          exact ContinuousAt.comp (f := fun p : ℂ => p⁻¹) this.continuousAt e0
        have e2 : ContinuousAt (fun z => (B + C (r * Complex.I)).eval z⁻¹) p :=
          ContinuousAt.comp (f := fun p : ℂ => p⁻¹) (g := fun z => (B + C (r * Complex.I)).eval z) (Polynomial.continuous _).continuousAt e0
        exact Complex.continuous_im.continuousAt.comp ((A.continuous.continuousAt.add e2).add ((e0.pow _).mul e1))
      · have := h1 _ ((le_max_left _ _).trans_lt p1)
        rw [p2, p3] at this
        exact this) (fun M => by
      obtain ⟨Y, h3⟩ := hgr M
      refine ⟨Real.exp Y, fun p hp => ?_⟩
      obtain ⟨p0, p1, p2, p3⟩ := hlog _ p hp
      have := h3 _ p1
      rwa [p2] at this) (fun R => ⟨closedBall 0 R, isCompact_closedBall _ _, fun p hp => ⟨p, by rwa [mem_closedBall_zero_iff], rfl, rfl⟩⟩)
  let t : ℂ → ℝ := fun z => s (Complex.exp z)
  have t1 : IsSigned t := by
    refine ⟨s1.cont.comp Complex.continuous_exp, fun z hz => ?_⟩
    obtain ⟨w, hw, hq⟩ := s1.loc _ hz
    exact ⟨fun z => w (Complex.exp z), ana_comp (f := Complex.exp) hw analyticAt_cexp, (Complex.continuous_exp.tendsto z).eventually hq⟩
  have t2 : ∀ z, |t z| = h (Complex.exp z) := fun z => s2 _
  have t4 : ∀ z, t (z + 2 * Real.pi * Complex.I) = t z := fun z => by simp only [t]; rw [Complex.exp_periodic z]
  have hrt : ∀ z, t z ≠ 0 → root t z ^ 2 = F.eval (Complex.exp z) * Complex.exp z ^ 2 := fun z hz => root_sq_of_abs Hx t1 t2 hz
  have hR : RightLimit t (Yf A 0) (2 * Real.pi * esum K A B) := by
    intro ε hε
    have := flux_right t1 A (B + C (r * Complex.I)) 0 G K dA (natDegree_add_C_le dB _) (by simp) (endA_coeff0 _ _ _) (by simp) hG
      (max X₂ 0) (fun z hz => by
        have h4 : 0 < z.re := (le_max_right _ _).trans_lt hz
        have h5 : X₂ < ‖Complex.exp z‖ := by
          rw [Complex.norm_exp]; linarith [Real.add_one_le_exp z.re, (le_max_left X₂ 0).trans_lt hz]
        show s _ = _
        rw [s3 _ h5]; simp only [T, Complex.exp_neg]) hε
    rw [sum_split] at this
    simpa [esum] using this
  have hL : LeftLimit t (Yf A 0) 0 := by
    obtain ⟨m1, m10, hm1⟩ := poly_bound A
    obtain ⟨m2, m20, hm2⟩ := poly_bound0 (P := eul A) (by rw [eul_coeff]; simp)
    obtain ⟨m3, m30, hm3⟩ := poly_bound F
    obtain ⟨m4, hm4⟩ := ((isCompact_closedBall (0 : ℂ) 1).image H.isHeight.cont).bddAbove
    have hm4' : ∀ p : ℂ, ‖p‖ ≤ 1 → h p ≤ m4 := fun p hp => hm4 (mem_image_of_mem h (by rwa [mem_closedBall_zero_iff]))
    have m40 : 0 ≤ m4 := (H.nonneg 0 (mem_univ _)).trans (hm4' 0 (by simp))
    set D := m4 * (1 + m3) + 2 * m4 * m2 + m1 * m2 with hD
    have D0 : 0 ≤ D := by positivity
    intro ε hε
    refine ⟨max 0 (Real.log ((2 * Real.pi * D + 1) / ε)), fun x hx => ⟨1, one_pos, fun δ hδ _ κ' θ Ξ TT => ?_⟩⟩
    have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
    have hx1 : (2 * Real.pi * D + 1) / ε ≤ Real.exp x := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact (le_max_right _ _).trans hx
    have hb : ∀ u ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖fieldX t (Yf A 0) θ Ξ (pt (-x) u)‖ ≤ D * Real.exp (-x) := by
      intro u _
      set z := pt (-x) u with hz
      have np : ‖Complex.exp z‖ = Real.exp (-x) := by rw [Complex.norm_exp, hz]; simp [pt]
      have np1 : ‖Complex.exp z‖ ≤ 1 := by rw [np]; exact Real.exp_le_one_iff.2 (by linarith)
      have ht : |t z| ≤ m4 := by rw [t2]; exact hm4' _ np1
      have hY1 : ‖deriv (Yf A 0) z‖ ≤ m2 * Real.exp (-x) := by
        rw [(hasDerivAt_Yf A 0 z).deriv, ← np]
        have : eul (0 : ℂ[X]) = 0 := by simp [eul]
        rw [this, eval_zero, sub_zero]; exact hm2 _ np1
      have hY0 : ‖Yf A 0 z‖ ≤ m1 := by unfold Yf; rw [eval_zero, add_zero]; exact hm1 _ np1
      have hrr : |Ξ (t z) * (root t z).im| ≤ m4 * ((1 + m3) * Real.exp (-x)) := by
        by_cases h0 : t z = 0
        · have := TT.Ξ_le (t z)
          rw [h0, abs_zero] at this
          rw [h0, abs_nonpos_iff.1 this, zero_mul, abs_zero]; positivity
        · rw [abs_mul]
          refine mul_le_mul ((TT.Ξ_le _).trans ht) ((Complex.abs_im_le_norm _).trans ?_) (abs_nonneg _) m40
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [← norm_pow, hrt z h0, norm_mul, norm_pow, np, mul_pow]
          refine mul_le_mul_of_nonneg_right ((hm3 _ np1).trans ?_) (by positivity)
          nlinarith
      rw [Real.norm_eq_abs]
      unfold fieldX
      refine (abs_add_le _ _).trans ?_
      have k1 : |2 * θ (t z) * (deriv (Yf A 0) z).im| ≤ 2 * m4 * (m2 * Real.exp (-x)) := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((TT.θ_le _).trans ht) two_pos.le) ((Complex.abs_im_le_norm _).trans hY1) (abs_nonneg _) (by positivity)
      have k2 : |(Yf A 0 z).im * (deriv (Yf A 0) z).im| ≤ m1 * (m2 * Real.exp (-x)) := by
        rw [abs_mul]
        exact mul_le_mul ((Complex.abs_im_le_norm _).trans hY0) ((Complex.abs_im_le_norm _).trans hY1) (abs_nonneg _) m10
      have k3 := abs_sub (Ξ (t z) * (root t z).im) (2 * θ (t z) * (deriv (Yf A 0) z).im)
      calc _ ≤ m4 * ((1 + m3) * Real.exp (-x)) + 2 * m4 * (m2 * Real.exp (-x)) + m1 * (m2 * Real.exp (-x)) := by linarith
        _ = D * Real.exp (-x) := by rw [hD]; ring
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_neg]
    unfold flux
    rw [← Real.norm_eq_abs]
    refine h3.trans ?_
    rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi), Real.exp_neg]
    rw [div_le_iff₀ hε] at hx1
    have he := Real.exp_pos x
    rw [mul_assoc, inv_mul_eq_div, mul_div_assoc', div_le_iff₀ he]
    nlinarith
  have h5 := energy_nonneg t1 (differentiable_Yf _ _) t4 (Yf_periodic _ _) hR hL
  rw [add_zero] at h5
  refine ⟨nonneg_of_mul_nonneg_right h5.1 (by positivity), fun h7 => ?_⟩
  have h8 := h5.2 (by rw [h7, mul_zero])
  obtain ⟨Y, hY⟩ := hgr 0
  have hz : Y < ((Y + 1 : ℝ) : ℂ).re := by simp
  obtain ⟨p, hp, hhp⟩ := exists_height_ne H (O := {0}ᶜ) isOpen_compl_singleton (Complex.exp_ne_zero ((Y + 1 : ℝ) : ℂ))
    (norm_pos_iff.1 (hY _ hz))
  have hp0 : p ≠ 0 := hp
  refine Polynomial.eq_of_infinite_eval_eq _ _ (infinite_of_mem_nhds p ?_)
  filter_upwards [isOpen_compl_singleton.mem_nhds hp, H.isHeight.cont.continuousAt.eventually_ne hhp] with q h9 h10
  have hq0 : q ≠ 0 := h9
  have h11 : Complex.exp (Complex.log q) = q := Complex.exp_log hq0
  have h12 : t (Complex.log q) ≠ 0 := fun h0 => h10 (by have := t2 (Complex.log q); rw [h11, h0, abs_zero] at this; exact this.symm)
  have h13 := hrt _ h12
  rw [h8 _ h12, (hasDerivAt_Yf A 0 _).deriv, h11] at h13
  have : eul (0 : ℂ[X]) = 0 := by simp [eul]
  rw [this, eval_zero, sub_zero] at h13
  unfold eul at h13
  simp only [eval_mul, eval_X] at h13
  show (derivative A ^ 2).eval q = F.eval q
  rw [eval_pow]
  refine mul_right_cancel₀ (pow_ne_zero 2 hq0) ?_
  linear_combination h13

end DNPOS
