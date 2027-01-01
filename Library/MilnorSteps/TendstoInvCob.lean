/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.DecayTop

@[expose] public section

/-!
# Bounds for `φ_x` and the primitives of its root at infinity and at the pole 0

HAND PROOF. (1) `bnd_out`: `φ_x(p) = p^(2N) E(1/p)` with `N = m(n-1)` and a polynomial `E`, `E(0) = 1`. So for large `|p|` the size of `φ_x` is between `|p|^(2N)/2` and a multiple of it, the derivative is at most `|p|^(2N)` for the estimate that is needed, and the two bounds follow. (2) `bnd_in`: if no `x_k` is 0, `φ_x(p) = p^(-2m)` times a polynomial that is not 0 at 0. The same argument for `p → 0` gives the three bounds with one constant. (3) `out_end`: for large `|p|` a branch of the root is a Laurent polynomial plus a rest that is `O(|p|^(-m(n-1)-3))` (`ends_infty`). The coefficient of `p⁻¹` is 0 by the hypotheses, so the
Laurent polynomial has the primitive term by term, and the rest has a small primitive. On the connected set `|p| > ρ` the potential is `|Im(H + c)|` with one constant `c` (`const_global`). (4) `in_end` is the same at the pole 0, with `ends_zero` and the connected set `0 < |p| < ρ`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

variable {n : ℕ}

theorem tendsto_inv_cob : Tendsto (fun p : ℂ => p⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded

theorem bnd_out (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) :
    ∀ᶠ p in Bornology.cobounded ℂ, 1 ≤ 8 * ‖phi m x p‖ ∧ ‖deriv (phi m x) p‖ ^ 2 ≤ 8 * ‖phi m x p‖ ^ 3 := by
  set N := m * (n - 1) with hN
  set E := DNPOS.Eu m x with hE
  have hE0 : E.eval 0 = 1 := by rw [hE, DNPOS.eval_Eu]; simp
  have c1 : Tendsto (fun p : ℂ => E.eval p⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    have := (E.continuous.tendsto 0).comp tendsto_inv_cob
    rwa [hE0] at this
  have c2 : Tendsto (fun p : ℂ => (Polynomial.derivative E).eval p⁻¹) (Bornology.cobounded ℂ) (𝓝 ((Polynomial.derivative E).eval 0)) :=
    ((Polynomial.derivative E).continuous.tendsto 0).comp tendsto_inv_cob
  have c3 : Tendsto (fun p : ℂ => 2 * N * p⁻¹ * E.eval p⁻¹ - p⁻¹ ^ 2 * (Polynomial.derivative E).eval p⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    have := ((tendsto_inv_cob.const_mul (2 * N : ℂ)).mul c1).sub ((tendsto_inv_cob.pow 2).mul c2)
    simpa using this
  have e1 := c1.norm.eventually (lt_mem_nhds (show (1/2 : ℝ) < ‖(1:ℂ)‖ by simp; norm_num))
  have e2 := c3.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))
  have e3 : ∀ᶠ p in Bornology.cobounded ℂ, (1:ℝ) ≤ ‖p‖ := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_ge_atTop 1)
  filter_upwards [e1, e2, e3, Bornology.eventually_ne_cobounded (0:ℂ)] with p h1 h2 h3 hp0
  have hA : (1:ℝ) ≤ ‖p‖ ^ (2 * N) := one_le_pow₀ h3
  have hφ : phi m x p = p ^ (2 * N) * E.eval p⁻¹ := by rw [phi_inf hn m x hp0]; ring
  have hd : deriv (phi m x) p = p ^ (2 * N) * (2 * N * p⁻¹ * E.eval p⁻¹ - p⁻¹ ^ 2 * (Polynomial.derivative E).eval p⁻¹) := by
    have hev : phi m x =ᶠ[𝓝 p] fun p => p ^ (2 * N) * E.eval p⁻¹ := by
      filter_upwards [eventually_ne_nhds hp0] with q hq; rw [phi_inf hn m x hq]; ring
    rw [hev.deriv_eq]
    have d1 := (hasDerivAt_pow (2 * N) p).mul (((E.hasDerivAt p⁻¹).comp p (hasDerivAt_inv hp0)))
    have d2 := d1.deriv
    refine d2.trans ?_
    simp only [Function.comp]
    have : ((2 * N : ℕ) : ℂ) * p ^ (2 * N - 1) = p ^ (2 * N) * (2 * N * p⁻¹) := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · simp [h0]
      · have h4 : p ^ (2 * N) = p ^ (2 * N - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [h4]; field_simp; push_cast; ring
    rw [this]; rw [inv_pow]; ring
  have k1 : ‖p‖ ^ (2 * N) / 2 ≤ ‖phi m x p‖ := by
    rw [hφ, norm_mul, norm_pow]; nlinarith
  have k2 : ‖deriv (phi m x) p‖ ≤ ‖p‖ ^ (2 * N) := by
    rw [hd, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) h2.le
  set A := ‖p‖ ^ (2 * N)
  refine ⟨by linarith, ?_⟩
  calc ‖deriv (phi m x) p‖ ^ 2 ≤ A ^ 2 := by gcongr
    _ ≤ A ^ 3 := pow_le_pow_right₀ hA (by norm_num)
    _ = 8 * (A / 2) ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem bnd_in {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) (hz : zc x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝[≠] (0:ℂ), 1 ≤ K * ‖phi m x p‖ ∧ ‖deriv (phi m x) p‖ ^ 2 ≤ K * ‖phi m x p‖ ^ 3 ∧
      1 ≤ K * ‖p‖ ^ (2 * m) * ‖phi m x p‖ := by
  set V := DNPOS.Ev m x with hV
  have hV0 : V.eval 0 ≠ 0 := by
    rw [hV, DNPOS.eval_Ev]
    refine Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ ?_
    have : x k ≠ 0 := fun h => (zc_pos_iff x).2 ⟨k, h⟩ hz
    simpa using this
  set κ : ℂ := (I ^ (n * m)) ^ 2 with hκ
  have hκ1 : ‖κ‖ = 1 := by rw [hκ, norm_pow, norm_pow, norm_I]; simp
  set v := ‖V.eval 0‖ with hv
  have hv0 : 0 < v := norm_pos_iff.2 hV0
  have c1 : Tendsto (fun p : ℂ => V.eval p) (𝓝[≠] (0:ℂ)) (𝓝 (V.eval 0)) := (V.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have c3 : Tendsto (fun p : ℂ => -(2 * m) * V.eval p + p * (Polynomial.derivative V).eval p) (𝓝[≠] (0:ℂ)) (𝓝 (-(2 * m) * V.eval 0 + 0 * (Polynomial.derivative V).eval 0)) := by
    have : Continuous fun p : ℂ => -(2 * m) * V.eval p + p * (Polynomial.derivative V).eval p := by
      have := V.continuous; have := (Polynomial.derivative V).continuous; fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  set C := ‖(-(2 * m) * V.eval 0 + 0 * (Polynomial.derivative V).eval 0 : ℂ)‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have e1 := c1.norm.eventually (lt_mem_nhds (show v / 2 < v by linarith))
  have e2 := c3.norm.eventually (gt_mem_nhds (show _ < C by rw [hC]; linarith))
  have e3 : ∀ᶠ p in 𝓝[≠] (0:ℂ), ‖p‖ < 1 := pun_iff.2 ⟨1, one_pos, fun p _ h => h⟩
  refine ⟨2 / v + 8 * C ^ 2 / v ^ 3, by positivity, ?_⟩
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with p h1 h2 h3 hp
  have hp0 : p ≠ 0 := hp
  have hn0 : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hi : 1 ≤ ‖p‖⁻¹ := (one_le_inv₀ hn0).2 h3.le
  set A := ‖p‖⁻¹ ^ (2 * m) with hAd
  have hA : (1:ℝ) ≤ A := one_le_pow₀ hi
  have hφ : ∀ q : ℂ, q ≠ 0 → phi m x q = κ * ((q ^ (2 * m))⁻¹ * V.eval q) := fun q hq => by
    have h : (q⁻¹ ^ m) ^ 2 = (q ^ (2 * m))⁻¹ := by rw [← pow_mul, inv_pow, mul_comm]
    rw [phi_zer m x hq, mul_pow, h, hκ, hV]; ring
  have hd : deriv (phi m x) p = κ * ((p ^ (2 * m))⁻¹ * p⁻¹ * (-(2 * m) * V.eval p + p * (Polynomial.derivative V).eval p)) := by
    have hev : phi m x =ᶠ[𝓝 p] fun q => κ * ((q ^ (2 * m))⁻¹ * V.eval q) := by
      filter_upwards [eventually_ne_nhds hp0] with q hq using hφ q hq
    rw [hev.deriv_eq]
    have d1 := (((hasDerivAt_pow (2 * m) p).inv (pow_ne_zero _ hp0)).mul (V.hasDerivAt p)).const_mul κ
    refine d1.deriv.trans ?_
    have h4 : p ^ (2 * m) = p ^ (2 * m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h5 : p ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ hp0
    simp only [Pi.inv_apply]
    rw [h4]; field_simp; push_cast; ring
  have hAn : ‖(p ^ (2 * m))⁻¹‖ = A := by rw [norm_inv, norm_pow, hAd, inv_pow]
  have k1 : A * (v / 2) ≤ ‖phi m x p‖ := by
    rw [hφ p hp0, norm_mul, hκ1, one_mul, norm_mul, hAn]; exact mul_le_mul_of_nonneg_left h1.le (by positivity)
  have k2 : ‖deriv (phi m x) p‖ ≤ A * ‖p‖⁻¹ * C := by
    rw [hd, norm_mul, hκ1, one_mul, norm_mul, norm_mul, hAn, norm_inv]; exact mul_le_mul_of_nonneg_left h2.le (by positivity)
  have hF : 0 < ‖phi m x p‖ := lt_of_lt_of_le (by positivity) k1
  have q1 : 1 ≤ 2 / v * ‖phi m x p‖ := by
    calc (1:ℝ) ≤ A := hA
      _ = 2 / v * (A * (v / 2)) := by field_simp
      _ ≤ _ := by gcongr
  have q3 : ‖deriv (phi m x) p‖ ^ 2 ≤ 8 * C ^ 2 / v ^ 3 * ‖phi m x p‖ ^ 3 := by
    have h7 : ‖p‖⁻¹ ^ 2 ≤ A := pow_le_pow_right₀ hi (by omega)
    calc ‖deriv (phi m x) p‖ ^ 2 ≤ (A * ‖p‖⁻¹ * C) ^ 2 := by gcongr
      _ = A ^ 2 * C ^ 2 * ‖p‖⁻¹ ^ 2 := by ring
      _ ≤ A ^ 2 * C ^ 2 * A := by gcongr
      _ = 8 * C ^ 2 / v ^ 3 * (A * (v / 2)) ^ 3 := by field_simp; ring
      _ ≤ _ := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ 8 * C ^ 2 / v ^ 3 * ‖phi m x p‖ := by positivity
    rw [add_mul]; linarith
  · have : 0 ≤ 2 / v * ‖phi m x p‖ ^ 3 := by positivity
    rw [add_mul]; linarith
  · have h8 : ‖p‖ ^ (2 * m) * A = 1 := by rw [hAd, ← mul_pow, mul_inv_cancel₀ hn0.ne', one_pow]
    have h9 : 1 ≤ 2 / v * ‖p‖ ^ (2 * m) * ‖phi m x p‖ := by
      calc (1:ℝ) = 2 / v * ‖p‖ ^ (2 * m) * (A * (v / 2)) := by
            have : 2 / v * ‖p‖ ^ (2 * m) * (A * (v / 2)) = (‖p‖ ^ (2 * m) * A) * (2 / v * (v / 2)) := by ring
            rw [this, h8]; field_simp
        _ ≤ _ := by gcongr
    have : 0 ≤ 8 * C ^ 2 / v ^ 3 * ‖p‖ ^ (2 * m) * ‖phi m x p‖ := by positivity
    calc (1:ℝ) ≤ _ := h9
      _ ≤ _ := by rw [add_mul, add_mul]; linarith

/-- the primitive at infinity -/
theorem out_end (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) {u : ℂ → ℝ} (hP : Pot (phi m x) (pole x) u)
    (hb : bb m x (-1) = 0) (ha : aa m x (-1) = 0) :
    ∃ (H er er' : ℂ → ℂ) (c : ℂ) (ρ C : ℝ), 0 < ρ ∧ 0 ≤ C ∧ ∀ p : ℂ, ρ < ‖p‖ →
      HasDerivAt H (De (MM n m) (fun k => scx m x k + e1x m x k) p + er' p) p ∧
      (De (MM n m) (fun k => scx m x k + e1x m x k) p + er' p) ^ 2 = phi m x p ∧ u p = |(H p).im| ∧
      H p = Pr (MM n m) (fun k => scx m x k + e1x m x k) p + er p + c ∧
      ‖er p‖ ≤ C * ‖p‖⁻¹ ^ (m * (n - 1) + 2) ∧ ‖er' p‖ ≤ C * ‖p‖⁻¹ ^ (m * (n - 1) + 3) ∧ ContinuousAt er p ∧ ContinuousAt er' p := by
  obtain ⟨R₀, hR₀, C, hC, er, er', h⟩ := ends_infty (by omega) m x
  set ρ := R₀ + ∑ k, ‖x k‖ with hρ
  have hS : 0 ≤ ∑ k, ‖x k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hρ0 : 0 < ρ := by linarith
  have hs1 : (fun k => scx m x k + e1x m x k) (-1) = 0 := by
    simp only [scx, e1x]; rw [if_neg (by norm_num), ha, hb]; simp
  have hsub : ∀ p ∈ {p : ℂ | ρ < ‖p‖}, p ∉ pole x ∧ phi m x p ≠ 0 := by
    intro p hp
    have hp' : ρ < ‖p‖ := hp
    have hp0 : p ≠ 0 := norm_pos_iff.1 (hρ0.trans hp')
    refine ⟨fun h => hp0 h.1, fun h => ?_⟩
    obtain ⟨k, hk⟩ := (phi_eq_zero_iff (by omega) x hp0).1 h
    have h1 : ‖p‖ = ‖x k‖ := by
      have := congrArg norm hk; rw [norm_pow, norm_pow] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have := Finset.single_le_sum (f := fun k => ‖x k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    have h2 : ‖x k‖ ≤ ∑ k, ‖x k‖ := this
    linarith
  have hD : ∀ p ∈ {p : ℂ | ρ < ‖p‖}, HasDerivAt (fun p => Pr (MM n m) (fun k => scx m x k + e1x m x k) p + er p)
      (De (MM n m) (fun k => scx m x k + e1x m x k) p + er' p) p ∧
      (De (MM n m) (fun k => scx m x k + e1x m x k) p + er' p) ^ 2 = phi m x p := by
    intro p hp
    have hp' : ρ < ‖p‖ := hp
    have hp0 : p ≠ 0 := norm_pos_iff.1 (hρ0.trans hp')
    obtain ⟨a1, a2, a3, a4, a5⟩ := h p (by linarith)
    rw [main_inf hn] at a5
    exact ⟨(Pr_hasDerivAt _ hs1 (Or.inl hp0)).add a1, a5⟩
  obtain ⟨c, hc⟩ := const_global hP (isOpen_lt continuous_const continuous_norm) (conn_outer hρ0)
    ⟨((ρ + 1 : ℝ) : ℂ), by show ρ < ‖((ρ + 1 : ℝ) : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩ hsub hD
  refine ⟨fun p => Pr (MM n m) (fun k => scx m x k + e1x m x k) p + er p + c, er, er', c, ρ, C, hρ0, hC, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h p (by linarith)
  exact ⟨(hD p hp).1.add_const c, (hD p hp).2, hc p hp, rfl, a2, a3, a1.continuousAt, a4⟩

/-- the primitive at a pole `0` -/
theorem in_end (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) {u : ℂ → ℝ} (hP : Pot (phi m x) (pole x) u) (hz : zc x = 0)
    (ha : aa m x (-1) = 0) :
    ∃ (H er er' : ℂ → ℂ) (c : ℂ) (ρ C : ℝ), 0 < ρ ∧ 0 ≤ C ∧ ∀ p : ℂ, p ≠ 0 → ‖p‖ < ρ →
      HasDerivAt H (De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p) p ∧
      (De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p) ^ 2 = phi m x p ∧ u p = |(H p).im| ∧
      H p = Pr (MM n m) (fun k => scx m x k + e2x m x k) p + er p + c ∧
      ‖er p‖ ≤ C * ‖p‖ ^ (m * (n - 1) + 2) ∧ ‖er' p‖ ≤ C * ‖p‖ ^ (m * (n - 1) + 1) ∧ ContinuousAt er p ∧ ContinuousAt er' p := by
  have hx : ∀ k, x k ≠ 0 := fun k h => (zc_pos_iff x).2 ⟨k, h⟩ hz
  obtain ⟨R₀, hR₀, C, hC, er, er', h⟩ := ends_zero m (m * (n - 1)) x hx
  obtain ⟨r₁, hr₁, hr⟩ : ∃ r₁ > 0, ∀ k, r₁ ≤ ‖x k‖ := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne fun k => ‖x k‖, ?_, fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩
    rw [gt_iff_lt, Finset.lt_inf'_iff]; exact fun k _ => norm_pos_iff.2 (hx k)
  set ρ := min R₀ r₁ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hs1 : (fun k => scx m x k + e2x m x k) (-1) = 0 := by
    simp only [scx, e2x]; rw [if_neg (by norm_num), ha, if_neg (by norm_num)]; simp
  have hsub : ∀ p ∈ {p : ℂ | p ≠ 0 ∧ ‖p‖ < ρ}, p ∉ pole x ∧ phi m x p ≠ 0 := by
    intro p hp
    refine ⟨fun h => hp.1 h.1, fun h => ?_⟩
    obtain ⟨k, hk⟩ := (phi_eq_zero_iff (by omega) x hp.1).1 h
    have h1 : ‖p‖ = ‖x k‖ := by
      have := congrArg norm hk; rw [norm_pow, norm_pow] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have h2 := hr k
    have h3 := hp.2.trans_le (min_le_right _ _)
    linarith
  have hD : ∀ p ∈ {p : ℂ | p ≠ 0 ∧ ‖p‖ < ρ}, HasDerivAt (fun p => Pr (MM n m) (fun k => scx m x k + e2x m x k) p + er p)
      (De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p) p ∧
      (De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p) ^ 2 = phi m x p := by
    intro p hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := h p hp.1 (hp.2.trans_le (min_le_left _ _))
    rw [main_zer hn m x hz] at a5
    exact ⟨(Pr_hasDerivAt _ hs1 (Or.inl hp.1)).add a1, a5⟩
  have hop : IsOpen {p : ℂ | p ≠ 0 ∧ ‖p‖ < ρ} := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨c, hc⟩ := const_global hP hop (conn_inner hρ0)
    ⟨((ρ / 2 : ℝ) : ℂ), by
      refine ⟨by exact_mod_cast (by linarith : (ρ/2) ≠ 0), ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩ hsub hD
  refine ⟨fun p => Pr (MM n m) (fun k => scx m x k + e2x m x k) p + er p + c, er, er', c, ρ, C, hρ0, hC, fun p hp0 hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h p hp0 (hp.trans_le (min_le_left _ _))
  exact ⟨(hD p ⟨hp0, hp⟩).1.add_const c, (hD p ⟨hp0, hp⟩).2, hc p ⟨hp0, hp⟩, rfl, a2, a3, a1.continuousAt, a4⟩

end PLZ1
