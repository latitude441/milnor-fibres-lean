/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PhiDp

@[expose] public section

/-!
# A real functional along a segment to a mirror point tends to the end point (type D)

HAND PROOF. `Om(ξ)` is the connection form of type `D_n` with the multiplicity `m`.
(1) `OmD_lin`, `OmD_sum`: it is linear in the vector. `OmD_self`: `Om(ξ) z = m (n - 1) ξ`, because each of the `n - 1` terms of the sum is `m ξ_k`.
(2) `OmD_quad`: its quadratic form is `(m/4) ∑ (β(ξ)/β(z)) |β(y)|²` over the forms `β = z_k ± z_j`. If the real part of each `β(ξ)/β(z)` is at least `-C`, the real part of the form is at least `-2 m n C |y|²`.
(3) `drift_est`: let `y' = -Om(v) y - κ v` and `y(a) = 0`. Then `u = |y|²` satisfies `u' ≤ (4 m n C + 1) u + κ² |v|²` by (2). The Gronwall inequality gives `|y(b)|² ≤ κ² |v|² e^(4mnC+1) (b - a)` for `b - a ≤ 1`.
(4) `slope_bound`: the real part of `b/(a + s b)` is bounded below for small `s > 0`: for `a = 0` it is `1/s > 0`, and for `a ≠ 0` the quotient is continuous at `s = 0`.
(5) `drift`: let `z(s) = x + s v` and let `z(s) = ∑ φ_j(s) l_j(s)` with flat fields `l_j`, and `φ_j(s) → c_j` for `s → 0`. For a fixed `a` the vector `y(s) = ∑ φ_j(a) l_j(s) - z(s)` is 0 at `s = a`, and by (1) it satisfies the equation of (3) with `κ = m (n - 1) + 1`. So `|y(s)|² ≤ const (s - a)`. Let `a → 0`, then `s → 0`: `∑ c_j l_j(s)` tends to `x`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem OmD_lin (m : ℕ) (z ξ W W' : Fin n → ℂ) (a b : ℂ) (k : Fin n) : OmD m z ξ (fun i => a * W i + b * W' i) k = a * OmD m z ξ W k + b * OmD m z ξ W' k := by
  unfold OmD; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem OmD_sum (m : ℕ) (z ξ : Fin n → ℂ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (W : ι → Fin n → ℂ) (k : Fin n) :
    OmD m z ξ (fun i => ∑ j ∈ s, c j * W j i) k = ∑ j ∈ s, c j * OmD m z ξ (W j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [OmD]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have := OmD_lin m z ξ (W i) (fun k => ∑ j ∈ s, c j * W j k) (c i) 1 k
    simp only [one_mul] at this
    rw [this, ih]

theorem OmD_self (m : ℕ) {z : Fin n → ℂ} (h : ∀ j k, j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0) (ξ : Fin n → ℂ) (k : Fin n) : OmD m z ξ z k = m * (n - 1 : ℕ) * ξ k := by
  unfold OmD
  have h1 : ∀ j, (if j = k then (0 : ℂ) else (m / 2 : ℂ) * ((ξ k - ξ j) / (z k - z j) * (z k - z j) + (ξ k + ξ j) / (z k + z j) * (z k + z j))) = if j = k then 0 else m * ξ k := by
    intro j
    split_ifs with hj
    · rfl
    · obtain ⟨h2, h3⟩ := h j k hj
      rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h3]; ring
  simp only [h1]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, zero_add, Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- the quadratic form of the connection -/
theorem OmD_quad (m : ℕ) (z ξ y : Fin n → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j k, j ≠ k → -C ≤ ((ξ k - ξ j) / (z k - z j)).re ∧ -C ≤ ((ξ k + ξ j) / (z k + z j)).re) :
    -(2 * m * n * C) * ∑ k, ‖y k‖ ^ 2 ≤ (∑ k, OmD m z ξ y k * (starRingEnd ℂ) (y k)).re := by
  have h1 : ∑ k, OmD m z ξ y k * (starRingEnd ℂ) (y k) = ∑ k, ∑ j, if j = k then (0 : ℂ) else
      (m / 4 : ℂ) * ((ξ k - ξ j) / (z k - z j) * ((‖y k - y j‖ ^ 2 : ℝ) : ℂ) + (ξ k + ξ j) / (z k + z j) * ((‖y k + y j‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [OmD, Finset.sum_mul]
    refine sum_sym fun i j => ?_
    by_cases hij : j = i
    · subst hij; simp
    have hji : i ≠ j := fun h => hij h.symm
    simp only [hij, hji, if_false]
    have e1 : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := fun w => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : ‖y j - y i‖ = ‖y i - y j‖ := norm_sub_rev _ _
    have e3 : ‖y j + y i‖ = ‖y i + y j‖ := by rw [add_comm]
    have e4 : (ξ j - ξ i) / (z j - z i) = (ξ i - ξ j) / (z i - z j) := by rw [← neg_sub (ξ i), ← neg_sub (z i), neg_div_neg_eq]
    rw [e2, e3, e4, add_comm (ξ j), add_comm (z j), e1, e1, map_sub, map_add]
    ring
  rw [h1, Complex.re_sum]
  have h2 : ∀ k, (∑ j, if j = k then (0 : ℂ) else (m / 4 : ℂ) * ((ξ k - ξ j) / (z k - z j) * ((‖y k - y j‖ ^ 2 : ℝ) : ℂ) + (ξ k + ξ j) / (z k + z j) * ((‖y k + y j‖ ^ 2 : ℝ) : ℂ))).re
      ≥ ∑ j, -(m * C) * (‖y k‖ ^ 2 + ‖y j‖ ^ 2) := by
    intro k
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · rw [Complex.zero_re]
      have : 0 ≤ m * C * (‖y k‖ ^ 2 + ‖y j‖ ^ 2) := by positivity
      linarith
    · obtain ⟨h3, h4⟩ := h j k hj
      rw [show (m / 4 : ℂ) = ((m / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
      have h5 : ‖y k - y j‖ ^ 2 + ‖y k + y j‖ ^ 2 = 2 * (‖y k‖ ^ 2 + ‖y j‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; ring
      have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖y k - y j‖)
      have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y k + y j‖)
      have h8 : (m : ℝ) / 4 * (-C * (2 * (‖y k‖ ^ 2 + ‖y j‖ ^ 2))) ≤ m / 4 * (((ξ k - ξ j) / (z k - z j)).re * ‖y k - y j‖ ^ 2 + ((ξ k + ξ j) / (z k + z j)).re * ‖y k + y j‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← h5]; linarith
      have h9 : 0 ≤ (m : ℝ) * C * (‖y k‖ ^ 2 + ‖y j‖ ^ 2) := by positivity
      nlinarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ => h2 k)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The drift estimate**: `y' = - Om(v) y - κ v`, `y(a) = 0` gives `|y|² ≤ const (s - a)`. -/
theorem drift_est {m : ℕ} {z : ℝ → Fin n → ℂ} {v : Fin n → ℂ} {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b) (hb1 : b - a ≤ 1) (h : ∀ s ∈ Icc a b, ∀ j k, j ≠ k →
      -C ≤ ((v k - v j) / (z s k - z s j)).re ∧ -C ≤ ((v k + v j) / (z s k + z s j)).re)
    {y : ℝ → Fin n → ℂ} {κ : ℝ} (hy : ∀ s ∈ Icc a b, ∀ k, HasDerivAt (fun s => y s k) (-OmD m (z s) v (y s) k - κ * v k) s) (hya : ∀ k, y a k = 0) :
    ∑ k, ‖y b k‖ ^ 2 ≤ (κ ^ 2 * ∑ k, ‖v k‖ ^ 2) * Real.exp (4 * m * n * C + 1) * (b - a) := by
  set A := 4 * m * n * C + 1 with hA
  set B := κ ^ 2 * ∑ k, ‖v k‖ ^ 2 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 ≤ B := by positivity
  let u : ℝ → ℝ := fun s => ∑ k, ‖y s k‖ ^ 2
  have hu : ∀ s ∈ Icc a b, HasDerivAt u (∑ k, 2 * ((-OmD m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re) s := by
    intro s hs
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 := (hy s hs k).norm_sq
    refine h1.congr_deriv ?_
    rw [Complex.inner]
  have hbd : ∀ s ∈ Icc a b, ∑ k, 2 * ((-OmD m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re ≤ A * u s + B := by
    intro s hs
    have h1 := OmD_quad m (z s) v (y s) hC (h s hs)
    have h2 : ∑ k, 2 * ((-OmD m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re =
        -2 * (∑ k, OmD m (z s) v (y s) k * (starRingEnd ℂ) (y s k)).re + ∑ k, -2 * κ * (v k * (starRingEnd ℂ) (y s k)).re := by
      rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_mul, neg_mul, Complex.sub_re, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul]; ring
    have h3 : ∑ k, -2 * κ * (v k * (starRingEnd ℂ) (y s k)).re ≤ ∑ k, (κ ^ 2 * ‖v k‖ ^ 2 + ‖y s k‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h4 : |(v k * (starRingEnd ℂ) (y s k)).re| ≤ ‖v k‖ * ‖y s k‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
      have h5 : -2 * κ * (v k * (starRingEnd ℂ) (y s k)).re ≤ 2 * |κ| * (‖v k‖ * ‖y s k‖) := by
        calc _ ≤ |-2 * κ * (v k * (starRingEnd ℂ) (y s k)).re| := le_abs_self _
          _ = 2 * |κ| * |(v k * (starRingEnd ℂ) (y s k)).re| := by rw [abs_mul, abs_mul]; norm_num
          _ ≤ _ := by gcongr
      have h6 := sq_nonneg (|κ| * ‖v k‖ - ‖y s k‖)
      have h7 : |κ| ^ 2 = κ ^ 2 := sq_abs κ
      nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun k => ‖v k‖ ^ 2)] at h3
    rw [h2]
    simp only [u, hA, hB]
    nlinarith
  have hE : ∀ s ∈ Icc a b, HasDerivAt (fun s => Real.exp (-(A * (s - a))) * u s - B * (s - a)) (-A * Real.exp (-(A * (s - a))) * u s + Real.exp (-(A * (s - a))) * (∑ k, 2 * ((-OmD m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re) - B) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => -(A * (s - a))) (-A) s := by simpa using (((hasDerivAt_id s).sub_const a).const_mul A).fun_neg
    have h2 := (h1.exp.mul (hu s hs)).sub (((hasDerivAt_id s).sub_const a).const_mul B)
    refine h2.congr_deriv ?_
    ring
  have hmono : AntitoneOn (fun s => Real.exp (-(A * (s - a))) * u s - B * (s - a)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun s hs => (hE s hs).continuousAt.continuousWithinAt) (fun s hs => (hE s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hE s hs').deriv]
    have h1 := hbd s hs'
    have h2 : 0 < Real.exp (-(A * (s - a))) := Real.exp_pos _
    have h3 : Real.exp (-(A * (s - a))) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hA0.le (sub_nonneg.2 hs'.1); linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 h2.le
    nlinarith
  have h1 := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hua : u a = 0 := by simp [u, hya]
  simp only [hua, sub_self, mul_zero] at h1
  have h2 : Real.exp (-(A * (b - a))) * u b ≤ B * (b - a) := by linarith
  have h3 : u b ≤ B * (b - a) * Real.exp (A * (b - a)) := by
    have h4 : u b = Real.exp (-(A * (b - a))) * u b * Real.exp (A * (b - a)) := by
      rw [mul_right_comm, ← Real.exp_add]; simp
    rw [h4]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h4 : Real.exp (A * (b - a)) ≤ Real.exp A := Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ _ := h3
    _ ≤ B * (b - a) * Real.exp A := mul_le_mul_of_nonneg_left h4 (mul_nonneg hB0 (sub_nonneg.2 hab))
    _ = _ := by ring

theorem slope_bound {a b : ℂ} (h : ∀ᶠ s : ℝ in 𝓝[>] 0, a + s * b ≠ 0) : ∃ C ≥ 0, ∀ᶠ s : ℝ in 𝓝[>] 0, -C ≤ (b / (a + s * b)).re := by
  by_cases ha : a = 0
  · refine ⟨0, le_refl _, ?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with s h1 h2
    have h3 : (0 : ℝ) < s := h2
    have hb : b ≠ 0 := by rintro rfl; simp [ha] at h1
    have h4 : b / (a + s * b) = ((s⁻¹ : ℝ) : ℂ) := by
      rw [ha, zero_add]; push_cast
      have : (s : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
      field_simp
    rw [h4, Complex.ofReal_re, neg_zero]; positivity
  · have h1 : Tendsto (fun s : ℝ => (b / (a + s * b)).re) (𝓝[>] 0) (𝓝 (b / a).re) := by
      have h2 : ContinuousAt (fun s : ℝ => (b / (a + s * b)).re) 0 := by
        refine Complex.continuous_re.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using ha))
      have h3 := h2.tendsto
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine ⟨|(b / a).re| + 1, by positivity, ?_⟩
    filter_upwards [h1.eventually (lt_mem_nhds (sub_one_lt _))] with s h2
    have := neg_abs_le (b / a).re
    linarith

/-- **The real functional tends to the point.** -/
theorem drift {m : ℕ} {x v : Fin n → ℂ} {δ : ℝ} (hδ : 0 < δ) {z : ℝ → Fin n → ℂ} (hz : ∀ s k, z s k = x k + s * v k)
    (hreg : ∀ s ∈ Ioc 0 δ, ∀ j k, j ≠ k → z s k - z s j ≠ 0 ∧ z s k + z s j ≠ 0) {ι : Type*} [Fintype ι] {l : ι → ℝ → Fin n → ℂ}
    (hl : ∀ j, ∀ s ∈ Ioc 0 δ, ∀ k, HasDerivAt (fun s => l j s k) (-OmD m (z s) v (l j s) k) s) {φ : ι → ℝ → ℂ}
    (hφ : ∀ s ∈ Ioc 0 δ, ∀ k, z s k = ∑ j, φ j s * l j s k) {c : ι → ℂ} (hc : ∀ j, Tendsto (φ j) (𝓝[>] 0) (𝓝 (c j))) :
    Tendsto (fun s k => ∑ j, c j * l j s k) (𝓝[>] 0) (𝓝 x) := by
  classical
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 δ := Ioc_mem_nhdsGT hδ
  obtain ⟨C, hC, hCb⟩ : ∃ C ≥ 0, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → -C ≤ ((v k - v j) / (z s k - z s j)).re ∧ -C ≤ ((v k + v j) / (z s k + z s j)).re := by
    have h1 : ∀ q : Fin n × Fin n, ∃ C ≥ 0, ∀ᶠ s : ℝ in 𝓝[>] 0, q.1 ≠ q.2 → -C ≤ ((v q.2 - v q.1) / (z s q.2 - z s q.1)).re ∧ -C ≤ ((v q.2 + v q.1) / (z s q.2 + z s q.1)).re := by
      rintro ⟨j, k⟩
      by_cases hjk : j = k
      · exact ⟨0, le_refl _, Eventually.of_forall fun s h => (h hjk).elim⟩
      obtain ⟨C1, h1, h2⟩ := slope_bound (a := x k - x j) (b := v k - v j) (by
        filter_upwards [hpos] with s hs h0
        apply (hreg s hs j k hjk).1; rw [hz, hz]; linear_combination h0)
      obtain ⟨C2, h3, h4⟩ := slope_bound (a := x k + x j) (b := v k + v j) (by
        filter_upwards [hpos] with s hs h0
        apply (hreg s hs j k hjk).2; rw [hz, hz]; linear_combination h0)
      refine ⟨max C1 C2, le_trans h1 (le_max_left _ _), ?_⟩
      filter_upwards [h2, h4] with s h5 h6 _
      have e1 : z s k - z s j = x k - x j + s * (v k - v j) := by rw [hz, hz]; ring
      have e2 : z s k + z s j = x k + x j + s * (v k + v j) := by rw [hz, hz]; ring
      show -(max C1 C2) ≤ ((v k - v j) / (z s k - z s j)).re ∧ -(max C1 C2) ≤ ((v k + v j) / (z s k + z s j)).re
      rw [e1, e2]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans h5, (neg_le_neg (le_max_right _ _)).trans h6⟩
    choose C h2 h3 using h1
    refine ⟨∑ q, C q, Finset.sum_nonneg fun q _ => h2 q, ?_⟩
    filter_upwards [eventually_all.2 h3] with s h4 j k hjk
    have h5 : C (j, k) ≤ ∑ q, C q := Finset.single_le_sum (fun q _ => h2 q) (Finset.mem_univ (j, k))
    obtain ⟨h6, h7⟩ := h4 (j, k) hjk
    exact ⟨(neg_le_neg h5).trans h6, (neg_le_neg h5).trans h7⟩
  obtain ⟨δ', hδ', hall⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 (hCb.and (hpos.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))))
  have hδ0 : (0 : ℝ) < δ' := hδ'
  set κ : ℝ := m * (n - 1 : ℕ) + 1 with hκ
  set D := (κ ^ 2 * ∑ k, ‖v k‖ ^ 2) * Real.exp (4 * m * n * C + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ s ∈ Ioc 0 δ', ∀ a ∈ Ioc 0 s, ∑ k, ‖∑ j, φ j a * l j s k - z s k‖ ^ 2 ≤ D * s := by
    intro s hs a ha
    have hI : ∀ t ∈ Icc a s, t ∈ Ioc 0 δ' := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans hs.2⟩
    have h1 := drift_est (m := m) (z := z) (v := v) (y := fun t k => ∑ j, φ j a * l j t k - z t k) (κ := κ) hC ha.2
      (by have := (hall hs).2.2.2; linarith [ha.1]) (fun t ht => (hall (hI t ht)).1) (fun t ht k => ?_) (fun k => by
        have h2 := hφ a (hall (hI a (left_mem_Icc.2 ha.2))).2.1 k
        show ∑ j, φ j a * l j a k - z a k = 0
        rw [← h2, sub_self])
    · refine h1.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [ha.1]) hD0
    · have ht' := (hall (hI t ht)).2.1
      have h2 : HasDerivAt (fun t => ∑ j, φ j a * l j t k) (∑ j, φ j a * -OmD m (z t) v (l j t) k) t := HasDerivAt.fun_sum fun j _ => (hl j t ht' k).const_mul _
      have h3 : HasDerivAt (fun t => z t k) (v k) t := by
        have h4 : HasDerivAt (fun t : ℝ => x k + (t : ℂ) * v k) (v k) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (v k)).const_add (x k)
        have h5 : (fun t => z t k) = fun t : ℝ => x k + (t : ℂ) * v k := funext fun t => hz t k
        rw [h5]; exact h4
      refine (h2.sub h3).congr_deriv ?_
      have h4 : OmD m (z t) v (fun k => ∑ j, φ j a * l j t k - z t k) k = ∑ j, φ j a * OmD m (z t) v (l j t) k - m * (n - 1 : ℕ) * v k := by
        have h5 := OmD_lin m (z t) v (fun k => ∑ j, φ j a * l j t k) (z t) 1 (-1) k
        rw [OmD_sum, OmD_self m (hreg t ht')] at h5
        simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h5
        exact h5
      rw [h4]
      simp only [mul_neg, Finset.sum_neg_distrib, hκ]
      push_cast; ring
  have key2 : ∀ s ∈ Ioc 0 δ', ∑ k, ‖∑ j, c j * l j s k - z s k‖ ^ 2 ≤ D * s := by
    intro s hs
    have h1 : Tendsto (fun a => ∑ k, ‖∑ j, φ j a * l j s k - z s k‖ ^ 2) (𝓝[>] 0) (𝓝 (∑ k, ‖∑ j, c j * l j s k - z s k‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ => (((tendsto_finsetSum _ fun j _ => (hc j).mul_const _).sub_const _).norm).pow 2
    exact le_of_tendsto h1 (by filter_upwards [Ioc_mem_nhdsGT hs.1] with a ha using key s hs a ha)
  rw [tendsto_pi_nhds]
  intro k
  have h1 : Tendsto (fun s : ℝ => ∑ j, c j * l j s k - z s k) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun s : ℝ => Real.sqrt (D * s)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => Real.sqrt (D * s) := by fun_prop
      have h3 := this.tendsto 0
      simp only [mul_zero, Real.sqrt_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [Ioc_mem_nhdsGT hδ0] with s hs
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (key2 s hs))
    exact Finset.single_le_sum (f := fun k => ‖∑ j, c j * l j s k - z s k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : Tendsto (fun s => z s k) (𝓝[>] 0) (𝓝 (x k)) := by
    have h3 : (fun s => z s k) = fun s : ℝ => x k + (s : ℂ) * v k := funext fun t => hz t k
    rw [h3]
    have : Continuous fun s : ℝ => x k + (s : ℂ) * v k := by fun_prop
    have h4 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  simpa using h3

end DNPOS
