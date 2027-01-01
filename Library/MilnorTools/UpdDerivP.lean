/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BoxCompact

@[expose] public section

/-!
# A bound for the real solutions on the box of the chamber

HAND PROOF. Let `y` be the coordinates of the chamber, with `0 < y_i ≤ 1`, and let `φ` be the gradient of a solution. (1) Let `N(y) = Σ_b φ(b)²` over the positive roots `b`. By the equations its derivative in the direction `η` is a sum of the terms `m (b(η)/b(y)) φ(b)²` with a constant, so `N` is monotone (`N_deriv`, `N_mono`).
(2) `offdiag`: if `p_j` is 0 on the wall `j`, integrate the second derivative from the wall. This gives `|∂_k p_j| ≤ c (y_j/y_k) √N` for `k ≠ j`. (3) `step`: scale a set `I` of coordinates by `t`. The function `N` times a power of the scale and an exponential factor is monotone, so `N` for `p_j` gets a factor of at most `c t^(mλ)`, with `λ` the eigenvalue of the roots of `I` on the component of `j`.
(4) `ratio`: induction on the number of the coordinates that are not 1. Take one level set `J` of these eigenvalues and its largest coordinate `t`, and scale `J` by `1/t`, so one more coordinate is 1. By (3) and a trace formula the two sides change by comparable factors. The result is `Π_j N_j ≤ K (Π_b b(y))^m`.
(5) `real_bound`: by hypothesis the square of the determinant of the gradients is at least `c₀ (Π_b b(y))^m`. Divide row `j` by `y_j √N_j` and multiply column `k` by `y_k`. By (2) the entries of the new matrix are bounded, and by (4) its determinant is bounded from below. So Cramer's rule gives `|u_k| ≤ C A y_k` for the solution `u` of the linear system.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace FLOWMR

open CLFLOWR hiding N_deriv N_mono dd_bound upd_deriv upd_deriv_p wall_grad offdiag step ratio real_bound

section Real

variable {B E : Type} [Fintype B] [DecidableEq B] [AddCommGroup E] [Module ℝ E]

variable {g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {R : Finset E} {a o : B → E} {h : ℝ} {m : ℕ}

/-- `p` with the gradient `φ` solves the system of level `m` at the points with positive coordinates, along each line. -/
structure IsSm (m : ℕ) (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : Finset E) (o : B → E) (p : (B → ℝ) → ℝ) (φ : (B → ℝ) → E →ₗ[ℝ] ℝ) : Prop where
  dφ : ∀ (y η : B → ℝ) (t : ℝ), (∀ i, 0 < (y + t • η) i) → ∀ v, HasDerivAt (fun t : ℝ => φ (y + t • η) v)
    ((m : ℝ) / 2 * ∑ b ∈ R, lv g o b η / lv g o b (y + t • η) * g b v * φ (y + t • η) b) t
  dp : ∀ (y η : B → ℝ) (t : ℝ), (∀ i, 0 < (y + t • η) i) → HasDerivAt (fun t : ℝ => p (y + t • η)) (∑ i, η i * φ (y + t • η) (o i)) t

variable {p : (B → ℝ) → ℝ} {φ : (B → ℝ) → E →ₗ[ℝ] ℝ}

theorem N_deriv (D : RD g R a o h) (S : IsSm m g R o p φ) {y η : B → ℝ} {t : ℝ} (ht : ∀ i, 0 < (y + t • η) i) :
    HasDerivAt (fun t : ℝ => N R φ (y + t • η)) ((m : ℝ) * h * ∑ b ∈ R, al g o b η / al g o b (y + t • η) * φ (y + t • η) b ^ 2) t := by
  have h1 := HasDerivAt.fun_sum (u := R) fun b _ => (S.dφ y η t ht b).pow 2
  refine h1.congr_deriv ?_
  set Y := y + t • η
  have h2 : ∀ u, ∑ b ∈ R, g u b * φ Y b = h * φ Y u := fun u => by
    have := congrArg (φ Y) (D.cas u); simpa [map_sum, map_smul] using this
  calc ∑ b ∈ R, ((2 : ℕ) : ℝ) * φ Y b ^ (2 - 1) * ((m : ℝ) / 2 * ∑ u ∈ R, lv g o u η / lv g o u Y * g u b * φ Y u)
      = ∑ b ∈ R, ∑ u ∈ R, (m : ℝ) * (lv g o u η / lv g o u Y * φ Y u) * (g u b * φ Y b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        push_cast; ring
    _ = ∑ u ∈ R, (m : ℝ) * (lv g o u η / lv g o u Y * φ Y u) * (h * φ Y u) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, h2]
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu => by rw [D.rat hu]; ring

theorem N_mono (D : RD g R a o h) (hh : 0 ≤ h) (S : IsSm m g R o p φ) {y y' : B → ℝ} (hy : ∀ i, 0 < y i) (hyy : ∀ i, y i ≤ y' i) : N R φ y ≤ N R φ y' := by
  have hpos : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < (y + t • (y' - y)) i := fun t ht i => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    nlinarith [hy i, mul_nonneg ht (sub_nonneg.2 (hyy i))]
  have h1 : MonotoneOn (fun t : ℝ => N R φ (y + t • (y' - y))) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (N_deriv D S (hpos t ht.1)).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (N_deriv D S (hpos t ht.1.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(N_deriv D S (hpos t ht.1.le)).deriv]
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hh) (Finset.sum_nonneg fun b hb => mul_nonneg (div_nonneg (al_nonneg b fun i => ?_) (D.al_pos hb (hpos t ht.1.le)).le) (sq_nonneg _))
      simpa using hyy i
  have h2 := h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simpa using h2

/-- the bound of the second derivatives: along `om_j` the function `d_k p` has the derivative `1/2 ∑ |b_j| b_k d_b p / |b(y)|` -/
theorem dd_bound (D : RD g R a o h) (S : IsSm m g R o p φ) {Y : B → ℝ} (hY : ∀ i, 0 < Y i) (j k : B) {d : ℝ} (hd : 0 < d) (hD : ∀ b ∈ R, g b (o j) ≠ 0 → g b (o k) ≠ 0 → d ≤ al g o b Y) :
    |(m : ℝ) / 2 * ∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b Y * g b (o k) * φ Y b| ≤ (m : ℝ) * K0 g R o / d * √(N R φ Y) := by
  have h1 : ∀ b ∈ R, |lv g o b (Pi.single j 1) / lv g o b Y * g b (o k) * φ Y b| ≤ cb g o b ^ 2 / d * √(N R φ Y) := fun b hb => by
    rw [D.rat hb, al_single, abs_mul, abs_mul, abs_div, abs_abs, abs_of_pos (D.al_pos hb hY)]
    refine mul_le_mul ?_ (le_N φ Y hb) (abs_nonneg _) (div_nonneg (sq_nonneg _) hd.le)
    by_cases hj : g b (o j) = 0
    · rw [hj]; simp; positivity
    by_cases hk : g b (o k) = 0
    · rw [hk]; simp; positivity
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (sq_nonneg _) ?_ hd (hD b hb hj hk)
    rw [sq]; exact mul_le_mul (le_cb b j) (le_cb b k) (abs_nonneg _) (cb_nonneg b)
  rw [abs_mul]
  have h2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  rw [← Finset.sum_mul, ← Finset.sum_div] at h2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : |((m : ℝ) / 2)| = m / 2 := abs_of_nonneg (by positivity)
  rw [h3]
  have h4 : 0 ≤ K0 g R o / d * √(N R φ Y) := by have := K0_nonneg (g := g) (R := R) (o := o); positivity
  have h5 : K0 g R o = ∑ b ∈ R, cb g o b ^ 2 := rfl
  rw [← h5] at h2
  have h6 := mul_le_mul_of_nonneg_left h2 hm0
  have h7 : (m : ℝ) * K0 g R o / d * √(N R φ Y) = m * (K0 g R o / d * √(N R φ Y)) := by ring
  have h8 := mul_nonneg hm0 (abs_nonneg (∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b Y * g b (o k) * φ Y b))
  rw [h7]
  linarith

theorem upd_deriv (S : IsSm m g R o p φ) {y : B → ℝ} (hy : ∀ i, 0 < y i) (j : B) {r : ℝ} (hr : 0 < r) (v : E) :
    HasDerivAt (fun r : ℝ => φ (Function.update y j r) v) ((m : ℝ) / 2 * ∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b (Function.update y j r) * g b v * φ (Function.update y j r) b) r := by
  have h1 := S.dφ y (Pi.single j 1) (r - y j) (by rw [← upd]; exact upd_pos hy j hr) v
  have h2 := h1.comp_sub_const r (y j)
  simp only [← upd] at h2
  exact h2

theorem upd_deriv_p (S : IsSm m g R o p φ) {y : B → ℝ} (hy : ∀ i, 0 < y i) (j : B) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => p (Function.update y j r)) (φ (Function.update y j r) (o j)) r := by
  have h1 := S.dp y (Pi.single j 1) (r - y j) (by rw [← upd]; exact upd_pos hy j hr)
  have h2 := h1.comp_sub_const r (y j)
  simp only [← upd] at h2
  simpa [Pi.single_apply] using h2

/-- on the wall `H_j` of `p` the derivative of `p` along the wall is zero -/
theorem wall_grad (D : RD g R a o h) (hh : 0 ≤ h) (S : IsSm m g R o p φ) {j k : B} (hjk : k ≠ j) (hw : Wall p j) {y : B → ℝ} (hy : ∀ i, 0 < y i) {m0 : ℝ} (hm0 : 0 < m0)
    (hmb : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|) : Tendsto (fun r : ℝ => φ (Function.update y j r) (o k)) (𝓝[>] 0) (𝓝 0) := by
  set y1 := Function.update y k (y k + 1) with hy1
  have hy1p : ∀ i, 0 < y1 i := upd_pos hy k (by linarith [hy k])
  set C := (m : ℝ) * K0 g R o / (m0 * y k) * √(N R φ (Function.update y1 j 1)) with hC
  have hC0 : 0 ≤ C := by have := K0_nonneg (g := g) (R := R) (o := o); have := hy k; positivity
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      |p (Function.update (Function.update y k (y k + s)) j r) - p (Function.update y j r) - s * φ (Function.update y j r) (o k)| ≤ C * s * s := by
    intro r hr hr1 s hs hs1
    set Y := Function.update y j r with hYd
    have hY : ∀ i, 0 < Y i := upd_pos hy j hr
    have hYk : Y k = y k := by simp [hYd, hjk]
    have hcomm : ∀ q, Function.update (Function.update y k q) j r = Function.update Y k q := fun q => Function.update_comm hjk _ _ _
    have hd1 : ∀ q ∈ Set.Icc (y k) (y k + s), HasDerivWithinAt (fun q => φ (Function.update Y k q) (o k)) _ (Set.Icc (y k) (y k + s)) q := fun q hq =>
      (upd_deriv S hY k ((hy k).trans_le hq.1) (o k)).hasDerivWithinAt
    have hb1 : ∀ q ∈ Set.Icc (y k) (y k + s), ‖(m : ℝ) / 2 * ∑ b ∈ R, lv g o b (Pi.single k 1) / lv g o b (Function.update Y k q) * g b (o k) * φ (Function.update Y k q) b‖ ≤ C := fun q hq => by
      have hq0 : 0 < q := (hy k).trans_le hq.1
      have hp := upd_pos hY k hq0
      refine (dd_bound D S hp k k (mul_pos hm0 (hy k)) fun b hb hb1 _ => ?_).trans ?_
      · refine le_trans ?_ (le_al b (fun i => (hp i).le) k)
        rw [Function.update_self]
        exact mul_le_mul (hmb b hb k hb1) hq.1 (hy k).le (abs_nonneg _)
      · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (N_mono D hh S hp fun i => ?_)) (div_nonneg (mul_nonneg (Nat.cast_nonneg m) K0_nonneg) (mul_pos hm0 (hy k)).le)
        by_cases hij : i = j
        · subst hij; simp [hjk.symm, hYd, hr1]
        · by_cases hik : i = k
          · subst hik; simp [hij, hy1]; linarith [hq.2]
          · simp [hij, hik, hYd, hy1]
    have hφ : ∀ q ∈ Set.Icc (y k) (y k + s), |φ (Function.update Y k q) (o k) - φ Y (o k)| ≤ C * s := fun q hq => by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hb1 (convex_Icc _ _) ⟨le_rfl, by linarith⟩ hq
      have h2 : Function.update Y k (y k) = Y := by rw [← hYk]; exact Function.update_eq_self k Y
      rw [h2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hq.1])]; linarith [hq.2]
    have hd2 : ∀ q ∈ Set.Icc (y k) (y k + s), HasDerivWithinAt (fun q => p (Function.update Y k q) - q * φ Y (o k)) (φ (Function.update Y k q) (o k) - φ Y (o k)) (Set.Icc (y k) (y k + s)) q := fun q hq => by
      have h1 := (upd_deriv_p S hY k ((hy k).trans_le hq.1)).sub ((hasDerivAt_id q).mul_const (φ Y (o k)))
      simp only [one_mul] at h1
      exact h1.hasDerivWithinAt
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hφ (convex_Icc _ _) ⟨le_rfl, by linarith⟩ (⟨by linarith, le_rfl⟩ : y k + s ∈ Set.Icc (y k) (y k + s))
    have h2 : Function.update Y k (y k) = Y := by rw [← hYk]; exact Function.update_eq_self k Y
    rw [h2, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hs] at h3
    rw [hcomm]
    refine le_trans (le_of_eq ?_) h3
    congr 1; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, hs1, hsC⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ C * s ≤ ε / 2 := by
    refine ⟨min 1 (ε / (2 * (C + 1))), by positivity, min_le_left _ _, ?_⟩
    calc C * min 1 (ε / (2 * (C + 1))) ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp
  have hys : ∀ i, 0 < Function.update y k (y k + s) i := upd_pos hy k (by linarith [hy k])
  have e1 := Metric.tendsto_nhds.1 (hw _ hys) (s * ε / 8) (by positivity)
  have e2 := Metric.tendsto_nhds.1 (hw _ hy) (s * ε / 8) (by positivity)
  have e3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 := by
    have : ∀ᶠ r : ℝ in 𝓝 0, r ≤ 1 := Iic_mem_nhds one_pos
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with r h1 h2 h3 h4
  have h5 := key r h4 h3 s hs hs1
  rw [Real.dist_eq, sub_zero] at h1 h2 ⊢
  have h6 : s * |φ (Function.update y j r) (o k)| ≤ C * s * s + s * ε / 8 + s * ε / 8 := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
    have := abs_sub_abs_le_abs_sub (s * φ (Function.update y j r) (o k)) (p (Function.update (Function.update y k (y k + s)) j r) - p (Function.update y j r))
    have h7 := abs_sub (p (Function.update (Function.update y k (y k + s)) j r)) (p (Function.update y j r))
    rw [abs_sub_comm (s * φ (Function.update y j r) (o k))] at this
    linarith
  have h8 : s * |φ (Function.update y j r) (o k)| < s * ε := by nlinarith
  exact lt_of_mul_lt_mul_left h8 hs.le

/-- **off the diagonal**: `|d_k p_j| ≤ K0 y_j / d |grad p_j|` -/
theorem offdiag (D : RD g R a o h) (hh : 0 ≤ h) (S : IsSm m g R o p φ) {j k : B} (hjk : k ≠ j) (hw : Wall p j) {y : B → ℝ} (hy : ∀ i, 0 < y i) {m0 : ℝ} (hm0 : 0 < m0)
    (hmb : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|) {d : ℝ} (hd : 0 < d)
    (hD : ∀ b ∈ R, g b (o j) ≠ 0 → g b (o k) ≠ 0 → ∀ r : ℝ, 0 < r → d ≤ al g o b (Function.update y j r)) : |φ y (o k)| ≤ (m : ℝ) * K0 g R o / d * √(N R φ y) * y j := by
  set C := (m : ℝ) * K0 g R o / d * √(N R φ y) with hC
  have hC0 : 0 ≤ C := by have := K0_nonneg (g := g) (R := R) (o := o); positivity
  have hd1 : ∀ q ∈ Set.Ioc 0 (y j), HasDerivWithinAt (fun q => φ (Function.update y j q) (o k)) _ (Set.Ioc 0 (y j)) q := fun q hq => (upd_deriv S hy j hq.1 (o k)).hasDerivWithinAt
  have hb1 : ∀ q ∈ Set.Ioc 0 (y j), ‖(m : ℝ) / 2 * ∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b (Function.update y j q) * g b (o k) * φ (Function.update y j q) b‖ ≤ C := fun q hq => by
    refine (dd_bound D S (upd_pos hy j hq.1) j k hd fun b hb h1 h2 => hD b hb h1 h2 q hq.1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (N_mono D hh S (upd_pos hy j hq.1) fun i => ?_)) (div_nonneg (mul_nonneg (Nat.cast_nonneg m) K0_nonneg) hd.le)
    by_cases hij : i = j
    · subst hij; simpa using hq.2
    · simp [hij]
  have h1 : ∀ r ∈ Set.Ioc 0 (y j), |φ y (o k)| ≤ C * y j + |φ (Function.update y j r) (o k)| := fun r hr => by
    have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hb1 (convex_Ioc _ _) hr (⟨hy j, le_rfl⟩ : y j ∈ Set.Ioc 0 (y j))
    rw [Function.update_eq_self, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2] : 0 ≤ y j - r)] at h2
    have h3 := abs_sub_abs_le_abs_sub (φ y (o k)) (φ (Function.update y j r) (o k))
    nlinarith [hr.1]
  have h2 : Tendsto (fun r : ℝ => C * y j + |φ (Function.update y j r) (o k)|) (𝓝[>] 0) (𝓝 (C * y j + |(0 : ℝ)|)) := tendsto_const_nhds.add (wall_grad D hh S hjk hw hy hm0 hmb).abs
  rw [abs_zero, add_zero] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioc_mem_nhdsGT (hy j)] with r hr using h1 r hr

/-- the constant of one step at the level `m` -/
noncomputable def Kstm (m : ℕ) (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : Finset E) (a o : B → E) (h m0 : ℝ) : ℝ := h * Kg g a * ((m : ℝ) * K0 g R o / m0) ^ 2

theorem Kstm_nonneg (hh : 0 ≤ h) (m0 : ℝ) : 0 ≤ Kstm m g R a o h m0 := mul_nonneg (mul_nonneg hh Kg_nonneg) (sq_nonneg _)

/-- **ONE STEP**: along the scaling of the coordinates in `I` the gradient of `p_j`, `j ∈ I`, decays at least as `t^(lam/2)` -/
theorem step (D : RD g R a o h) (hh : 0 ≤ h) (S : IsSm m g R o p φ) {j : B} (hw : Wall p j) {m0 : ℝ} (hm0 : 0 < m0) (hmb : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|)
    {I : Finset B} (hj : j ∈ I) {lam : ℝ} (hlam : 0 ≤ lam) (hI : ∀ i ∈ I, ∑ b ∈ RI R g o I, g (a i) b • b = lam • a i) {y : B → ℝ} (hy : ∀ i, 0 < y i) (hy1 : ∀ i, y i ≤ 1)
    (hc : ∀ b ∈ R, (∃ i ∈ I, g b (o i) ≠ 0) → (∃ k, k ∉ I ∧ g b (o k) ≠ 0) → ∃ l, l ∉ I ∧ g b (o l) ≠ 0 ∧ y l = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    N R φ (sc I t y) ≤ Real.exp (m * lam * Kstm m g R a o h m0) * Real.exp (m * lam * Real.log t) * N R φ y := by
  have hmn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c := m * lam * Kstm m g R a o h m0 with hcd
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hmn hlam) (Kstm_nonneg hh m0)
  let G : ℝ → ℝ := fun s => N R φ (sc I s y) * Real.exp (-(m * lam) * Real.log s + c * s ^ 2)
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => N R φ (sc I s y)) ((m : ℝ) * h * ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2) s := fun s hs => by
    have h1 := N_deriv D S (y := sc I 0 y) (η := sc Iᶜ 0 y) (t := s) (by rw [← sc_line]; exact sc_pos hs hy)
    simp only [← sc_line] at h1
    exact h1
  have hlow : ∀ s, 0 < s → s ≤ 1 → (m * lam / s - c * s) * N R φ (sc I s y) ≤ (m : ℝ) * h * ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2 := fun s hs hs1 => by
    set Y := sc I s y with hY
    have hYp : ∀ i, 0 < Y i := sc_pos hs hy
    have hn := N_nonneg (R := R) φ Y
    have e1 : ∀ k, k ∉ I → |φ Y (o k)| ≤ (m : ℝ) * K0 g R o / m0 * √(N R φ Y) * s := fun k hk => by
      have hkj : k ≠ j := fun h => hk (h ▸ hj)
      have h1 := offdiag D hh S hkj hw hYp hm0 hmb hm0 fun b hb hbj hbk r hr => by
        obtain ⟨l, hl, hbl, hyl⟩ := hc b hb ⟨j, hj, hbj⟩ ⟨k, hk, hbk⟩
        have hlj : l ≠ j := fun h => hl (h ▸ hj)
        have h2 := le_al (g := g) (o := o) b (y := Function.update Y j r) (fun i => (upd_pos hYp j hr i).le) l
        have h3 : Function.update Y j r l = 1 := by simp [hlj, hY, sc, hl, hyl]
        rw [h3, mul_one] at h2
        exact (hmb b hb l hbl).trans h2
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (mul_nonneg hmn K0_nonneg) hm0.le) (Real.sqrt_nonneg _)))
      simp only [hY, sc, hj, if_true]
      exact mul_le_of_le_one_right hs.le (hy1 j)
    have e2 := quad D hh hlam hI (φ Y) e1
    have e3 : ((m : ℝ) * K0 g R o / m0 * √(N R φ Y) * s) ^ 2 = ((m : ℝ) * K0 g R o / m0) ^ 2 * N R φ Y * s ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn]
    have e4 : ∑ b ∈ RI R g o I, (1 / s) * φ Y b ^ 2 ≤ ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b Y * φ Y b ^ 2 := by
      have hsub : RI R g o I ⊆ R := fun b hb => (mem_RI.1 hb).1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => mul_nonneg (div_nonneg (al_nonneg b fun i => ?_) (D.al_pos hb hYp).le) (sq_nonneg _))
      · obtain ⟨hbR, hb0⟩ := mem_RI.1 hb
        have h1 : al g o b (sc Iᶜ 0 y) = al g o b y := by
          simp only [al]; refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ I
          · simp [sc, hi]
          · rw [hb0 i hi]; simp
        rw [h1, hY, al_const b I hb0]
        have := (D.al_pos hbR hy).ne'
        field_simp
      · unfold sc; split_ifs
        · simp
        · exact (hy i).le
    rw [← Finset.mul_sum] at e4
    have e5 := mul_le_mul_of_nonneg_left e4 (mul_nonneg hmn hh)
    refine le_trans ?_ e5
    have e6 : N R φ Y = ∑ b ∈ R, φ Y b ^ 2 := rfl
    rw [← e6, e3] at e2
    have e7 : (m * lam / s - c * s) * N R φ Y = m / s * (lam * N R φ Y - lam * h * Kg g a * (((m : ℝ) * K0 g R o / m0) ^ 2 * N R φ Y * s ^ 2)) := by
      rw [hcd, Kstm]; field_simp
    rw [e7]
    calc _ ≤ m / s * (h * ∑ b ∈ RI R g o I, φ Y b ^ 2) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  have hG : ∀ s, 0 < s → HasDerivAt G ((m * h * ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2) * Real.exp (-(m * lam) * Real.log s + c * s ^ 2) +
      N R φ (sc I s y) * (Real.exp (-(m * lam) * Real.log s + c * s ^ 2) * (-(m * lam) * s⁻¹ + c * (2 * s)))) s := fun s hs => by
    refine (hd s hs).mul (HasDerivAt.exp ?_)
    refine ((Real.hasDerivAt_log hs.ne').const_mul _).add ?_
    have := (hasDerivAt_pow 2 s).const_mul c
    simpa using this
  have hmono : MonotoneOn G (Set.Icc t 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t 1) (fun s hs => (hG s (ht.trans_le hs.1)).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hG s (ht.trans hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs0 := ht.trans hs.1
      rw [(hG s hs0).deriv]
      have h1 := hlow s hs0 hs.2.le
      have h2 := N_nonneg (R := R) φ (sc I s y)
      have h3 : 0 ≤ m * h * (∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2) + N R φ (sc I s y) * (-(m * lam) * s⁻¹ + c * (2 * s)) := by
        have h4 : (m * lam / s - c * s) * N R φ (sc I s y) + N R φ (sc I s y) * (-(m * lam) * s⁻¹ + c * (2 * s)) = c * s * N R φ (sc I s y) := by
          rw [div_eq_mul_inv]; ring
        have h5 : 0 ≤ c * s * N R φ (sc I s y) := by positivity
        linarith
      have h4 := mul_nonneg h3 (Real.exp_pos (-(m * lam) * Real.log s + c * s ^ 2)).le
      exact h4.trans_eq (by ring)
  have h1 := hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  have h2 : sc I 1 y = y := by funext i; simp [sc]
  simp only [G, h2, Real.log_one, mul_zero, zero_add, one_pow, mul_one] at h1
  have h3 : Real.exp (-(m * lam) * Real.log t) ≤ Real.exp (-(m * lam) * Real.log t + c * t ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])
  have h4 : N R φ (sc I t y) * Real.exp (-(m * lam) * Real.log t) ≤ N R φ y * Real.exp c := (mul_le_mul_of_nonneg_left h3 (N_nonneg _ _)).trans h1
  have h5 : Real.exp (-(m * lam) * Real.log t) * Real.exp (m * lam * Real.log t) = 1 := by rw [← Real.exp_add]; simp
  calc N R φ (sc I t y) = N R φ (sc I t y) * Real.exp (-(m * lam) * Real.log t) * Real.exp (m * lam * Real.log t) := by rw [mul_assoc, h5, mul_one]
    _ ≤ N R φ y * Real.exp c * Real.exp (m * lam * Real.log t) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by ring

/-- **THE RATIO**: `∏ N_j ≤ K ∏ |b|^m` on the box -/
theorem ratio (D : RD g R a o h) (hh : 0 ≤ h) {p : B → (B → ℝ) → ℝ} {φ : B → (B → ℝ) → E →ₗ[ℝ] ℝ} (S : ∀ j, IsSm m g R o (p j) (φ j)) (hw : ∀ j, Wall (p j) j) {m0 : ℝ} (hm0 : 0 < m0)
    (hmb : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|) : ∃ K : ℝ, 0 < K ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → ∏ j, N R (φ j) y ≤ K * (∏ b ∈ R, al g o b y) ^ m := by
  classical
  set κ : ℝ := m0 / (m0 + ∑ b ∈ R, cb g o b) with hκ
  have hsum : 0 ≤ ∑ b ∈ R, cb g o b := Finset.sum_nonneg fun b _ => cb_nonneg b
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκb : ∀ b ∈ R, κ * cb g o b ≤ m0 := fun b hb => by
    have h1 : cb g o b ≤ m0 + ∑ b ∈ R, cb g o b := by
      have := Finset.single_le_sum (f := fun b => cb g o b) (fun b _ => cb_nonneg b) hb
      linarith
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 hm0.le
  set C : ℝ := Real.exp (m * (R.card * Kstm m g R a o h m0)) / (κ ^ R.card) ^ m with hC
  have hC0 : 0 < C := by positivity
  set K₁ : ℝ := (∏ j, N R (φ j) 1 + 1) / (∏ b ∈ R, al g o b 1) ^ m with hK₁
  have hal1 : 0 < ∏ b ∈ R, al g o b 1 := Finset.prod_pos fun b hb => D.al_pos hb fun i => one_pos
  have hN1 : 0 ≤ ∏ j, N R (φ j) 1 := Finset.prod_nonneg fun j _ => N_nonneg _ _
  have hK₁0 : 0 < K₁ := by positivity
  have key : ∀ n : ℕ, ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → (Finset.univ.filter fun i => y i ≠ 1).card ≤ n → ∏ j, N R (φ j) y ≤ C ^ n * K₁ * (∏ b ∈ R, al g o b y) ^ m := by
    intro n
    induction n with
    | zero =>
      intro y hy hy1 hn
      have h1 : y = 1 := by
        funext i
        by_contra hc
        have : i ∈ Finset.univ.filter fun i => y i ≠ 1 := Finset.mem_filter.2 ⟨Finset.mem_univ i, hc⟩
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this
        exact absurd this (Finset.notMem_empty i)
      rw [h1, pow_zero, one_mul, hK₁, div_mul_cancel₀ _ (pow_pos hal1 m).ne']
      linarith
    | succ n ih =>
      intro y hy hy1 hn
      set I := Finset.univ.filter fun i => y i ≠ 1 with hI
      have hmI : ∀ i, i ∈ I ↔ y i ≠ 1 := fun i => by rw [hI]; simp
      by_cases hne : I.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h1 := ih y hy hy1 (by rw [← hI, hne]; simp)
        refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ (Nat.le_succ n)) hK₁0.le) (pow_nonneg (Finset.prod_nonneg fun b hb => (D.al_pos hb hy).le) m))
        rw [hC, le_div_iff₀ (by positivity), one_mul]
        exact (pow_le_one₀ (pow_nonneg hκ0.le _) (pow_le_one₀ hκ0.le hκ1)).trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Kstm_nonneg hh m0))))
      obtain ⟨i₀, hi₀⟩ := hne
      set J := lev R g a o I i₀ with hJ
      have hJI : ∀ i ∈ J, i ∈ I := fun i hi => (mem_lev.1 hi).1
      have hi₀J : i₀ ∈ J := mem_lev.2 ⟨hi₀, rfl⟩
      set lam := ev R g o I (a i₀) with hlam
      have hlam0 : 0 ≤ lam := Finset.sum_nonneg fun b _ => sq_nonneg _
      have heig : ∀ i ∈ J, ∑ b ∈ RI R g o J, g (a i) b • b = lam • a i := fun i hi => lev_eig D hi
      have htr := lev_tr D heig
      obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image J y ⟨i₀, hi₀J⟩
      set t := y i₁ with ht
      have ht0 : 0 < t := hy i₁
      have ht1 : t ≤ 1 := hy1 i₁
      set y' := sc J t⁻¹ y with hy'
      have hy'0 : ∀ i, 0 < y' i := sc_pos (inv_pos.2 ht0) hy
      have hy'1 : ∀ i, y' i ≤ 1 := fun i => by
        simp only [hy', sc]; split_ifs with hi
        · rw [inv_mul_le_iff₀ ht0, mul_one]; exact hmax i hi
        · exact hy1 i
      have hback : sc J t y' = y := by
        funext i; simp only [hy', sc]; split_ifs with hi
        · field_simp
        · rfl
      have hcard : (Finset.univ.filter fun i => y' i ≠ 1).card ≤ n := by
        have h1 : (Finset.univ.filter fun i => y' i ≠ 1) ⊆ I.erase i₁ := fun i hi => by
          have hi' : y' i ≠ 1 := (Finset.mem_filter.1 hi).2
          rw [Finset.mem_erase, hmI]
          refine ⟨fun h => hi' ?_, fun h => ?_⟩
          · rw [h]; simp only [hy', sc, hi₁, if_true]; exact inv_mul_cancel₀ ht0.ne'
          · by_cases hiJ : i ∈ J
            · exact (hmI i).1 (hJI i hiJ) h
            · apply hi'; simp only [hy', sc, hiJ, if_false]; exact h
        have h2 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem (hJI _ hi₁)] at h2
        omega
      have hc : ∀ b ∈ R, (∃ i ∈ J, g b (o i) ≠ 0) → (∃ k, k ∉ J ∧ g b (o k) ≠ 0) → ∃ l, l ∉ J ∧ g b (o l) ≠ 0 ∧ y l = 1 := by
        rintro b hb ⟨i, hi, hbi⟩ ⟨k, hk, hbk⟩
        by_contra hcon
        push Not at hcon
        have hbI : b ∈ RI R g o I := mem_RI.2 ⟨hb, fun l hl => by
          by_contra hbl
          exact hcon l (fun h => hl (hJI l h)) hbl (by by_contra h; exact hl ((hmI l).2 h))⟩
        have hkI : k ∈ I := by by_contra h; exact hbk ((mem_RI.1 hbI).2 k h)
        exact hk (mem_lev.2 ⟨hkI, ((ev_supp D hbI hbk).trans (ev_supp D hbI hbi).symm).trans (mem_lev.1 hi).2⟩)
      have hc' : ∀ b ∈ R, (∃ i ∈ J, g b (o i) ≠ 0) → (∃ k, k ∉ J ∧ g b (o k) ≠ 0) → ∃ l, l ∉ J ∧ g b (o l) ≠ 0 ∧ y' l = 1 := fun b hb h1 h2 => by
        obtain ⟨l, h3, h4, h5⟩ := hc b hb h1 h2
        exact ⟨l, h3, h4, by simp only [hy', sc, h3, if_false]; exact h5⟩
      have hNJ : ∀ j ∈ J, N R (φ j) y ≤ Real.exp (m * lam * Kstm m g R a o h m0) * Real.exp (m * lam * Real.log t) * N R (φ j) y' := fun j hj => by
        have := step D hh (S j) (hw j) hm0 hmb hj hlam0 heig hy'0 hy'1 hc' ht0 ht1
        rwa [hback] at this
      have hNn : ∀ j, N R (φ j) y ≤ N R (φ j) y' := fun j => N_mono D hh (S j) hy fun i => by
        simp only [hy', sc]; split_ifs with hi
        · rw [← div_eq_inv_mul, le_div_iff₀ ht0]; exact mul_le_of_le_one_right (hy i).le ht1
        · exact le_rfl
      have h1 : ∏ j, N R (φ j) y ≤ (Real.exp (m * lam * Kstm m g R a o h m0) * Real.exp (m * lam * Real.log t)) ^ J.card * ∏ j, N R (φ j) y' := by
        have e1 : ∀ j, N R (φ j) y ≤ (if j ∈ J then Real.exp (m * lam * Kstm m g R a o h m0) * Real.exp (m * lam * Real.log t) else 1) * N R (φ j) y' := fun j => by
          split_ifs with hj
          · exact hNJ j hj
          · rw [one_mul]; exact hNn j
        refine (Finset.prod_le_prod₀ (fun j _ => N_nonneg _ _) fun j _ => e1 j).trans (le_of_eq ?_)
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      have h2 : (Real.exp (m * lam * Kstm m g R a o h m0) * Real.exp (m * lam * Real.log t)) ^ J.card ≤ Real.exp (m * (R.card * Kstm m g R a o h m0)) * (t ^ (RI R g o J).card) ^ m := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have e1 : (J.card : ℝ) * (m * lam * Kstm m g R a o h m0) = m * ((RI R g o J).card * Kstm m g R a o h m0) := by rw [← htr]; ring
        have e2 : (J.card : ℝ) * (m * lam * Real.log t) = m * ((RI R g o J).card * Real.log t) := by rw [← htr]; ring
        rw [e1, e2, Real.exp_nat_mul _ m, Real.exp_nat_mul _ m, Real.exp_nat_mul (Real.log t), Real.exp_log ht0, Real.exp_nat_mul _ m]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Kstm_nonneg hh m0))) m) (by positivity)
        exact_mod_cast Finset.card_le_card fun b hb => (mem_RI.1 hb).1
      have h3 : t ^ (RI R g o J).card * κ ^ R.card * ∏ b ∈ R, al g o b y' ≤ ∏ b ∈ R, al g o b y := by
        have e1 : ∀ b ∈ R, (if b ∈ RI R g o J then t else 1) * κ * al g o b y' ≤ al g o b y := fun b hb => by
          have hp := D.al_pos hb hy'0
          split_ifs with hbJ
          · have e2 : al g o b y = t * al g o b y' := by rw [← hback]; exact al_const b J (mem_RI.1 hbJ).2 y' t
            rw [e2, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp.le hκ1) ht0.le
          · rw [one_mul]
            have hk : ∃ k, k ∉ J ∧ g b (o k) ≠ 0 := by
              by_contra hcon; push Not at hcon
              exact hbJ (mem_RI.2 ⟨hb, hcon⟩)
            by_cases hi : ∃ i ∈ J, g b (o i) ≠ 0
            · obtain ⟨l, hl, hbl, hyl⟩ := hc b hb hi hk
              calc κ * al g o b y' ≤ κ * cb g o b := mul_le_mul_of_nonneg_left (al_le_cb b hy'1) hκ0.le
                _ ≤ m0 := hκb b hb
                _ ≤ |g b (o l)| := hmb b hb l hbl
                _ ≤ _ := al_eq_one_ge (fun i => (hy i).le) hyl
            · push Not at hi
              have e2 : al g o b y = al g o b y' := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hiJ : i ∈ J
                · rw [hi i hiJ]; simp
                · simp [hy', sc, hiJ]
              rw [e2]; exact mul_le_of_le_one_left hp.le hκ1
        have e2 := Finset.prod_le_prod₀ (fun b hb => ?_) e1
        · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.prod_const] at e2
          rwa [Finset.inter_eq_right.2 fun b hb => (mem_RI.1 hb).1] at e2
        · have hp := (D.al_pos hb hy'0).le
          split_ifs <;> positivity
      have h4 := ih y' hy'0 hy'1 hcard
      have h5 : 0 ≤ ∏ b ∈ R, al g o b y' := Finset.prod_nonneg fun b hb => (D.al_pos hb hy'0).le
      have h6 : (t ^ (RI R g o J).card * κ ^ R.card * ∏ b ∈ R, al g o b y') ^ m ≤ (∏ b ∈ R, al g o b y) ^ m := pow_le_pow_left₀ (by positivity) h3 m
      calc ∏ j, N R (φ j) y ≤ _ := h1
        _ ≤ (Real.exp (m * (R.card * Kstm m g R a o h m0)) * (t ^ (RI R g o J).card) ^ m) * (C ^ n * K₁ * (∏ b ∈ R, al g o b y') ^ m) := mul_le_mul h2 h4 (Finset.prod_nonneg fun j _ => N_nonneg _ _) (by positivity)
        _ = C ^ (n + 1) * K₁ * (t ^ (RI R g o J).card * κ ^ R.card * ∏ b ∈ R, al g o b y') ^ m := by
          have hk : (κ ^ R.card) ^ m ≠ 0 := by positivity
          rw [pow_succ, hC, mul_pow, mul_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  exact ⟨C ^ Fintype.card B * K₁, by positivity, fun y hy hy1 => key _ y hy hy1 (Finset.card_le_univ _)⟩

/-- **THE BOUND ON THE REAL CHAMBER** -/
theorem real_bound (D : RD g R a o h) (hh : 0 ≤ h) {p : B → (B → ℝ) → ℝ} {φ : B → (B → ℝ) → E →ₗ[ℝ] ℝ} (S : ∀ j, IsSm m g R o (p j) (φ j)) (hw : ∀ j, Wall (p j) j) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdet : ∀ y : B → ℝ, (∀ i, 0 < y i) → c₀ * (∏ b ∈ R, al g o b y) ^ m ≤ (Matrix.det (Matrix.of fun j k => φ j y (o k))) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → ∀ (u v ε : B → ℂ), (∀ j, ‖ε j‖ = 1) →
      (∀ j, ∑ k, (φ j y (o k) : ℂ) * u k = ε j * starRingEnd ℂ (∑ k, (φ j y (o k) : ℂ) * v k)) → ∀ A : ℝ, 0 ≤ A → (∀ k, ‖v k‖ ≤ A * y k) → ∀ k, ‖u k‖ ≤ C * A * y k := by
  classical
  obtain ⟨m0, hm0, hmb⟩ : ∃ m0 : ℝ, 0 < m0 ∧ ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)| := by
    set F := (R ×ˢ (Finset.univ : Finset B)).filter fun q => g q.1 (o q.2) ≠ 0 with hF
    by_cases hne : F.Nonempty
    · refine ⟨F.inf' hne fun q => |g q.1 (o q.2)|, (Finset.lt_inf'_iff hne).2 fun q hq => abs_pos.2 (Finset.mem_filter.1 hq).2, fun b hb i hi => ?_⟩
      exact Finset.inf'_le (f := fun q : E × B => |g q.1 (o q.2)|) (b := (b, i)) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, Finset.mem_univ i⟩, hi⟩)
    · exact ⟨1, one_pos, fun b hb i hi => absurd ⟨(b, i), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, Finset.mem_univ i⟩, hi⟩⟩ hne⟩
  obtain ⟨K, hK, hratio⟩ := ratio D hh S hw hm0 hmb
  set x₀ : ℝ := (m : ℝ) * K0 g R o / m0 + ∑ j, ∑ i, |g (o j) (o i)| with hx₀
  have hx1 : 0 ≤ ∑ j, ∑ i, |g (o j) (o i)| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx2 : 0 ≤ (m : ℝ) * K0 g R o / m0 := div_nonneg (mul_nonneg (Nat.cast_nonneg m) K0_nonneg) hm0.le
  have hx₀0 : 0 ≤ x₀ := by positivity
  set δ : ℝ := √(c₀ / K) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  set n := Fintype.card B
  refine ⟨n * (n.factorial * x₀ ^ n) / δ, by positivity, fun y hy hy1 u v ε hε huv A hA hv k => ?_⟩
  set M : Matrix B B ℝ := Matrix.of fun j k => φ j y (o k) with hM
  set T : B → ℝ := fun j => √(N R (φ j) y) with hT
  have hprod : 0 < ∏ b ∈ R, al g o b y := Finset.prod_pos fun b hb => D.al_pos hb hy
  have hdet0 : 0 < M.det ^ 2 := lt_of_lt_of_le (by positivity) (hdet y hy)
  have hmem : ∀ j k, |M j k| ≤ x₀ * T j * (y j / y k) := fun j k => by
    by_cases hjk : k = j
    · subst hjk
      rw [div_self (hy k).ne', mul_one]
      have h1 : φ k y (o k) = ∑ i, g (o k) (o i) * φ k y (a i) := by
        conv_lhs => rw [D.exp (o k)]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      calc |M k k| = |∑ i, g (o k) (o i) * φ k y (a i)| := by rw [← h1]; rfl
        _ ≤ ∑ i, |g (o k) (o i)| * T k := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_N _ _ (D.simple i)) (abs_nonneg _))
        _ = (∑ i, |g (o k) (o i)|) * T k := by rw [Finset.sum_mul]
        _ ≤ x₀ * T k := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have := Finset.single_le_sum (f := fun j => ∑ i, |g (o j) (o i)|) (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
          linarith
    · have h1 := offdiag D hh (S j) hjk (hw j) hy hm0 hmb (mul_pos hm0 (hy k)) fun b hb hbj hbk r hr => by
        have h2 := le_al (g := g) (o := o) b (y := Function.update y j r) (fun i => (upd_pos hy j hr i).le) k
        rw [Function.update_of_ne hjk] at h2
        exact (mul_le_mul_of_nonneg_right (hmb b hb k hbk) (hy k).le).trans h2
      calc |M j k| ≤ (m : ℝ) * K0 g R o / (m0 * y k) * T j * y j := h1
        _ = (m : ℝ) * K0 g R o / m0 * T j * (y j / y k) := by have := (hy k).ne'; field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (div_pos (hy j) (hy k)).le
  have hT0 : ∀ j, 0 < T j := fun j => by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => hdet0.ne' ?_
    have h1 : ∀ k, M j k = 0 := fun k => by have := hmem j k; rw [← h0, mul_zero, zero_mul] at this; exact abs_nonpos_iff.1 this
    rw [Matrix.det_eq_zero_of_row_eq_zero j h1]; norm_num
  set L : Matrix B B ℂ := Matrix.of fun j k => ((M j k * y k / (y j * T j) : ℝ) : ℂ) with hL
  have hLe : ∀ j k, ‖L j k‖ ≤ x₀ := fun j k => by
    have hp : 0 < y j * T j := mul_pos (hy j) (hT0 j)
    simp only [hL, Matrix.of_apply]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hy k), abs_of_pos hp, div_le_iff₀ hp]
    calc |M j k| * y k ≤ x₀ * T j * (y j / y k) * y k := mul_le_mul_of_nonneg_right (hmem j k) (hy k).le
      _ = _ := by have := (hy k).ne'; field_simp
  have hLd : δ ≤ ‖L.det‖ := by
    have h1 : L = (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y).map (fun r : ℝ => (r : ℂ)) := by
      ext j k
      simp only [hL, Matrix.of_apply, Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      push_cast; ring
    have h2 : L.det = (((∏ j, (y j * T j)⁻¹) * M.det * ∏ j, y j : ℝ) : ℂ) := by
      rw [h1]
      have h3 := (Complex.ofRealHom.map_det (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y)).symm
      have h4 : (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y).map (fun r : ℝ => (r : ℂ)) = Complex.ofRealHom.mapMatrix (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y) := rfl
      rw [h4, h3, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]; rfl
    have hyp : 0 < ∏ j, y j := Finset.prod_pos fun j _ => hy j
    have hTp : 0 < ∏ j, T j := Finset.prod_pos fun j _ => hT0 j
    have h3 : (∏ j, (y j * T j)⁻¹) * M.det * ∏ j, y j = M.det / ∏ j, T j := by
      rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib]; field_simp
    rw [h2, h3, Complex.norm_real, Real.norm_eq_abs, hδ]
    apply Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    rw [sq_abs, div_pow, div_le_div_iff₀ hK (by positivity)]
    have h4 : (∏ j, T j) ^ 2 = ∏ j, N R (φ j) y := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => Real.sq_sqrt (N_nonneg _ _)
    rw [h4]
    calc c₀ * ∏ j, N R (φ j) y ≤ c₀ * (K * (∏ b ∈ R, al g o b y) ^ m) := mul_le_mul_of_nonneg_left (hratio y hy hy1) hc₀.le
      _ = (c₀ * (∏ b ∈ R, al g o b y) ^ m) * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdet y hy) hK.le
  have hmul : ∀ (w : B → ℂ) j, L.mulVec (fun k => w k / y k) j = (∑ k, (φ j y (o k) : ℂ) * w k) / ((y j * T j : ℝ) : ℂ) := fun w j => by
    simp only [Matrix.mulVec, dotProduct, hL, Matrix.of_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (y k : ℂ) ≠ 0 := by exact_mod_cast (hy k).ne'
    have h2 : ((y j * T j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (hy j) (hT0 j)).ne'
    have h3 : M j k = φ j y (o k) := rfl
    rw [h3]; push_cast at h2 ⊢; field_simp
  have h1 : ∀ j, ‖L.mulVec (fun k => u k / y k) j‖ ≤ n * A * x₀ := fun j => by
    have h2 : ‖L.mulVec (fun k => u k / y k) j‖ = ‖L.mulVec (fun k => v k / y k) j‖ := by
      rw [hmul, hmul, huv, norm_div, norm_div, norm_mul, hε, one_mul, RCLike.norm_conj]
    rw [h2]
    calc ‖L.mulVec (fun k => v k / y k) j‖ ≤ ∑ k, ‖L j k * (v k / y k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : B, x₀ * A := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        refine mul_le_mul (hLe j k) ?_ (norm_nonneg _) hx₀0
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy k).le, div_le_iff₀ (hy k)]; exact hv k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 := cram hx₀0 hδ0 hLe hLd (by positivity : 0 ≤ (n : ℝ) * A) h1 k
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy k).le, div_le_iff₀ (hy k)] at h2
  refine h2.trans (le_of_eq ?_)
  ring

end Real

end FLOWMR
