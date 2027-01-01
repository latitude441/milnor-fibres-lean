/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ISqPow

@[expose] public section

/-!
# Flat functions have limits on the closed chamber of type `D`

HAND PROOF. The open chamber is `{z : z_i > |z_j| for i < j}`. It is open and convex, and the base point `v₀ = (n, n-1, …, 1)` is in it. If `y` is in the closed chamber, `y + ε v₀` is in the open chamber for each `ε > 0`. The map `w` is a solution of the linear system `d_ξ w = Ω_x(ξ) w` on the open chamber, and `f(x) = (x, w(x))`.
(1) `OmR_pos`: for `x`, `ξ` in the chamber, `(W, Ω_x(ξ) W) ≥ 0`. In the double sum, the terms of the pairs `(j, k)` and `(k, j)` add to `(m/2)` times a sum of the two squares `(W_k ∓ W_j)²` with the coefficients `(ξ_k ∓ ξ_j)/(x_k ∓ x_j) ≥ 0`.
(2) `RF.grow`: so `|w|²` does not decrease along `x + t v₀`, and `|w(x)| ≤ |w(x + v₀)|`.
(3) `ff_lip`: let `y` be in the closed chamber. The point `y + v₀` is in the open chamber, where `w` is continuous, so by (2) `w` is bounded on the part of a ball at `y` that is in the open chamber. The derivative of `f` in the direction `ξ` is a constant times `(ξ, w)`. The part of the ball is convex, so `f` is Lipschitz on it.
(4) `ff_lim`: a Lipschitz function extends continuously, so `f` has a limit at `y`. `ff_ext`: if `f` has the limit `a` along a smaller set that has `y` in its closure, then by (3) it has the limit `a` along the chamber.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

theorem ChR_reg : ChR n ⊆ RegR n := fun z hz j k hjk => by
  rcases lt_or_gt_of_ne hjk with h | h
  · obtain ⟨h1, h2⟩ := hz j k h; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hz k j h; exact ⟨by linarith, by linarith⟩

theorem ChR_open : IsOpen (ChR n) := by
  have : ChR n = ⋂ i, ⋂ j, {z : RV n | i < j → z j < z i ∧ 0 < z i + z j} := by ext; simp [ChR]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i < j
  · simp only [h, true_imp_iff]
    exact (isOpen_lt (continuous_apply j) (continuous_apply i)).inter (isOpen_lt continuous_const ((continuous_apply i).add (continuous_apply j)))
  · simp [h]

theorem ChR_convex : Convex ℝ (ChR n) := by
  intro x hx y hy a b ha hb hab i j hij
  obtain ⟨h1, h2⟩ := hx i j hij
  obtain ⟨h3, h4⟩ := hy i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · subst h; have : b = 1 := by linarith
    subst this; constructor <;> linarith
  · constructor <;> nlinarith [mul_pos h (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h3).le, mul_pos h h2, mul_nonneg hb h4.le]

/-- a base point -/
def v0 (n : ℕ) : RV n := fun i => (n : ℝ) - i.val

theorem v0_pos (i : Fin n) : 0 < v0 n i := by unfold v0; have : (i.val : ℝ) < n := by exact_mod_cast i.2
                                              linarith

theorem v0_lt {i j : Fin n} (h : i < j) : v0 n j < v0 n i := by
  unfold v0; have : (i.val : ℝ) < j.val := by exact_mod_cast h
  linarith

theorem v0_mem : v0 n ∈ ChR n := fun i j h => ⟨v0_lt h, add_pos (v0_pos i) (v0_pos j)⟩

/-- the closed chamber -/
def ChC (n : ℕ) : Set (RV n) := {z | ∀ i j, i < j → z j ≤ z i ∧ 0 ≤ z i + z j}

theorem ChC_add {y : RV n} (hy : y ∈ ChC n) {ε : ℝ} (hε : 0 < ε) : y + ε • v0 n ∈ ChR n := fun i j h => by
  obtain ⟨h1, h2⟩ := hy i j h
  have h3 := mul_lt_mul_of_pos_left (v0_lt h) hε
  have h4 := mul_pos hε (v0_pos i); have h5 := mul_pos hε (v0_pos j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; constructor <;> linarith

theorem ChR_sub : ChR n ⊆ ChC n := fun z hz i j h => ⟨(hz i j h).1.le, (hz i j h).2.le⟩

theorem ChR_ray {x : RV n} (hx : x ∈ ChR n) {t : ℝ} (ht : 0 ≤ t) : x + t • v0 n ∈ ChR n := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]; simpa using hx
  · exact ChC_add (ChR_sub hx) h

/-- the connection form is positive in positive directions -/
theorem OmR_pos {m : ℕ} {z ξ : RV n} (hz : z ∈ ChR n) (hξ : ξ ∈ ChR n) (W : RV n) : 0 ≤ bpR W (OmR m z ξ W) := by
  classical
  let F : Fin n → Fin n → ℝ := fun k j => W k * (if j = k then 0 else (m / 2) * ((ξ k - ξ j) / (z k - z j) * (W k - W j) + (ξ k + ξ j) / (z k + z j) * (W k + W j)))
  have h1 : bpR W (OmR m z ξ W) = ∑ k, ∑ j, F k j := by unfold bpR OmR; simp only [Finset.mul_sum, F]
  have h2 : ∀ k j, 0 ≤ F k j + F j k := by
    intro k j
    by_cases h : j = k
    · subst h; simp [F]
    · have h' : ¬ k = j := fun h3 => h h3.symm
      simp only [F, if_neg h, if_neg h']
      have e1 : (ξ j - ξ k) / (z j - z k) = (ξ k - ξ j) / (z k - z j) := by rw [← neg_sub (ξ k), ← neg_sub (z k), neg_div_neg_eq]
      have p1 : 0 ≤ (ξ k - ξ j) / (z k - z j) := by
        rcases lt_or_gt_of_ne h with h3 | h3
        · exact div_nonneg_of_nonpos (by linarith [(hξ j k h3).1]) (by linarith [(hz j k h3).1])
        · exact div_nonneg (by linarith [(hξ k j h3).1]) (by linarith [(hz k j h3).1])
      have p2 : 0 ≤ (ξ k + ξ j) / (z k + z j) := by
        rcases lt_or_gt_of_ne h with h3 | h3
        · exact div_nonneg (by linarith [(hξ j k h3).2]) (by linarith [(hz j k h3).2])
        · exact div_nonneg (hξ k j h3).2.le (hz k j h3).2.le
      rw [e1, add_comm (ξ j) (ξ k), add_comm (z j) (z k)]
      have hm : (0 : ℝ) ≤ m / 2 := by positivity
      have := mul_nonneg hm (add_nonneg (mul_nonneg p1 (sq_nonneg (W k - W j))) (mul_nonneg p2 (sq_nonneg (W k + W j))))
      nlinarith
  have h3 : 0 ≤ ∑ k, ∑ j, (F k j + F j k) := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => h2 k j
  simp only [Finset.sum_add_distrib] at h3
  rw [Finset.sum_comm (f := fun k j => F j k)] at h3
  rw [h1]; linarith

/-- the length grows along positive directions -/
theorem RF.grow {m : ℕ} {w : RV n → RV n} (H : RF 1 m w (ChR n)) {x : RV n} (hx : x ∈ ChR n) : bpR (w x) (w x) ≤ bpR (w (x + v0 n)) (w (x + v0 n)) := by
  let γ : ℝ → RV n := fun t => x + t • v0 n
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ChR n := fun t ht => ChR_ray hx ht.1
  have hγd : ∀ t, HasDerivAt γ (v0 n) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (v0 n)).const_add x
    simpa [γ] using this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bpR (w (γ t)) (w (γ t))) (2 * bpR (w (γ t)) (OmR m (γ t) (v0 n) (w (γ t)))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => bpR (w (γ t)) (w (γ t))) (∑ k, ((1 * OmR m (γ t) (v0 n) (w (γ t)) k) * w (γ t) k + w (γ t) k * (1 * OmR m (γ t) (v0 n) (w (γ t)) k))) t :=
      HasDerivAt.fun_sum fun k _ => (H.along (hγ t ht) (hγd t) k).mul (H.along (hγ t ht) (hγd t) k)
    refine h1.congr_deriv ?_
    unfold bpR; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hmono : MonotoneOn (fun t => bpR (w (γ t)) (w (γ t))) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_nonneg zero_le_two (OmR_pos (hγ t (interior_subset ht)) v0_mem _)
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simpa [γ] using this

/-- the flat function -/
def fR (w : RV n → RV n) (x : RV n) : ℝ := bpR x (w x)

/-- **A flat function is Lipschitz near each point of the closed chamber.** -/
theorem ff_lip {m : ℕ} {w : RV n → RV n} (H : RF 1 m w (ChR n)) {y : RV n} (hy : y ∈ ChC n) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ x ∈ ball y ε ∩ ChR n, ∀ x' ∈ ball y ε ∩ ChR n, |fR w x' - fR w x| ≤ C * ‖x' - x‖ := by
  have hyv : y + v0 n ∈ ChR n := by simpa using ChC_add hy one_pos
  have hc : ContinuousAt (fun x => bpR (w (x + v0 n)) (w (x + v0 n))) y := by
    have h1 : ContinuousAt (fun x => w (x + v0 n)) y := ContinuousAt.comp_of_eq (g := w) (H.cont hyv) (continuous_id.add continuous_const).continuousAt rfl
    unfold bpR
    exact tendsto_finsetSum _ fun k _ => ((continuousAt_pi.1 h1 k).mul (continuousAt_pi.1 h1 k))
  set B := bpR (w (y + v0 n)) (w (y + v0 n)) + 1 with hB
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (gt_mem_nhds (lt_add_one _)))
  have hBx : ∀ x ∈ ball y ε ∩ ChR n, ∀ k, |w x k| ≤ B + 1 := by
    intro x hx k
    have h2 := (H.grow hx.2).trans (h1 x hx.1).le
    have h3 : w x k * w x k ≤ bpR (w x) (w x) := Finset.single_le_sum (f := fun k => w x k * w x k) (fun i _ => mul_self_nonneg _) (Finset.mem_univ k)
    rw [← abs_mul_abs_self] at h3
    nlinarith [abs_nonneg (w x k), sq_nonneg (|w x k| - 1)]
  have hB0 : 0 ≤ B + 1 := by
    have : 0 ≤ bpR (w (y + v0 n)) (w (y + v0 n)) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    linarith
  have hn : (0 : ℝ) ≤ (m * (n - 1 : ℕ) + 1) := by positivity
  refine ⟨ε, hε, (m * (n - 1 : ℕ) + 1) * (n * (B + 1)), mul_nonneg hn (mul_nonneg (Nat.cast_nonneg n) hB0), fun x hx x' hx' => ?_⟩
  let γ : ℝ → RV n := fun t => x + t • (x' - x)
  have hcv : Convex ℝ (ball y ε ∩ ChR n) := (convex_ball y ε).inter ChR_convex
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball y ε ∩ ChR n := fun t ht => hcv.add_smul_sub_mem hx hx' ht
  have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => fR w (γ t)) (f' := fun t => (m * (n - 1 : ℕ) + 1) * bpR (x' - x) (w (γ t))) (C := (m * (n - 1 : ℕ) + 1) * (n * (B + 1)) * ‖x' - x‖)
    (fun t ht => (H.grad ChR_reg (hγ t ht).2 (rline x x' t)).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hn
      unfold bpR
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k : Fin n, ‖x' - x‖ * (B + 1) := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x' - x) k) (hBx _ (hγ t ⟨ht.1, ht.2.le⟩) k) (abs_nonneg _) (norm_nonneg _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  simpa [γ, Real.norm_eq_abs] using h4

/-- a limit along a smaller set is a limit along the chamber -/
theorem ff_ext {m : ℕ} {w : RV n → RV n} (H : RF 1 m w (ChR n)) {y : RV n} (hy : y ∈ ChC n) {T : Set (RV n)} (hT : T ⊆ ChR n) (hyT : (𝓝[T] y).NeBot) {a : ℝ}
    (h : Tendsto (fR w) (𝓝[T] y) (𝓝 a)) : Tendsto (fR w) (𝓝[ChR n] y) (𝓝 a) := by
  obtain ⟨ε, hε, C, hC, h1⟩ := ff_lip H hy
  rw [Metric.tendsto_nhds]
  intro e he
  set δ := min ε (e / (4 * (C + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have q1 : ∀ᶠ x in 𝓝[T] y, dist (fR w x) a < e / 2 := (Metric.tendsto_nhds.1 h) (e / 2) (by positivity)
  have q2 : ∀ᶠ x in 𝓝[T] y, x ∈ ball y δ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hδ0)
  have q3 : ∀ᶠ x in 𝓝[T] y, x ∈ T := self_mem_nhdsWithin
  obtain ⟨x₀, h2, h3, h4⟩ := (q1.and (q2.and q3)).exists
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hδ0), self_mem_nhdsWithin] with x h5 h6
  have h7 := h1 x₀ ⟨ball_subset_ball (min_le_left _ _) h3, hT h4⟩ x ⟨ball_subset_ball (min_le_left _ _) h5, h6⟩
  have h8 : ‖x - x₀‖ < 2 * δ := by
    rw [← dist_eq_norm]; have := dist_triangle_right x x₀ y; have := mem_ball.1 h5; have := mem_ball.1 h3; linarith
  have h9 : C * ‖x - x₀‖ ≤ e / 2 := by
    have h10 : δ ≤ e / (4 * (C + 1)) := min_le_right _ _
    have h11 : (C + 1) * (2 * (e / (4 * (C + 1)))) = e / 2 := by field_simp; ring
    calc C * ‖x - x₀‖ ≤ (C + 1) * (2 * (e / (4 * (C + 1)))) := by
          refine mul_le_mul (by linarith) (h8.le.trans (by linarith)) (norm_nonneg _) (by linarith)
      _ = _ := h11
  rw [Real.dist_eq] at h2 ⊢
  have := abs_sub_le (fR w x) (fR w x₀) a
  linarith

theorem ne_bot_ray {y : RV n} {T : Set (RV n)} (h : ∀ ε : ℝ, 0 < ε → y + ε • v0 n ∈ T) : (𝓝[T] y).NeBot := by
  have h1 : Tendsto (fun ε : ℝ => y + ε • v0 n) (𝓝[>] 0) (𝓝[T] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε⟩
    have h2 : Continuous fun ε : ℝ => y + ε • v0 n := by fun_prop
    have h3 := h2.tendsto 0
    simp only [zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  exact h1.neBot

/-- a limit exists at each point of the closed chamber -/
theorem ff_lim {m : ℕ} {w : RV n → RV n} (H : RF 1 m w (ChR n)) {y : RV n} (hy : y ∈ ChC n) : ∃ a, Tendsto (fR w) (𝓝[ChR n] y) (𝓝 a) := by
  obtain ⟨ε, hε, C, hC, h1⟩ := ff_lip H hy
  have hb : (𝓝[ChR n] y).NeBot := ne_bot_ray fun e he => ChC_add hy he
  have hL : LipschitzOnWith ⟨C, hC⟩ (fR w) (ball y ε ∩ ChR n) := LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => by
    rw [Real.dist_eq, dist_eq_norm]; exact h1 x' hx' x hx
  obtain ⟨g, hg, hgE⟩ := hL.extend_real
  refine ⟨g y, (hg.continuous.tendsto y).mono_left nhdsWithin_le_nhds |>.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hε), self_mem_nhdsWithin] with x h2 h3 using (hgE ⟨h2, h3⟩).symm

end DNPOS
