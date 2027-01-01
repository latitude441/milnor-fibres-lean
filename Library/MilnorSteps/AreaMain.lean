/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.MonoLim

@[expose] public section

/-!
# The area of the difference of a square root and its Laurent part

HAND PROOF. For a point `x` let `φ` be the function `phi m x`, `S` its Laurent polynomial of the main terms (coefficients `scx`), and `g` the branch of `√φ` with the sign `σ` on the open set where the potential `u` is positive. Suppose that the coefficients of
`p^(-1)` at both ends are `0`. (1) Near `∞`, and near `0` when `0` is a pole, `√φ` has a primitive `H` with a leading power, so `|H| → ∞`, and `u = |Im H|`. This gives the bounds and the sign `σ` at the ends (`signs`). (2) Let `B` be a primitive of `S`. With a smooth cut-off
function of radius `R` the integral of `|S - σg|²` over the cut-off plane becomes a sum of integrals over the rings at the two ends (`cut`). On these rings all terms are Laurent terms plus errors that tend to `0`, and each ring integral tends to
`2π` times the real part of a sum of products of coefficients (`ring_part`). (3) `sum_A0`: a change of the index shows that the two sums give `A₀`. (4) The integrand is not negative and the cut-off functions tend to `1`, so the integral over the plane exists and is
`2π Re A₀` (`mono_lim`, `area_main`).

FIDELITY. This is a support file; it states no printed result by itself. The statements for the paper are in the folder `MilnorFibres/`.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

variable {n : ℕ}

theorem De_meas (M : ℤ) (a : ℤ → ℂ) : Measurable (De M a) := by
  unfold De
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_id.pow_const (i - 1))

theorem Pr_meas (M : ℤ) (a : ℤ → ℂ) : Measurable (Pr M a) := by
  unfold Pr Lp
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_id.pow_const i)

theorem De_cont (M : ℤ) (a : ℤ → ℂ) {p : ℂ} (hp : p ≠ 0 ∨ ∀ k, a k ≠ 0 → 0 ≤ k) : ContinuousAt (De M a) p := by
  unfold De
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases h : a (i - 1) = 0
  · simp only [h, zero_mul]; exact tendsto_const_nhds
  · exact continuousAt_const.mul (continuousAt_zpow₀ p (i - 1) (hp.imp id fun h' => h' _ h))

/-- the two sums of the ends give `A_0` -/
theorem sum_A0 (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) :
    -(∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e1x m x (-i - 1)) +
      ∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e2x m x (-i - 1) = A0 m x := by
  have hmN : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have s1 : ∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e1x m x (-i - 1) =
      ∑ k ∈ Finset.range (m * (n - 1) + 1), bb m x k * (bb m x (-k - 2) - aa m x (-k - 2)) / (k + 1) := by
    symm
    unfold MM
    refine Finset.sum_of_injOn (fun j : ℕ => (j : ℤ) + 1) (fun a _ b _ h => by simp only at h; omega) (fun j hj => ?_) (fun i hi hi' => ?_) (fun j hj => ?_)
    · simp only [Finset.coe_range, mem_Iio, Finset.coe_Icc, mem_Icc] at hj ⊢; omega
    · by_cases h0 : i = 0
      · subst h0; simp
      have h1 : i ≤ -1 ∨ ((m * (n - 1) : ℕ) : ℤ) + 1 < i := by
        by_contra hcon
        push Not at hcon
        apply hi'
        refine ⟨(i - 1).toNat, ?_, ?_⟩
        · simp only [Finset.coe_range, mem_Iio]; omega
        · simp only; omega
      unfold e1x
      rw [if_neg (by omega), mul_zero]
    · simp only [Finset.mem_range] at hj
      have e1 : scx m x ((j : ℤ) + 1 - 1) = bb m x j := by unfold scx; rw [if_pos (by omega), add_sub_cancel_right]
      have e2 : e1x m x (-((j : ℤ) + 1) - 1) = bb m x (-j - 2) - aa m x (-j - 2) := by
        unfold e1x; rw [if_pos (by omega), show -((j : ℤ) + 1) - 1 = -j - 2 by ring]
      rw [e1, e2]; push_cast; ring
  have s2 : ∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e2x m x (-i - 1) =
      -∑ l ∈ Finset.Icc 1 (m - 1), aa m x (-l - 1) * (aa m x (l - 1) - bb m x (l - 1)) / l := by
    rw [← Finset.sum_neg_distrib]
    symm
    unfold MM
    refine Finset.sum_of_injOn (fun j : ℕ => -(j : ℤ)) (fun a _ b _ h => by simp only at h; omega) (fun j hj => ?_) (fun i hi hi' => ?_) (fun j hj => ?_)
    · simp only [Finset.coe_Icc, mem_Icc] at hj ⊢; omega
    · by_cases h0 : 0 ≤ i
      · unfold e2x; rw [if_neg (by omega), mul_zero]
      have h1 : i < -((m:ℤ) - 1) := by
        by_contra hcon
        push Not at hcon
        apply hi'
        refine ⟨(-i).toNat, ?_, ?_⟩
        · simp only [Finset.coe_Icc, mem_Icc]; omega
        · simp only; omega
      unfold scx
      rw [if_neg (by omega), aa_low m x (by omega)]; simp
    · simp only [Finset.mem_Icc] at hj
      have e1 : scx m x (-(j : ℤ) - 1) = aa m x (-j - 1) := by unfold scx; rw [if_neg (by omega)]
      have e2 : e2x m x (-(-(j : ℤ)) - 1) = aa m x (j - 1) - bb m x (j - 1) := by
        unfold e2x; rw [if_pos (by omega), show -(-(j : ℤ)) - 1 = j - 1 by ring]
      rw [e1, e2]; push_cast; rw [div_neg]; ring
  rw [s1, s2]
  have c := cross hn m x
  have t1 : ∑ k ∈ Finset.range (m * (n - 1) + 1), bb m x k * (bb m x (-k - 2) - aa m x (-k - 2)) / (k + 1) =
      ∑ k ∈ Finset.range (m * (n - 1) + 1), bb m x k * bb m x (-k - 2) / (k + 1) - ∑ k ∈ Finset.range (m * (n - 1) + 1), bb m x k * aa m x (-k - 2) / (k + 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have t2 : ∑ l ∈ Finset.Icc 1 (m - 1), aa m x (-l - 1) * (aa m x (l - 1) - bb m x (l - 1)) / l =
      ∑ l ∈ Finset.Icc 1 (m - 1), aa m x (-l - 1) * aa m x (l - 1) / l - ∑ l ∈ Finset.Icc 1 (m - 1), aa m x (-l - 1) * bb m x (l - 1) / l := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [t1, t2, c, A0]; ring

/-- the density of the area, `|S - ε_j g_j|²` -/
noncomputable def Fd (m : ℕ) (x : Fin n → ℂ) (σ : ℂ → ℝ) (p : ℂ) : ℝ :=
  ‖De (MM n m) (scx m x) p - sg (pole x) (upot (phi m x) (pole x)) σ p‖ ^ 2

set_option maxHeartbeats 1600000 in
theorem area_main (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0)
    (hb : bb m x (-1) = 0) (ha : aa m x (-1) = 0) :
    (Bnd (phi m x) (pole x) (upot (phi m x) (pole x)) ∧ ∃ (ρ₁ ρ₂ M₀ M₁ : ℝ) (H : ℂ → ℂ), 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧
      Ends (pole x) (upot (phi m x) (pole x)) {p | ρ₁ < ‖p‖ ∨ (zc x = 0 ∧ p ≠ 0 ∧ ‖p‖ < ρ₂)} H M₀ M₁ ∧
      Tendsto (fun p => ‖H p‖) (Bornology.cobounded ℂ) atTop ∧ (zc x = 0 → Tendsto (fun p => ‖H p‖) (𝓝[≠] (0:ℂ)) atTop)) ∧
    ∃ σ : ℂ → ℝ, (∀ p ∈ Up (pole x) (upot (phi m x) (pole x)), (σ p = 1 ∨ σ p = -1) ∧ ∀ᶠ q in 𝓝 p, σ q = σ p) ∧
      (∃ (er' : ℂ → ℂ) (C : ℝ), ∀ᶠ p in Bornology.cobounded ℂ, ‖er' p‖ ≤ C * ‖p‖⁻¹ ^ (m * (n - 1) + 3) ∧
        (De (MM n m) (fun k => scx m x k + e1x m x k) p + er' p) ^ 2 = phi m x p ∧ (0 < upot (phi m x) (pole x) p → sg (pole x) (upot (phi m x) (pole x)) σ p = De (MM n m) (fun k => scx m x k + e1x m x k) p + er' p)) ∧
      (zc x = 0 → ∃ (er' : ℂ → ℂ) (C : ℝ), ∀ᶠ p in 𝓝[≠] (0:ℂ), ‖er' p‖ ≤ C * ‖p‖ ^ (m * (n - 1) + 1) ∧
        (De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p) ^ 2 = phi m x p ∧ (0 < upot (phi m x) (pole x) p → sg (pole x) (upot (phi m x) (pole x)) σ p = De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p)) ∧
      Integrable (Fd m x σ) ∧ ∫ p, Fd m x σ p = 2 * Real.pi * (A0 m x).re := by
  classical
  have hP := pot_phi (by omega : m ≠ 0) hx hx0
  set u := upot (phi m x) (pole x) with hu
  set N := m * (n - 1) with hN
  have hmN : m ≤ N := Nat.le_mul_of_pos_right _ (by omega)
  have hPole : ∀ p, p ∈ pole x ↔ p = 0 ∧ zc x = 0 := fun p => Iff.rfl
  have hm2 : zc x = 0 → 2 ≤ m := by
    intro h; by_contra hc
    have : m = 1 := by omega
    subst this; exact aa_bot 1 x h (by simpa using ha)
  have hMN : ((N:ℤ) + 1) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have hMm : (-((m - 1 : ℕ) : ℤ)) ∈ Finset.Icc (-(MM n m)) (MM n m) := by unfold MM; rw [Finset.mem_Icc]; omega
  have hsc1 : scx m x (-1) = 0 := by unfold scx; rw [if_neg (by norm_num), ha]
  have he1 : e1x m x (-1) = 0 := by unfold e1x; rw [ha, hb]; simp
  have he2 : e2x m x (-1) = 0 := by unfold e2x; rw [if_neg (by norm_num)]
  have hschi : ∀ k : ℤ, (N:ℤ) < k → scx m x k = 0 := fun k h => by unfold scx; rw [if_pos (by omega), bb_high m x h]
  have hsclo : ∀ k : ℤ, k < -m → scx m x k = 0 := fun k h => by unfold scx; rw [if_neg (by omega), aa_low m x h]
  obtain ⟨H₁, er₁, er₁', c₁, ρ₁, C₁, hρ₁, hC₁, h₁⟩ := out_end hn hm x hP hb ha
  have ev1 : ∀ᶠ p in Bornology.cobounded ℂ, ρ₁ < ‖p‖ := cob_iff.2 ⟨ρ₁, fun p hp => hp⟩
  have top1 : Tendsto (fun p => Pr (MM n m) (fun k => scx m x k + e1x m x k) p / p ^ ((N + 1 : ℕ) : ℤ)) (Bornology.cobounded ℂ) (𝓝 (1 / ((N:ℂ) + 1))) := by
    have := Lp_top (Finset.Icc (-(MM n m)) (MM n m)) (fun i => (scx m x (i - 1) + e1x m x (i - 1)) / i) (K := ((N + 1 : ℕ) : ℤ)) (by push_cast; exact hMN)
      (fun i _ h => by
        push_cast at h
        rw [hschi _ (by omega)]; unfold e1x; rw [if_neg (by omega)]; simp)
    refine Eq.subst (motive := fun z => Tendsto _ _ (𝓝 z)) ?_ this
    have e : scx m x (((N + 1 : ℕ) : ℤ) - 1) = 1 := by
      unfold scx; rw [if_pos (by push_cast; omega), show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℕ) by push_cast; ring]; exact bb_top hn m x
    simp only [e]; unfold e1x; rw [if_neg (by push_cast; omega)]; push_cast; simp
  have hN1 : (N:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have er1b : ∀ᶠ p in Bornology.cobounded ℂ, ‖er₁ p‖ ≤ C₁ := by
    filter_upwards [ev1, (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_ge_atTop 1)] with p hp hp1
    refine (h₁ p hp).2.2.2.2.1.trans (mul_le_of_le_one_right hC₁ (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)))
  have top1' : Tendsto (fun p => H₁ p / p ^ ((N + 1 : ℕ) : ℤ)) (Bornology.cobounded ℂ) (𝓝 (1 / ((N:ℂ) + 1))) := by
    refine (lead_top (by omega) (c := c₁) top1 er1b).congr' ?_
    filter_upwards [ev1] with p hp; rw [(h₁ p hp).2.2.2.1]
  have grow1 := grow_top (by omega) (one_div_ne_zero hN1) top1'
  obtain ⟨H₂, er₂, er₂', c₂, ρ₂, C₂, hρ₂, hC₂, h₂⟩ : ∃ (H er er' : ℂ → ℂ) (c : ℂ) (ρ C : ℝ), 0 < ρ ∧ 0 ≤ C ∧ (zc x = 0 → ∀ p : ℂ, p ≠ 0 → ‖p‖ < ρ →
      HasDerivAt H (De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p) p ∧
      (De (MM n m) (fun k => scx m x k + e2x m x k) p + er' p) ^ 2 = phi m x p ∧ u p = |(H p).im| ∧
      H p = Pr (MM n m) (fun k => scx m x k + e2x m x k) p + er p + c ∧
      ‖er p‖ ≤ C * ‖p‖ ^ (N + 2) ∧ ‖er' p‖ ≤ C * ‖p‖ ^ (N + 1) ∧ ContinuousAt er p ∧ ContinuousAt er' p) := by
    by_cases hz : zc x = 0
    · obtain ⟨H, er, er', c, ρ, C, a, b, h⟩ := in_end hn hm x hP hz ha
      exact ⟨H, er, er', c, ρ, C, a, b, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, 1, 0, one_pos, le_rfl, fun h => absurd h hz⟩
  have ev2 : ∀ᶠ p in 𝓝[≠] (0:ℂ), p ≠ 0 ∧ ‖p‖ < min ρ₂ 1 := pun_iff.2 ⟨min ρ₂ 1, by positivity, fun p h0 hp => ⟨h0, hp⟩⟩
  have bot2 : zc x = 0 → Tendsto (fun p => Pr (MM n m) (fun k => scx m x k + e2x m x k) p / p ^ (-((m - 1 : ℕ) : ℤ))) (𝓝[≠] (0:ℂ)) (𝓝 (aa m x (-m) / (-((m - 1 : ℕ) : ℤ) : ℤ))) := by
    intro hz
    have hm2' := hm2 hz
    have := Lp_bot (Finset.Icc (-(MM n m)) (MM n m)) (fun i => (scx m x (i - 1) + e2x m x (i - 1)) / i) (K := (-((m - 1 : ℕ) : ℤ))) hMm
      (fun i _ h => by
        rw [hsclo _ (by omega)]; unfold e2x; rw [if_neg (by omega)]; simp)
    refine Eq.subst (motive := fun z => Tendsto _ _ (𝓝 z)) ?_ this
    have e : scx m x (-((m - 1 : ℕ) : ℤ) - 1) = aa m x (-m) := by
      unfold scx; rw [if_neg (by omega), show -((m - 1 : ℕ) : ℤ) - 1 = -m by omega]
    simp only [e]; unfold e2x; rw [if_neg (by omega), add_zero]
  have er2b : zc x = 0 → ∀ᶠ p in 𝓝[≠] (0:ℂ), ‖er₂ p‖ ≤ C₂ := by
    intro hz
    filter_upwards [ev2] with p hp
    exact (h₂ hz p hp.1 (hp.2.trans_le (min_le_left _ _))).2.2.2.2.1.trans (mul_le_of_le_one_right hC₂ (pow_le_one₀ (norm_nonneg _) (hp.2.trans_le (min_le_right _ _)).le))
  have bot2' : zc x = 0 → Tendsto (fun p => H₂ p / p ^ (-((m - 1 : ℕ) : ℤ))) (𝓝[≠] (0:ℂ)) (𝓝 (aa m x (-m) / (-((m - 1 : ℕ) : ℤ) : ℤ))) := by
    intro hz
    have hm2' := hm2 hz
    refine (lead_bot (by omega) (c := c₂) (bot2 hz) (er2b hz)).congr' ?_
    filter_upwards [ev2] with p hp; rw [(h₂ hz p hp.1 (hp.2.trans_le (min_le_left _ _))).2.2.2.1]
  have grow2 : zc x = 0 → Tendsto (fun p => ‖H₂ p‖) (𝓝[≠] (0:ℂ)) atTop := by
    intro hz
    have hm2' := hm2 hz
    refine grow_bot (by omega) (div_ne_zero (aa_bot m x hz) ?_) (bot2' hz)
    exact_mod_cast (by omega : (-((m - 1 : ℕ) : ℤ)) ≠ 0)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, zc x = 0 → ∀ᶠ p in 𝓝[≠] (0:ℂ), 1 ≤ K₂ * ‖phi m x p‖ ∧ ‖deriv (phi m x) p‖ ^ 2 ≤ K₂ * ‖phi m x p‖ ^ 3 ∧ 1 ≤ K₂ * ‖p‖ ^ 4 * ‖phi m x p‖ := by
    by_cases hz : zc x = 0
    · obtain ⟨K, hK0, hK⟩ := bnd_in hm x hz
      refine ⟨K, fun _ => ?_⟩
      filter_upwards [hK, ev2] with p h1 h3
      refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
      have : ‖p‖ ^ (2 * m) ≤ ‖p‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg _) (h3.2.trans_le (min_le_right _ _)).le (by have := hm2 hz; omega)
      gcongr
    · exact ⟨0, fun h => absurd h hz⟩
  obtain ⟨hBE, σ, hσ, s1, s2⟩ := signs hP hPole (bnd_out (by omega) m x) hK₂
    (g₁ := fun p => De (MM n m) (fun k => scx m x k + e1x m x k) p + er₁' p) (ev1.mono fun p hp => ⟨(h₁ p hp).1, (h₁ p hp).2.2.1⟩) grow1
    (g₂ := fun p => De (MM n m) (fun k => scx m x k + e2x m x k) p + er₂' p)
    (fun hz => ev2.mono fun p hp => by
      have := h₂ hz p hp.1 (hp.2.trans_le (min_le_left _ _)); exact ⟨this.1, this.2.2.1⟩) grow2
  refine ⟨hBE, σ, hσ, ⟨er₁', C₁, ?_⟩, fun hz => ⟨er₂', C₂, ?_⟩, ?_⟩
  · filter_upwards [ev1, s1] with p hp hs using ⟨(h₁ p hp).2.2.2.2.2.1, (h₁ p hp).2.1, hs.2⟩
  · filter_upwards [ev2, s2 hz] with p hp hs using ⟨(h₂ hz p hp.1 (hp.2.trans_le (min_le_left _ _))).2.2.2.2.2.1, (h₂ hz p hp.1 (hp.2.trans_le (min_le_left _ _))).2.1, hs.2⟩
  set S := De (MM n m) (scx m x) with hS
  set B := Pr (MM n m) (scx m x) with hB
  have hoff : ∀ p, p ∉ pole x → p ≠ 0 ∨ ∀ k, scx m x k ≠ 0 → 0 ≤ k := by
    intro p hp
    by_cases h0 : p = 0
    · right
      intro k hk
      by_contra hc
      have hz : zc x ≠ 0 := fun h => hp ⟨h0, h⟩
      apply hk; unfold scx; rw [if_neg hc, aa_zero m x k ((zc_pos_iff x).1 hz)]
    · exact Or.inl h0
  have hBS : ∀ p, p ∉ pole x → HasDerivAt B (S p) p := fun p hp => Pr_hasDerivAt _ hsc1 (hoff p hp)
  have hSc : ∀ p, p ∉ pole x → ContinuousAt S p := fun p hp => De_cont _ _ (hoff p hp)
  have nz : ∀ᶠ p in Bornology.cobounded ℂ, p ≠ 0 := Bornology.eventually_ne_cobounded 0
  have topL : ∀ a : ℤ → ℂ, (∀ k : ℤ, (N:ℤ) < k → a k = 0) →
      ∃ A, Tendsto (fun p => Lp (Finset.Icc (-(MM n m)) (MM n m)) (fun i => a (i - 1)) p / p ^ ((N:ℤ) + 1)) (Bornology.cobounded ℂ) (𝓝 A) := fun a h =>
    ⟨_, Lp_top _ _ hMN fun i _ hi => h _ (by omega)⟩
  have R1 : Tendsto (fun R => ∫ p, rho R p * Yd (pole x) u σ B S p) atTop
      (𝓝 (2 * Real.pi * (∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e1x m x (-i - 1)).re)) := by
    have erz : ∀ᶠ p in Bornology.cobounded ℂ, ‖er₁ p‖ ≤ C₁ * ‖p‖ ^ (-(((N:ℤ) + 1) + 1)) := by
      filter_upwards [ev1] with p hp
      have := (h₁ p hp).2.2.2.2.1
      rwa [inv_pow, ← zpow_natCast, ← zpow_neg, show -(((N + 2 : ℕ)) : ℤ) = -(((N:ℤ) + 1) + 1) by push_cast; ring] at this
    refine ring_part (L := Bornology.cobounded ℂ) (eventually_gt_atTop 0) (fun s hs => ?_) (MM n m) (scx m x) (e1x m x) c₁ hsc1 he1 (fun i hi => ?_) (fun i hi => ?_)
      (H := H₁) (g := fun p => De (MM n m) (fun k => scx m x k + e1x m x k) p + er₁' p) (er := er₁) (er' := er₁') nz
      (ev1.mono fun p hp => (h₁ p hp).2.2.2.1) (Eventually.of_forall fun _ => rfl) ?_ (ev1.mono fun p hp => (h₁ p hp).2.2.2.2.2.2) ?_ ?_ ?_
    · obtain ⟨r, hr⟩ := cob_iff.1 (hs : ∀ᶠ p in Bornology.cobounded ℂ, p ∈ s)
      filter_upwards [eventually_gt_atTop r] with R hR p hp _ using hr p (hR.trans_le hp)
    · refine mu_top ?_
      unfold e1x at hi
      by_contra hc
      by_cases h0 : i = 0
      · subst h0; exact hi (by have := he1; unfold e1x at this; simpa using this)
      · exact hi (by rw [if_neg (by omega)])
    · unfold e1x at hi ⊢
      by_cases h0 : i = 0
      · subst h0; exact absurd (by have := he1; unfold e1x at this; simpa using this) hi
      · rw [if_neg]
        intro h; apply hi; rw [if_neg (by omega)]
    · filter_upwards [s1, ev1] with p hp hp1
      refine ⟨hp.1, ?_⟩
      by_cases h : 0 < u p
      · rw [hp.2 h]
      · have h4 : (H₁ p).im = 0 := by
          have h5 := (h₁ p hp1).2.2.1
          have h6 := abs_nonneg (H₁ p).im
          exact abs_eq_zero.1 (by linarith)
        rw [h4]; simp
    · obtain ⟨A, hA⟩ := topL (scx m x) hschi
      exact decay_top hA erz
    · obtain ⟨A, hA⟩ := topL (e1x m x) fun k h => by unfold e1x; rw [if_neg (by omega)]
      exact decay_top hA erz
    · have := decay_top (K := (N:ℤ) + 1) (er := fun p => p * er₁' p) (C := C₁) (by simpa using top1') (by
        filter_upwards [ev1, nz] with p hp hp0
        have h3 := (h₁ p hp).2.2.2.2.2.1
        have hn0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
        rw [norm_mul]
        calc ‖p‖ * ‖er₁' p‖ ≤ ‖p‖ * (C₁ * ‖p‖⁻¹ ^ (N + 3)) := by gcongr
          _ = C₁ * ‖p‖⁻¹ ^ (N + 2) := by rw [show N + 3 = (N + 2) + 1 by ring, pow_succ]; field_simp
          _ = _ := by rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 2)
      refine this.congr fun p => ?_
      ring
  have R2 : zc x = 0 → Tendsto (fun R : ℝ => ∫ p, rho R⁻¹ p * Yd (pole x) u σ B S p) atTop
      (𝓝 (2 * Real.pi * (∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e2x m x (-i - 1)).re)) := by
    intro hz
    have hm2' := hm2 hz
    have ev3 : ∀ᶠ p in 𝓝[≠] (0:ℂ), p ≠ 0 ∧ ‖p‖ < ρ₂ ∧ ‖p‖ ≤ 1 := ev2.mono fun p hp => ⟨hp.1, hp.2.trans_le (min_le_left _ _), (hp.2.trans_le (min_le_right _ _)).le⟩
    have pw : ∀ {p : ℂ} {j : ℕ}, p ≠ 0 → ‖p‖ ≤ 1 → m ≤ j → ‖p‖ ^ j ≤ ‖p‖ ^ (-(-((m - 1 : ℕ) : ℤ)) + 1) := by
      intro p j h0 h1 h2
      rw [show (-(-((m - 1 : ℕ) : ℤ)) + 1) = (m : ℤ) by omega, zpow_natCast]
      exact pow_le_pow_of_le_one (norm_nonneg _) h1 h2
    have erz : ∀ᶠ p in 𝓝[≠] (0:ℂ), ‖er₂ p‖ ≤ C₂ * ‖p‖ ^ (-(-((m - 1 : ℕ) : ℤ)) + 1) := by
      filter_upwards [ev3] with p hp
      exact (h₂ hz p hp.1 hp.2.1).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (pw hp.1 hp.2.2 (by omega)) hC₂)
    have botL : ∀ a : ℤ → ℂ, (∀ k : ℤ, k < -(m:ℤ) → a k = 0) →
      ∃ A, Tendsto (fun p => Lp (Finset.Icc (-(MM n m)) (MM n m)) (fun i => a (i - 1)) p / p ^ (-((m - 1 : ℕ) : ℤ))) (𝓝[≠] (0:ℂ)) (𝓝 A) := fun a h =>
      ⟨_, Lp_bot _ _ hMm fun i _ hi => h _ (by omega)⟩
    have := ring_part (l := 𝓝[>] (0:ℝ)) (L := 𝓝[≠] (0:ℂ)) (w := sw (pole x) u σ) (s := sg (pole x) u σ) (eventually_mem_nhdsWithin) (fun s hs => ?_) (MM n m) (scx m x) (e2x m x) c₂ hsc1 he2 (fun i hi => ?_) (fun i hi => ?_)
      (H := H₂) (g := fun p => De (MM n m) (fun k => scx m x k + e2x m x k) p + er₂' p) (er := er₂) (er' := er₂') self_mem_nhdsWithin
      (ev3.mono fun p hp => (h₂ hz p hp.1 hp.2.1).2.2.2.1) (Eventually.of_forall fun _ => rfl) ?_ (ev3.mono fun p hp => (h₂ hz p hp.1 hp.2.1).2.2.2.2.2.2) ?_ ?_ ?_
    · exact this.comp tendsto_inv_atTop_nhdsGT_zero
    · obtain ⟨r, hr0, hr⟩ := pun_iff.1 (hs : ∀ᶠ p in 𝓝[≠] (0:ℂ), p ∈ s)
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < r / 2 by positivity)] with R hR p hp hp2
      exact hr p (norm_pos_iff.1 (hR.1.trans_le hp)) (by have := hR.2; linarith)
    · refine mu_zero ?_
      unfold e2x at hi
      by_contra hc
      exact hi (by rw [if_neg (by omega)])
    · unfold e2x at hi ⊢
      rw [if_neg]
      intro h; apply hi; rw [if_neg (by omega)]
    · filter_upwards [s2 hz, ev3] with p hp hp1
      refine ⟨hp.1, ?_⟩
      by_cases h : 0 < u p
      · rw [hp.2 h]
      · have h4 : (H₂ p).im = 0 := by
          have h5 := (h₂ hz p hp1.1 hp1.2.1).2.2.1
          have h6 := abs_nonneg (H₂ p).im
          exact abs_eq_zero.1 (by linarith)
        rw [h4]; simp
    · obtain ⟨A, hA⟩ := botL (scx m x) hsclo
      exact decay_bot hA erz
    · obtain ⟨A, hA⟩ := botL (e2x m x) fun k h => by unfold e2x; rw [if_neg (by omega)]
      exact decay_bot hA erz
    · have := decay_bot (er := fun p => p * er₂' p) (C := C₂) (bot2' hz) (by
        filter_upwards [ev3] with p hp
        have h3 := (h₂ hz p hp.1 hp.2.1).2.2.2.2.2.1
        rw [norm_mul]
        calc ‖p‖ * ‖er₂' p‖ ≤ ‖p‖ * (C₂ * ‖p‖ ^ (N + 1)) := by gcongr
          _ = C₂ * ‖p‖ ^ (N + 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pw hp.1 hp.2.2 (by omega)) hC₂)
      refine this.congr fun p => ?_
      ring
  have hcut := fun (R : ℝ) (hR : 2 ≤ R) => cut hP hPole hσ hBS hSc (Pr_meas _ _) (De_meas _ _) hR
  have hlim : Tendsto (fun R : ℝ => ∫ p, (eo R p - (if zc x = 0 then 1 else 0) * eo R⁻¹ p) * Fd m x σ p) atTop (𝓝 (2 * Real.pi * (A0 m x).re)) := by
    have hsum := sum_A0 hn hm x
    set T₁ := ∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e1x m x (-i - 1)
    set T₂ := ∑ i ∈ Finset.Icc (-(MM n m)) (MM n m), scx m x (i - 1) / i * e2x m x (-i - 1) with hT₂
    have R2' : Tendsto (fun R : ℝ => (if zc x = 0 then 1 else 0) * ∫ p, rho R⁻¹ p * Yd (pole x) u σ B S p) atTop (𝓝 (2 * Real.pi * T₂.re)) := by
      by_cases hz : zc x = 0
      · simp only [if_pos hz, one_mul]; exact R2 hz
      · have h0 : T₂ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hzz := (zc_pos_iff x).1 hz
          by_cases h : i ≤ 0
          · unfold scx; rw [if_neg (by omega), aa_zero m x _ hzz]; simp
          · unfold e2x; rw [if_neg (by omega), mul_zero]
        simp only [if_neg hz, zero_mul, h0, Complex.zero_re, mul_zero]; exact tendsto_const_nhds
    have := (R1.neg).add R2'
    have e : -(2 * Real.pi * T₁.re) + 2 * Real.pi * T₂.re = 2 * Real.pi * (A0 m x).re := by
      rw [← hsum, Complex.add_re, Complex.neg_re]; ring
    rw [e] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    exact (hcut R hR).2.symm
  have hFm : AEStronglyMeasurable (Fd m x σ) volume :=
    (((De_meas _ _).aestronglyMeasurable.sub (sg_meas hP hσ).1).norm.pow 2)
  exact mono_lim (fun p => by unfold Fd; positivity) hFm (by split_ifs <;> simp) (fun R hR => (hcut R hR).1) hlim

end PLZ1
