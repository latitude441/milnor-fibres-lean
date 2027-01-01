/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SmallEx

@[expose] public section

/-!
# Real periods are carried along a convex set of regular points

HAND PROOF. `RegS n` is the set of the `z ∈ ℂⁿ` with `z_k ≠ ± z_j` for `j ≠ k`. It is a finite intersection of sets where a continuous function is not `0`, so it is open (`isOpen_RegS`).
`HV_convex`: let `m` be odd, `U ⊆ RegS n` open and convex, and `L` a field on `U` without zeros that solves the flat equation `IsFl (-1) m`. If `L(z₀)` has real periods (`HV`) at one point `z₀ ∈ U` with all coordinates different from `0`, then `L(z)` has real periods at
each `z ∈ U` with all coordinates different from `0`. Proof. For real `s` take the path `γ_s(t) = z₀ + (t + i s t(1 - t)) (z - z₀)`, `0 ≤ t ≤ 1`, from `z₀` to `z`. (1) `γ_0` is the segment, which is in `U`; as `[0,1]` is compact and `U` is open, `γ_s` is in `U` for all small `s`.
(2) The `k`-th coordinate of `γ_s(t)` is `0` only if `t + i s t(1 - t) = μ_k` with `μ_k = -z₀,k / (z_k - z₀,k)`. Then `t = Re μ_k` and `s = Im μ_k / (Re μ_k (1 - Re μ_k))`; here `t ≠ 0, 1` because the end points have no zero coordinate. So each `k` excludes at most one `s`, and there is a small
`s > 0` for which no coordinate is `0` on the path (`ne_right`). (3) Near each point of this path the property `HV` at one point gives it at each other point, by the local statement `HV_local`. The interval `[0,1]` is connected, so the property goes from `γ_s(0) = z₀` to `γ_s(1) = z`.

FIDELITY. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem isOpen_RegS : IsOpen (RegS n) := by
  have : RegS n = ⋂ j, ⋂ k, {z : CV n | j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0} := by ext; simp [RegS]
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ?_
  by_cases h : j = k
  · simp [h]
  · have : {z : CV n | j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0} = {z | z k - z j ≠ 0} ∩ {z | z k + z j ≠ 0} := by ext; simp [h]
    rw [this]
    exact (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)

theorem ne_right (c : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≠ c := by
  rcases le_or_gt c 0 with h | h
  · filter_upwards [self_mem_nhdsWithin] with s hs using (lt_of_le_of_lt h hs).ne'
  · filter_upwards [Ioo_mem_nhdsGT h] with s hs using hs.2.ne

/-- the property that all real periods hold on `U` -/
def HVon (m : ℕ) (L : CV n → CV n) (U : Set (CV n)) : Prop := ∀ z ∈ U, (∀ k, z k ≠ 0) → HV m z (L z)

/-- **Propagation of real periods on a convex set.** -/
theorem HV_convex {m : ℕ} (hm : Odd m) {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegS n) {L : CV n → CV n} (hL : IsFl (-1) m L U)
    (hL0 : ∀ z ∈ U, L z ≠ 0) {z₀ : CV n} (h0 : z₀ ∈ U) (h1 : ∀ k, z₀ k ≠ 0) (H : HV m z₀ (L z₀)) : HVon m L U := by
  intro z hz hz0
  let γ : ℝ → ℝ → CV n := fun s t => z₀ + ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * Complex.I) • (z - z₀)
  have hγc : Continuous fun q : ℝ × ℝ => γ q.1 q.2 := by fun_prop
  have hin : ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, γ s t ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun s t => γ s t ∈ U) fun t ht => ?_
    refine hγc.continuousAt.eventually_mem (hU.mem_nhds ?_)
    have := line_mem hc h0 hz ht
    simpa [γ] using this
  have hav : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, γ s t k ≠ 0 := by
    refine eventually_all.2 fun k => ?_
    let μ : ℂ := -(z₀ k) / (z k - z₀ k)
    filter_upwards [ne_right (μ.im / (μ.re * (1 - μ.re)))] with s hs t ht h3
    have h4 : z₀ k + ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * Complex.I) * (z k - z₀ k) = 0 := h3
    by_cases hd : z k - z₀ k = 0
    · rw [hd, mul_zero, add_zero] at h4; exact h1 k h4
    have h5 : ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * Complex.I) = μ := by
      simp only [μ]; rw [eq_div_iff hd]; linear_combination h4
    have h6 : μ.re = t := by rw [← h5]; simp
    have h7 : μ.im = s * (t * (1 - t)) := by rw [← h5]; simp
    have ht0 : t ≠ 0 := by rintro rfl; simp at h4; exact h1 k h4
    have ht1 : 1 - t ≠ 0 := fun h => by
      have : t = 1 := by linarith
      subst this; simp at h4; exact hz0 k h4
    apply hs
    rw [h6, h7]; field_simp
  obtain ⟨s, h2, h3⟩ := ((hin.filter_mono nhdsWithin_le_nhds).and hav).exists
  have hγs : Continuous (γ s) := hγc.comp (by fun_prop : Continuous fun t : ℝ => (s, t))
  have key := isPreconnected_Icc.induction₂' (s := Icc (0 : ℝ) 1) (fun t t' => HV m (γ s t) (L (γ s t)) → HV m (γ s t') (L (γ s t'))) (fun t ht => ?_)
    (fun a b c _ _ _ h5 h6 h7 => h6 (h5 h7)) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · have e0 : γ s 0 = z₀ := by simp [γ]
    have e1 : γ s 1 = z := by simp [γ]
    simp only [e0, e1] at key
    exact key H
  · obtain ⟨η, hη, h4⟩ := HV_local hm (hr (h2 t ht)) (fun k => h3 k t ht)
    obtain ⟨η', hη', h5⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (h2 t ht))
    set η₂ := min η η' with hη₂d
    have hη₂ : 0 < η₂ := lt_min hη hη'
    have hsub : ball (γ s t) η₂ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans h5
    have hloc : ∀ a ∈ ball (γ s t) η₂, ∀ b ∈ ball (γ s t) η₂, HV m a (L a) → HV m b (L b) := fun a ha b hb hH =>
      h4 η₂ hη₂ (min_le_left _ _) L (hL.mono hsub) a ha b hb (hL0 _ (hsub ha)) (hL0 _ (hsub hb)) hH
    have h7 : ∀ᶠ t' in 𝓝[Icc 0 1] t, γ s t' ∈ ball (γ s t) η₂ := (hγs.continuousAt.eventually_mem (ball_mem_nhds _ hη₂)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h7] with t' h8
    exact ⟨hloc _ (mem_ball_self hη₂) _ h8, hloc _ h8 _ (mem_ball_self hη₂)⟩

end DNPOS
