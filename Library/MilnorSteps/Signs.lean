/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.TendstoInvCob

@[expose] public section

/-!
# The signs of a potential, from its behaviour at infinity and at a pole at 0

HAND PROOF. `u` is a potential of `φ`, and near `∞`, and near 0 if 0 is a pole, `u = |Im H|` with a primitive `H` of a branch of the root, `|H| → ∞`. Choose the radii `ρ₂ < ρ₁` so that the bounds and the formulas hold for `|p| > ρ₁` and for `0 < |p| < ρ₂`. The rest `K₀` of the plane, `|p| ≤ ρ₁` (and `|p| ≥ ρ₂` at a pole), is compact without poles. (1) `Bnd`: on `K₀ ∩ {u ≥ c}` the function `φ` is continuous and not 0, so `|φ|` has a positive lower bound and `|φ'|` an upper bound; outside `K₀` use the given bounds. (2) `Ends`: `u` is bounded on `K₀`, so points with large `u` are in the two end
regions; and near the boundary of the end regions `|H|` is bounded, so points with large `|H|` stay inside. (3) So the theorem on the signs applies (`exists_sign`): there is a locally constant sign `σ = ± 1` on `{u > 0}` with `σ u = Im H` far out. As `|H| → ∞`, this holds near `∞` and near the pole, and the derivative gives the statement for the branches.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

/-- the signs, from the behaviour at the ends -/
theorem signs {φ : ℂ → ℂ} {Pole : Set ℂ} {u : ℂ → ℝ} (hP : Pot φ Pole u) {hole : Prop} (hPole : ∀ p, p ∈ Pole ↔ p = 0 ∧ hole)
    {K₁ : ℝ} (b1 : ∀ᶠ p in Bornology.cobounded ℂ, 1 ≤ K₁ * ‖φ p‖ ∧ ‖deriv φ p‖ ^ 2 ≤ K₁ * ‖φ p‖ ^ 3)
    {K₂ : ℝ} (b2 : hole → ∀ᶠ p in 𝓝[≠] (0:ℂ), 1 ≤ K₂ * ‖φ p‖ ∧ ‖deriv φ p‖ ^ 2 ≤ K₂ * ‖φ p‖ ^ 3 ∧ 1 ≤ K₂ * ‖p‖ ^ 4 * ‖φ p‖)
    {H₁ g₁ : ℂ → ℂ} (d1 : ∀ᶠ p in Bornology.cobounded ℂ, HasDerivAt H₁ (g₁ p) p ∧ u p = |(H₁ p).im|)
    (t1 : Tendsto (fun p => ‖H₁ p‖) (Bornology.cobounded ℂ) atTop)
    {H₂ g₂ : ℂ → ℂ} (d2 : hole → ∀ᶠ p in 𝓝[≠] (0:ℂ), HasDerivAt H₂ (g₂ p) p ∧ u p = |(H₂ p).im|)
    (t2 : hole → Tendsto (fun p => ‖H₂ p‖) (𝓝[≠] (0:ℂ)) atTop) :
    (Bnd φ Pole u ∧ ∃ (ρ₁ ρ₂ M₀ M₁ : ℝ) (H : ℂ → ℂ), 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ Ends Pole u {p | ρ₁ < ‖p‖ ∨ (hole ∧ p ≠ 0 ∧ ‖p‖ < ρ₂)} H M₀ M₁ ∧
      Tendsto (fun p => ‖H p‖) (Bornology.cobounded ℂ) atTop ∧ (hole → Tendsto (fun p => ‖H p‖) (𝓝[≠] (0:ℂ)) atTop)) ∧
    ∃ σ : ℂ → ℝ, (∀ p ∈ Up Pole u, (σ p = 1 ∨ σ p = -1) ∧ ∀ᶠ q in 𝓝 p, σ q = σ p) ∧
      (∀ᶠ p in Bornology.cobounded ℂ, sw Pole u σ p = (H₁ p).im ∧ (0 < u p → sg Pole u σ p = g₁ p)) ∧
      (hole → ∀ᶠ p in 𝓝[≠] (0:ℂ), sw Pole u σ p = (H₂ p).im ∧ (0 < u p → sg Pole u σ p = g₂ p)) := by
  classical
  obtain ⟨R, hR⟩ := cob_iff.1 (b1.and d1)
  obtain ⟨r, hr, hr2⟩ : ∃ r > 0, hole → ∀ p : ℂ, p ≠ 0 → ‖p‖ < r → (1 ≤ K₂ * ‖φ p‖ ∧ ‖deriv φ p‖ ^ 2 ≤ K₂ * ‖φ p‖ ^ 3 ∧ 1 ≤ K₂ * ‖p‖ ^ 4 * ‖φ p‖) ∧
      HasDerivAt H₂ (g₂ p) p ∧ u p = |(H₂ p).im| := by
    by_cases h : hole
    · obtain ⟨r, hr, h1⟩ := pun_iff.1 ((b2 h).and (d2 h)); exact ⟨r, hr, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  set ρ₁ := max R 1 + r + 1 with hρ₁
  have hρR : R < ρ₁ := by have := le_max_left R 1; linarith
  have hρ1 : 1 < ρ₁ := by have := le_max_right R 1; linarith
  set ρ₂ := r / 2 with hρ₂
  have hρ20 : 0 < ρ₂ := by positivity
  have hρ12 : ρ₂ + 1 < ρ₁ := by have := le_max_right R 1; linarith
  let E : Set ℂ := {p | ρ₁ < ‖p‖ ∨ (hole ∧ p ≠ 0 ∧ ‖p‖ < ρ₂)}
  let H : ℂ → ℂ := fun p => if ρ₁ < ‖p‖ then H₁ p else H₂ p
  let G : ℂ → ℂ := fun p => if ρ₁ < ‖p‖ then g₁ p else g₂ p
  have npole : ∀ p, p ∉ Pole ↔ p ≠ 0 ∨ ¬ hole := fun p => by rw [hPole]; tauto
  let K₀ : Set ℂ := {p | ‖p‖ ≤ ρ₁ ∧ (hole → ρ₂ ≤ ‖p‖)}
  have hK₀ : IsCompact K₀ := by
    refine (isCompact_closedBall (0:ℂ) ρ₁).of_isClosed_subset ?_ fun p hp => mem_closedBall_zero_iff.2 hp.1
    by_cases h : hole
    · simp only [K₀, h, true_imp_iff]
      exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const continuous_norm)
    · simp only [K₀, h, false_imp_iff, and_true]
      exact isClosed_le continuous_norm continuous_const
  have hK₀P : ∀ p ∈ K₀, p ∉ Pole := by
    intro p hp h
    obtain ⟨h1, h2⟩ := (hPole p).1 h
    have := hp.2 h2; rw [h1, norm_zero] at this; linarith
  have hcover : ∀ p, p ∉ Pole → p ∉ E → p ∈ K₀ := by
    intro p hp hE
    simp only [E, mem_setOf_eq, not_or, not_and, not_lt] at hE
    exact ⟨hE.1, fun h => hE.2 h (((npole p).1 hp).resolve_right (not_not.2 h))⟩
  have hHd : ∀ p ∈ E, HasDerivAt H (G p) p ∧ u p = |(H p).im| := by
    rintro p (hp | ⟨h1, h2, h3⟩)
    · have h4 := hR p (hρR.trans hp)
      have e : H =ᶠ[𝓝 p] H₁ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
        exact if_pos hq
      simp only [G, if_pos hp]
      exact ⟨h4.2.1.congr_of_eventuallyEq e, by rw [e.self_of_nhds]; exact h4.2.2⟩
    · have hn : ¬ ρ₁ < ‖p‖ := by linarith
      have h4 := (hr2 h1 p h2 (by linarith)).2
      have e : H =ᶠ[𝓝 p] H₂ := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h3] with q hq
        have hq' : ‖q‖ < ρ₂ := hq
        exact if_neg (by linarith)
      simp only [G, if_neg hn]
      exact ⟨h4.1.congr_of_eventuallyEq e, by rw [e.self_of_nhds]; exact h4.2⟩
  have hB : Bnd φ Pole u := by
    constructor
    · intro c hc
      let K₁' : Set ℂ := K₀ ∩ {p | c ≤ u p}
      have huc : ContinuousOn u K₀ := fun p hp => (hP.contAt (hK₀P p hp)).continuousWithinAt
      have hKc : IsCompact K₁' := by
        have := huc.preimage_isClosed_of_isClosed hK₀.isClosed (isClosed_Ici (a := c))
        exact hK₀.of_isClosed_subset this inter_subset_left
      have hne : ∀ p ∈ K₁', φ p ≠ 0 := fun p hp h0 => by
        have h1 := (hP.zero p (hK₀P p hp.1) h0).1
        have h2 : c ≤ u p := hp.2
        linarith
      have hO := hP.closed.isOpen_compl
      have hφd : DifferentiableOn ℂ φ Poleᶜ := fun p hp => (hP.diff p hp).differentiableWithinAt
      have hsub : K₁' ⊆ Poleᶜ := fun p hp => hK₀P p hp.1
      obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuousOn (f := fun p => (φ p)⁻¹)
        (ContinuousOn.inv₀ (hφd.continuousOn.mono hsub) hne)
      obtain ⟨D, hD⟩ := hKc.exists_bound_of_continuousOn (f := deriv φ) ((hφd.deriv hO).continuousOn.mono hsub)
      refine ⟨max K₁ 0 + max K₂ 0 + (max A 0 + (max D 0) ^ 2 * (max A 0) ^ 3), by positivity, fun p hp hu => ?_⟩
      have mono : ∀ {k : ℝ}, 1 ≤ k * ‖φ p‖ ∧ ‖deriv φ p‖ ^ 2 ≤ k * ‖φ p‖ ^ 3 → k ≤ max K₁ 0 + max K₂ 0 + (max A 0 + (max D 0) ^ 2 * (max A 0) ^ 3) →
          1 ≤ (max K₁ 0 + max K₂ 0 + (max A 0 + (max D 0) ^ 2 * (max A 0) ^ 3)) * ‖φ p‖ ∧ ‖deriv φ p‖ ^ 2 ≤ (max K₁ 0 + max K₂ 0 + (max A 0 + (max D 0) ^ 2 * (max A 0) ^ 3)) * ‖φ p‖ ^ 3 := by
        intro k h1 h2
        exact ⟨h1.1.trans (by gcongr), h1.2.trans (by gcongr)⟩
      have z1 := le_max_left K₁ 0; have z2 := le_max_left K₂ 0; have z3 := le_max_right K₁ 0; have z4 := le_max_right K₂ 0
      have z5 : 0 ≤ (max A 0 + (max D 0) ^ 2 * (max A 0) ^ 3) := by positivity
      by_cases hE : p ∈ E
      · rcases hE with h1 | ⟨h1, h2, h3⟩
        · exact mono (hR p (hρR.trans h1)).1 (by linarith)
        · have h4 := (hr2 h1 p h2 (by linarith)).1
          exact mono ⟨h4.1, h4.2.1⟩ (by linarith)
      · have hpK : p ∈ K₁' := ⟨hcover p hp hE, hu⟩
        have h0 := hne p hpK
        have h1 : 0 < ‖φ p‖ := norm_pos_iff.2 h0
        have h2 : ‖φ p‖⁻¹ ≤ max A 0 := by have := hA p hpK; rw [norm_inv] at this; exact this.trans (le_max_left _ _)
        have h3 : ‖deriv φ p‖ ≤ max D 0 := (hD p hpK).trans (le_max_left _ _)
        have h4 : 1 ≤ max A 0 * ‖φ p‖ := by
          have := mul_le_mul_of_nonneg_right h2 h1.le; rwa [inv_mul_cancel₀ h1.ne'] at this
        refine mono (k := max A 0 + (max D 0) ^ 2 * (max A 0) ^ 3) ⟨?_, ?_⟩ (by linarith)
        · have : 0 ≤ (max D 0) ^ 2 * (max A 0) ^ 3 * ‖φ p‖ := by positivity
          rw [add_mul]; linarith
        · have h5 : 1 ≤ (max A 0 * ‖φ p‖) ^ 3 := one_le_pow₀ h4
          have h6 : 0 ≤ max A 0 * ‖φ p‖ ^ 3 := by positivity
          calc ‖deriv φ p‖ ^ 2 ≤ (max D 0) ^ 2 := by gcongr
            _ ≤ (max D 0) ^ 2 * (max A 0 * ‖φ p‖) ^ 3 := le_mul_of_one_le_right (by positivity) h5
            _ = (max D 0) ^ 2 * (max A 0) ^ 3 * ‖φ p‖ ^ 3 := by ring
            _ ≤ _ := by rw [add_mul]; linarith
    · intro q hq
      obtain ⟨h1, h2⟩ := (hPole q).1 hq
      subst h1
      refine ⟨max K₂ 0, le_max_right _ _, ?_⟩
      filter_upwards [ball_mem_nhds (0:ℂ) hr] with p hp hp0
      have := (hr2 h2 p hp0 (by simpa using hp)).1.2.2
      rw [sub_zero]
      exact this.trans (by gcongr; exact le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := hK₀.exists_bound_of_continuousOn (f := u) (fun p hp => (hP.contAt (hK₀P p hp)).continuousWithinAt)
  have cA₁ : IsCompact {p : ℂ | ρ₁ ≤ ‖p‖ ∧ ‖p‖ ≤ ρ₁ + 1} :=
    (isCompact_closedBall (0:ℂ) (ρ₁ + 1)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun p hp => mem_closedBall_zero_iff.2 hp.2)
  obtain ⟨N₁, hN₁⟩ := cA₁.exists_bound_of_continuousOn (f := H₁) (fun p hp =>
    (hR p (hρR.trans_le hp.1)).2.1.continuousAt.continuousWithinAt)
  have cA₂ : IsCompact {p : ℂ | ρ₂ / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ ρ₂} :=
    (isCompact_closedBall (0:ℂ) ρ₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun p hp => mem_closedBall_zero_iff.2 hp.2
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℝ, hole → ∀ p : ℂ, (ρ₂ / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ ρ₂) → ‖H₂ p‖ ≤ N₂ := by
    by_cases h : hole
    · obtain ⟨N₂, h2⟩ := cA₂.exists_bound_of_continuousOn (f := H₂) (fun (p : ℂ) (hp : ρ₂ / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ ρ₂) =>
        (hr2 h p (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hp.1)) (by have := hp.2; linarith)).2.1.continuousAt.continuousWithinAt)
      exact ⟨N₂, fun _ => h2⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  set M₁ := |N₁| + |N₂| + 1 with hM₁
  have hEnds : Ends Pole u E H (|M₀| + 1) M₁ := by
    refine ⟨?_, ?_, fun p hp => ⟨_, (hHd p hp).1⟩, fun p hp => (hHd p hp).2, by positivity, ?_, ?_⟩
    · have o1 : IsOpen {p : ℂ | ρ₁ < ‖p‖} := isOpen_lt continuous_const continuous_norm
      refine o1.union (s₂ := {p : ℂ | hole ∧ p ≠ 0 ∧ ‖p‖ < ρ₂}) ?_
      by_cases h : hole
      · simp only [h, true_and]; exact isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
      · simp only [h, false_and]; exact isOpen_const
    · rintro p (hp | hp) h
      · have := ((hPole p).1 h).1; rw [this, norm_zero] at hp; linarith
      · exact hp.2.1 ((hPole p).1 h).1
    · intro p hp hu
      by_contra hE
      have h1 := hM₀ p (hcover p hp hE)
      rw [Real.norm_eq_abs] at h1
      have := le_abs_self (u p); have := le_abs_self M₀; linarith
    · intro p hp hcl
      by_contra hE
      have hpK := hcover p hp hE
      obtain ⟨q, ⟨hqE, hqM⟩, hqd⟩ := Metric.mem_closure_iff.1 hcl (min 1 (ρ₂ / 2)) (by positivity)
      have hd1 : ‖p - q‖ < 1 := by rw [← dist_eq_norm]; exact hqd.trans_le (min_le_left _ _)
      have hd2 : ‖p - q‖ < ρ₂ / 2 := by rw [← dist_eq_norm]; exact hqd.trans_le (min_le_right _ _)
      have n1 : ‖q‖ ≤ ‖p‖ + ‖p - q‖ := by
        have := norm_sub_le p (p - q); rwa [sub_sub_cancel] at this
      have n2 : ‖p‖ ≤ ‖q‖ + ‖p - q‖ := by
        have := norm_add_le q (p - q); rwa [add_sub_cancel] at this
      have a1 := le_abs_self N₁; have a2 := le_abs_self N₂; have a3 := abs_nonneg N₁; have a4 := abs_nonneg N₂
      have hqM' : M₁ ≤ ‖H q‖ := hqM
      rcases hqE with h1 | ⟨h1, h2, h3⟩
      · simp only [H, if_pos h1] at hqM'
        have := hN₁ q ⟨h1.le, by have := hpK.1; linarith⟩
        linarith
      · have hn : ¬ ρ₁ < ‖q‖ := by linarith
        simp only [H, if_neg hn] at hqM'
        have := hN₂ h1 q ⟨by have := hpK.2 h1; linarith, h3.le⟩
        linarith
  obtain ⟨σ, hσ, hσ2⟩ := exists_sign hP hB hEnds
  have fin : ∀ p ∈ E, M₁ + (|M₀| + 1) ≤ ‖H p‖ → sw Pole u σ p = (H p).im ∧ (0 < u p → sg Pole u σ p = G p) := by
    intro p hp hM
    have hnp := hEnds.sub p hp
    by_cases h : 0 < u p
    · have hU : p ∈ Up Pole u := ⟨hnp, h⟩
      have h1 := hσ2 p hp h hM
      refine ⟨by rw [sw, if_pos hU]; exact h1, fun _ => ?_⟩
      obtain ⟨e, he, h2, h3⟩ := hEnds.deriv_eq hP hp h
      have he2 : e = σ p := mul_right_cancel₀ h.ne' (h2.trans h1.symm)
      rw [sg, if_pos hU, ← he2]
      exact h3.unique (hHd p hp).1
    · have hU : p ∉ Up Pole u := fun hh => h hh.2
      have h0 : u p = 0 := le_antisymm (not_lt.1 h) (hP.nonneg hnp)
      refine ⟨?_, fun h' => absurd h' h⟩
      rw [sw, if_neg hU]
      have := (hHd p hp).2; rw [h0] at this; exact (abs_eq_zero.1 this.symm).symm
  refine ⟨⟨hB, ρ₁, ρ₂, _, _, H, hρ20, by linarith, hEnds, ?_, fun hh => ?_⟩, σ, hσ, ?_, fun hh => ?_⟩
  · refine t1.congr' ?_
    filter_upwards [cob_iff.2 ⟨ρ₁, fun p hp => hp⟩] with p h1
    simp only [H, if_pos h1]
  · refine (t2 hh).congr' ?_
    filter_upwards [pun_iff.2 ⟨ρ₂, hρ20, fun p h0 hp => hp⟩] with p h1
    have hn : ¬ ρ₁ < ‖p‖ := by linarith
    simp only [H, if_neg hn]
  · filter_upwards [cob_iff.2 ⟨ρ₁, fun p hp => hp⟩, t1.eventually (eventually_ge_atTop (M₁ + (|M₀| + 1)))] with p h1 h2
    have := fin p (Or.inl h1) (by simp only [H, if_pos h1]; exact h2)
    simpa only [H, G, if_pos h1] using this
  · filter_upwards [pun_iff.2 ⟨ρ₂, hρ20, fun p h0 hp => (⟨h0, hp⟩ : p ≠ 0 ∧ ‖p‖ < ρ₂)⟩, (t2 hh).eventually (eventually_ge_atTop (M₁ + (|M₀| + 1)))] with p h1 h2
    have hn : ¬ ρ₁ < ‖p‖ := by have := h1.2; linarith
    have := fin p (Or.inr ⟨hh, h1⟩) (by simp only [H, if_neg hn]; exact h2)
    simpa only [H, G, if_neg hn] using this

end PLZ1
