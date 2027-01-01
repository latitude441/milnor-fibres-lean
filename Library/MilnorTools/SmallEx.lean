/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PhiDp
public import Library.MilnorTools.OmDSmulLeft

@[expose] public section

/-!
# The existence of a height is carried along near a point (type D)

HAND PROOF. `small_ex`: finitely many positive numbers have a positive lower bound. `Sp_ex`: at a regular point `z` with all `z_k ≠ 0` the numbers `|z_k|`, `|z_k - z_j|`, `|z_k + z_j|` (`j ≠ k`) are positive, so one `R > 0` has all of them `≥ c R`.
`fl_zero`, `fl_ne`: the zero field is flat, and a flat field on a convex open set is fixed by its value at one point (`fl_unique`); so a flat field that is not zero at one point is zero at no point.
`HV_local`: take `R` for `c = 6`, `τ = R²/4`, and a ball round `z₀` of a radius `η` with `η ≤ 1`, `η ≤ R` and `16 (|z₀| + 1) η ≤ τ`. In the ball all points have the separation `3R`, and the squares `z_k²` move by at most `τ/4`. Let `z`, `z'` be two points of the ball. A flat field on the segment from `z` to `z'` satisfies the differential equation that the lemma `transport` needs. Its other hypotheses are estimates: outside the discs `|p² - z'_k²| ≤ τ` no point `p` meets a zero of `φ` along the segment; on the circles round the zeros `|p² - z'_j²|` is large; and a point with `|p² - z'_k²| ≤ τ` has the distance at most `R/2` from `z'_k` or from `-z'_k`. So `transport` moves the height at `z` to a height at `z'`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem small_ex {ι : Type*} [Finite ι] {f : ι → ℝ} (h : ∀ i, 0 < f i) : ∃ ε > 0, ∀ i, ε ≤ f i := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε ≤ f i := eventually_all.2 fun i => by
    filter_upwards [Ioc_mem_nhdsGT (h i)] with ε hε using hε.2
  obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

theorem Sp_ex {z : CV n} (hz : z ∈ RegS n) (h0 : ∀ k, z k ≠ 0) (c : ℝ) (hc : 0 < c) : ∃ R > 0, (∀ k, c * R ≤ ‖z k‖) ∧ ∀ j k, j ≠ k → c * R ≤ ‖z k - z j‖ ∧ c * R ≤ ‖z k + z j‖ := by
  classical
  obtain ⟨e1, h1, h2⟩ := small_ex (f := fun k => ‖z k‖) (fun k => norm_pos_iff.2 (h0 k))
  obtain ⟨e2, h3, h4⟩ := small_ex (f := fun q : Fin n × Fin n => if q.1 = q.2 then 1 else ‖z q.2 - z q.1‖) (fun q => by
    split_ifs with h; exacts [one_pos, norm_pos_iff.2 (hz _ _ h).1])
  obtain ⟨e3, h5, h6⟩ := small_ex (f := fun q : Fin n × Fin n => if q.1 = q.2 then 1 else ‖z q.2 + z q.1‖) (fun q => by
    split_ifs with h; exacts [one_pos, norm_pos_iff.2 (hz _ _ h).2])
  refine ⟨min e1 (min e2 e3) / c, by positivity, fun k => ?_, fun j k hjk => ⟨?_, ?_⟩⟩
  · rw [mul_div_cancel₀ _ hc.ne']; exact (min_le_left _ _).trans (h2 k)
  · rw [mul_div_cancel₀ _ hc.ne']; have := h4 (j, k); simp only [if_neg hjk] at this
    exact (min_le_right _ _).trans ((min_le_left _ _).trans this)
  · rw [mul_div_cancel₀ _ hc.ne']; have := h6 (j, k); simp only [if_neg hjk] at this
    exact (min_le_right _ _).trans ((min_le_right _ _).trans this)

theorem fl_zero (σ : ℂ) (m : ℕ) (U : Set (CV n)) : IsFl σ m (fun _ => 0) U := fun z _ k => ⟨0, hasFDerivAt_const _ _, fun ξ => by simp [OmD]⟩

theorem fl_ne {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegS n) (h1 : IsFl σ m Φ U)
    {z₀ : CV n} (h0 : z₀ ∈ U) (h : Φ z₀ ≠ 0) {z : CV n} (hz : z ∈ U) : Φ z ≠ 0 := fun h2 =>
  h (fl_unique hU hc hr h1 (fl_zero σ m U) hz h2 h0)

/-- **Real periods are carried along near a point.** -/
theorem HV_local {m : ℕ} (hm : Odd m) {z₀ : CV n} (hz : z₀ ∈ RegS n) (h0 : ∀ k, z₀ k ≠ 0) : ∃ η₁ > 0, ∀ η > 0, η ≤ η₁ → ∀ L : CV n → CV n, IsFl (-1) m L (ball z₀ η) →
    ∀ z ∈ ball z₀ η, ∀ z' ∈ ball z₀ η, L z ≠ 0 → L z' ≠ 0 → HV m z (L z) → HV m z' (L z') := by
  obtain ⟨R, hR, ha, hb⟩ := Sp_ex hz h0 6 (by norm_num)
  set τ := R ^ 2 / 4 with hτ
  set B := ‖z₀‖ + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min 1 (min R (τ / (16 * B))), by positivity, fun η hη0 hη => ?_⟩
  have e1 : η ≤ 1 := hη.trans (min_le_left _ _)
  have e2 : η ≤ R := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : η * (16 * B) ≤ τ := by
    have : η ≤ τ / (16 * B) := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have co : ∀ z ∈ ball z₀ η, ∀ k, ‖z k - z₀ k‖ < η := fun z hz k => by
    rw [mem_ball, dist_eq_norm] at hz; exact (norm_le_pi_norm (z - z₀) k).trans_lt hz
  have hSp : ∀ z ∈ ball z₀ η, Sp R z := fun z hz => by
    have h1 := co z hz
    refine ⟨fun k => ?_, fun j k hjk => ⟨?_, ?_⟩⟩
    · have h2 := norm_sub_norm_le (z₀ k) (z₀ k - z k)
      rw [sub_sub_cancel, norm_sub_rev] at h2
      linarith [h1 k, ha k]
    · have h2 := norm_sub_norm_le (z₀ k - z₀ j) ((z₀ k - z k) - (z₀ j - z j))
      rw [show z₀ k - z₀ j - (z₀ k - z k - (z₀ j - z j)) = z k - z j by ring] at h2
      have h3 := norm_sub_le (z₀ k - z k) (z₀ j - z j)
      rw [norm_sub_rev (z₀ k), norm_sub_rev (z₀ j)] at h3
      linarith [h1 k, h1 j, (hb j k hjk).1]
    · have h2 := norm_sub_norm_le (z₀ k + z₀ j) ((z₀ k - z k) + (z₀ j - z j))
      rw [show z₀ k + z₀ j - (z₀ k - z k + (z₀ j - z j)) = z k + z j by ring] at h2
      have h3 := norm_add_le (z₀ k - z k) (z₀ j - z j)
      rw [norm_sub_rev (z₀ k), norm_sub_rev (z₀ j)] at h3
      linarith [h1 k, h1 j, (hb j k hjk).2]
  have sqd : ∀ z ∈ ball z₀ η, ∀ z' ∈ ball z₀ η, ∀ k, ‖z k ^ 2 - z' k ^ 2‖ ≤ τ / 4 := fun z hz z' hz' k => by
    have h1 := co z hz k
    have h2 := co z' hz' k
    have h3 := norm_le_pi_norm z₀ k
    have h4 : ‖z k‖ ≤ B := by have := norm_sub_norm_le (z k) (z₀ k); linarith
    have h5 : ‖z' k‖ ≤ B := by have := norm_sub_norm_le (z' k) (z₀ k); linarith
    have h6 : ‖z k - z' k‖ ≤ 2 * η := by
      have := norm_sub_le (z k - z₀ k) (z' k - z₀ k)
      rw [sub_sub_sub_cancel_right] at this; linarith
    rw [show z k ^ 2 - z' k ^ 2 = (z k - z' k) * (z k + z' k) by ring, norm_mul]
    calc _ ≤ 2 * η * (B + B) := mul_le_mul h6 ((norm_add_le _ _).trans (add_le_add h4 h5)) (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  intro L hL z hzb z' hzb' hl0 hl1 hH
  let ζ : ℝ → CV n := fun t => z + (t : ℂ) • (z' - z)
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1, ζ t ∈ ball z₀ η := fun t ht => line_mem (convex_ball _ _) hzb hzb' ht
  have ζ0 : ζ 0 = z := by simp [ζ]
  have ζ1 : ζ 1 = z' := by simp [ζ]
  have hpos : ∀ w ∈ ball z₀ η, w ∈ RegS n := fun w hw j k hjk => by
    obtain ⟨h1, h2⟩ := (hSp w hw).b j k hjk
    exact ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1), norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h2)⟩
  have Hs : Seg m ζ (fun t => L (ζ t)) (z' - z) := by
    refine ⟨fun t _ k => (hasDerivAt_pi.1 (hasDerivAt_line z z' t)) k, fun t ht k => ?_, fun t ht => hpos _ (hζ t ht)⟩
    have := hL.along (hζ t ht) (hasDerivAt_line z z' t) k
    rwa [neg_one_mul] at this
  let K : Set ℂ := {p | p ≠ 0 ∧ ∀ k, τ < ‖p ^ 2 - z' k ^ 2‖}
  have hK : IsOpen K := by
    have : K = {p | p ≠ 0} ∩ ⋂ k, {p | τ < ‖p ^ 2 - z' k ^ 2‖} := by ext; simp [K]
    rw [this]
    exact isOpen_ne.inter (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop))
  have S1 := hSp z' hzb'
  have hτ0 : 0 < τ := by positivity
  have key := transport hm (Real.sqrt_pos.2 hR) (Real.sq_sqrt hR.le).symm Hs (by rw [ζ0]; exact hSp z hzb) (by rw [ζ1]; exact S1) hK (fun p hp t ht => ?_)
    (fun ζ' k hk p h1 h2 => ?_) (fun p hp hpK => ?_) (by simp only [ζ0]; exact hl0) (by simp only [ζ1]; exact hl1) (by simp only [ζ0]; exact hH)
  · simpa only [ζ1] using key
  · refine ⟨hp.1, fun k => ?_⟩
    have h1 := sqd _ (hζ t ht) z hzb k
    have h2 := sqd z' hzb' z hzb k
    have h3 := hp.2 k
    have h4 := norm_sub_norm_le (p ^ 2 - z' k ^ 2) (z k ^ 2 - z' k ^ 2)
    rw [show p ^ 2 - z' k ^ 2 - (z k ^ 2 - z' k ^ 2) = p ^ 2 - z k ^ 2 by ring, norm_sub_rev (z k ^ 2)] at h4
    rw [ζ0]
    linarith
  · rw [ζ1] at hk
    obtain ⟨s, hs, hζ'⟩ := sgn_of_sq hk
    have hζn : 3 * R ≤ ‖ζ'‖ := by
      have : ‖ζ'‖ = ‖z' k‖ := by rw [hζ', norm_mul]; rcases hs with rfl | rfl <;> simp
      rw [this]; exact S1.a k
    refine ⟨fun h => by rw [h, zero_sub, norm_neg] at h2; linarith, fun j => ?_⟩
    have far : ∀ t : ℂ, (t = 1 ∨ t = -1) → s * z' k ≠ t * z' j → 2 * R ≤ ‖p - t * z' j‖ := fun t ht hne => by
      rcases S1.pair hR hs ht k j with h | h
      · exact (hne h).elim
      · have h3 := norm_sub_norm_le (ζ' - t * z' j) (ζ' - p)
        rw [sub_sub_sub_cancel_left, norm_sub_rev ζ' p, hζ'] at h3
        rw [hζ'] at h2
        linarith
    have hall : ∀ t : ℂ, (t = 1 ∨ t = -1) → R / 2 ≤ ‖p - t * z' j‖ := fun t ht => by
      by_cases h : s * z' k = t * z' j
      · rw [← h, ← hζ']; exact h1.le
      · linarith [far t ht h]
    have h5 : ‖p ^ 2 - z' j ^ 2‖ = ‖p - 1 * z' j‖ * ‖p - (-1) * z' j‖ := by rw [← norm_mul]; congr 1; ring
    rw [h5]
    by_cases h : s * z' k = 1 * z' j
    · have h6 : s * z' k ≠ (-1) * z' j := fun h7 => by
        rw [h] at h7
        have h8 : z' j = 0 := by linear_combination (1 / 2 : ℂ) * h7
        have := S1.a j; rw [h8, norm_zero] at this; linarith
      have := mul_le_mul (hall 1 (Or.inl rfl)) (far (-1) (Or.inr rfl) h6) (by positivity) (norm_nonneg _)
      nlinarith
    · have := mul_le_mul (far 1 (Or.inl rfl) h) (hall (-1) (Or.inr rfl)) (by positivity) (norm_nonneg _)
      nlinarith
  · rw [ζ1]
    have h1 : ∃ k, ‖p ^ 2 - z' k ^ 2‖ ≤ τ := by
      by_contra h; push Not at h; exact hpK ⟨hp, h⟩
    obtain ⟨k, hk⟩ := h1
    have h5 : ‖p ^ 2 - z' k ^ 2‖ = ‖p - z' k‖ * ‖p - -z' k‖ := by rw [← norm_mul]; congr 1; ring
    by_cases h : ‖p - z' k‖ ≤ R / 2
    · exact ⟨z' k, k, rfl, h⟩
    · refine ⟨-z' k, k, by ring, ?_⟩
      by_contra h'
      push Not at h h'
      have := mul_lt_mul'' h h' (by positivity) (by positivity)
      rw [← h5] at this; rw [hτ] at hk; nlinarith

end DNPOS
