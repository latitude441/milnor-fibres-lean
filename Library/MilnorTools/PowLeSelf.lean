/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SlopeStar

@[expose] public section

/-!
# Bounds along the extremal ray at a branch point

HAND PROOF. `φ_z(q) = ∏_k (q² - z_k²)^m / q^(2m)`. `Ray x v z k₀` says: for small `s > 0` the coordinates of `z(s)` are `x_k + s v_k`; only the coordinate `k₀`, and only if `x_(k₀) = v_(k₀) = 0`, can be another number of size at most `s²`; and no
coordinate of `z(s)` is `0`. So `z(s) → x` (`Ray.lim`). `Ext m z ζ` says: there are a direction `u` with `|u| = 1` and numbers `b ≥ 0`, `ρ > 0`, `D ≥ 0` such that for all small `s` the point `ζ + s b u` is a branch point of `φ_(z(s))`, and for
`s b < t ≤ ρ` the point `q = ζ + t u` is not `0`, is no branch point, and has `|φ(q)| ≤ D (t - s b)` and `|z_k| / |q² - z_k²| ≤ D / (t - s b)`.
(1) `box`: by continuity all the numbers `|q|`, `|z_k|`, `|q² - z_k²|` have common upper bounds near `(ζ, x)`, and those that are not `0` at `(ζ, x)` have a common lower bound `1/M`.
(2) `ext_ne`, `ζ ≠ 0`. Among the `k` with `ζ² = x_k²`, that is `ζ = σ_k x_k` with `σ_k = ± 1`, take the index `i` with the largest `|v_i|`. Put `b = |v_i|` and let `u` be the direction of `σ_i v_i`. Then `ζ + s b u = σ_i z_i(s)`. For each such `k`,
`|q - σ_k z_k| = |t u - s σ_k v_k| ≥ t - s b`, and the other factor `|q + σ_k z_k|` is at least `1/M`. For the other `k` the difference is at least `1/M`. This gives the lower bound for all `|q² - z_k²|`, and so the second estimate. For the first
estimate, the factor of `i` is at most `2M (t - s b)`, the other factors are bounded, and `σ^m ≤ σ` for `0 ≤ σ ≤ 1` (`pow_le_self`, `prod_two`).
(3) `ext_zero`, `ζ = 0`, with two different indices `j₁, j₂` with `x_(j₁) = x_(j₂) = 0`. Take `i` with the largest `|v_i|` among the `k` with `x_k = 0`; `v_i ≠ 0`, because one of the two indices is not `k₀` and its coordinate of `z(s)` is not `0`. For
these `k`, `|z_k(s)| ≤ s b`, so `|q² - z_k²| ≥ t² - (s b)² ≥ (t - s b) t`. In `φ` the two factors of `i` and of a second index `j` with `x_j = 0` are at most `(2 t (t - s b))^m` and `(2 t²)^m`; together they cancel the denominator `t^(2m)`.

FIDELITY. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

/-- The points near the end of the path. -/
structure Ray (x v : Fin n → ℂ) (z : ℝ → Fin n → ℂ) (k₀ : Fin n) : Prop where
  a : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, k ≠ k₀ → z s k = x k + s * v k
  b : ∀ᶠ s : ℝ in 𝓝[>] 0, z s k₀ = x k₀ + s * v k₀ ∨ (x k₀ = 0 ∧ v k₀ = 0 ∧ ‖z s k₀‖ ≤ s ^ 2)
  ne : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, z s k ≠ 0

theorem Ray.lim {x v : Fin n → ℂ} {z : ℝ → Fin n → ℂ} {k₀ : Fin n} (H : Ray x v z k₀) : Tendsto z (𝓝[>] 0) (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro k
  have h1 : Tendsto (fun s : ℝ => x k + (s : ℂ) * v k) (𝓝[>] 0) (𝓝 (x k)) := by
    have : Continuous fun s : ℝ => x k + (s : ℂ) * v k := by fun_prop
    have h4 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  by_cases hk : k = k₀
  · subst hk
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    have h2 : Tendsto (fun s : ℝ => ‖x k + (s : ℂ) * v k - x k‖ + s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have := (continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).tendsto 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using h1.add h3
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [H.b] with s hs
    rcases hs with hs | ⟨hx, hv, hs⟩
    · rw [hs]; exact le_add_of_nonneg_right (sq_nonneg s)
    · rw [hx, sub_zero]; exact hs.trans (le_add_of_nonneg_left (norm_nonneg _))
  · exact h1.congr' (H.a.mono fun s hs => (hs k hk).symm)

theorem phi_norm (m : ℕ) (z : Fin n → ℂ) (q : ℂ) : ‖phi m z q‖ = (∏ k, ‖q ^ 2 - z k ^ 2‖ ^ m) / ‖q‖ ^ (2 * m) := by
  unfold phi; rw [norm_div, norm_prod, norm_pow]; simp only [norm_pow]

theorem dir_of (b : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ b = ‖b‖ * u := by
  by_cases hb : b = 0
  · exact ⟨1, by simp, by simp [hb]⟩
  · have h1 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hb).ne'
    refine ⟨b / ‖b‖, ?_, by field_simp⟩
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_pos_iff.2 hb).ne']

/-- uniform bounds near `(ζ, x)` -/
theorem box (x : Fin n → ℂ) (ζ : ℂ) : ∃ M ≥ 1, ∃ ρ > 0, ∀ (q : ℂ) (z : Fin n → ℂ), ‖q - ζ‖ < ρ → (∀ k, ‖z k - x k‖ < ρ) → ‖q‖ ≤ M ∧ (∀ k, ‖z k‖ ≤ M) ∧ (∀ k, ‖q ^ 2 - z k ^ 2‖ ≤ M) ∧
    (∀ k, ζ ^ 2 ≠ x k ^ 2 → 1 / M ≤ ‖q ^ 2 - z k ^ 2‖) ∧ (ζ ≠ 0 → 1 / M ≤ ‖q‖) ∧
    ∀ k, ∀ s : ℂ, (s = 1 ∨ s = -1) → ζ = s * x k → ζ ≠ 0 → 1 / M ≤ ‖q + s * z k‖ := by
  let M1 : ℝ := ‖ζ‖ + ‖x‖ + ∑ k, ‖ζ ^ 2 - x k ^ 2‖ + ∑ k, 1 / ‖ζ ^ 2 - x k ^ 2‖ + 1 / ‖ζ‖ + 1
  have s1 : ∀ k, ‖ζ ^ 2 - x k ^ 2‖ ≤ ∑ k, ‖ζ ^ 2 - x k ^ 2‖ := fun k => Finset.single_le_sum (f := fun k => ‖ζ ^ 2 - x k ^ 2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have s2 : ∀ k, 1 / ‖ζ ^ 2 - x k ^ 2‖ ≤ ∑ k, 1 / ‖ζ ^ 2 - x k ^ 2‖ := fun k => Finset.single_le_sum (f := fun k => 1 / ‖ζ ^ 2 - x k ^ 2‖) (fun _ _ => by positivity) (Finset.mem_univ k)
  have p1 : 0 ≤ ∑ k, ‖ζ ^ 2 - x k ^ 2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have p2 : 0 ≤ ∑ k, 1 / ‖ζ ^ 2 - x k ^ 2‖ := Finset.sum_nonneg fun _ _ => by positivity
  have p3 : 0 ≤ 1 / ‖ζ‖ := by positivity
  have hM1 : 1 ≤ M1 := by simp only [M1]; linarith [norm_nonneg ζ, norm_nonneg x]
  have hM0 : 0 < M1 := by linarith
  have low : ∀ a : ℝ, 0 < a → 1 / a ≤ M1 → 1 / (2 * M1) < a := fun a ha h => by
    rw [div_le_iff₀ ha] at h
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hev : ∀ᶠ w : ℂ × (Fin n → ℂ) in 𝓝 (ζ, x), ‖w.1‖ ≤ 2 * M1 ∧ (∀ k, ‖w.2 k‖ ≤ 2 * M1) ∧ (∀ k, ‖w.1 ^ 2 - w.2 k ^ 2‖ ≤ 2 * M1) ∧
      (∀ k, ζ ^ 2 ≠ x k ^ 2 → 1 / (2 * M1) ≤ ‖w.1 ^ 2 - w.2 k ^ 2‖) ∧ (ζ ≠ 0 → 1 / (2 * M1) ≤ ‖w.1‖) ∧
      ∀ k, ∀ s ∈ ({1, -1} : Finset ℂ), ζ = s * x k → ζ ≠ 0 → 1 / (2 * M1) ≤ ‖w.1 + s * w.2 k‖ := by
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))))
    · have : ContinuousAt (fun w : ℂ × (Fin n → ℂ) => ‖w.1‖) (ζ, x) := by fun_prop
      exact (this.eventually (gt_mem_nhds (by simp only [M1]; linarith [norm_nonneg ζ, norm_nonneg x] : ‖ζ‖ < 2 * M1))).mono fun _ h => h.le
    · refine eventually_all.2 fun k => ?_
      have : ContinuousAt (fun w : ℂ × (Fin n → ℂ) => ‖w.2 k‖) (ζ, x) := by fun_prop
      exact (this.eventually (gt_mem_nhds (by have := norm_le_pi_norm x k; simp only [M1]; linarith [norm_nonneg ζ, norm_nonneg x] : ‖x k‖ < 2 * M1))).mono fun _ h => h.le
    · refine eventually_all.2 fun k => ?_
      have : ContinuousAt (fun w : ℂ × (Fin n → ℂ) => ‖w.1 ^ 2 - w.2 k ^ 2‖) (ζ, x) := by fun_prop
      exact (this.eventually (gt_mem_nhds (by have := s1 k; simp only [M1]; linarith [norm_nonneg ζ, norm_nonneg x] : ‖ζ ^ 2 - x k ^ 2‖ < 2 * M1))).mono fun _ h => h.le
    · refine eventually_all.2 fun k => ?_
      by_cases hk : ζ ^ 2 = x k ^ 2
      · exact Eventually.of_forall fun _ h => (h hk).elim
      have : ContinuousAt (fun w : ℂ × (Fin n → ℂ) => ‖w.1 ^ 2 - w.2 k ^ 2‖) (ζ, x) := by fun_prop
      refine (this.eventually (lt_mem_nhds (low _ (norm_pos_iff.2 (sub_ne_zero.2 hk)) ?_))).mono fun _ h _ => h.le
      have := s2 k; simp only [M1]; linarith [norm_nonneg ζ, norm_nonneg x]
    · by_cases hk : ζ = 0
      · exact Eventually.of_forall fun _ h => (h hk).elim
      have : ContinuousAt (fun w : ℂ × (Fin n → ℂ) => ‖w.1‖) (ζ, x) := by fun_prop
      refine (this.eventually (lt_mem_nhds (low _ (norm_pos_iff.2 hk) ?_))).mono fun _ h _ => h.le
      simp only [M1]; linarith [norm_nonneg ζ, norm_nonneg x]
    · refine eventually_all.2 fun k => (Finset.eventually_all _).2 fun s _ => ?_
      by_cases hk : ζ = s * x k ∧ ζ ≠ 0
      · have : ContinuousAt (fun w : ℂ × (Fin n → ℂ) => ‖w.1 + s * w.2 k‖) (ζ, x) := by fun_prop
        refine (this.eventually (lt_mem_nhds (?_ : 1 / (2 * M1) < ‖ζ + s * x k‖))).mono fun _ h _ _ => h.le
        have h1 := norm_pos_iff.2 hk.2
        have h2 : ‖ζ + s * x k‖ = 2 * ‖ζ‖ := by rw [← hk.1, ← two_mul, norm_mul]; simp
        rw [h2]
        have h3 := low _ h1 (by simp only [M1]; linarith [norm_nonneg ζ, norm_nonneg x])
        linarith
      · exact Eventually.of_forall fun _ h1 h2 => (hk ⟨h1, h2⟩).elim
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨2 * M1, by linarith, ρ, hρ, fun q z hq hz => ?_⟩
  have h1 := h (q, z) (by
    rw [← ball_prod_same]; refine ⟨by rw [mem_ball, dist_eq_norm]; exact hq, ?_⟩
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]; exact hz)
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, fun k s hs => h1.2.2.2.2.2 k s ?_⟩
  rcases hs with rfl | rfl <;> simp

/-- The bounds along the extremal ray at the point `ζ`. -/
def Ext (m : ℕ) (z : ℝ → Fin n → ℂ) (ζ : ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ b ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧ ∃ D ≥ (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] 0, (∃ k, (ζ + (s * b : ℝ) * u) ^ 2 = z s k ^ 2) ∧ ζ + (s * b : ℝ) * u ≠ 0 ∧
    ∀ t : ℝ, s * b < t → t ≤ ρ → ζ + t * u ≠ 0 ∧ (∀ k, (ζ + t * u) ^ 2 ≠ z s k ^ 2) ∧ ‖phi m (z s) (ζ + t * u)‖ ≤ D * (t - s * b) ∧
      ∀ k, ‖z s k‖ / ‖(ζ + t * u) ^ 2 - z s k ^ 2‖ ≤ D / (t - s * b)

theorem pow_le_self {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {m : ℕ} (hm : 1 ≤ m) : σ ^ m ≤ σ := by
  simpa using pow_le_pow_of_le_one h0 h1 hm

theorem prod_two {m : ℕ} (hm : 1 ≤ m) {B σ : ℝ} (hB : 1 ≤ B) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {A : Fin n → ℝ} (hA0 : ∀ k, 0 ≤ A k) (hA : ∀ k, A k ≤ B) {i : Fin n}
    (hi : A i ≤ B * σ) : ∏ k, A k ^ m ≤ B ^ (m * n) * σ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h2 : ∏ k ∈ Finset.univ.erase i, A k ^ m ≤ (B ^ m) ^ (n - 1) := by
    have h4 : ∏ k ∈ Finset.univ.erase i, A k ^ m ≤ ∏ _k ∈ Finset.univ.erase i, B ^ m := by
      gcongr with k _
      · exact fun k _ => pow_nonneg (hA0 k) m
      · exact hA0 k
      · exact hA k
    refine h4.trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h3 : A i ^ m ≤ B ^ m * σ := by
    refine (pow_le_pow_left₀ (hA0 i) hi m).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_self h0 h1 hm) (by positivity)
  have hn : 1 ≤ n := by have := i.2; omega
  calc _ ≤ B ^ m * σ * (B ^ m) ^ (n - 1) := mul_le_mul h3 h2 (Finset.prod_nonneg fun _ _ => pow_nonneg (hA0 _) _) (by positivity)
    _ = B ^ m * (B ^ m) ^ (n - 1) * σ := by ring
    _ = _ := by rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel hn]

theorem ext_ne {m : ℕ} (hm : 1 ≤ m) {x v : Fin n → ℂ} {z : ℝ → Fin n → ℂ} {k₀ : Fin n} (H : Ray x v z k₀) {ζ : ℂ} (hζ : ζ ≠ 0) (hx : ∃ k, ζ ^ 2 = x k ^ 2) : Ext m z ζ := by
  classical
  obtain ⟨M, hM, ρ₁, hρ₁, hbox⟩ := box x ζ
  have hM0 : 0 < M := by linarith
  let I : Finset (Fin n) := Finset.univ.filter fun k => ζ ^ 2 = x k ^ 2
  have hI : I.Nonempty := by obtain ⟨k, hk⟩ := hx; exact ⟨k, by simp [I, hk]⟩
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun k => ‖v k‖) hI
  have hiI : ζ ^ 2 = x i ^ 2 := by simpa [I] using hi
  obtain ⟨σi, hσi, hζi⟩ := sgn_of_sq hiI
  obtain ⟨u, hu, hbu⟩ := dir_of (σi * v i)
  have hσn : ‖σi‖ = 1 := by rcases hσi with h | h <;> rw [h] <;> simp
  have hσ2 : σi ^ 2 = 1 := by rcases hσi with h | h <;> rw [h] <;> ring
  set b := ‖σi * v i‖ with hb
  have hbv : b = ‖v i‖ := by rw [hb, norm_mul, hσn, one_mul]
  have hmem : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ζ ^ 2 = x k ^ 2 → z s k = x k + s * v k := by
    filter_upwards [H.a, H.b] with s h1 h2 k hk
    by_cases hk0 : k = k₀
    · subst hk0
      rcases h2 with h2 | ⟨h2, _⟩
      · exact h2
      · rw [h2] at hk; exact (hζ (by simpa using hk)).elim
    · exact h1 k hk0
  set ρ := min (ρ₁ / 2) (min 1 (1 / (2 * M))) with hρ
  have hρ0 : 0 < ρ := by positivity
  have r1 : ρ < ρ₁ := (min_le_left _ _).trans_lt (by linarith)
  have r2 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hlim := H.lim
  rw [tendsto_pi_nhds] at hlim
  have hclose : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ‖z s k - x k‖ < ρ₁ := eventually_all.2 fun k => by
    have := (hlim k).eventually (ball_mem_nhds _ hρ₁)
    exact this.mono fun s hs => by rw [← dist_eq_norm]; exact hs
  have hsb : ∀ᶠ s : ℝ in 𝓝[>] 0, s * b < ρ := by
    have h1 : Tendsto (fun s : ℝ => s * b) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_mul_const b).tendsto 0
      rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    exact h1.eventually (gt_mem_nhds hρ0)
  refine ⟨u, hu, b, norm_nonneg _, ρ, hρ0, r2, (2 * M) ^ (m * n) * M ^ (2 * m) + M * M + M * M, by positivity, ?_⟩
  filter_upwards [hmem, hclose, hsb, self_mem_nhdsWithin] with s h1 h2 h3 h4
  have hs0 : (0 : ℝ) < s := h4
  have hsb0 : 0 ≤ s * b := by positivity
  have hq : ∀ t : ℝ, 0 ≤ t → t ≤ ρ → ‖ζ + t * u - ζ‖ < ρ₁ := fun t ht0 ht => by
    rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht.trans_lt r1
  have hzi : ζ + ((s * b : ℝ) : ℂ) * u = σi * z s i := by
    rw [h1 i hiI, mul_add, ← hζi]; push_cast
    have : (s : ℂ) * b * u = s * (σi * v i) := by rw [mul_assoc]; conv_rhs => rw [hbu]
    rw [this]; ring
  have hne : ∀ t : ℝ, 0 ≤ t → t ≤ ρ → ζ + t * u ≠ 0 := fun t ht0 ht => by
    have h5 := (hbox _ _ (hq t ht0 ht) h2).2.2.2.2.1 hζ
    have h6 : 0 < 1 / M := by positivity
    exact norm_pos_iff.1 (h6.trans_le h5)
  refine ⟨⟨i, by rw [hzi, mul_pow, hσ2, one_mul]⟩, hne _ hsb0 h3.le, fun t ht1 ht2 => ?_⟩
  have ht0 : 0 ≤ t := hsb0.trans ht1.le
  set σ := t - s * b with hσ
  have hσ0 : 0 < σ := sub_pos.2 ht1
  have hσ1 : σ ≤ 1 := by linarith
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox _ _ (hq t ht0 ht2) h2
  set q := ζ + t * u with hqd
  have low : ∀ k, σ / M ≤ ‖q ^ 2 - z s k ^ 2‖ := by
    intro k
    by_cases hk : ζ ^ 2 = x k ^ 2
    · obtain ⟨σk, hσk, hζk⟩ := sgn_of_sq hk
      have hn1 : ‖σk‖ = 1 := by rcases hσk with h | h <;> rw [h] <;> simp
      have hn2 : σk ^ 2 = 1 := by rcases hσk with h | h <;> rw [h] <;> ring
      have e1 : q ^ 2 - z s k ^ 2 = (q - σk * z s k) * (q + σk * z s k) := by
        have : z s k ^ 2 = (σk * z s k) ^ 2 := by rw [mul_pow, hn2, one_mul]
        rw [this]; ring
      have e2 : σ ≤ ‖q - σk * z s k‖ := by
        have e3 : q - σk * z s k = t * u - s * (σk * v k) := by rw [h1 k hk, mul_add, ← hζk, hqd]; ring
        rw [e3]
        have e4 : ‖(t : ℂ) * u‖ = t := by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
        have e5 : ‖(s : ℂ) * (σk * v k)‖ ≤ s * b := by
          rw [norm_mul, norm_mul, hn1, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hbv]
          exact mul_le_mul_of_nonneg_left (hmax k (by simp [I, hk])) hs0.le
        have := norm_sub_norm_le ((t : ℂ) * u) ((s : ℂ) * (σk * v k))
        rw [e4] at this; linarith
      rw [e1, norm_mul, div_eq_mul_one_div]
      exact mul_le_mul e2 (b6 k σk hσk hζk hζ) (by positivity) (norm_nonneg _)
    · refine le_trans ?_ (b4 k hk)
      gcongr
  have pos : ∀ k, 0 < ‖q ^ 2 - z s k ^ 2‖ := fun k => lt_of_lt_of_le (by positivity) (low k)
  refine ⟨hne t ht0 ht2, fun k hk => (pos k).ne' (by rw [hk, sub_self, norm_zero]), ?_, fun k => ?_⟩
  ·
    have hAi : ‖q ^ 2 - z s i ^ 2‖ ≤ σ * (2 * M) := by
      have e1 : q ^ 2 - z s i ^ 2 = (q - σi * z s i) * (q + σi * z s i) := by
        have : z s i ^ 2 = (σi * z s i) ^ 2 := by rw [mul_pow, hσ2, one_mul]
        rw [this]; ring
      have e2 : q - σi * z s i = (σ : ℂ) * u := by rw [← hzi, hqd, hσ]; push_cast; ring
      rw [e1, norm_mul, e2, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hσ0.le
      rw [norm_mul, hσn, one_mul]; linarith [b2 i]
    rw [phi_norm, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hne t ht0 ht2)) _)]
    have h5 := prod_two hm (by linarith : (1 : ℝ) ≤ 2 * M) hσ0.le hσ1 (A := fun k => ‖q ^ 2 - z s k ^ 2‖) (fun k => norm_nonneg _) (fun k => (b3 k).trans (by linarith)) (by rw [mul_comm]; exact hAi)
    refine h5.trans ?_
    have h6 : 1 ≤ M ^ (2 * m) * ‖q‖ ^ (2 * m) := by
      rw [← mul_pow]
      have h7 := b5 hζ
      rw [div_le_iff₀ hM0] at h7
      exact one_le_pow₀ (by linarith)
    have h8 : 0 ≤ (2 * M) ^ (m * n) * σ := by positivity
    calc (2 * M) ^ (m * n) * σ ≤ (2 * M) ^ (m * n) * σ * (M ^ (2 * m) * ‖q‖ ^ (2 * m)) := le_mul_of_one_le_right h8 h6
      _ = ((2 * M) ^ (m * n) * M ^ (2 * m)) * σ * ‖q‖ ^ (2 * m) := by ring
      _ ≤ _ := by gcongr; nlinarith [mul_pos hM0 hM0]
  · have h5 : ‖z s k‖ / ‖q ^ 2 - z s k ^ 2‖ ≤ M / (σ / M) := div_le_div₀ hM0.le (b2 k) (by positivity) (low k)
    refine h5.trans ?_
    rw [div_div_eq_mul_div]
    have : 0 ≤ (2 * M) ^ (m * n) * M ^ (2 * m) + M * M := by positivity
    gcongr
    linarith

theorem ext_zero {m : ℕ} (hm : 1 ≤ m) {x v : Fin n → ℂ} {z : ℝ → Fin n → ℂ} {k₀ : Fin n} (H : Ray x v z k₀) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) (h1 : x j₁ = 0) (h2 : x j₂ = 0) : Ext m z 0 := by
  classical
  obtain ⟨M, hM, ρ₁, hρ₁, hbox⟩ := box x 0
  have hM0 : 0 < M := by linarith
  let I : Finset (Fin n) := Finset.univ.filter fun k => x k = 0
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun k => ‖v k‖) ⟨j₁, by simp [I, h1]⟩
  have hiI : x i = 0 := by simpa [I] using hi
  have hvi : v i ≠ 0 := by
    obtain ⟨j, hjk, hjx⟩ : ∃ j, j ≠ k₀ ∧ x j = 0 := by
      by_cases h : j₁ = k₀
      · exact ⟨j₂, fun h3 => hj (h.trans h3.symm), h2⟩
      · exact ⟨j₁, h, h1⟩
    obtain ⟨s, h3, h4⟩ := (H.a.and H.ne).exists
    have h5 := h4 j
    rw [h3 j hjk, hjx, zero_add] at h5
    have h6 : v j ≠ 0 := fun h => h5 (by rw [h, mul_zero])
    have h7 := hmax j (by simp [I, hjx])
    exact norm_pos_iff.1 ((norm_pos_iff.2 h6).trans_le h7)
  obtain ⟨j, hji, hjx⟩ : ∃ j, j ≠ i ∧ x j = 0 := by
    by_cases h : j₁ = i
    · exact ⟨j₂, fun h3 => hj (h.trans h3.symm), h2⟩
    · exact ⟨j₁, h, h1⟩
  obtain ⟨u, hu, hbu⟩ := dir_of (v i)
  set b := ‖v i‖ with hb
  have hb0 : 0 < b := norm_pos_iff.2 hvi
  have hzi : ∀ᶠ s : ℝ in 𝓝[>] 0, z s i = s * v i := by
    filter_upwards [H.a, H.b] with s h3 h4
    by_cases hk0 : i = k₀
    · subst hk0
      rcases h4 with h4 | ⟨_, h4, _⟩
      · rw [h4, hiI, zero_add]
      · exact (hvi h4).elim
    · rw [h3 i hk0, hiI, zero_add]
  have hzk : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, x k = 0 → ‖z s k‖ ≤ s * b := by
    filter_upwards [H.a, H.b, Ioc_mem_nhdsGT hb0] with s h3 h4 h5 k hk
    have h6 : ‖(s : ℂ) * v k‖ ≤ s * b := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h5.1.le]
      exact mul_le_mul_of_nonneg_left (hmax k (by simp [I, hk])) h5.1.le
    by_cases hk0 : k = k₀
    · subst hk0
      rcases h4 with h4 | ⟨_, _, h4⟩
      · rw [h4, hk, zero_add]; exact h6
      · exact h4.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h5.2 h5.1.le)
    · rw [h3 k hk0, hk, zero_add]; exact h6
  set ρ := min (ρ₁ / 2) 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have r1 : ρ < ρ₁ := (min_le_left _ _).trans_lt (by linarith)
  have r2 : ρ ≤ 1 := min_le_right _ _
  have hlim := H.lim
  rw [tendsto_pi_nhds] at hlim
  have hclose : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ‖z s k - x k‖ < ρ₁ := eventually_all.2 fun k => by
    have := (hlim k).eventually (ball_mem_nhds _ hρ₁)
    exact this.mono fun s hs => by rw [← dist_eq_norm]; exact hs
  refine ⟨u, hu, b, hb0.le, ρ, hρ0, r2, 4 ^ m * M ^ (m * n) + M * M + 1, by positivity, ?_⟩
  filter_upwards [hzi, hzk, hclose, self_mem_nhdsWithin] with s h3 h4 h5 h6
  have hs0 : (0 : ℝ) < s := h6
  have hsb0 : 0 < s * b := by positivity
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  have hzi' : ((s * b : ℝ) : ℂ) * u = z s i := by
    rw [h3]; push_cast; rw [mul_assoc]; conv_rhs => rw [hbu]
  have hne : ∀ t : ℝ, 0 < t → (0 : ℂ) + t * u ≠ 0 := fun t ht => by
    rw [zero_add]; exact mul_ne_zero (by exact_mod_cast ht.ne') hu0
  refine ⟨⟨i, by rw [zero_add, hzi']⟩, hne _ hsb0, fun t ht1 ht2 => ?_⟩
  have ht0 : 0 < t := hsb0.trans ht1
  set σ := t - s * b with hσ
  have hσ0 : 0 < σ := sub_pos.2 ht1
  have hσ1 : σ ≤ 1 := by linarith
  have ht1' : t ≤ 1 := ht2.trans r2
  set q : ℂ := 0 + t * u with hqd
  have hqn : ‖q‖ = t := by rw [hqd, zero_add, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  obtain ⟨b1, b2, b3, b4, -, -⟩ := hbox q (z s) (by rw [sub_zero, hqn]; exact ht2.trans_lt r1) h5
  have low0 : ∀ k, x k = 0 → σ * t ≤ ‖q ^ 2 - z s k ^ 2‖ := by
    intro k hk
    have h7 := norm_sub_norm_le (q ^ 2) (z s k ^ 2)
    rw [norm_pow, norm_pow, hqn] at h7
    have h8 : ‖z s k‖ ^ 2 ≤ (s * b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h4 k hk) 2
    nlinarith
  have pos : ∀ k, 0 < ‖q ^ 2 - z s k ^ 2‖ := fun k => by
    by_cases hk : x k = 0
    · exact lt_of_lt_of_le (by positivity) (low0 k hk)
    · have h7 := b4 k (by simpa using (Ne.symm (pow_ne_zero 2 hk)))
      have h8 : 0 < 1 / M := by positivity
      exact h8.trans_le h7
  refine ⟨hne t ht0, fun k hk => (pos k).ne' (by rw [hk, sub_self, norm_zero]), ?_, fun k => ?_⟩
  · have hAi : ‖q ^ 2 - z s i ^ 2‖ ≤ 2 * t * σ := by
      have e1 : q ^ 2 - z s i ^ 2 = ((σ * (t + s * b) : ℝ) : ℂ) * u ^ 2 := by rw [← hzi', hqd, hσ]; push_cast; ring
      rw [e1, norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have hAj : ‖q ^ 2 - z s j ^ 2‖ ≤ 2 * t ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow, hqn]
      have h8 : ‖z s j‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((h4 j hjx).trans ht1.le) 2
      linarith
    rw [phi_norm, hqn, div_le_iff₀ (by positivity)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)]
    have h8 : ∏ k ∈ (Finset.univ.erase i).erase j, ‖q ^ 2 - z s k ^ 2‖ ^ m ≤ M ^ (m * n) := by
      have h4 : ∏ k ∈ (Finset.univ.erase i).erase j, ‖q ^ 2 - z s k ^ 2‖ ^ m ≤ ∏ _k ∈ (Finset.univ.erase i).erase j, M ^ m := by
        gcongr with k _
        exact b3 k
      refine h4.trans ?_
      rw [Finset.prod_const, ← pow_mul]
      refine pow_le_pow_right₀ hM (Nat.mul_le_mul_left m ?_)
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card fun _ _ => Finset.mem_univ _
        _ = n := by simp
    calc _ ≤ (2 * t * σ) ^ m * ((2 * t ^ 2) ^ m * M ^ (m * n)) := by gcongr
      _ = (4 ^ m * M ^ (m * n)) * (σ ^ m * t ^ m) * t ^ (2 * m) := by
        rw [mul_pow, mul_pow, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_mul t 2 m]; ring
      _ ≤ (4 ^ m * M ^ (m * n)) * (σ * 1) * t ^ (2 * m) := by
        gcongr
        · exact pow_le_self hσ0.le hσ1 hm
        · exact pow_le_one₀ ht0.le ht1'
      _ ≤ _ := by
        rw [mul_one]; gcongr
        nlinarith [mul_pos hM0 hM0]
  · by_cases hk : x k = 0
    · have h7 : ‖z s k‖ / ‖q ^ 2 - z s k ^ 2‖ ≤ (s * b) / (σ * t) := div_le_div₀ hsb0.le (h4 k hk) (by positivity) (low0 k hk)
      refine h7.trans ?_
      have h8 : s * b / (σ * t) ≤ 1 / σ := by
        rw [div_le_div_iff₀ (by positivity) hσ0]; nlinarith
      refine h8.trans ?_
      gcongr
      have : 0 ≤ 4 ^ m * M ^ (m * n) := by positivity
      nlinarith [mul_pos hM0 hM0]
    · have h7 := b4 k (by simpa using (Ne.symm (pow_ne_zero 2 hk)))
      have h8 : ‖z s k‖ / ‖q ^ 2 - z s k ^ 2‖ ≤ M / (1 / M) := div_le_div₀ hM0.le (b2 k) (by positivity) h7
      refine h8.trans ?_
      rw [div_div_eq_mul_div, div_one, le_div_iff₀ hσ0]
      have : 0 ≤ 4 ^ m * M ^ (m * n) := by positivity
      nlinarith [mul_pos hM0 hM0]

end DNPOS
