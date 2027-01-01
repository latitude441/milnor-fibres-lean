/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.MulImLe

@[expose] public section

/-!
# Limits at the two ends of the plane, and the main terms of the square root

HAND PROOF. (1) `decay_top`, `decay_bot`: if `f` grows as `p^K` and the error `er` is at most a constant times `|p|^(-K-1)`, then `er · f` is at most a constant times `1/|p|`, so it tends to `0`; the same holds near `0` with the powers reversed. (2) `lead_top`, `lead_bot`: a bounded error and a constant do not change the leading term
of the power `K ≥ 1`. (3) `grow_top`, `grow_bot`: with a leading coefficient that is not `0`, `|f| → ∞`. (4) `scx` are the coefficients of the Laurent polynomial `S`, from the expansion at `∞` for the powers `≥ 0` and from the expansion at `0` for the powers `< 0`; `e1x` and `e2x` are the cut-off differences of the two expansions and `S`. `main_inf`
and `main_zer` say that `S` plus the difference is the start of the expansion at the end; they are changes of the index of a finite sum. (5) The leading coefficient at `∞` is `1`, and at a pole `0` it is a power of `i` times powers of the non-zero coordinates, so it is not `0`.

FIDELITY. This is a support file; it states no printed result.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

variable {n : ℕ}

theorem cob_iff {P : ℂ → Prop} : (∀ᶠ p in Bornology.cobounded ℂ, P p) ↔ ∃ r : ℝ, ∀ p, r < ‖p‖ → P p := by
  rw [← comap_norm_atTop, (atTop_basis_Ioi.comap _).eventually_iff]; simp

theorem pun_iff {P : ℂ → Prop} : (∀ᶠ p in 𝓝[≠] (0:ℂ), P p) ↔ ∃ r > 0, ∀ p, p ≠ 0 → ‖p‖ < r → P p := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨r, hr, h⟩; exact ⟨r, hr, fun p h0 h1 => h (by simpa using h1) h0⟩
  · rintro ⟨r, hr, h⟩; exact ⟨r, hr, fun p h1 h0 => h p h0 (by simpa using h1)⟩

theorem decay_top {f er : ℂ → ℂ} {K : ℤ} {a : ℂ} {C : ℝ} (hf : Tendsto (fun p => f p / p ^ K) (Bornology.cobounded ℂ) (𝓝 a))
    (her : ∀ᶠ p in Bornology.cobounded ℂ, ‖er p‖ ≤ C * ‖p‖ ^ (-(K + 1))) : Tendsto (fun p => er p * f p) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h0 := Bornology.eventually_ne_cobounded (0:ℂ)
  have h1 : Tendsto (fun p => er p * p ^ K) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun p : ℂ => C * ‖p‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa using ((tendsto_norm_cobounded_atTop (E := ℂ)).inv_tendsto_atTop).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [her, h0] with p hp hp0
    rw [norm_mul, norm_zpow]
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← zpow_add₀ (norm_ne_zero_iff.2 hp0), show -(K+1)+K = -1 by ring, zpow_neg_one]
  have := h1.mul hf
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [h0] with p hp0
  have := zpow_ne_zero K hp0
  field_simp

theorem decay_bot {f er : ℂ → ℂ} {K : ℤ} {a : ℂ} {C : ℝ} (hf : Tendsto (fun p => f p / p ^ K) (𝓝[≠] (0:ℂ)) (𝓝 a))
    (her : ∀ᶠ p in 𝓝[≠] (0:ℂ), ‖er p‖ ≤ C * ‖p‖ ^ (-K + 1)) : Tendsto (fun p => er p * f p) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  have h0 : ∀ᶠ p in 𝓝[≠] (0:ℂ), p ≠ 0 := self_mem_nhdsWithin
  have h1 : Tendsto (fun p => er p * p ^ K) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun p : ℂ => C * ‖p‖) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
      have : Continuous fun p : ℂ => C * ‖p‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [her, h0] with p hp hp0
    rw [norm_mul, norm_zpow]
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← zpow_add₀ (norm_ne_zero_iff.2 hp0), show -K+1+K = 1 by ring, zpow_one]
  have := h1.mul hf
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [h0] with p hp0
  have := zpow_ne_zero K hp0
  field_simp

/-- a primitive with the leading term `a p^K`, plus a small term and a constant -/
theorem lead_top {f er : ℂ → ℂ} {K : ℕ} (hK : 1 ≤ K) {a c : ℂ} {C : ℝ} (hf : Tendsto (fun p => f p / p ^ (K:ℤ)) (Bornology.cobounded ℂ) (𝓝 a))
    (her : ∀ᶠ p in Bornology.cobounded ℂ, ‖er p‖ ≤ C) : Tendsto (fun p => (f p + er p + c) / p ^ (K:ℤ)) (Bornology.cobounded ℂ) (𝓝 a) := by
  have h2 : Tendsto (fun p : ℂ => (er p + c) / p ^ (K:ℤ)) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun p : ℂ => (C + ‖c‖) * (‖p‖⁻¹) ^ K) (Bornology.cobounded ℂ) (𝓝 0) := by
      have := (((tendsto_norm_cobounded_atTop (E := ℂ)).inv_tendsto_atTop).pow K).const_mul (C + ‖c‖)
      simpa [show K ≠ 0 by omega] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [her] with p hp
    rw [norm_div, zpow_natCast, norm_pow, div_eq_mul_inv, inv_pow]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (by positivity)
  have := hf.add h2
  rw [add_zero] at this
  refine this.congr fun p => ?_
  ring

theorem lead_bot {f er : ℂ → ℂ} {K : ℕ} (hK : 1 ≤ K) {a c : ℂ} {C : ℝ} (hf : Tendsto (fun p => f p / p ^ (-(K:ℤ))) (𝓝[≠] (0:ℂ)) (𝓝 a))
    (her : ∀ᶠ p in 𝓝[≠] (0:ℂ), ‖er p‖ ≤ C) : Tendsto (fun p => (f p + er p + c) / p ^ (-(K:ℤ))) (𝓝[≠] (0:ℂ)) (𝓝 a) := by
  have h2 : Tendsto (fun p : ℂ => (er p + c) / p ^ (-(K:ℤ))) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun p : ℂ => (C + ‖c‖) * ‖p‖ ^ K) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
      have : Continuous fun p : ℂ => (C + ‖c‖) * ‖p‖ ^ K := by fun_prop
      simpa [show K ≠ 0 by omega] using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [her] with p hp
    rw [zpow_neg, div_inv_eq_mul, zpow_natCast, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (by positivity)
  have := hf.add h2
  rw [add_zero] at this
  refine this.congr fun p => ?_
  ring

theorem grow_top {f : ℂ → ℂ} {K : ℕ} (hK : 1 ≤ K) {a : ℂ} (ha : a ≠ 0) (hf : Tendsto (fun p => f p / p ^ (K:ℤ)) (Bornology.cobounded ℂ) (𝓝 a)) :
    Tendsto (fun p => ‖f p‖) (Bornology.cobounded ℂ) atTop := by
  have h1 : Tendsto (fun p : ℂ => ‖p‖ ^ K) (Bornology.cobounded ℂ) atTop :=
    (tendsto_pow_atTop (by omega)).comp (tendsto_norm_cobounded_atTop (E := ℂ))
  have := hf.norm.pos_mul_atTop (norm_pos_iff.2 ha) h1
  refine this.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0:ℂ)] with p hp
  rw [← norm_pow, ← norm_mul, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hp)]

theorem grow_bot {f : ℂ → ℂ} {K : ℕ} (hK : 1 ≤ K) {a : ℂ} (ha : a ≠ 0) (hf : Tendsto (fun p => f p / p ^ (-(K:ℤ))) (𝓝[≠] (0:ℂ)) (𝓝 a)) :
    Tendsto (fun p => ‖f p‖) (𝓝[≠] (0:ℂ)) atTop := by
  have h1 : Tendsto (fun p : ℂ => (‖p‖⁻¹) ^ K) (𝓝[≠] (0:ℂ)) atTop :=
    (tendsto_pow_atTop (by omega)).comp (tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero)
  have := hf.norm.pos_mul_atTop (norm_pos_iff.2 ha) h1
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : p ≠ 0 := hp
  rw [← norm_inv, ← norm_pow, ← norm_mul, zpow_neg, zpow_natCast, inv_pow, div_mul_cancel₀ _ (inv_ne_zero (pow_ne_zero _ hp0))]

/-- the coefficients of `S` -/
noncomputable def scx (m : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℂ := if 0 ≤ k then bb m x k else aa m x k

/-- the coefficients of `g_∞ - S`, cut off -/
noncomputable def e1x (m : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℂ := if -((m * (n - 1) : ℕ) + 2 : ℤ) ≤ k ∧ k ≤ -1 then bb m x k - aa m x k else 0

/-- the coefficients of `g_0 - S`, cut off -/
noncomputable def e2x (m : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℂ := if 0 ≤ k ∧ k ≤ (m * (n - 1) : ℕ) then aa m x k - bb m x k else 0

/-- the range of the sums -/
def MM (n m : ℕ) : ℤ := 2 * (m * (n - 1) : ℕ) + 5

theorem main_inf (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) (p : ℂ) :
    ∑ i ∈ Finset.range (2 * (m * (n - 1)) + 3), PowerSeries.coeff i (DNPOS.useries m x) * p ^ (((m * (n - 1) : ℕ) : ℤ) - i) =
      De (MM n m) (fun k => scx m x k + e1x m x k) p := by
  have hmN : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold De MM
  refine Finset.sum_of_injOn (fun j : ℕ => ((m * (n - 1) : ℕ) : ℤ) - j + 1) (fun a _ b _ h => by simp only at h; omega) (fun j hj => ?_) (fun i hi hi' => ?_) (fun j hj => ?_)
  · simp only [Finset.coe_range, mem_Iio, Finset.coe_Icc, mem_Icc] at hj ⊢; omega
  · have h1 : i - 1 < -((m * (n - 1) : ℕ) + 2 : ℤ) ∨ ((m * (n - 1) : ℕ) : ℤ) < i - 1 := by
      by_contra hcon
      push Not at hcon
      apply hi'
      refine ⟨(((m * (n - 1) : ℕ) : ℤ) + 1 - i).toNat, ?_, ?_⟩
      · simp only [Finset.coe_range, mem_Iio]; omega
      · simp only; omega
    unfold scx e1x; beta_reduce
    rcases h1 with h1 | h1
    · rw [if_neg (by omega), if_neg (by omega), aa_low m x (by omega)]; simp
    · rw [if_pos (by omega), if_neg (by omega), bb_high m x h1]; simp
  · simp only [Finset.mem_range] at hj
    simp only [add_sub_cancel_right]
    have h2 : scx m x (((m * (n - 1) : ℕ) : ℤ) - j) + e1x m x (((m * (n - 1) : ℕ) : ℤ) - j) = bb m x (((m * (n - 1) : ℕ) : ℤ) - j) := by
      unfold scx e1x
      by_cases h : (0:ℤ) ≤ ((m * (n - 1) : ℕ) : ℤ) - j
      · rw [if_pos h, if_neg (by omega), add_zero]
      · rw [if_neg h, if_pos (by omega)]; ring
    rw [h2, bb_uc m x _ j (by ring)]; rfl

theorem main_zer (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) (hz : zc x = 0) (p : ℂ) :
    ∑ i ∈ Finset.range (m + m * (n - 1) + 1), I ^ (n * m) * PowerSeries.coeff i (DNPOS.vseries m x) * p ^ (-(m : ℤ) + i) =
      De (MM n m) (fun k => scx m x k + e2x m x k) p := by
  have hmN : m ≤ m * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold De MM
  refine Finset.sum_of_injOn (fun j : ℕ => -(m : ℤ) + j + 1) (fun a _ b _ h => by simp only at h; omega) (fun j hj => ?_) (fun i hi hi' => ?_) (fun j hj => ?_)
  · simp only [Finset.coe_range, mem_Iio, Finset.coe_Icc, mem_Icc] at hj ⊢; omega
  · have h1 : i - 1 < -(m : ℤ) ∨ ((m * (n - 1) : ℕ) : ℤ) < i - 1 := by
      by_contra hcon
      push Not at hcon
      apply hi'
      refine ⟨(i - 1 + m).toNat, ?_, ?_⟩
      · simp only [Finset.coe_range, mem_Iio]; omega
      · simp only; omega
    unfold scx e2x; beta_reduce
    rcases h1 with h1 | h1
    · rw [if_neg (by omega), if_neg (by omega), aa_low m x h1]; simp
    · rw [if_pos (by omega), if_neg (by omega), bb_high m x h1]; simp
  · simp only [Finset.mem_range] at hj
    simp only [add_sub_cancel_right]
    have h2 : scx m x (-(m : ℤ) + j) + e2x m x (-(m : ℤ) + j) = aa m x (-(m : ℤ) + j) := by
      unfold scx e2x
      by_cases h : (0:ℤ) ≤ -(m : ℤ) + j
      · rw [if_pos h, if_pos (by omega)]; ring
      · rw [if_neg h, if_neg (by omega), add_zero]
    rw [h2]; unfold aa
    rw [if_pos ⟨by omega, hz⟩]; congr 3; ring_nf; simp

theorem bb_top (hn : 2 ≤ n) (m : ℕ) (x : Fin n → ℂ) : bb m x (m * (n - 1) : ℕ) = 1 := by
  rw [bb_uc m x _ 0 (by simp)]; unfold DNPOS.uc
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, DNPOS.useries_const]

theorem aa_bot (m : ℕ) (x : Fin n → ℂ) (hz : zc x = 0) : aa m x (-(m:ℤ)) ≠ 0 := by
  unfold aa
  rw [if_pos ⟨le_rfl, hz⟩, neg_add_cancel, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, DNPOS.vseries_const]
  refine mul_ne_zero (pow_ne_zero _ I_ne_zero) (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ fun h => (zc_pos_iff x).2 ⟨k, h⟩ hz)

end PLZ1
