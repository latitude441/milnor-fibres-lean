/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SqrtCont

@[expose] public section

/-!
# The sign of the explicit square root on the real axis, and a lower bound of one period

HAND PROOF. Let `z` be in the open chamber of type `D_n`, and let `g(t) = ((∏_k (t - z_k)^(1/2) (t + z_k)^(1/2))/t)^m`, so that `g² = φ`.
1. `gg_cut`: let `t > 0` be smaller than the first `c` coordinates and larger than the absolute values of the others. Each factor `(t - z_k)^(1/2)` with `k ≤ c` is `i` times a positive number, and all other factors are positive. So `g(t) = i^(cm) r` with `r > 0`.
2. `Cut.pp`, `neg_sign`: for odd `m`, `(i^(cm))² = (-1)^c`. So with `θ² = ς` the number `θ g(t)` is real if `ς (-1)^c = 1`, and it is `s i` times a positive number, with one sign `s`, if `ς (-1)^c = -1`.
3. `gap_sign`: on an interval that contains the gap between two consecutive coordinates `z_k < z_j`, the count `c` is `j`, `j + 1`, `j + 2` in the three parts. By step 2, `Im(θ g)` is `0` outside the gap and `s |g|` in the gap; at the two ends `g = 0`.
4. `gap_low`: the function `s Im(θ g)` is `≥ 0` on the large interval and at least `μ` on `[a, b]`. So its integral is at least `(b - a) μ`.

FIDELITY. This is a support file and states no printed result.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

/-- the open chamber in coordinates -/
def ChR (n : ℕ) : Set (RV n) := {z | ∀ i j, i < j → z j < z i ∧ 0 < z i + z j}

theorem ChR.ab {z : RV n} (hz : z ∈ ChR n) {i j : Fin n} (h : i < j) : |z j| < z i := by
  have := hz i j h; exact abs_lt.2 ⟨by linarith, this.1⟩

/-- `t` lies below exactly the first `c` coordinates -/
structure Cut (z : RV n) (c : ℕ) (t : ℝ) : Prop where
  ps : 0 < t
  up : ∀ i : Fin n, i.val < c → t < z i
  dn : ∀ i : Fin n, c ≤ i.val → |z i| < t

theorem half_pos {a : ℝ} (ha : 0 ≤ a) : (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha]; push_cast; rfl

theorem half_neg {a : ℝ} (ha : 0 ≤ a) : (-(a : ℂ)) ^ (1 / 2 : ℂ) = Complex.I * (Real.sqrt a : ℂ) := by
  have h := Complex.ofReal_cpow_of_nonpos (x := -a) (by linarith) (1 / 2 : ℂ)
  have e : Complex.exp (Real.pi * Complex.I * (1 / 2)) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi / 2 * Complex.I by ring]; exact Complex.exp_pi_div_two_mul_I
  rw [e] at h
  push_cast at h
  rw [neg_neg] at h
  rw [h, half_pos ha]; ring

theorem gg_cut (m : ℕ) {z : RV n} {c : ℕ} (hc : c ≤ n) {t : ℝ} (h : Cut z c t) : ∃ r : ℝ, 0 < r ∧ gg m z t = (Complex.I ^ c) ^ m * (r : ℂ) := by
  classical
  let ρ : Fin n → ℝ := fun k => Real.sqrt |t - z k| * Real.sqrt (t + z k)
  have hk : ∀ k : Fin n, ((t : ℂ) - z k) ^ (1 / 2 : ℂ) * ((t : ℂ) + z k) ^ (1 / 2 : ℂ) = (if k.val < c then Complex.I else 1) * (ρ k : ℂ) ∧ 0 < ρ k := by
    intro k
    have ht := h.ps
    split_ifs with h1
    · have h2 := h.up k h1
      have h3 : |t - z k| = z k - t := by rw [abs_of_neg (by linarith)]; ring
      refine ⟨?_, mul_pos (Real.sqrt_pos.2 (by rw [h3]; linarith)) (Real.sqrt_pos.2 (by linarith))⟩
      have e1 : (t : ℂ) - z k = -((z k - t : ℝ) : ℂ) := by push_cast; ring
      have e2 : (t : ℂ) + z k = ((t + z k : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, half_neg (by linarith), half_pos (by linarith)]
      simp only [ρ]; rw [h3]; push_cast; ring
    · have h2 := abs_lt.1 (h.dn k (not_lt.1 h1))
      have h3 : |t - z k| = t - z k := abs_of_pos (by linarith)
      refine ⟨?_, mul_pos (Real.sqrt_pos.2 (by rw [h3]; linarith)) (Real.sqrt_pos.2 (by linarith))⟩
      have e1 : (t : ℂ) - z k = ((t - z k : ℝ) : ℂ) := by push_cast; ring
      have e2 : (t : ℂ) + z k = ((t + z k : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, half_pos (by linarith), half_pos (by linarith)]
      simp only [ρ]; rw [h3]; push_cast; ring
  refine ⟨((∏ k, ρ k) / t) ^ m, pow_pos (div_pos (Finset.prod_pos fun k _ => (hk k).2) h.ps) m, ?_⟩
  unfold gg
  rw [Finset.prod_congr rfl fun k _ => (hk k).1, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter fun k : Fin n => k.val < c).card = c := by
    rw [Fin.card_filter_val_lt, min_eq_right hc]
  rw [hcard]; push_cast; rw [mul_div_assoc, mul_pow]

theorem I_sq_pow {m : ℕ} (hm : Odd m) (c : ℕ) : ((Complex.I ^ c) ^ m) ^ 2 = (((-1 : ℝ) ^ c : ℝ) : ℂ) := by
  have h : ((Complex.I ^ c) ^ m) ^ 2 = ((Complex.I ^ 2) ^ m) ^ c := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [h, Complex.I_sq, hm.neg_one_pow]; push_cast; rfl

theorem Cut.pp {m : ℕ} (hm : Odd m) {z : RV n} {c : ℕ} (hc : c ≤ n) {t : ℝ} (h : Cut z c t) {ς : ℝ} (hς : ς * (-1) ^ c = 1) : PP m z ς t := by
  obtain ⟨r, hr, hg⟩ := gg_cut m hc h
  refine ⟨h.ps.ne', fun k hk => ?_, ?_⟩
  · have h1 : t ^ 2 = z k ^ 2 := by simp only [Zc] at hk; exact_mod_cast hk
    have h2 : |z k| = t := by rw [← abs_of_pos h.ps]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h1.symm
    rcases lt_or_ge k.val c with h3 | h3
    · have := h.up k h3; have := h.ps; rw [abs_of_pos (by linarith)] at h2; linarith
    · have := h.dn k h3; linarith
  · rw [← gg_sq, hg, mul_pow, I_sq_pow hm]
    have : (ς : ℂ) * ((((-1 : ℝ) ^ c : ℝ) : ℂ) * (r : ℂ) ^ 2) = ((ς * (-1) ^ c * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re, hς]; positivity

theorem Cut.neg_pp {m : ℕ} {z : RV n} {ς t : ℝ} (h : PP m z ς t) : PP m z ς (-t) := ⟨neg_ne_zero.2 h.ne, fun k => by push_cast; rw [neg_sq]; exact h.rg k, by
    have : phi m (Zc z) ((-t : ℝ) : ℂ) = phi m (Zc z) t := by unfold phi; push_cast; simp [pow_mul]
    rw [this]; exact h.ps⟩

/-- the sign on a negative interval -/
theorem neg_sign {m : ℕ} (hm : Odd m) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) {c : ℕ} (hc : c ≤ n) (hς : ς * (-1) ^ c = -1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (z : RV n) (t : ℝ), Cut z c t → s * (θ * gg m z t).im = ‖gg m z t‖ := by
  have h1 : (θ * (Complex.I ^ c) ^ m) ^ 2 = Complex.I ^ 2 := by
    rw [mul_pow, I_sq_pow hm, hθ, Complex.I_sq, ← Complex.ofReal_mul, hς]; simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → θ * (Complex.I ^ c) ^ m = s * Complex.I → ∀ (z : RV n) (t : ℝ), Cut z c t → s * (θ * gg m z t).im = ‖gg m z t‖ := by
    intro s hs hI z t h
    obtain ⟨r, hr, hg⟩ := gg_cut m hc h
    rw [hg, ← mul_assoc, hI, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have : ((s : ℂ) * Complex.I * r).im = s * r := by simp
    rw [this]; rcases hs with h | h <;> rw [h] <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) (by rw [h]; simp)⟩
  · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) (by rw [h]; simp)⟩

theorem gg_zero {m : ℕ} (hm : m ≠ 0) (z : RV n) (k : Fin n) : gg m z (z k) = 0 := by
  unfold gg
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [sub_self, Complex.zero_cpow (by norm_num), zero_mul]), zero_div, zero_pow hm]

/-- **The integrand on an interval that contains one negative gap.** -/
theorem gap_sign {m : ℕ} (hm : Odd m) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) {j k : Fin n} (hjk : k.val = j.val + 1) (hς : ς * (-1) ^ j.val = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ ChR n, 0 < z k → ∀ t₁ t₂, Cut z j.val t₁ → Cut z (j.val + 2) t₂ → ∀ t ∈ Icc t₂ t₁,
      0 ≤ s * (θ * gg m z t).im ∧ (t ∈ Icc (z k) (z j) → s * (θ * gg m z t).im = ‖gg m z t‖) ∧ (t ≤ z k ∨ z j ≤ t → (θ * gg m z t).im = 0) := by
  have hj2 : j.val + 2 ≤ n := by have := k.2; omega
  obtain ⟨s, hs, h⟩ := neg_sign (n := n) hm hθ (c := j.val + 1) (by omega) (by rw [pow_succ]; linarith)
  refine ⟨s, hs, fun z hz h0 t₁ t₂ h1 h2 t ht => ?_⟩
  have ht0 : 0 < t := h2.ps.trans_le ht.1
  have hzz : z k < z j := (hz j k (Fin.lt_def.2 (by omega))).1
  have up : ∀ i : Fin n, i.val < j.val → t < z i := fun i hi => ht.2.trans_lt (h1.up i hi)
  have dn : ∀ i : Fin n, j.val + 2 ≤ i.val → |z i| < t := fun i hi => (h2.dn i hi).trans_le ht.1
  have ej : ∀ i : Fin n, i.val = j.val → i = j := fun i hi => Fin.ext hi
  have ek : ∀ i : Fin n, i.val = j.val + 1 → i = k := fun i hi => Fin.ext (by omega)
  have zj : (θ * gg m z (z j)).im = 0 := by rw [gg_zero hm.pos.ne']; simp
  have zk : (θ * gg m z (z k)).im = 0 := by rw [gg_zero hm.pos.ne']; simp
  have a1 : t < z k → (θ * gg m z t).im = 0 := fun h3 => by
    have : Cut z (j.val + 2) t := ⟨ht0, fun i hi => by
      rcases lt_trichotomy i.val j.val with h4 | h4 | h4
      · exact up i h4
      · rw [ej i h4]; linarith
      · rw [ek i (by omega)]; exact h3, dn⟩
    exact (this.pp hm hj2 (ς := ς) (by rw [pow_add]; linarith)).real hθ
  have a2 : z j < t → (θ * gg m z t).im = 0 := fun h3 => by
    have : Cut z j.val t := ⟨ht0, up, fun i hi => by
      rcases Nat.lt_or_ge i.val (j.val + 2) with h4 | h4
      · rcases Nat.lt_or_ge i.val (j.val + 1) with h5 | h5
        · rw [ej i (by omega), abs_of_pos (by linarith)]; exact h3
        · rw [ek i (by omega), abs_of_pos h0]; linarith
      · exact dn i h4⟩
    exact (this.pp hm (by omega) hς).real hθ
  have a3 : t ∈ Icc (z k) (z j) → s * (θ * gg m z t).im = ‖gg m z t‖ := fun h3 => by
    rcases h3.1.eq_or_lt with h4 | h4
    · rw [← h4, zk, gg_zero hm.pos.ne']; simp
    rcases h3.2.eq_or_lt with h5 | h5
    · rw [h5, zj, gg_zero hm.pos.ne']; simp
    refine h z t ⟨ht0, fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i.val j.val with h6 | h6
      · exact up i h6
      · rw [ej i (by omega)]; exact h5
    · rcases Nat.lt_or_ge i.val (j.val + 2) with h6 | h6
      · rw [ek i (by omega), abs_of_pos h0]; exact h4
      · exact dn i h6
  refine ⟨?_, a3, ?_⟩
  · rcases lt_or_ge t (z k) with h3 | h3
    · rw [a1 h3, mul_zero]
    rcases lt_or_ge (z j) t with h4 | h4
    · rw [a2 h4, mul_zero]
    rw [a3 ⟨h3, h4⟩]; exact norm_nonneg _
  · rintro (h3 | h3)
    · rcases h3.eq_or_lt with h4 | h4
      · rw [h4, zk]
      · exact a1 h4
    · rcases h3.eq_or_lt with h4 | h4
      · rw [← h4, zj]
      · exact a2 h4

theorem im_contOn (m : ℕ) (z : RV n) (θ : ℂ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (fun t : ℝ => (θ * gg m z t).im) (Icc a b) := by
  refine Complex.continuous_im.comp_continuousOn (continuousOn_const.mul ((gg_contc m z).comp Complex.continuous_ofReal.continuousOn fun t ht => ⟨by simp [cH], ?_⟩))
  show (t : ℂ) ≠ 0
  have := ha.trans_le ht.1
  exact_mod_cast this.ne'

/-- **Lower bound of the period of a gap.** -/
theorem gap_low {m : ℕ} {z : RV n} {θ : ℂ} {s t₁ t₂ a b μ : ℝ} (h0 : 0 < t₂) (h1 : t₂ ≤ a) (h2 : a ≤ b) (h3 : b ≤ t₁)
    (hp : ∀ t ∈ Icc t₂ t₁, 0 ≤ s * (θ * gg m z t).im) (hμ : ∀ t ∈ Icc a b, μ ≤ s * (θ * gg m z t).im) : (b - a) * μ ≤ s * ∫ t in t₂..t₁, (θ * gg m z t).im := by
  have h12 : t₂ ≤ t₁ := h1.trans (h2.trans h3)
  have hc : ContinuousOn (fun t : ℝ => s * (θ * gg m z t).im) (Icc t₂ t₁) := continuousOn_const.mul (im_contOn m z θ h0)
  have hi : IntervalIntegrable (fun t : ℝ => s * (θ * gg m z t).im) MeasureTheory.volume t₂ t₁ := (by rwa [← uIcc_of_le h12] at hc : ContinuousOn _ (uIcc t₂ t₁)).intervalIntegrable
  have hc' := hc.mono (Icc_subset_Icc h1 h3)
  have hi' : IntervalIntegrable (fun t : ℝ => s * (θ * gg m z t).im) MeasureTheory.volume a b := (by rwa [← uIcc_of_le h2] at hc' : ContinuousOn _ (uIcc a b)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  calc (b - a) * μ = ∫ _ in a..b, μ := by simp
    _ ≤ ∫ t in a..b, s * (θ * gg m z t).im := intervalIntegral.integral_mono_on h2 (by simp) hi' hμ
    _ ≤ _ := intervalIntegral.integral_mono_interval h1 h2 h3 ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => hp t ⟨ht.1.le, ht.2⟩)) hi

end DNPOS
