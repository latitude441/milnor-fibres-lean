/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SgnOfSq

@[expose] public section

/-!
# Heights form a real vector space

Notation: `φ(p) = ∏_k (p² - z_k²)^m / p^(2m)`, `κ_l(p) = -∑_k l_k m z_k/(p² - z_k²)`. A height for `l` is a function `h ≥ 0`, continuous for `p ≠ 0`, that is `0` at the points `p = ±z_k`, and is `|Im w|` near each other point `p ≠ 0`, with a holomorphic `w` such that `w'² = φ κ_l²`. `HV m z l` says that a height exists; it is the statement that the periods of `√φ κ_l dp` are real.

HAND PROOF.
1. `φ` is holomorphic and not `0` at a point `p ≠ 0` that is not `±z_k`, so near `p` it has a holomorphic root `g`, unique up to the sign, and `w' = g κ_l` for the function `w` of the height.
2. `Pr.rel`: two choices of `(w, g)` at the same point with `g₂ = ±g` satisfy `w₂ = ±w + c` with a real `c`, because both have the same `|Im w|` and `w` is not constant.
3. `HV.comb`: let `h`, `h'` be heights for `l`, `l'`, with `l, l' ≠ 0`. Near `p` choose `w`, `w'` with the same root `g`, and put `h'' = |Im(a w + b w')|`. By step 2 a change of the choice changes `a w + b w'` by the sign and a real constant only, so `h''` is well defined. It is at most `|a| h + |b| h'`, so it goes to `0` at `±z_k`. It is a height for `a l + b l'`.
4. `HV.zero`, `HV.smul`, `HV.add'`, `HV.sum`: the cases of the zero vector, of a real multiple, and of a finite real combination.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem Pr.rel {f k : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} {w g w₂ g₂ : ℂ → ℂ} (H : Pr f k h p w g) (H₂ : Pr f k h p w₂ g₂)
    (hn : ¬ ∀ᶠ q in 𝓝 p, f q * k q ^ 2 = 0) (hg0 : ∃ᶠ q in 𝓝 p, g q ≠ 0) {e : ℂ} (he : e = 1 ∨ e = -1) (h1 : ∀ᶠ q in 𝓝 p, g₂ q = e * g q) :
    ∃ c : ℂ, c.im = 0 ∧ ∀ᶠ q in 𝓝 p, w₂ q = e * w q + c := by
  have h2 : ∀ᶠ q in 𝓝 p, deriv w₂ q = e * deriv w q := by
    filter_upwards [H.ev, H₂.ev, h1] with q h2 h3 h4
    rw [h3.2.1, h2.2.1, h4]; ring
  have hnd : ¬ ∀ᶠ q in 𝓝 p, deriv w q = 0 := fun h3 => hn (by
    filter_upwards [h3, H.ev] with q h4 h5
    rw [← h5.2.2, ← mul_pow, ← h5.2.1, h4]; simp)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (H.hw.eventually_analyticAt.and H₂.hw.eventually_analyticAt))
  have h4 : EqOn w₂ (fun q => e * w q + (w₂ p - e * w p)) (ball p r) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball p r).isPreconnected (fun q hq => (h3 q hq).2.2.differentiableAt.differentiableWithinAt)
      (fun q hq => (((h3 q hq).2.1.differentiableAt.const_mul e).add_const _).differentiableWithinAt) (fun q hq => ?_) (mem_ball_self hr) (by ring)
    rw [deriv_add_const, deriv_const_mul _ (h3 q hq).2.1.differentiableAt]; exact (h3 q hq).1
  set c := w₂ p - e * w p
  have h5 : ∀ᶠ q in 𝓝 p, w₂ q = e * w q + c := by filter_upwards [ball_mem_nhds p hr] with q hq using h4 hq
  refine ⟨c, ?_, h5⟩
  rcases he with rfl | rfl
  · refine (abs_const H.hw hnd (c := 0) (c' := c.im) ?_).symm
    filter_upwards [H.ev, H₂.ev, h5] with q h6 h7 h8
    rw [add_zero, ← h6.1, h7.1, h8]; simp
  · have := abs_const_neg H.hw hnd (c := 0) (c' := c.im) (by
      filter_upwards [H.ev, H₂.ev, h5] with q h6 h7 h8
      rw [add_zero, ← h6.1, h7.1, h8]; simp)
    linarith

theorem phi_an {m : ℕ} {z : Fin n → ℂ} {p : ℂ} (hp : p ≠ 0) : AnalyticAt ℂ (phi m z) p := by
  unfold phi
  refine AnalyticAt.div ?_ (analyticAt_id.pow _) (pow_ne_zero _ hp)
  exact Finset.analyticAt_fun_prod _ fun k _ => ((analyticAt_id.pow 2).sub analyticAt_const).pow m

theorem phi_ne {m : ℕ} {z : Fin n → ℂ} {p : ℂ} (hp : p ≠ 0) (h : ∀ k, p ^ 2 ≠ z k ^ 2) : phi m z p ≠ 0 :=
  div_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (sub_ne_zero.2 (h k))) (pow_ne_zero _ hp)

theorem kk_an {m : ℕ} {z l : Fin n → ℂ} {p : ℂ} (h : ∀ k, p ^ 2 ≠ z k ^ 2) : AnalyticAt ℂ (kk m z l) p := by
  unfold kk vk
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (AnalyticAt.div analyticAt_const ((analyticAt_id.pow 2).sub analyticAt_const) (sub_ne_zero.2 (h k)))

theorem HVh.pr {m : ℕ} {z l : Fin n → ℂ} {h : ℂ → ℝ} (H : HVh m z l h) {p : ℂ} (hp : p ≠ 0) (h0 : ∀ k, p ^ 2 ≠ z k ^ 2) :
    ∃ w g, Pr (phi m z) (kk m z l) h p w g := exists_pr (phi_an hp) (phi_ne hp h0) (kk_an h0) (H.loc p hp h0)

theorem kk_add (m : ℕ) (z l l' : Fin n → ℂ) (a b : ℂ) (p : ℂ) : kk m z (a • l + b • l') p = a * kk m z l p + b * kk m z l' p := by
  unfold kk; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem HV.zero (m : ℕ) (z : Fin n → ℂ) : HV m z 0 :=
  ⟨fun _ => 0, fun _ _ => continuousAt_const, fun _ => le_refl _, fun _ _ _ => rfl, fun p _ _ => ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun q => by simp [kk]⟩⟩

/-- **Real combinations.** -/
theorem HV.comb {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l l' : Fin n → ℂ} (hz : Sp R z) (H : HV m z l) (H' : HV m z l') (hl : l ≠ 0) (hl' : l' ≠ 0) (a b : ℝ) :
    HV m z ((a : ℂ) • l + (b : ℂ) • l') := by
  classical
  obtain ⟨h, H⟩ := H
  obtain ⟨h', H'⟩ := H'
  have key : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ z k ^ 2) → ∃ w g w' : ℂ → ℂ, Pr (phi m z) (kk m z l) h p w g ∧ Pr (phi m z) (kk m z l') h' p w' g := by
    intro p hp h0
    obtain ⟨w, g, h1⟩ := H.pr hp h0
    obtain ⟨w', g', h2⟩ := H'.pr hp h0
    obtain ⟨e, he, h3⟩ := sq_dich h1.hg h2.hg (by filter_upwards [h1.ev, h2.ev] with q h4 h5; rw [h4.2.2, h5.2.2])
    refine ⟨w, g, fun q => e * w' q, h1, analyticAt_const.mul h2.hw, h1.hg, ?_⟩
    filter_upwards [h2.ev, h3, h1.ev, h2.hw.eventually_analyticAt] with q h4 h5 h6 h7
    refine ⟨?_, ?_, h6.2.2⟩
    · rw [h4.1]; rcases he with rfl | rfl <;> simp
    · rw [deriv_const_mul _ h7.differentiableAt, h4.2.1, h5]; ring
  choose! w g w' h1 h2 using key
  let h'' : ℂ → ℝ := fun p => if p ≠ 0 ∧ ∀ k, p ^ 2 ≠ z k ^ 2 then |(a * w p p + b * w' p p).im| else 0
  have loc : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ z k ^ 2) → ∀ᶠ q in 𝓝 p, h'' q = |(a * w p q + b * w' p q).im| := by
    intro p hp h0
    have ho : ∀ᶠ q in 𝓝 p, q ≠ 0 ∧ ∀ k, q ^ 2 ≠ z k ^ 2 := by
      refine (isOpen_ne.eventually_mem hp).and (eventually_all.2 fun k => ?_)
      exact ((continuous_pow 2).continuousAt (x := p)).eventually_ne (h0 k)
    filter_upwards [ho, (h1 p hp h0).nhds, (h2 p hp h0).nhds] with q h3 h4 h5
    simp only [h'', h3, and_self, implies_true, ne_eq, not_false_eq_true, if_true]
    have h6 := h1 q h3.1 h3.2
    have h7 := h2 q h3.1 h3.2
    have hg0 : ∃ᶠ x in 𝓝 q, g p x ≠ 0 := (Eventually.frequently (by
      filter_upwards [h4.ev, (phi_an (m := m) (z := z) h3.1).continuousAt.eventually_ne (phi_ne h3.1 h3.2)] with x h8 h9 h10
      rw [← h8.2.2, h10] at h9; simp at h9))
    obtain ⟨e, he, h8⟩ := sq_dich h6.hg h4.hg (by filter_upwards [h4.ev, h6.ev] with x h9 h10; rw [h9.2.2, h10.2.2])
    obtain ⟨c, hc, h9⟩ := h4.rel h6 (nondeg hm hR hz hl q) hg0 he h8
    obtain ⟨c', hc', h10⟩ := h5.rel h7 (nondeg hm hR hz hl' q) hg0 he h8
    rw [h9.self_of_nhds, h10.self_of_nhds]
    rcases he with rfl | rfl
    · congr 1; simp [hc, hc']
    · rw [← abs_neg]; congr 1; simp [hc, hc']; ring
  have hbd : ∀ p, h'' p ≤ |a| * h p + |b| * h' p := by
    intro p
    by_cases h3 : p ≠ 0 ∧ ∀ k, p ^ 2 ≠ z k ^ 2
    · simp only [h'', if_pos h3]
      rw [(h1 p h3.1 h3.2).ev.self_of_nhds.1, (h2 p h3.1 h3.2).ev.self_of_nhds.1, ← abs_mul, ← abs_mul]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; simp
    · simp only [h'', if_neg h3]
      have := H.nonneg p; have := H'.nonneg p; positivity
  have hnn : ∀ p, 0 ≤ h'' p := fun p => by
    simp only [h'']; split_ifs
    · exact abs_nonneg _
    · exact le_refl _
  have hz0 : ∀ p k, p ^ 2 = z k ^ 2 → h'' p = 0 := fun p k hk => by
    simp only [h'']; rw [if_neg]; exact fun h3 => h3.2 k hk
  have hloc : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ z k ^ 2) → Loc (fun p => phi m z p * kk m z ((a : ℂ) • l + (b : ℂ) • l') p ^ 2) h'' p := by
    intro p hp h0
    refine ⟨fun q => a * w p q + b * w' p q, (analyticAt_const.mul (h1 p hp h0).hw).add (analyticAt_const.mul (h2 p hp h0).hw), ?_⟩
    filter_upwards [loc p hp h0, (h1 p hp h0).ev, (h2 p hp h0).ev, (h1 p hp h0).hw.eventually_analyticAt, (h2 p hp h0).hw.eventually_analyticAt] with q h3 h4 h5 h6 h7
    refine ⟨h3, ?_⟩
    have h8 := ((h6.differentiableAt.hasDerivAt.const_mul (a : ℂ)).add (h7.differentiableAt.hasDerivAt.const_mul (b : ℂ))).deriv
    have h9 : deriv (fun q => a * w p q + b * w' p q) q = a * deriv (w p) q + b * deriv (w' p) q := h8
    rw [h9, h4.2.1, h5.2.1, kk_add, ← h4.2.2]; ring
  refine ⟨h'', fun p hp => ?_, hnn, hz0, hloc⟩
  by_cases h0 : ∀ k, p ^ 2 ≠ z k ^ 2
  · exact (hloc p hp h0).cont
  · push Not at h0
    obtain ⟨k, hk⟩ := h0
    unfold ContinuousAt
    rw [hz0 p k hk]
    refine squeeze_zero hnn hbd ?_
    have h3 := ((H.cont p hp).tendsto.const_mul |a|).add ((H'.cont p hp).tendsto.const_mul |b|)
    rw [H.zero p k hk, H'.zero p k hk] at h3
    simpa using h3

theorem HV.smul {m : ℕ} {z l : Fin n → ℂ} (H : HV m z l) (a : ℝ) : HV m z ((a : ℂ) • l) := by
  obtain ⟨h, H⟩ := H
  refine ⟨fun p => |a| * h p, fun p hp => continuousAt_const.mul (H.cont p hp), fun p => mul_nonneg (abs_nonneg _) (H.nonneg p), fun p k hk => by rw [H.zero p k hk, mul_zero], fun p hp h0 => ?_⟩
  obtain ⟨w, hw, hq⟩ := H.loc p hp h0
  refine ⟨fun q => a * w q, analyticAt_const.mul hw, ?_⟩
  filter_upwards [hq, hw.eventually_analyticAt] with q h1 h2
  refine ⟨by rw [h1.1, Complex.im_ofReal_mul, abs_mul], ?_⟩
  have h3 : kk m z ((a : ℂ) • l) q = a * kk m z l q := by
    have := kk_add m z l 0 a 0 q; simpa using this
  rw [deriv_const_mul _ h2.differentiableAt, mul_pow, h1.2, h3]; ring

theorem HV.add' {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l l' : Fin n → ℂ} (hz : Sp R z) (H : HV m z l) (H' : HV m z l') : HV m z (l + l') := by
  by_cases h1 : l = 0
  · rwa [h1, zero_add]
  by_cases h2 : l' = 0
  · rwa [h2, add_zero]
  have := HV.comb hm hR hz H H' h1 h2 1 1
  simpa using this

theorem HV.sum {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (hz : Sp R z) {ι : Type*} (s : Finset ι) {l : ι → Fin n → ℂ} (H : ∀ i, HV m z (l i)) (a : ι → ℝ) :
    HV m z (∑ i ∈ s, (a i : ℂ) • l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HV.zero m z
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact HV.add' hm hR hz ((H i).smul _) ih

end DNPOS
