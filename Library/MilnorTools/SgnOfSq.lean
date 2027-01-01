/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ParamDeriv

@[expose] public section

/-!
# Local models of a quadratic differential and the height of its primitive

HAND PROOF. Here `φ(p) = ∏ (p² - z_k²)^m / p^(2m)`, and `k(p)` is a combination, with coefficients `l`, of rational functions with simple poles at the points `±z_j`. The special points are `0` and `±z_j`. A height is a function that is locally `|Im w|` for a primitive `w` of `√φ · k`.
(1) `Sp.pair`, `Sp.ne`, `Sp.reg`, `Sp.disc`: if the special points are at distances of at least `3R`, then discs of radius `R` around them are apart; this is the triangle inequality.
(2) `sgn_of_sq`: `p² = a²` gives `p = ±a`. `sq_dich`: two holomorphic functions near a point with equal squares are equal up to one sign near the point, because the zeros of a holomorphic function that is not `0` are isolated.
(3) `zero_mod`: for odd `m`, near `ζ = ±z_j` the function `φ k²` is `(p - ζ)^(m-2)` times the square of a holomorphic function and a function without zeros, and `exists_mod` gives the local model.
(4) `kk_poly`, `nondeg`: `φ k²` is not `0` on an open set if the vector of the coefficients is not `0`. Multiply `k` by the product of all `p² - z_j²`; the result is a polynomial. If the statement is false, it has infinitely many zeros, so it is `0`, and its values at the `z_j` give that all coefficients are `0`.
(5) `exists_pr`: near a regular point there are holomorphic `w` and `g` with `g² = φ` and `w' = g k`, such that the height is `|Im w|`. `Pr.indep`: `|Im(w + g N)|` does not depend on the choice. Another pair is `(±w + c, ±g)`, and `c` is real because the two heights are equal near the point (`abs_const`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

noncomputable def phi (m : ℕ) (z : Fin n → ℂ) (p : ℂ) : ℂ := (∏ k, (p ^ 2 - z k ^ 2) ^ m) / p ^ (2 * m)

/-- a height for the functional `l` at the point `z` (all `z_k ≠ 0`): the periods of `l(g v dp)` are real -/
structure HVh (m : ℕ) (z l : Fin n → ℂ) (h : ℂ → ℝ) : Prop where
  cont : ∀ p, p ≠ 0 → ContinuousAt h p
  nonneg : ∀ p, 0 ≤ h p
  zero : ∀ p k, p ^ 2 = z k ^ 2 → h p = 0
  loc : ∀ p, p ≠ 0 → (∀ k, p ^ 2 ≠ z k ^ 2) → Loc (fun p => phi m z p * kk m z l p ^ 2) h p

def HV (m : ℕ) (z l : Fin n → ℂ) : Prop := ∃ h, HVh m z l h

/-- the special points are separated by `3 R` -/
structure Sp (R : ℝ) (z : Fin n → ℂ) : Prop where
  a : ∀ k, 3 * R ≤ ‖z k‖
  b : ∀ j k, j ≠ k → 3 * R ≤ ‖z k - z j‖ ∧ 3 * R ≤ ‖z k + z j‖

theorem Sp.pair {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (H : Sp R z) {s t : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (k j : Fin n) :
    s * z k = t * z j ∨ 3 * R ≤ ‖s * z k - t * z j‖ := by
  by_cases hjk : j = k
  · subst hjk
    have h1 := H.a j
    have h2 : ‖z j + z j‖ = 2 * ‖z j‖ := by rw [← two_mul, norm_mul]; simp
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · left; rfl
    · right; rw [show (1 : ℂ) * z j - -1 * z j = z j + z j by ring, h2]; linarith
    · right; rw [show (-1 : ℂ) * z j - 1 * z j = -(z j + z j) by ring, norm_neg, h2]; linarith
    · left; rfl
  · obtain ⟨h1, h2⟩ := H.b j k hjk
    right
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · rw [show (1 : ℂ) * z k - 1 * z j = z k - z j by ring]; exact h1
    · rw [show (1 : ℂ) * z k - -1 * z j = z k + z j by ring]; exact h2
    · rw [show (-1 : ℂ) * z k - 1 * z j = -(z k + z j) by ring, norm_neg]; exact h2
    · rw [show (-1 : ℂ) * z k - -1 * z j = -(z k - z j) by ring, norm_neg]; exact h1

theorem Sp.ne {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (H : Sp R z) (k : Fin n) : z k ≠ 0 := norm_pos_iff.1 (by have := H.a k; linarith)

theorem Sp.reg {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (H : Sp R z) (j k : Fin n) (h : j ≠ k) : z k - z j ≠ 0 ∧ z k + z j ≠ 0 :=
  ⟨norm_pos_iff.1 (by have := (H.b j k h).1; linarith), norm_pos_iff.1 (by have := (H.b j k h).2; linarith)⟩

theorem sgn_of_sq {p a : ℂ} (h : p ^ 2 = a ^ 2) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ p = s * a := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩

/-- off the special points near a special point -/
theorem Sp.disc {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (H : Sp R z) {s : ℂ} (hs : s = 1 ∨ s = -1) (k : Fin n) {p : ℂ} (hp : ‖p - s * z k‖ < R) :
    p ≠ 0 ∧ p + s * z k ≠ 0 ∧ (∀ j, j ≠ k → p ^ 2 - z j ^ 2 ≠ 0) ∧ (p ≠ s * z k → ∀ j, p ^ 2 ≠ z j ^ 2) := by
  have hs1 : ‖s‖ = 1 := by rcases hs with h | h <;> rw [h] <;> simp
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> ring
  have hn : ‖s * z k‖ = ‖z k‖ := by rw [norm_mul, hs1, one_mul]
  have key : ∀ j, p ^ 2 = z j ^ 2 → p = s * z k := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := sgn_of_sq hj
    rcases H.pair hR ht hs j k with h1 | h1
    · exact h1
    · linarith
  refine ⟨?_, ?_, fun j hj h0 => ?_, fun h j hj => h (key j hj)⟩
  · rintro rfl
    rw [zero_sub, norm_neg, hn] at hp
    linarith [H.a k]
  · intro h0
    have h1 : p - s * z k = -(2 * (s * z k)) := by linear_combination h0
    rw [h1, norm_neg, norm_mul, hn] at hp
    simp at hp
    linarith [H.a k]
  · have h1 := key j (sub_eq_zero.1 h0)
    rw [h1, mul_pow, hs2, one_mul] at h0
    have h2 := H.reg hR j k hj
    have h3 : (z k - z j) * (z k + z j) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h2.1 h4
    · exact h2.2 h4

theorem zero_mod {m : ℕ} (hm : Odd m) {R r : ℝ} (hr : 0 < r) (hR : R = r ^ 2) {z : Fin n → ℂ} (H : Sp R z) (l : Fin n → ℂ) {s : ℂ} (hs : s = 1 ∨ s = -1) (k : Fin n) :
    ∃ Ω, Mod (fun p => phi m z p * kk m z l p ^ 2) (s * z k) r Ω := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> ring
  set ζ := s * z k with hζ
  have hD : ∀ p ∈ ball ζ (r ^ 2), ‖p - ζ‖ < R := fun p hp => by rw [hR]; rwa [mem_ball, dist_eq_norm] at hp
  refine exists_mod (A := fun p => (p + ζ) ^ m * (∏ j ∈ Finset.univ.erase k, (p ^ 2 - z j ^ 2) ^ m) / p ^ (2 * m))
    (a := fun p => l k * (-(m * z k) / (p + ζ)) + (p - ζ) * ∑ j ∈ Finset.univ.erase k, l j * vk m z p j) hr ?_ ?_ ?_ hm ?_
  · intro p hp
    obtain ⟨h1, _, _, _⟩ := H.disc hR0 hs k (hD p hp)
    have h1' := pow_ne_zero (2 * m) h1
    refine DifferentiableAt.differentiableWithinAt ?_
    fun_prop (disch := assumption)
  · intro p hp
    obtain ⟨h1, h2, h3, _⟩ := H.disc hR0 hs k (hD p hp)
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (h3 j (Finset.ne_of_mem_erase hj)))) (pow_ne_zero _ h1)
  · intro p hp
    obtain ⟨h1, h2, h3, _⟩ := H.disc hR0 hs k (hD p hp)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (by fun_prop (disch := assumption) : DifferentiableAt ℂ (fun p => l k * (-(m * z k) / (p + ζ))) p).fun_add ((by fun_prop : DifferentiableAt ℂ (fun p => p - ζ) p).fun_mul ?_)
    refine DifferentiableAt.fun_sum fun j hj => (differentiableAt_const _).mul ?_
    unfold vk
    have h3' := h3 j (Finset.ne_of_mem_erase hj)
    fun_prop (disch := assumption)
  · intro p hp hpζ
    obtain ⟨h1, h2, h3, _⟩ := H.disc hR0 hs k (hD p hp)
    have h4 : p - ζ ≠ 0 := sub_ne_zero.2 hpζ
    have h5 : p ^ 2 - z k ^ 2 = (p - ζ) * (p + ζ) := by
      have : ζ ^ 2 = z k ^ 2 := by rw [hζ, mul_pow, hs2, one_mul]
      rw [← this]; ring
    have h6 : kk m z l p = (l k * (-(m * z k) / (p + ζ)) + (p - ζ) * ∑ j ∈ Finset.univ.erase k, l j * vk m z p j) / (p - ζ) := by
      unfold kk
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have h7 : vk m z p k = -(m * z k) / (p + ζ) / (p - ζ) := by unfold vk; rw [h5, div_div]; congr 1; ring
      rw [h7]
      field_simp
    have h8 : phi m z p = (p - ζ) ^ m * ((p + ζ) ^ m * (∏ j ∈ Finset.univ.erase k, (p ^ 2 - z j ^ 2) ^ m) / p ^ (2 * m)) := by
      unfold phi
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), h5, mul_pow]; ring
    show phi m z p * kk m z l p ^ 2 = _
    rw [h6, h8]

theorem kk_poly {m : ℕ} {z l : Fin n → ℂ} {q : ℂ} (h : ∀ k, q ^ 2 - z k ^ 2 ≠ 0) :
    kk m z l q * ∏ j, (q ^ 2 - z j ^ 2) = ∑ k, -(l k * (m * z k)) * ∏ j ∈ Finset.univ.erase k, (q ^ 2 - z j ^ 2) := by
  unfold kk vk
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have := h k
  field_simp

theorem nondeg {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℂ} (H : Sp R z) (hl : l ≠ 0) (p : ℂ) :
    ¬ ∀ᶠ q in 𝓝 p, phi m z q * kk m z l q ^ 2 = 0 := by
  intro hev
  open Polynomial in
  let Q : ℂ[X] := ∑ k, C (-(l k * (m * z k))) * ∏ j ∈ Finset.univ.erase k, (X ^ 2 - C (z j ^ 2))
  open Polynomial in
  let P : ℂ[X] := X * (∏ j, (X ^ 2 - C (z j ^ 2))) * Q
  have hQe : ∀ q, Q.eval q = ∑ k, -(l k * (m * z k)) * ∏ j ∈ Finset.univ.erase k, (q ^ 2 - z j ^ 2) := by
    intro q; simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  have h1 : ∀ᶠ q in 𝓝 p, P.IsRoot q := by
    filter_upwards [hev] with q hq
    show P.eval q = 0
    simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C]
    by_cases h0 : q = 0
    · rw [h0]; simp
    by_cases h2 : ∃ j, q ^ 2 - z j ^ 2 = 0
    · obtain ⟨j, hj⟩ := h2
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]; simp
    push Not at h2
    have h3 : phi m z q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h2 j)) (pow_ne_zero _ h0)
    have h4 : kk m z l q = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hq).resolve_left h3)
    rw [hQe, ← kk_poly h2, h4]; simp
  have h2 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (infinite_of_mem_nhds p h1)
  have h3 : ∀ j, (Polynomial.X ^ 2 - Polynomial.C (z j ^ 2) : Polynomial ℂ) ≠ 0 := fun j => (Polynomial.monic_X_pow_sub_C _ two_ne_zero).ne_zero
  have h4 : Q = 0 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero Polynomial.X_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h3 j))
  apply hl
  funext k
  have h5 := hQe (z k)
  rw [h4, Polynomial.eval_zero, Finset.sum_eq_single k] at h5
  · have h6 : ∏ j ∈ Finset.univ.erase k, (z k ^ 2 - z j ^ 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => by
      obtain ⟨h7, h8⟩ := H.reg hR j k (Finset.ne_of_mem_erase hj)
      rw [show z k ^ 2 - z j ^ 2 = (z k - z j) * (z k + z j) by ring]; exact mul_ne_zero h7 h8
    have h7 := (mul_eq_zero.1 h5.symm).resolve_right h6
    have h8 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h9 := H.ne hR k
    simpa [h8, h9] using h7
  · intro j _ hj
    rw [Finset.prod_eq_zero (i := k) (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ k⟩) (sub_self _), mul_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- `h = |Im w|`, `w' = g k`, `g² = f` near `p`. -/
structure Pr (f k : ℂ → ℂ) (h : ℂ → ℝ) (p : ℂ) (w g : ℂ → ℂ) : Prop where
  hw : AnalyticAt ℂ w p
  hg : AnalyticAt ℂ g p
  ev : ∀ᶠ q in 𝓝 p, h q = |(w q).im| ∧ deriv w q = g q * k q ∧ g q ^ 2 = f q

theorem sq_dich {a b : ℂ → ℂ} {p : ℂ} (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p) (h : ∀ᶠ q in 𝓝 p, a q ^ 2 = b q ^ 2) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ᶠ q in 𝓝 p, a q = e * b q := by
  rcases (ha.sub hb).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact ⟨1, Or.inl rfl, h1.mono fun q hq => by rw [one_mul]; exact sub_eq_zero.1 hq⟩
  rcases (ha.add hb).eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact ⟨-1, Or.inr rfl, h3.mono fun q hq => by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left hq⟩
  exfalso
  obtain ⟨q, ⟨h4, h5⟩, h6⟩ := ((h1.and h3).and (h.filter_mono nhdsWithin_le_nhds)).exists
  have : (a q - b q) * (a q + b q) = 0 := by linear_combination h6
  rcases mul_eq_zero.1 this with h7 | h7
  · exact h4 h7
  · exact h5 h7

theorem Pr.nhds {f k : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} {w g : ℂ → ℂ} (H : Pr f k h p w g) : ∀ᶠ q in 𝓝 p, Pr f k h q w g := by
  filter_upwards [H.hw.eventually_analyticAt, H.hg.eventually_analyticAt, H.ev.eventually_nhds] with q h1 h2 h3 using ⟨h1, h2, h3⟩

theorem exists_pr {f k : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} (hf : AnalyticAt ℂ f p) (hf0 : f p ≠ 0) (hk : AnalyticAt ℂ k p) (H : Loc (fun p => f p * k p ^ 2) h p) :
    ∃ w g, Pr f k h p w g := by
  obtain ⟨w, hw, hq⟩ := H
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and (hf.continuousAt.eventually_ne hf0))
  obtain ⟨g, hg, hg2⟩ := exists_sqrt_ball (fun q hq => (h1 q hq).1.differentiableAt.differentiableWithinAt) (fun q hq => (h1 q hq).2)
  have hga : AnalyticAt ℂ g p := hg.analyticAt (ball_mem_nhds p hr)
  obtain ⟨e, he, h2⟩ := sq_dich hw.deriv (hga.mul hk) (by
    filter_upwards [hq, ball_mem_nhds p hr] with q h3 h4
    rw [h3.2, Pi.mul_apply, mul_pow, hg2 q h4])
  refine ⟨w, fun q => e * g q, hw, analyticAt_const.mul hga, ?_⟩
  filter_upwards [hq, h2, ball_mem_nhds p hr] with q h3 h4 h5
  refine ⟨h3.1, by rw [h4, Pi.mul_apply]; ring, ?_⟩
  rw [mul_pow, hg2 q h5]
  rcases he with rfl | rfl <;> ring

/-- The corrected height does not depend on the pair. -/
theorem Pr.indep {f k : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} {w g w₂ g₂ : ℂ → ℂ} (H : Pr f k h p w g) (H₂ : Pr f k h p w₂ g₂)
    (hn : ¬ ∀ᶠ q in 𝓝 p, f q * k q ^ 2 = 0) (N : ℂ → ℂ) : ∀ᶠ q in 𝓝 p, |(w q + g q * N q).im| = |(w₂ q + g₂ q * N q).im| := by
  obtain ⟨e, he, h1⟩ := sq_dich H₂.hg H.hg (by filter_upwards [H.ev, H₂.ev] with q h2 h3; rw [h2.2.2, h3.2.2])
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
  have hc : c.im = 0 := by
    rcases he with rfl | rfl
    · refine (abs_const H.hw hnd (c := 0) (c' := c.im) ?_).symm
      filter_upwards [H.ev, H₂.ev, h5] with q h6 h7 h8
      rw [add_zero, ← h6.1, h7.1, h8]; simp
    · have := abs_const_neg H.hw hnd (c := 0) (c' := c.im) (by
        filter_upwards [H.ev, H₂.ev, h5] with q h6 h7 h8
        rw [add_zero, ← h6.1, h7.1, h8]; simp)
      linarith
  filter_upwards [h5, h1] with q h6 h7
  rw [h6, h7]
  rcases he with rfl | rfl
  · congr 1; simp [hc]
  · have h8 : (-1 * w q + c + -1 * g q * N q).im = -(w q + g q * N q).im := by
      rw [show (-1 * w q + c + -1 * g q * N q) = -(w q + g q * N q) + c by ring, Complex.add_im (-(w q + g q * N q)) c, hc, add_zero, Complex.neg_im]
    rw [h8, abs_neg]

end DNPOS
