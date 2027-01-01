/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PuncturedPreconnected
public import Library.MilnorTools.PosoddOfPeriods

@[expose] public section

/-!
# The points with real periods are a cone (type `D_n`)

HAND PROOF.
1. (`isF_real_smul`) A homogeneous polynomial function `f` of degree `D` satisfies `f(t x) = t^D f(x)` for real `t`.
2. (`hasHeight_smul`) Let `x` have a height function `h` for the polynomial `F` of its one-form (all periods are real). For `t > 0` the substitution `p ↦ p/t` carries the domain for `t x` onto the domain for `x`. By step 1 the polynomial for `t x` is a power of `t` times the polynomial for `x` at `p/t`. So the same power of `t` times `h(p/t)` is a height function for `t x`. The continuity and the local form of the height go over with the substitution.
3. (`realPeriods_of_point`) The set of the points that are `0` or have real periods is closed (`hasHeight_closed`), and by step 2 it is stable under all `t ≥ 0`. With the hypothesis on each point this is the statement `RealPeriods`.
4. (`posodd_of_point`) `posodd_of_periods` gives the positivity statement for type `D_n` from step 3.

FIDELITY. This is a support file. It states no printed result. `PointPeriods` is a hypothesis of the two last theorems, not a theorem of this file.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

theorem isF_real_smul {D : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsF D f) (t : ℝ) (x : Fin n → ℂ) : f (t • x) = ((t ^ D : ℝ) : ℂ) * f x := by
  obtain ⟨P, h1, h2⟩ := hf
  rw [h2, h2]
  have h3 : (t • x : Fin n → ℂ) = fun i => (t : ℂ) * x i := by ext i; simp
  rw [h3]
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h5 : ∑ i, d i = D := by
    have := h1 (MvPolynomial.mem_support_iff.1 hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, h5]
  push_cast; ring

/-- **The points with real periods form a cone.** -/
theorem hasHeight_smul (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} {x : Fin n → ℂ} (H : HasHeight m e x) {t : ℝ} (ht : 0 < t) : HasHeight m e (t • x) := by
  obtain ⟨h1, h2, F, h, hFc, hF, hH⟩ := H
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hdom : ∀ p ∈ dom (t • x), p / t ∈ dom x := by
    rintro p (hp | ⟨k, hk⟩)
    · exact Or.inl (div_ne_zero hp ht0)
    · refine Or.inr ⟨k, ?_⟩
      have : (t : ℂ) * x k = 0 := by simpa using hk
      exact (mul_eq_zero.1 this).resolve_left ht0
  have hdc : Continuous fun p : ℂ => p / t := by fun_prop
  refine ⟨?_, ?_, fun p => (t : ℂ) ^ (2 * m * (n - 1)) * F (p / t), fun p => t ^ (m * (n - 1) + 1) * h (p / t), ?_, ?_, ?_⟩
  · rw [isF_real_smul (isF_rho hn hm e).1, Complex.im_ofReal_mul, h1, mul_zero]
  · rw [isF_real_smul (isF_rho hn hm e).2, Complex.im_ofReal_mul, h2, mul_zero]
  · exact continuousOn_const.mul (hFc.comp hdc.continuousOn hdom)
  · intro p hp
    have h3 := hF (p / t) (div_ne_zero hp ht0)
    have h4 : ∀ k, (p ^ 2 - (t • x) k ^ 2) ^ m = (t : ℂ) ^ (2 * m) * ((p / t) ^ 2 - x k ^ 2) ^ m := by
      intro k
      rw [pow_mul, ← mul_pow]
      congr 1
      simp only [Pi.smul_apply, Complex.real_smul]
      field_simp
    simp only [h4]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h5 : p ^ (2 * m) = (t : ℂ) ^ (2 * m) * (p / t) ^ (2 * m) := by rw [← mul_pow]; congr 1; field_simp
    rw [h5]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc _ = (t : ℂ) ^ (2 * m * j) * (t : ℂ) ^ (2 * m) * (F (p / t) * (p / t) ^ (2 * m)) := by ring
      _ = _ := by rw [h3]; ring
  · refine ⟨continuousOn_const.mul (hH.cont.comp hdc.continuousOn hdom), fun p hp => mul_nonneg (by positivity) (hH.nonneg _ (hdom p hp)), fun p hp h3 => ?_, fun p hp h3 => ?_⟩
    · have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ ht0)
      simp only [hH.zero _ (hdom p hp) h4, mul_zero]
    · have h4 : F (p / t) ≠ 0 := fun h5 => h3 (by simp only [h5, mul_zero])
      obtain ⟨w, hw, hq⟩ := hH.loc _ (hdom p hp) h4
      have hda : AnalyticAt ℂ (fun p : ℂ => p / t) p := by
        have : (fun p : ℂ => p / t) = fun p => p * (t : ℂ)⁻¹ := by ext; rw [div_eq_mul_inv]
        rw [this]; exact analyticAt_id.mul analyticAt_const
      have hwc : AnalyticAt ℂ (fun p : ℂ => w (p / t)) p := AnalyticAt.comp_of_eq (g := w) (f := fun p : ℂ => p / t) hw hda rfl
      refine ⟨fun p => ((t ^ (m * (n - 1) + 1) : ℝ) : ℂ) * w (p / t), analyticAt_const.mul hwc, ?_⟩
      have hda2 : ∀ᶠ q in 𝓝 p, AnalyticAt ℂ w (q / t) := (hdc.tendsto p).eventually hw.eventually_analyticAt
      filter_upwards [(hdc.tendsto p).eventually hq, hda2] with q h5 h6
      refine ⟨?_, ?_⟩
      · rw [h5.1, Complex.im_ofReal_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t ^ (m * (n - 1) + 1))]
      · have h7 : HasDerivAt (fun q : ℂ => w (q / t)) (deriv w (q / t) * (1 / t)) q :=
          HasDerivAt.comp_of_eq (h₂ := w) (h := fun q : ℂ => q / t) q h6.differentiableAt.hasDerivAt ((hasDerivAt_id q).div_const _) rfl
        rw [(h7.const_mul _).deriv, ← h5.2]
        push_cast
        have h8 : (t : ℂ) ^ (2 * m * (n - 1)) = ((t : ℂ) ^ (m * (n - 1))) ^ 2 := by rw [← pow_mul]; congr 1; ring
        rw [h8]
        field_simp
        ring

/-- **The missing sentence, point by point**: with one number `e ≠ 0`, each point `z` of `SIG_1^(m)` is `0` or has real periods. -/
def PointPeriods (n : ℕ) [Fact (4 ≤ n)] (χ : Fin n → Bool) (m : ℕ) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ ∀ z ∈ REDS.SIG1S (Phi n) (dv n) χ m (2 * n - 2), toC n z = 0 ∨ HasHeight m e (toC n z)

theorem realPeriods_of_point (n : ℕ) [hn : Fact (4 ≤ n)] {χ : Fin n → Bool} {m : ℕ} (hm : 1 ≤ m) (H : PointPeriods n χ m) : RealPeriods n χ m := by
  have hn1 : 1 ≤ n := by have := hn.out; omega
  obtain ⟨e, he, H⟩ := H
  refine ⟨e, he, {x | x = 0 ∨ HasHeight m e x}, hasHeight_closed hn1 hm, ?_, fun x hx h0 => hx.resolve_left h0, H⟩
  rintro x (rfl | hx) t ht
  · exact Or.inl (smul_zero _)
  · exact Or.inr (hasHeight_smul hn1 hm hx ht)

/-- **POSODD for D_n from the pointwise period sentence.** -/
theorem posodd_of_point (n : ℕ) [Fact (4 ≤ n)] (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ χ, THMRED.IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ → PointPeriods n χ m) :
    REDS.POSODDS (fun i j : Fin n => (CartanMatrix.D n i j : ℝ)) m :=
  posodd_of_periods n m hm fun χ hχ => realPeriods_of_point n hm (H χ hχ)

end DNPOS
