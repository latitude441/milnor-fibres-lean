/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EvalExpNe

@[expose] public section

/-!
# An energy inequality for a function with two ends

HAND PROOF. A height function `h` for a holomorphic `f` is locally `|Im w|` with `w'² = f`, and it is `0` where `f = 0`. The composition with the exponential function and with `z ↦ -z` gives again height functions (`HeightOn.exp`, `HeightOn.neg`).
The theorem `two_ends`: let `f` and `h` have the period `2πi`. At the right end, `f` is `(c e^(κz))²` times a polynomial in `e^(-z)`, and this polynomial has the square root `P` up to a high order, without the term that gives a residue; the same holds at the left end with `c'`, `κ'`, `P'`. Integration of the square root gives a growing part `A` (`endA`) and a decaying part `B` (`endB`), and
`A'`, `B'` at the other end. Write `⟨A, B⟩ = ∑ k Re(A_k B_k)` (`esum`). The claim is `⟨A, B⟩ + ⟨A', B'⟩ > 0`.
(1) By `end_data`, for large `|Re z|` the height `h` is the absolute value of the imaginary part of an explicit function `T₁` at the right end and `T₂` at the left end.
(2) For each sign `ε = ±1` there is a continuous signed function `s` with `|s| = h` that is `Im T₁` at the right end and `ε Im T₂` at the left end (`exists_signed`). It has the period `2πi`, because the strip of one period is compact for bounded `Re z`.
(3) Compare `s` with the function `Im (A(e^z) + ε A'(e^(-z)))`. The flux of the difference through the two ends is `2π (⟨A, B⟩ + ⟨A', B'⟩ - 2ε ⟨A, A'⟩)` (`flux_right` at each end), and it is an energy, so it is `≥ 0`. If it is `0`, the derivatives of the two functions agree where `s ≠ 0`.
(4) The sum of the inequalities for `ε = 1` and `ε = -1` gives `⟨A, B⟩ + ⟨A', B'⟩ ≥ 0`. If this is `0`, both energies are `0`, and the two conclusions of (3) contradict each other, for this reason: the comparison functions for `ε = 1` and `ε = -1` then have the same derivative near the right end, so the part `A'` in which they differ has the derivative `0` on an open set and has no terms; but one of its coefficients is not `0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology Polynomial

namespace DNPOS

theorem ana_comp {g f : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (fun z => g (f z)) x :=
  AnalyticAt.comp hg hf

theorem exists_strip (p : ℂ) : ∃ n : ℤ, 0 ≤ (p + n * (2 * Real.pi * Complex.I)).im ∧ (p + n * (2 * Real.pi * Complex.I)).im ≤ 2 * Real.pi ∧
    (p + n * (2 * Real.pi * Complex.I)).re = p.re := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨-⌊p.im / (2 * Real.pi)⌋, ?_⟩
  have him : (p + (-⌊p.im / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I)).im = p.im - ⌊p.im / (2 * Real.pi)⌋ * (2 * Real.pi) := by simp; ring
  have h1 := Int.floor_le (p.im / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (p.im / (2 * Real.pi))
  rw [le_div_iff₀ h2pi] at h1
  rw [div_lt_iff₀ h2pi] at h2
  rw [him]
  refine ⟨by linarith, by linarith, by simp⟩

theorem HeightOn.neg {f : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn univ f h) : HeightOn univ (fun z => f (-z)) (fun z => h (-z)) where
  cont := continuousOn_univ.2 ((continuousOn_univ.1 H.cont).comp continuous_neg)
  nonneg := fun p _ => H.nonneg _ (mem_univ _)
  zero := fun p _ => H.zero _ (mem_univ _)
  loc := by
    intro p _ hp
    obtain ⟨w, hw, hq⟩ := H.loc (-p) (mem_univ _) hp
    have hn : Tendsto (fun z : ℂ => -z) (𝓝 p) (𝓝 (-p)) := continuous_neg.tendsto p
    refine ⟨fun z => w (-z), ana_comp (f := fun z : ℂ => -z) hw analyticAt_id.neg, ?_⟩
    filter_upwards [hn.eventually hq] with q h1
    refine ⟨h1.1, ?_⟩
    rw [deriv_comp_neg, neg_sq]; exact h1.2

/-- Pull-back of a height function by the exponential function. -/
theorem HeightOn.exp {U : Set ℂ} (hU : ∀ p, p ≠ 0 → p ∈ U) {f : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn U f h) :
    HeightOn univ (fun z => f (Complex.exp z) * Complex.exp z ^ 2) (fun z => h (Complex.exp z)) where
  cont := by
    refine H.cont.comp Complex.continuous_exp.continuousOn fun z _ => hU _ (Complex.exp_ne_zero z)
  nonneg := fun p _ => H.nonneg _ (hU _ (Complex.exp_ne_zero _))
  zero := fun p _ h0 => H.zero _ (hU _ (Complex.exp_ne_zero _)) ((mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 (Complex.exp_ne_zero _)))
  loc := by
    intro p _ hp
    obtain ⟨w, hw, hq⟩ := H.loc (Complex.exp p) (hU _ (Complex.exp_ne_zero _)) (left_ne_zero_of_mul hp)
    have hn : Tendsto Complex.exp (𝓝 p) (𝓝 (Complex.exp p)) := Complex.continuous_exp.tendsto p
    refine ⟨fun z => w (Complex.exp z), ana_comp (f := Complex.exp) hw analyticAt_cexp, ?_⟩
    filter_upwards [hn.eventually hq, hn.eventually hw.eventually_analyticAt] with q h1 h2
    refine ⟨h1.1, ?_⟩
    have h3 : HasDerivAt (fun z => w (Complex.exp z)) (deriv w (Complex.exp q) * Complex.exp q) q :=
      h2.differentiableAt.hasDerivAt.comp q (Complex.hasDerivAt_exp q)
    rw [h3.deriv, mul_pow, h1.2]

theorem coeff_add_C (B : ℂ[X]) (r : ℂ) (k : ℕ) : (k : ℂ) * (B + C r).coeff k = k * B.coeff k := by
  rcases k with _ | k
  · simp
  · simp [coeff_C]

theorem endA_natDegree (c : ℂ) (κ : ℕ) (P : ℂ[X]) : (endA c κ P).natDegree ≤ κ := sum_natDegree _ _

theorem endB_natDegree (c : ℂ) (κ K : ℕ) (P : ℂ[X]) : (endB c κ K P).natDegree ≤ K := sum_natDegree _ _

theorem endA_coeff0 (c : ℂ) (κ : ℕ) (P : ℂ[X]) : (endA c κ P).coeff 0 = 0 := sum_coeff0 _ _

/-- The energy sum. -/
noncomputable def esum (K : ℕ) (A B : ℂ[X]) : ℝ := ∑ k ∈ Finset.range (K + 1), (k * (A.coeff k * B.coeff k)).re

theorem sum_split (K : ℕ) (A B D : ℂ[X]) (r : ℂ) :
    ∑ k ∈ Finset.range (K + 1), (k : ℝ) * (A.coeff k * ((B + C r).coeff k - D.coeff k)).re = esum K A B - esum K A D := by
  unfold esum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.sub_re, ← Complex.re_ofReal_mul]
  congr 1
  push_cast
  linear_combination (A.coeff k) * coeff_add_C B r k

theorem esum_comm (K : ℕ) (A B : ℂ[X]) : esum K A B = esum K B A := by
  unfold esum; refine Finset.sum_congr rfl fun k _ => ?_; rw [mul_comm (A.coeff k)]

theorem esum_smul (K : ℕ) (A B : ℂ[X]) (r : ℝ) : esum K (C (r : ℂ) * A) B = r * esum K A B := by
  unfold esum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, ← Complex.re_ofReal_mul]; congr 1; ring

theorem natDegree_add_C_le {B : ℂ[X]} {K : ℕ} (h : B.natDegree ≤ K) (r : ℂ) : (B + C r).natDegree ≤ K := by
  rw [natDegree_add_C]; exact h

set_option maxHeartbeats 1600000 in
/-- **The energy inequality for two ends.** -/
theorem two_ends {f : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn univ f h) (hfc : Continuous f) (hhp : ∀ z, h (z + 2 * Real.pi * Complex.I) = h z)
    (hfp : ∀ z, f (z + 2 * Real.pi * Complex.I) = f z) {K κ κ' : ℕ} (hκ : 0 < κ) (hκ' : 0 < κ') (hK : κ ≤ K) (hK' : κ' ≤ K) {c c' : ℂ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) {E E' P P' R R' : ℂ[X]} (hP : P ^ 2 = E + X ^ (κ + K + 1) * R) (hP' : P' ^ 2 = E' + X ^ (κ' + K + 1) * R')
    (h0 : P.coeff 0 ≠ 0) (h0' : P'.coeff 0 ≠ 0) (hd : P.natDegree ≤ κ + K) (hd' : P'.natDegree ≤ κ' + K) (hres : P.coeff κ = 0)
    (hres' : P'.coeff κ' = 0) (hf : ∀ z, f z = (c * Complex.exp z ^ κ) ^ 2 * E.eval (Complex.exp (-z)))
    (hf' : ∀ z, f z = (c' * Complex.exp (-z) ^ κ') ^ 2 * E'.eval (Complex.exp z)) :
    0 < esum K (endA c κ P) (endB c κ K P) + esum K (endA c' κ' P') (endB c' κ' K P') := by
  have hpi := Real.pi_pos
  set A := endA c κ P with hA
  set B := endB c κ K P with hB
  set A' := endA c' κ' P' with hA'
  set B' := endB c' κ' K P' with hB'
  have dA : A.natDegree ≤ K := (endA_natDegree _ _ _).trans hK
  have dA' : A'.natDegree ≤ K := (endA_natDegree _ _ _).trans hK'
  have dB : B.natDegree ≤ K := endB_natDegree _ _ _ _
  have dB' : B'.natDegree ≤ K := endB_natDegree _ _ _ _
  obtain ⟨G, hG, r, X₀, h1⟩ := end_data hc hP h0 hd hres hf (fun z hz => H.loc z (mem_univ z) hz)
  obtain ⟨G', hG', r', X₀', h1'⟩ := end_data (f := fun z => f (-z)) (h := fun z => h (-z)) hc' hP' h0' hd' hres'
    (fun z => by rw [hf', neg_neg]) (fun z hz => H.neg.loc z (mem_univ z) hz)
  obtain ⟨X₁, h2⟩ := eventually_exp_neg hG.eventually_analyticAt
  obtain ⟨X₁', h2'⟩ := eventually_exp_neg hG'.eventually_analyticAt
  have hE0 : ∀ {E P R : ℂ[X]} {M : ℕ}, P ^ 2 = E + X ^ (M + 1) * R → P.coeff 0 ≠ 0 → E.eval 0 ≠ 0 := by
    intro E P R M h3 h4
    have := congrArg (fun Q : ℂ[X] => Q.eval 0) h3
    simp only [eval_pow, eval_add, eval_mul, eval_X] at this
    rw [← coeff_zero_eq_eval_zero] at this
    rw [show E.eval 0 = P.coeff 0 ^ 2 by rw [this]; ring]
    exact pow_ne_zero 2 h4
  set X₂ := max (max (max X₀ X₀') (max X₁ X₁')) 0 with hX₂
  have m0 : X₀ ≤ X₂ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have m0' : X₀' ≤ X₂ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have m1 : X₁ ≤ X₂ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have m1' : X₁' ≤ X₂ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have m2 : 0 ≤ X₂ := le_max_right _ _
  let T₁ : ℂ → ℂ := fun z => A.eval (Complex.exp z) + (B + C (r * Complex.I)).eval (Complex.exp (-z)) + Complex.exp (-z) ^ (K + 1) * G (Complex.exp (-z))
  let T₂ : ℂ → ℂ := fun z => A'.eval (Complex.exp (-z)) + (B' + C (r' * Complex.I)).eval (Complex.exp z) + Complex.exp z ^ (K + 1) * G' (Complex.exp z)
  let T : ℝ → ℂ → ℝ := fun sg z => if 0 < z.re then (T₁ z).im else sg * (T₂ z).im
  have c1 : ∀ z : ℂ, X₂ < z.re → ContinuousAt T₁ z := by
    intro z hz
    have e1 : ContinuousAt (fun z => G (Complex.exp (-z))) z := by
      refine ContinuousAt.comp (f := fun z : ℂ => Complex.exp (-z)) (h2 z (m1.trans_lt hz)).continuousAt (by fun_prop)
    have e2 : ContinuousAt (fun z => A.eval (Complex.exp z) + (B + C (r * Complex.I)).eval (Complex.exp (-z))) z := by fun_prop
    exact e2.add (ContinuousAt.mul (by fun_prop) e1)
  have c2 : ∀ z : ℂ, z.re < -X₂ → ContinuousAt T₂ z := by
    intro z hz
    have e1 : ContinuousAt (fun z => G' (Complex.exp z)) z := by
      have := h2' (-z) (by rw [Complex.neg_re]; linarith)
      rw [neg_neg] at this
      exact ContinuousAt.comp (f := fun z : ℂ => Complex.exp z) this.continuousAt (by fun_prop)
    have e2 : ContinuousAt (fun z => A'.eval (Complex.exp (-z)) + (B' + C (r' * Complex.I)).eval (Complex.exp z)) z := by fun_prop
    exact e2.add (ContinuousAt.mul (by fun_prop) e1)
  have hT1 : ∀ z : ℂ, X₂ < z.re → h z = |(T₁ z).im| := fun z hz => h1 z (m0.trans_lt hz)
  have hT2 : ∀ z : ℂ, z.re < -X₂ → h z = |(T₂ z).im| := fun z hz => by
    have := h1' (-z) (by rw [Complex.neg_re]; linarith)
    simpa only [neg_neg] using this
  have per : ∀ z : ℂ, Complex.exp (z + 2 * Real.pi * Complex.I) = Complex.exp z := fun z => Complex.exp_periodic z
  have per' : ∀ z : ℂ, Complex.exp (-(z + 2 * Real.pi * Complex.I)) = Complex.exp (-z) := fun z => by
    rw [Complex.exp_neg, per, ← Complex.exp_neg]
  have key : ∀ sg : ℝ, |sg| = 1 → ∃ s : ℂ → ℝ, IsSigned s ∧ (∀ p, |s p| = h p) ∧ (∃ X₁, ∀ p : ℂ, X₁ < |p.re| → s p = T sg p) ∧
      ∀ z, s (z + 2 * Real.pi * Complex.I) = s z := by
    intro sg hsg
    obtain ⟨s, s1, s2, s3, s4⟩ := exists_signed (T := T sg) (X := X₂) H.isHeight hfc (N := fun z => |z.re|) (fun p q => by
        have := Complex.abs_re_le_norm (q - p)
        rw [Complex.sub_re] at this
        rw [dist_eq_norm]
        linarith [abs_sub_abs_le_abs_sub q.re p.re]) (fun z hz => by
        rcases lt_abs.1 hz with hz | hz
        · have h3 : 0 < z.re := m2.trans_lt hz
          have h4 : T sg =ᶠ[𝓝 z] fun z => (T₁ z).im := by
            filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h3)] with q hq
            simp only [T, hq, ite_true]
          refine ⟨(Complex.continuous_im.continuousAt.comp (c1 z hz)).congr h4.symm, ?_⟩
          rw [h4.self_of_nhds]; exact hT1 z hz
        · have h3 : z.re < 0 := by linarith
          have h4 : T sg =ᶠ[𝓝 z] fun z => sg * (T₂ z).im := by
            filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h3)] with q hq
            simp only [T, not_lt.2 hq.le, ite_false]
          refine ⟨(continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (c2 z (by linarith)))).congr h4.symm, ?_⟩
          rw [h4.self_of_nhds]
          simp only [abs_mul, hsg, one_mul]; exact hT2 z (by linarith)) (fun M => by
        obtain ⟨Y₁, h3⟩ := end_growth hc hκ (hE0 hP h0) M
        obtain ⟨Y₂, h4⟩ := end_growth hc' hκ' (hE0 hP' h0') M
        refine ⟨max Y₁ Y₂, fun z hz => ?_⟩
        rcases lt_abs.1 hz with hz | hz
        · rw [hf]; exact h3 z ((le_max_left _ _).trans_lt hz)
        · have := h4 (-z) (by rw [Complex.neg_re]; exact (le_max_right _ _).trans_lt hz)
          rw [hf']; simpa only [neg_neg] using this) (fun R => by
        refine ⟨(fun p : ℝ × ℝ => pt p.1 p.2) '' (Icc (-R) R ×ˢ Icc 0 (2 * Real.pi)),
          (isCompact_Icc.prod isCompact_Icc).image (by unfold pt; fun_prop), fun p hp => ?_⟩
        obtain ⟨n, h3, h4, h5⟩ := exists_strip p
        refine ⟨p + n * (2 * Real.pi * Complex.I), ⟨((p + n * (2 * Real.pi * Complex.I)).re, (p + n * (2 * Real.pi * Complex.I)).im),
          ⟨by rw [h5]; exact abs_le.1 hp, h3, h4⟩, ?_⟩, ?_, ?_⟩
        · exact Complex.re_add_im (p + n * (2 * Real.pi * Complex.I))
        · have : Function.Periodic h (2 * Real.pi * Complex.I) := hhp
          exact this.int_mul n p
        · have : Function.Periodic f (2 * Real.pi * Complex.I) := hfp
          exact this.int_mul n p)
    refine ⟨s, s1, s2, s3, s4 _ hhp fun z => ?_⟩
    have h3 : (z + 2 * Real.pi * Complex.I).re = z.re := by simp
    simp only [T, T₁, T₂, h3, per, per']
  have key2 : ∀ sg : ℝ, |sg| = 1 → ∀ s : ℂ → ℝ, IsSigned s → (∃ X₁, ∀ p : ℂ, X₁ < |p.re| → s p = T sg p) →
      (∀ z, s (z + 2 * Real.pi * Complex.I) = s z) →
      0 ≤ esum K A B + sg ^ 2 * esum K A' B' - 2 * sg * esum K A A' ∧
      (esum K A B + sg ^ 2 * esum K A' B' - 2 * sg * esum K A A' = 0 → ∀ z, s z ≠ 0 → root s z = deriv (Yf A (C (sg : ℂ) * A')) z) := by
    rintro sg hsg s s1 ⟨Y₁, h3⟩ s4
    have dC : ∀ Q : ℂ[X], Q.natDegree ≤ K → (C (sg : ℂ) * Q).natDegree ≤ K := fun Q hQ => (natDegree_C_mul_le _ _).trans hQ
    have zC : (C (sg : ℂ) * A').coeff 0 = 0 := by rw [coeff_C_mul, hA', endA_coeff0, mul_zero]
    have hR : RightLimit s (Yf A (C (sg : ℂ) * A')) (2 * Real.pi * (esum K A B - sg * esum K A A')) := by
      intro ε hε
      have := flux_right s1 A (B + C (r * Complex.I)) (C (sg : ℂ) * A') G K dA (natDegree_add_C_le dB _) (dC _ dA') (endA_coeff0 _ _ _) zC hG
        (max Y₁ 0) (fun z hz => by
          have h4 : 0 < z.re := (le_max_right _ _).trans_lt hz
          rw [h3 z ((le_max_left _ _).trans_lt (hz.trans_le (le_abs_self _)))]
          simp only [T, h4, ite_true, T₁]) hε
      rw [sum_split, esum_comm K A (C (sg : ℂ) * A'), esum_smul, esum_comm K A' A] at this
      exact this
    have hL : LeftLimit s (Yf A (C (sg : ℂ) * A')) (2 * Real.pi * (sg ^ 2 * esum K A' B' - sg * esum K A A')) := by
      refine left_of_right s4 fun ε hε => ?_
      have hsn : IsSigned fun z => s (-z) := by
        refine ⟨s1.cont.comp continuous_neg, fun z hz => ?_⟩
        obtain ⟨w, hw, hq⟩ := s1.loc (-z) hz
        exact ⟨fun z => w (-z), ana_comp (f := fun z : ℂ => -z) hw analyticAt_id.neg, (continuous_neg.tendsto z).eventually hq⟩
      have := flux_right hsn (C (sg : ℂ) * A') (C (sg : ℂ) * B' + C (sg * (r' * Complex.I))) A (fun q => sg * G' q) K (dC _ dA')
        (natDegree_add_C_le (dC _ dB') _) dA zC (endA_coeff0 _ _ _) (analyticAt_const.mul hG')
        (max Y₁ 0) (fun z hz => by
          have h4 : 0 < z.re := (le_max_right _ _).trans_lt hz
          have h5 : ¬ 0 < (-z).re := by rw [Complex.neg_re]; linarith
          show s (-z) = _
          rw [h3 (-z) (by rw [Complex.neg_re, abs_neg]; exact (le_max_left _ _).trans_lt (hz.trans_le (le_abs_self _)))]
          simp only [T, h5, ite_false, T₂]
          rw [neg_neg, ← Complex.im_ofReal_mul]
          congr 1
          simp only [eval_add, eval_mul, eval_C]; ring) hε
      rw [sum_split, esum_smul, esum_smul, esum_comm K A' (C (sg : ℂ) * B'), esum_smul, esum_comm K B' A', esum_comm K A' A] at this
      rw [show sg ^ 2 * esum K A' B' - sg * esum K A A' = sg * (sg * esum K A' B') - sg * esum K A A' by ring]
      exact this
    have h5 := energy_nonneg s1 (differentiable_Yf _ _) s4 (Yf_periodic _ _) hR hL
    have h6 : 2 * Real.pi * (esum K A B - sg * esum K A A') + 2 * Real.pi * (sg ^ 2 * esum K A' B' - sg * esum K A A')
        = 2 * Real.pi * (esum K A B + sg ^ 2 * esum K A' B' - 2 * sg * esum K A A') := by ring
    rw [h6] at h5
    refine ⟨nonneg_of_mul_nonneg_right h5.1 (by positivity), fun h7 => h5.2 (by rw [h7, mul_zero])⟩
  obtain ⟨s, s1, s2, s3, s4⟩ := key 1 (by simp)
  obtain ⟨t, t1, t2, t3, t4⟩ := key (-1) (by simp)
  obtain ⟨p1, q1⟩ := key2 1 (by simp) s s1 s3 s4
  obtain ⟨p2, q2⟩ := key2 (-1) (by simp) t t1 t3 t4
  refine lt_of_le_of_ne (by linarith) fun hz => ?_
  have q1 := q1 (by linarith)
  have q2 := q2 (by linarith)
  obtain ⟨Y₁, s3⟩ := s3
  obtain ⟨Y₂, t3⟩ := t3
  obtain ⟨Y₃, hgr⟩ := end_growth hc hκ (hE0 hP h0) 0
  set Y := max (max Y₁ Y₂) (max Y₃ 0) with hY
  have n1 : Y₁ ≤ Y := (le_max_left _ _).trans (le_max_left _ _)
  have n2 : Y₂ ≤ Y := (le_max_right _ _).trans (le_max_left _ _)
  have n3 : Y₃ ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have n4 : 0 ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨z₀, hz₀, hh₀⟩ : ∃ z : ℂ, Y < z.re ∧ h z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hzz : Y < ((Y + 1 : ℝ) : ℂ).re := by simp
    obtain ⟨w, hw, hq⟩ := H.loc ((Y + 1 : ℝ) : ℂ) (mem_univ _) (norm_pos_iff.1 (by rw [hf]; exact hgr _ (n3.trans_lt hzz)))
    have h3 : ∀ᶠ z : ℂ in 𝓝 ((Y + 1 : ℝ) : ℂ), (w z).im = 0 := by
      filter_upwards [hq, Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hzz)] with z h4 h5
      rw [hcon z h5] at h4; exact abs_eq_zero.1 h4.1.symm
    have h4 := (fderiv_im_comp hw.differentiableAt).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (h3.mono fun z hz => hz.symm)
    have h5 := h4.unique (hasFDerivAt_const _ _)
    have h9 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h5
    have h10 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h5
    simp [ContinuousLinearMap.toSpanSingleton_apply] at h9 h10
    have h11 : deriv w ((Y + 1 : ℝ) : ℂ) = 0 := Complex.ext (by simpa using h10) (by simpa using h9)
    have h12 := hq.self_of_nhds.2
    rw [h11] at h12
    have h13 := hgr _ (n3.trans_lt hzz)
    rw [← hf, ← h12] at h13
    simp at h13
  have hst : ∀ᶠ z in 𝓝 z₀, (eul A').eval (Complex.exp (-z)) = 0 := by
    have hre : ∀ᶠ z : ℂ in 𝓝 z₀, Y < z.re := Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz₀)
    have hhc : ∀ᶠ z in 𝓝 z₀, h z ≠ 0 := (continuousOn_univ.1 H.cont).continuousAt.eventually_ne hh₀
    filter_upwards [hre.eventually_nhds, hhc] with z h3 h4
    have h5 : s =ᶠ[𝓝 z] t := by
      filter_upwards [h3] with q hq
      have h6 : 0 < q.re := n4.trans_lt hq
      rw [s3 q (n1.trans_lt (hq.trans_le (le_abs_self _))), t3 q (n2.trans_lt (hq.trans_le (le_abs_self _)))]
      simp only [T, h6, ite_true]
    have h6 : root s z = root t z := by unfold root; rw [h5.fderiv_eq]
    have h7 : s z ≠ 0 := fun h0 => h4 (by rw [← s2, h0, abs_zero])
    have h8 : t z ≠ 0 := fun h0 => h4 (by rw [← t2, h0, abs_zero])
    rw [q1 z h7, q2 z h8, (hasDerivAt_Yf _ _ _).deriv, (hasDerivAt_Yf _ _ _).deriv] at h6
    have h9 : ∀ a : ℂ, eul (C a * A') = C a * eul A' := fun a => by unfold eul; rw [derivative_C_mul]; ring
    rw [h9, h9] at h6
    simp only [eval_mul, eval_C] at h6
    push_cast at h6
    linear_combination (-1 / 2 : ℂ) * h6
  have hA0 : eul A' = 0 := by
    have h3 : ∀ᶠ q in 𝓝 (Complex.exp (-z₀)), (eul A').eval q = 0 := by
      have h4 : HasStrictDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-z₀)) z₀ := by
        have := (Complex.hasStrictDerivAt_exp (-z₀)).comp z₀ (hasStrictDerivAt_neg z₀)
        refine (this.congr_deriv (by ring) : HasStrictDerivAt (Complex.exp ∘ Neg.neg) (-Complex.exp (-z₀)) z₀)
      rw [← h4.map_nhds_eq (neg_ne_zero.2 (Complex.exp_ne_zero _))]
      exact hst
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    exact infinite_of_mem_nhds _ h3
  have h3 := congrArg (fun Q : ℂ[X] => Q.coeff κ') hA0
  simp only [eul_coeff, coeff_zero] at h3
  have h4 : A'.coeff κ' = c' * P'.coeff 0 / κ' := by
    obtain ⟨j, rfl⟩ : ∃ j, κ' = j + 1 := ⟨κ' - 1, by omega⟩
    rw [hA']; unfold endA
    rw [sum_coeff (fun i => c' * P'.coeff (j + 1 - (i + 1)) / (i + 1)), ite_eq_left (by omega)]
    simp
  rw [h4] at h3
  have h5 : (κ' : ℂ) ≠ 0 := by exact_mod_cast hκ'.ne'
  exact mul_ne_zero h5 (div_ne_zero (mul_ne_zero hc' h0') h5) h3

end DNPOS
