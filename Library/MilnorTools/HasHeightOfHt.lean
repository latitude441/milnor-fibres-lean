/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EndHeight
public import Library.MilnorTools.RightForm

@[expose] public section

/-!
# A height function forces the two residues to be real

HAND PROOF. Let `F(p) p^(2m) = e² ∏ (p² - x_k²)^m`, and let `h` be a height of `F`: `h ≥ 0` is continuous, `0` at the zeros of `F`, and near each other point `h = |Im w|` with `(w')² = F`.
1. `residue_real`. Put `p = e^z` or `p = e^(-z)`. In a half plane `Re z > X₀` the function `f` has no zero, and a square root of it has an expansion in `e^z` and `e^(-z)`. So it has the primitive `W(z) = Q(z) + c a z`, where `Q` has the period `2πi` and `c a` is the residue (`end_expansion`).
2. The half plane is connected, so `h = |Im W + C|` for one constant `C` (`height_const`). The height has the period `2πi`, and `Im W` changes by `2π Re(c a)` in one period. If this number is not `0`, the absolute value can only stay the same if `Im W + C` has the constant value `-π Re(c a)`. Then `W' = 0`, so `f = 0`, which is false. So `Re(c a) = 0`.
3. `hasHeight_of_ht` uses step 2 at the two ends: at `p → 0` with `p = e^(-z)`, where the series of the square root is truncated at the power `m - 1`, and at `p → ∞` with `p = e^z`. The two conclusions are the two conditions on the residues in `HasHeight`. If some `x_k = 0` the first residue is `0`.
4. `end_hasHeight`: along a path that ends at `x`, the heights have a limit that is a height at `x` (`end_height`), and step 3 applies.

FIDELITY. This is a support file and states no printed result.
-/

open Metric Set Filter Topology Polynomial

namespace DNPOS

variable {n : ℕ}

/-- **The residue of a `2πi`-periodic height is real.** -/
theorem residue_real {c : ℂ} (hc : c ≠ 0) {κ K : ℕ} {E P R : ℂ[X]} (hP : P ^ 2 = E + X ^ (κ + K + 1) * R) (h0 : P.coeff 0 ≠ 0)
    (hd : P.natDegree ≤ κ + K) {f : ℂ → ℂ} {h : ℂ → ℝ} (hf : ∀ z, f z = (c * Complex.exp z ^ κ) ^ 2 * E.eval (Complex.exp (-z)))
    (hloc : ∀ z, f z ≠ 0 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w z ∧ ∀ᶠ q in 𝓝 z, h q = |(w q).im| ∧ deriv w q ^ 2 = f q)
    (hper : ∀ z, h (z + 2 * Real.pi * Complex.I) = h z) : (c * P.coeff κ).re = 0 := by
  obtain ⟨u, v, hv, huv⟩ := exists_sqrt hP h0
  set a := P.coeff κ with ha
  let P' : ℂ[X] := P - C a * X ^ κ
  have hP'0 : P'.coeff κ = 0 := by simp [P', ha]
  have hP'd : P'.natDegree ≤ κ + K := (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  obtain ⟨G, hG, X₁, h1⟩ := end_expansion c P' hP'd hP'0 (u := fun q => u q - a * q ^ κ) hv (huv.mono fun q hq => by
    rw [hq.2]; simp [P']; ring)
  obtain ⟨X₂, h2⟩ := eventually_exp_neg (huv.mono fun q hq => hq.1)
  have hE0 : E.eval 0 ≠ 0 := by
    have := congrArg (fun Q : ℂ[X] => Q.eval 0) hP
    simp only [eval_pow, eval_add, eval_mul, eval_X] at this
    rw [← coeff_zero_eq_eval_zero] at this
    rw [show E.eval 0 = P.coeff 0 ^ 2 by rw [this]; ring]
    exact pow_ne_zero 2 h0
  obtain ⟨X₃, h3⟩ := eval_exp_ne hE0
  set X₀ := max X₁ (max X₂ X₃) with hX₀
  let Q : ℂ → ℂ := fun z => (endA c κ P').eval (Complex.exp z) + (endB c κ K P').eval (Complex.exp (-z)) + Complex.exp (-z) ^ (K + 1) * G (Complex.exp (-z))
  let D : Set ℂ := {z | X₀ < z.re}
  have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hDc : IsPreconnected D := (convex_halfSpace_re_gt X₀).isPreconnected
  have hpq : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by rw [← Complex.exp_add]; simp
  let W : ℂ → ℂ := fun z => Q z + c * a * z
  have hW : ∀ z ∈ D, HasDerivAt W (c * Complex.exp z ^ κ * u (Complex.exp (-z))) z := by
    intro z hz
    refine ((h1 z ((le_max_left _ _).trans_lt hz)).add ((hasDerivAt_id z).const_mul (c * a))).congr_deriv ?_
    have h5 : Complex.exp z ^ κ * Complex.exp (-z) ^ κ = 1 := by rw [← mul_pow, hpq, one_pow]
    linear_combination -(c * a) * h5
  have hfne : ∀ z ∈ D, f z ≠ 0 := by
    intro z hz
    rw [hf]
    refine mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hc (pow_ne_zero _ (Complex.exp_ne_zero _)))) fun h4 => ?_
    have h5 := h3 z ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hz))
    rw [h4, norm_zero] at h5
    have := norm_nonneg (E.eval 0); linarith
  have hW2 : ∀ z ∈ D, deriv W z ^ 2 = f z := fun z hz => by
    rw [(hW z hz).deriv, hf, ← h2 z ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hz))]; ring
  have hWd : DifferentiableOn ℂ W D := fun z hz => (hW z hz).differentiableAt.differentiableWithinAt
  have hz1 : ((X₀ + 1 : ℝ) : ℂ) ∈ D := by simp [D]
  obtain ⟨C₀, hC⟩ := height_const (h := h) hDo hDc ⟨_, hz1⟩ (fun z hz => hloc z (hfne z hz)) hWd hW2 hfne
  by_contra hcon
  have hQper : ∀ z, Q (z + 2 * Real.pi * Complex.I) = Q z := fun z => by
    simp only [Q]
    rw [Complex.exp_periodic z, show -(z + 2 * Real.pi * Complex.I) = -z - 2 * Real.pi * Complex.I by ring, Complex.exp_periodic.sub_eq]
  have h6 : ∀ z ∈ D, (W z).im = -C₀ - Real.pi * (c * a).re := by
    intro z hz
    have h7 : z + 2 * Real.pi * Complex.I ∈ D := by
      show X₀ < (z + 2 * Real.pi * Complex.I).re
      have : (z + 2 * Real.pi * Complex.I).re = z.re := by simp
      rw [this]; exact hz
    have h8 := hC _ h7
    rw [hper, hC z hz] at h8
    have h9 : (W (z + 2 * Real.pi * Complex.I)).im = (W z).im + 2 * Real.pi * (c * a).re := by
      simp only [W]; rw [hQper]
      have : c * a * (z + 2 * Real.pi * Complex.I) = c * a * z + ((2 * Real.pi : ℝ) : ℂ) * (c * a * Complex.I) := by push_cast; ring
      rw [this, ← add_assoc, Complex.add_im, Complex.im_ofReal_mul, Complex.mul_I_im]
    rw [h9] at h8
    rcases abs_eq_abs.1 h8 with h10 | h10
    · have h11 : 2 * Real.pi * (c * a).re = 0 := by linarith
      exact (hcon ((mul_eq_zero.1 h11).resolve_left (by positivity))).elim
    · linarith
  have h7 := (deriv_zero_of_im (hWd.analyticAt (hDo.mem_nhds hz1)) (by filter_upwards [hDo.mem_nhds hz1] with z hz using h6 z hz)).self_of_nhds
  exact hfne _ hz1 (by rw [← hW2 _ hz1, h7]; ring)

/-- **From the height alone to all fields of `HasHeight`.** -/
theorem hasHeight_of_ht (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e ≠ 0) {x : Fin n → ℂ}
    (ht : ∃ (F : ℂ → ℂ) (h : ℂ → ℝ), ContinuousOn F (dom x) ∧ (∀ p, p ≠ 0 → F p * p ^ (2 * m) = e ^ 2 * ∏ k, (p ^ 2 - x k ^ 2) ^ m) ∧ HeightOn (dom x) F h) :
    HasHeight m e x := by
  have ht0 := ht
  obtain ⟨F, h, hFc, hF, Hh⟩ := ht
  have hdom : ∀ p : ℂ, p ≠ 0 → p ∈ dom x := fun p hp => Or.inl hp
  have hpq : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by rw [← Complex.exp_add]; simp
  have Hx := Hh.exp hdom
  refine ⟨?_, ?_, ht0⟩
  · by_cases hx : ∃ k, x k = 0
    · unfold rho1; rw [vc_zero m _ (by omega) x hx, mul_zero, Complex.zero_im]
    push Not at hx
    obtain ⟨R', hR'⟩ := trunc_sq (vseries m x) (Ev m x) (vseries_sq m x hx) (m - 1 + kap n m)
    have key := residue_real (c := e * Complex.I ^ (n * m)) (mul_ne_zero he (pow_ne_zero _ Complex.I_ne_zero)) (κ := m - 1) (K := kap n m) hR'
      (by rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, vseries_const]
          exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hx k))
      (by have := PowerSeries.natDegree_trunc_lt (vseries m x) (m - 1 + kap n m); omega)
      (f := fun z => F (Complex.exp (-z)) * Complex.exp (-z) ^ 2) (h := fun z => h (Complex.exp (-z)))
      (fun z => left_form hm e x (by rw [mul_comm]; exact hpq z) (hF _ (Complex.exp_ne_zero _)))
      (fun z hz => by
        obtain ⟨w, hw, hq⟩ := Hx.loc (-z) (mem_univ _) hz
        have hneg : Tendsto (fun z : ℂ => -z) (𝓝 z) (𝓝 (-z)) := continuous_neg.tendsto z
        refine ⟨fun z => w (-z), hw.comp_of_eq (by fun_prop) rfl, ?_⟩
        filter_upwards [hneg.eventually hq, hneg.eventually hw.eventually_analyticAt] with q h1 h2
        refine ⟨h1.1, ?_⟩
        rw [deriv_comp_neg, neg_sq]; exact h1.2)
      (fun z => by
        show h (Complex.exp (-(z + 2 * Real.pi * Complex.I))) = h (Complex.exp (-z))
        rw [show -(z + 2 * Real.pi * Complex.I) = -z - 2 * Real.pi * Complex.I by ring, Complex.exp_periodic.sub_eq])
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), ← vc_eq m _ (by omega) x hx] at key
    unfold rho1
    rw [show e * Complex.I * Complex.I ^ (n * m) * vc m (m - 1) x = e * Complex.I ^ (n * m) * vc m (m - 1) x * Complex.I by ring, Complex.mul_I_im]
    exact key
  · obtain ⟨R, hR⟩ := trunc_sq (useries m x) (Eu m x) (useries_sq m x) (kap n m + kap n m)
    have key := residue_real he hR
      (by rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, useries_const]; exact one_ne_zero)
      (by have := PowerSeries.natDegree_trunc_lt (useries m x) (kap n m + kap n m); omega)
      (f := fun z => F (Complex.exp z) * Complex.exp z ^ 2) (h := fun z => h (Complex.exp z))
      (fun z => right_form hn m e x (hpq z) (hF _ (Complex.exp_ne_zero z))) (fun z hz => Hx.loc z (mem_univ _) hz)
      (fun z => by show h (Complex.exp (z + 2 * Real.pi * Complex.I)) = h (Complex.exp z); rw [Complex.exp_periodic z])
    rw [trunc_u _ _ _ _ (by omega)] at key
    unfold rho2
    rw [show e * Complex.I * uc m (kap n m) x = e * uc m (kap n m) x * Complex.I by ring, Complex.mul_I_im]
    exact key

/-- **The end point of the path has real periods.** -/
theorem end_hasHeight (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e * kp n m ≠ 0) {x v : Fin n → ℂ} (hx : x ≠ 0) {z y : ℝ → Fin n → ℂ} {k₀ : Fin n} (H : Ray x v z k₀)
    (hy : Tendsto y (𝓝[>] 0) (𝓝 0)) {h : ℝ → ℂ → ℝ} (hh : ∀ᶠ s : ℝ in 𝓝[>] 0, HS m e (z s) (y s) (h s)) : HasHeight m (e * kp n m) x := by
  obtain ⟨F, g, h1, h2, h3⟩ := end_height hm he hx H hy hh
  exact hasHeight_of_ht hn hm he ⟨F, g, h1, h2, h3⟩

end DNPOS
