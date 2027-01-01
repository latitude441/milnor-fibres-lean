/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Assemble

@[expose] public section

/-!
# Normal form near one nondegenerate critical point

`quad`: the real part of a nondegenerate complex quadratic form on `ℂ^(d+1)` is `|x|^2 - |y|^2` in linear real coordinates.
`loc`: if `f - f p - (|x|^2 - |y|^2)` is small of second order at `p`, together with its derivative, then `f` can be changed near `p` only, by a small amount, so that it is
`f p + κ + |x|^2 - |y|^2` near `p` and has no other critical point where it was changed.

HAND PROOF of `loc`. Let `N = |y|^2 + 2|x|^2`, `E = f - f p - (|x|^2 - |y|^2)`, `β` a cutoff that is 1 on `s ≤ 1/2` and 0 on `s ≥ 1`, and `f₁ = f - β(N/r)(E - κ)`. Pair
the derivative with the vector with the coordinates `(x, -y)`. The derivative of `|x|^2 - |y|^2` gives at least `N`. The derivative of `E` is at most `ε N`; the derivative
of `β(N/r)` is at most a constant `B`; and `|E - κ| ≤ ε N + |κ|`. Where `β' ≠ 0` we have `N ≥ r/2`. So the sum is positive if `ε` and `κ/r` are small.
-/

noncomputable section
open Set Topology Filter

namespace WLevel

theorem quad {d : ℕ} (Q : QuadraticForm ℂ (Fin (d + 1) → ℂ)) (hQ : (QuadraticMap.associated Q).SeparatingLeft) :
    ∃ L : (Fin (d + 1) → ℂ) ≃L[ℝ] WW d × WW d, ∀ v, (Q v).re = ‖(L v).1‖ ^ 2 - ‖(L v).2‖ ^ 2 := by
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed Q hQ
  have hn : Module.finrank ℂ (Fin (d + 1) → ℂ) = d + 1 := by simp
  let e1 : (Fin (d + 1) → ℂ) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) := e.toLinearEquiv.trans (LinearEquiv.funCongrLeft ℂ ℂ (finCongr hn.symm))
  have he : ∀ v, Q v = ∑ i, e1 v i * e1 v i := fun v => by
    have h := e.map_app v
    rw [← h, QuadraticMap.weightedSumSquares_apply]
    simp only [Pi.one_apply, one_smul]
    exact (Equiv.sum_comp (finCongr hn.symm) fun i => e v i * e v i).symm
  let L0 : (Fin (d + 1) → ℂ) ≃ₗ[ℝ] WW d × WW d :=
    { toFun := fun v => (WithLp.toLp 2 fun i => (e1 v i).re, WithLp.toLp 2 fun i => (e1 v i).im)
      map_add' := fun v w => by ext i <;> simp
      map_smul' := fun r v => by
        have h : e1 (r • v) = r • e1 v := by
          have : r • v = (r : ℂ) • v := by ext i; simp
          rw [this, map_smul]; ext i; simp
        ext i <;> simp [h]
      invFun := fun w => e1.symm fun i => ⟨w.1 i, w.2 i⟩
      left_inv := fun v => by
        rw [LinearEquiv.symm_apply_eq]
      right_inv := fun w => by
        ext i <;> simp }
  refine ⟨L0.toContinuousLinearEquiv, fun v => ?_⟩
  show (Q v).re = ‖(WithLp.toLp 2 fun i => (e1 v i).re : WW d)‖ ^ 2 - ‖(WithLp.toLp 2 fun i => (e1 v i).im : WW d)‖ ^ 2
  rw [he, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

/-- the cutoff -/
def be (s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s)
theorem be_cd : ContDiff ℝ 1 be := (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
theorem be_one {s : ℝ} (h : s ≤ 1 / 2) : be s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem be_zero {s : ℝ} (h : 1 ≤ s) : be s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem be_nn (s : ℝ) : 0 ≤ be s := Real.smoothTransition.nonneg _
theorem be_le (s : ℝ) : be s ≤ 1 := Real.smoothTransition.le_one _
theorem be_bd : ∃ B : ℝ, 0 < B ∧ ∀ s, 0 ≤ s → s ≤ 1 → |deriv be s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (be_cd.continuous_deriv le_rfl).continuousOn
  exact ⟨max B 1, by positivity, fun s h0 h1 => (hB s ⟨h0, h1⟩).trans (le_max_left _ _)⟩

set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

/-- the vector with the coordinates `(x, -y)` -/
def rv (L : E ≃L[ℝ] WW d × WW d) (p z : E) : E := L.symm ((L (z - p)).1, -(L (z - p)).2)

theorem qq_cd (L : E ≃L[ℝ] WW d × WW d) (p : E) : ContDiff ℝ 1 (qq L p) := by
  have h : ContDiff ℝ 1 fun z => L (z - p) := L.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (h.fst.norm_sq ℝ).sub (h.snd.norm_sq ℝ)

theorem line (L : E ≃L[ℝ] WW d × WW d) (p z : E) (t : ℝ) :
    nn L p (z + t • rv L p z) = (1 - t) ^ 2 * ‖(L (z - p)).2‖ ^ 2 + 2 * ((1 + t) ^ 2 * ‖(L (z - p)).1‖ ^ 2) ∧
      qq L p (z + t • rv L p z) = (1 + t) ^ 2 * ‖(L (z - p)).1‖ ^ 2 - (1 - t) ^ 2 * ‖(L (z - p)).2‖ ^ 2 := by
  have hL : L (z + t • rv L p z - p) = ((1 + t) • (L (z - p)).1, (1 - t) • (L (z - p)).2) := by
    have : z + t • rv L p z - p = (z - p) + t • rv L p z := by abel
    rw [this, map_add, map_smul, rv, L.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · show _ + t • _ = _; rw [add_smul, one_smul]
    · show (L (z - p)).2 + t • (-(L (z - p)).2) = (1 - t) • (L (z - p)).2; rw [sub_smul, one_smul, smul_neg, ← sub_eq_add_neg]
  unfold nn qq
  rw [hL]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, and_self]

theorem along {h : E → ℝ} (hd : Differentiable ℝ h) (z v : E) : HasDerivAt (fun t : ℝ => h (z + t • v)) (fderiv ℝ h z v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 : HasFDerivAt h (fderiv ℝ h z) (z + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact (hd z).hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

theorem sqp (X : ℝ) : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * X) (2 * X) 0 :=
  ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const X).congr_deriv (by simp)
theorem sqm (X : ℝ) : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 * X) (-(2 * X)) 0 :=
  ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).mul_const X).congr_deriv (by simp)

theorem d_qq (L : E ≃L[ℝ] WW d × WW d) (p z : E) : fderiv ℝ (qq L p) z (rv L p z) = 2 * ‖(L (z - p)).1‖ ^ 2 + 2 * ‖(L (z - p)).2‖ ^ 2 := by
  have h1 := along ((qq_cd L p).differentiable one_ne_zero) z (rv L p z)
  simp only [fun t => (line L p z t).2] at h1
  have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * ‖(L (z - p)).1‖ ^ 2 - (1 - t) ^ 2 * ‖(L (z - p)).2‖ ^ 2) (2 * ‖(L (z - p)).1‖ ^ 2 + 2 * ‖(L (z - p)).2‖ ^ 2) 0 := by
    exact ((sqp _).sub (sqm _)).congr_deriv (by ring)
  exact h1.unique h2

theorem d_nn (L : E ≃L[ℝ] WW d × WW d) (p z : E) : fderiv ℝ (nn L p) z (rv L p z) = 4 * ‖(L (z - p)).1‖ ^ 2 - 2 * ‖(L (z - p)).2‖ ^ 2 := by
  have h1 := along ((nn_cd L p).differentiable one_ne_zero) z (rv L p z)
  simp only [fun t => (line L p z t).1] at h1
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 * ‖(L (z - p)).2‖ ^ 2 + 2 * ((1 + t) ^ 2 * ‖(L (z - p)).1‖ ^ 2)) (4 * ‖(L (z - p)).1‖ ^ 2 - 2 * ‖(L (z - p)).2‖ ^ 2) 0 := by
    exact ((sqm _).add ((sqp _).const_mul 2)).congr_deriv (by ring)
  exact h1.unique h2

/-- small of second order at `p` -/
def Sm (f : E → ℝ) (p : E) (L : E ≃L[ℝ] WW d × WW d) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ z, nn L p z < r → |f z - f p - qq L p z| ≤ ε * nn L p z ∧ |fderiv ℝ f z (rv L p z) - fderiv ℝ (qq L p) z (rv L p z)| ≤ ε * nn L p z

theorem loc {f : E → ℝ} (hf : ContDiff ℝ 1 f) {p : E} {L : E ≃L[ℝ] WW d × WW d} (hS : Sm f p L) {r0 η : ℝ} (hr0 : 0 < r0) (hη : 0 < η) :
    ∃ r, 0 < r ∧ r < r0 ∧ ∃ κ0 > 0, ∀ κ, |κ| < κ0 → ∃ f1 : E → ℝ, ContDiff ℝ 1 f1 ∧ (∀ z, r ≤ nn L p z → f1 z = f z) ∧ (∀ z, |f1 z - f z| < η) ∧
      (∃ ρ, Nf f1 p (f p + κ) L ρ) ∧ ∀ z, nn L p z ≤ r → fderiv ℝ f1 z = 0 → z = p := by
  obtain ⟨B, hB, hb⟩ := be_bd
  obtain ⟨r1, hr1, h1⟩ := hS (1 / (8 * (B + 1))) (by positivity)
  let r := min (r0 / 2) (min (r1 / 2) (η / 2))
  have rp : 0 < r := by positivity
  have ra : r < r0 := (min_le_left _ _).trans_lt (by linarith)
  have rb : r < r1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have rc : r ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, rp, ra, min (r / (16 * (B + 1))) (η / 4), by positivity, fun κ hκ => ?_⟩
  have k1 := hκ.trans_le (min_le_left _ _)
  have k2 := hκ.trans_le (min_le_right _ _)
  let G : E → ℝ := fun z => f z - f p - qq L p z - κ
  have hG : ContDiff ℝ 1 G := ((hf.sub contDiff_const).sub (qq_cd L p)).sub contDiff_const
  let χ : E → ℝ := fun z => be (nn L p z / r)
  have hχ : ContDiff ℝ 1 χ := be_cd.comp ((nn_cd L p).div_const r)
  let f1 : E → ℝ := fun z => f z - χ z * G z
  have hf1 : ContDiff ℝ 1 f1 := hf.sub (hχ.mul hG)
  have hε : 1 / (8 * (B + 1)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hnear : ∀ z, nn L p z < r / 2 → f1 z = f p + κ + qq L p z := fun z hz => by
    have : χ z = 1 := be_one (by rw [div_le_iff₀ rp]; linarith)
    show f z - χ z * (f z - f p - qq L p z - κ) = _
    rw [this]; ring
  refine ⟨f1, hf1, fun z hz => ?_, fun z => ?_, ⟨r / 2, by positivity, hnear⟩, fun z hz h0 => ?_⟩
  · have : χ z = 0 := be_zero (by rwa [le_div_iff₀ rp, one_mul])
    show f z - χ z * G z = f z
    rw [this]; ring
  · show |f z - χ z * G z - f z| < η
    rw [show f z - χ z * G z - f z = -(χ z * G z) by ring, abs_neg, abs_mul, abs_of_nonneg (be_nn _)]
    rcases le_total r (nn L p z) with h | h
    · have : χ z = 0 := be_zero (by rwa [le_div_iff₀ rp, one_mul])
      have h2 : be (nn L p z / r) = 0 := this
      rw [h2, zero_mul]; exact hη
    · have h3 := (h1 z (by linarith)).1
      have h4 : |G z| ≤ 1 / 8 * nn L p z + |κ| := (abs_sub _ _).trans (add_le_add (h3.trans (mul_le_mul_of_nonneg_right hε (nn_nn L p z))) le_rfl)
      calc be (nn L p z / r) * |G z| ≤ 1 * |G z| := mul_le_mul_of_nonneg_right (be_le _) (abs_nonneg _)
        _ < η := by linarith
  · -- the critical points
    by_contra hzp
    have N0 : 0 < nn L p z := lt_of_le_of_ne (nn_nn L p z) fun h => hzp (nn_zero h.symm)
    have h3 := h1 z (by linarith)
    have hX := sq_nonneg ‖(L (z - p)).1‖
    have hY := sq_nonneg ‖(L (z - p)).2‖
    have hNe : nn L p z = ‖(L (z - p)).2‖ ^ 2 + 2 * ‖(L (z - p)).1‖ ^ 2 := rfl
    have hqd := d_qq L p z
    have hnd := d_nn L p z
    set v := rv L p z
    have dG : fderiv ℝ G z v = fderiv ℝ f z v - fderiv ℝ (qq L p) z v := by
      have a := ((((hf.differentiable one_ne_zero z).hasFDerivAt.sub_const (f p)).sub ((qq_cd L p).differentiable one_ne_zero z).hasFDerivAt).sub_const κ).fderiv
      rw [show fderiv ℝ G z = _ from a]; rfl
    have dχ : fderiv ℝ χ z v = deriv be (nn L p z / r) * (fderiv ℝ (nn L p) z v / r) := by
      have a1 := (along ((nn_cd L p).differentiable one_ne_zero) z v).div_const r
      have a2 : HasDerivAt be (deriv be (nn L p z / r)) (nn L p (z + (0 : ℝ) • v) / r) := by
        rw [zero_smul, add_zero]; exact (be_cd.differentiable one_ne_zero _).hasDerivAt
      exact (along (hχ.differentiable one_ne_zero) z v).unique (HasDerivAt.comp (h₂ := be) (h := fun t : ℝ => nn L p (z + t • v) / r) (0 : ℝ) a2 a1)
    have dF : fderiv ℝ f1 z v = fderiv ℝ f z v - (χ z * fderiv ℝ G z v + G z * fderiv ℝ χ z v) := by
      have a := ((hf.differentiable one_ne_zero z).hasFDerivAt.sub ((hχ.differentiable one_ne_zero z).hasFDerivAt.mul (hG.differentiable one_ne_zero z).hasFDerivAt)).fderiv
      rw [show fderiv ℝ f1 z = _ from a]; rfl
    rw [h0, dχ] at dF
    have c0 : 0 ≤ χ z := be_nn _
    have c1 : χ z ≤ 1 := be_le _
    have hdG : |fderiv ℝ G z v| ≤ 1 / 8 * nn L p z := by rw [dG]; exact h3.2.trans (mul_le_mul_of_nonneg_right hε N0.le)
    have e1 : (1 - χ z) * fderiv ℝ G z v ≥ -(1 / 8 * nn L p z) := by
      have := (abs_le.1 hdG).1
      nlinarith
    have e2 : |G z * (deriv be (nn L p z / r) * (fderiv ℝ (nn L p) z v / r))| ≤ 1 / 2 * nn L p z := by
      rcases le_total (nn L p z) (r / 2) with h | h
      · have h7 : deriv be (nn L p z / r) = 0 := by
          refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
          rw [be_one (show nn L p z / r ≤ 1 / 2 by rw [div_le_iff₀ rp]; linarith)]
          exact be_le s
        rw [h7, zero_mul, mul_zero, abs_zero]; positivity
      · have b1 := hb (nn L p z / r) (by positivity) (by rw [div_le_one rp]; exact hz)
        have b2 : |fderiv ℝ (nn L p) z v / r| ≤ 2 := by
          rw [abs_div, abs_of_pos rp, div_le_iff₀ rp, abs_le, hnd]
          constructor <;> linarith
        have b3 : |G z| ≤ 1 / (4 * (B + 1)) * nn L p z := by
          have h4 : |G z| ≤ 1 / (8 * (B + 1)) * nn L p z + |κ| := (abs_sub _ _).trans (add_le_add h3.1 le_rfl)
          have h5 : r / (16 * (B + 1)) ≤ 1 / (8 * (B + 1)) * nn L p z := by
            rw [div_le_iff₀ (by positivity)]
            field_simp
            linarith
          have h6 : 1 / (4 * (B + 1)) * nn L p z = 1 / (8 * (B + 1)) * nn L p z + 1 / (8 * (B + 1)) * nn L p z := by field_simp; ring
          linarith
        rw [abs_mul, abs_mul]
        calc |G z| * (|deriv be (nn L p z / r)| * |fderiv ℝ (nn L p) z v / r|) ≤ (1 / (4 * (B + 1)) * nn L p z) * (B * 2) := by gcongr
          _ ≤ 1 / 2 * nn L p z := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
    have e3 := (abs_le.1 e2).2
    have e4 : (0 : ℝ) = fderiv ℝ (qq L p) z v + (1 - χ z) * fderiv ℝ G z v - G z * (deriv be (nn L p z / r) * (fderiv ℝ (nn L p) z v / r)) := by
      have : (0 : E →L[ℝ] ℝ) v = 0 := rfl
      rw [this] at dF
      rw [dG] at dF ⊢
      linarith
    rw [hqd] at e4
    linarith

end WLevel
end
end
