/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Local

@[expose] public section

/-!
# The real part of a polynomial near a nondegenerate critical point

`sm_poly`: if all `∂h/∂z_i` vanish at `p` and the Hessian matrix at `p` is nondegenerate, then `Re h` satisfies the hypothesis `Sm` of `loc` at `p`.

HAND PROOF. Let `H` be the Hessian matrix and `Q(v) = ½ ∑ H_ij v_i v_j`. The functions `ψ_i(z) = ∂_i h(z) - ∑ H_ij (z_j - p_j)` vanish at `p` with their derivatives. They are
the partial derivatives of `E(z) = h(z) - h(p) - Q(z - p)`. So `dE = o(|z - p|)`, and the mean value theorem gives `E = o(|z - p|^2)`.
-/

noncomputable section
open Set Topology Filter MvPolynomial

namespace WLevel

section gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

theorem w_le (w : WW d × WW d) : ‖w‖ ^ 2 ≤ ‖w.2‖ ^ 2 + 2 * ‖w.1‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases max_cases ‖w.1‖ ‖w.2‖ with h | h <;> rw [h.1] <;> nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]

theorem sm_of {f : E → ℝ} (hf : ContDiff ℝ 1 f) {p : E} {L : E ≃L[ℝ] WW d × WW d}
    (h : ∀ ε > 0, ∀ᶠ z in 𝓝 p, ‖fderiv ℝ f z - fderiv ℝ (qq L p) z‖ ≤ ε * ‖z - p‖) : Sm f p L := by
  intro ε hε
  let K : ℝ := ‖(L.symm : WW d × WW d →L[ℝ] E)‖ + 1
  have K0 : 0 < K := by positivity
  have kk : ∀ w : WW d × WW d, ‖L.symm w‖ ≤ K * ‖w‖ := fun w =>
    ((L.symm : WW d × WW d →L[ℝ] E).le_opNorm w).trans (mul_le_mul_of_nonneg_right (by simp [K]) (norm_nonneg _))
  have k1 : ∀ z, ‖z - p‖ ≤ K * √(nn L p z) := fun z => by
    have h1 := kk (L (z - p))
    rw [L.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (w_le _)) K0.le)
  have k2 : ∀ z, ‖rv L p z‖ ≤ K * √(nn L p z) := fun z => by
    refine (kk _).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((w_le _).trans ?_)) K0.le)
    show ‖-(L (z - p)).2‖ ^ 2 + 2 * ‖(L (z - p)).1‖ ^ 2 ≤ _
    rw [norm_neg]; rfl
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h (ε / K ^ 2) (by positivity))
  refine ⟨(δ / K) ^ 2, by positivity, fun z hz => ?_⟩
  have hs : √(nn L p z) ^ 2 = nn L p z := Real.sq_sqrt (nn_nn L p z)
  have hz1 : ‖z - p‖ < δ := by
    refine (k1 z).trans_lt ?_
    rw [← lt_div_iff₀' K0]
    exact (Real.sqrt_lt' (by positivity)).2 hz
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hq : Differentiable ℝ (qq L p) := (qq_cd L p).differentiable one_ne_zero
  constructor
  · have m := (convex_closedBall p ‖z - p‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => f z - qq L p z) (f' := fun z => fderiv ℝ f z - fderiv ℝ (qq L p) z)
      (C := ε / K ^ 2 * ‖z - p‖) (fun w _ => ((hd w).hasFDerivAt.sub (hq w).hasFDerivAt).hasFDerivWithinAt) (fun w hw => by
        have h1 : ‖w - p‖ ≤ ‖z - p‖ := by rwa [← dist_eq_norm]
        exact (hb w (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
      (Metric.mem_closedBall_self (norm_nonneg _)) (show z ∈ Metric.closedBall p ‖z - p‖ by rw [Metric.mem_closedBall, dist_eq_norm])
    have h0 : qq L p p = 0 := by unfold qq; rw [sub_self, L.map_zero]; simp
    rw [h0, sub_zero, Real.norm_eq_abs] at m
    rw [show f z - f p - qq L p z = f z - qq L p z - f p by ring]
    refine m.trans ?_
    calc ε / K ^ 2 * ‖z - p‖ * ‖z - p‖ ≤ ε / K ^ 2 * (K * √(nn L p z)) * (K * √(nn L p z)) := by gcongr <;> exact k1 z
      _ = ε * √(nn L p z) ^ 2 := by field_simp
      _ = _ := by rw [hs]
  · rw [← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc ‖fderiv ℝ f z - fderiv ℝ (qq L p) z‖ * ‖rv L p z‖ ≤ ε / K ^ 2 * ‖z - p‖ * ‖rv L p z‖ :=
          mul_le_mul_of_nonneg_right (hb z (by rwa [Metric.mem_ball, dist_eq_norm])) (norm_nonneg _)
      _ ≤ ε / K ^ 2 * (K * √(nn L p z)) * (K * √(nn L p z)) := by gcongr; exacts [k1 z, k2 z]
      _ = ε * √(nn L p z) ^ 2 := by field_simp
      _ = _ := by rw [hs]
end gen

variable {n : ℕ}

/-- the Hessian matrix is nondegenerate -/
def Nd (h : MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ) : Prop := ∀ v : Fin n → ℂ, (∀ i, ∑ j, eval p (pderiv j (pderiv i h)) * v j = 0) → v = 0

theorem hes_symm (h : MvPolynomial (Fin n) ℂ) (i j : Fin n) : pderiv j (pderiv i h) = pderiv i (pderiv j h) := by
  have h1 : ⁅(pderiv j : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)), pderiv i⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h2 := DFunLike.congr_fun h1 h
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.1 h2

/-- the symmetric form with the matrix `H / 2` -/
def bH (H : Matrix (Fin n) (Fin n) ℂ) : LinearMap.BilinMap ℂ (Fin n → ℂ) ℂ := (1 / 2 : ℂ) • Matrix.toLinearMap₂' ℂ H

theorem bH_apply (H : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) : bH H v w = 1 / 2 * ∑ i, v i * ∑ j, H i j * w j := by
  show (1 / 2 : ℂ) • Matrix.toLinearMap₂' ℂ H v w = _
  rw [Matrix.toLinearMap₂'_apply', smul_eq_mul]; rfl

theorem bH_symm {H : Matrix (Fin n) (Fin n) ℂ} (hH : ∀ i j, H i j = H j i) (v w : Fin n → ℂ) : bH H v w = bH H w v := by
  rw [bH_apply, bH_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH j i]; ring

theorem sm_poly {d : ℕ} (h : MvPolynomial (Fin (d + 1)) ℂ) (p : Fin (d + 1) → ℂ) (h1 : ∀ i, eval p (pderiv i h) = 0) (h2 : Nd h p) :
    ∃ L : (Fin (d + 1) → ℂ) ≃L[ℝ] WW d × WW d, Sm (fun z => (eval z h).re) p L := by
  let H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun i j => eval p (pderiv j (pderiv i h))
  have hH : ∀ i j, H i j = H j i := fun i j => congrArg (eval p) (hes_symm h i j)
  let Q : QuadraticForm ℂ (Fin (d + 1) → ℂ) := (bH H).toQuadraticMap
  have hQ : (QuadraticMap.associated Q).SeparatingLeft := by
    have h3 : QuadraticMap.associated Q = bH H := QuadraticMap.associated_left_inverse' ℂ (B₁ := bH H) (LinearMap.ext₂ fun v w => bH_symm hH w v)
    rw [h3]
    intro v hv
    refine h2 v fun i => ?_
    have h4 := hv (Pi.single i 1)
    rw [bH_symm hH, bH_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul] at h4
    simpa using h4
  obtain ⟨L, hL⟩ := quad Q hQ
  have hqq : ∀ z, qq L p z = (1 / 2 * ∑ i, (z i - p i) * ∑ j, H i j * (z j - p j)).re := fun z => by
    have := hL (z - p)
    have h5 : Q (z - p) = bH H (z - p) (z - p) := rfl
    rw [h5, bH_apply] at this
    exact this.symm
  let ψ : Fin (d + 1) → (Fin (d + 1) → ℂ) → ℂ := fun i z => eval z (pderiv i h) - ∑ j, H i j * (z j - p j)
  let ℓ : Fin (d + 1) → (Fin (d + 1) → ℂ) →L[ℂ] ℂ := fun i => ∑ j, H i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) j
  have hℓ : ∀ i v, ℓ i v = ∑ j, H i j * v j := fun i v => by simp [ℓ]
  have hℓD : ∀ i z, HasFDerivAt (fun z : Fin (d + 1) → ℂ => ∑ j, H i j * (z j - p j)) (ℓ i) z := fun i z => by
    have a := (ℓ i).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
    rw [ContinuousLinearMap.comp_id] at a
    exact a.congr_of_eventuallyEq (Eventually.of_forall fun w => (hℓ i (w - p)).symm)
  have hψ0 : ∀ i, ψ i p = 0 := fun i => by simp [ψ, h1]
  have hψD : ∀ i, HasFDerivAt (ψ i) (0 : (Fin (d + 1) → ℂ) →L[ℂ] ℂ) p := fun i => by
    have a := (hasD (pderiv i h) p).sub (hℓD i p)
    have : dP (pderiv i h) p - ℓ i = 0 := ContinuousLinearMap.ext fun v => by rw [sub_apply, dP_apply, hℓ]; exact sub_self _
    rwa [this] at a
  -- the derivative of the quadratic form
  have hqD : ∀ z, HasFDerivAt (fun z : Fin (d + 1) → ℂ => 1 / 2 * ∑ i, (z i - p i) * ∑ j, H i j * (z j - p j)) (∑ i, (ℓ i (z - p)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) i) z := fun z => by
    have a := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) i).hasFDerivAt (x := z)).sub_const (p i)).mul (hℓD i z)).const_mul (1 / 2 : ℂ)
    refine a.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have s1 : ∑ i, (z i - p i) * ∑ j, H i j * v j = ∑ i, v i * ∑ j, H i j * (z j - p j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH j i]; ring
    simp only [smul_apply, sum_apply, add_apply, hℓ, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.sub_apply, Finset.sum_add_distrib]
    rw [s1]
    have s2 : ∑ i, (∑ j, H i j * (z j - p j)) * v i = ∑ i, v i * ∑ j, H i j * (z j - p j) := Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [s2]; ring
  have cf : ContDiff ℝ 1 fun z => (eval z h).re := Complex.reCLM.contDiff.comp (eval_cd h)
  refine ⟨L, sm_of cf fun ε hε => ?_⟩
  have hsum : ∀ᶠ z in 𝓝 p, ∀ i, ‖ψ i z‖ ≤ ε / (d + 1) * ‖z - p‖ := eventually_all.2 fun i => by
    have := (hasFDerivAt_iff_isLittleO.1 (hψD i)).def (show 0 < ε / (d + 1) by positivity)
    filter_upwards [this] with z hz
    simpa [hψ0 i] using hz
  filter_upwards [hsum] with z hz
  have e1 : fderiv ℝ (fun z => (eval z h).re) z = dRe h z := (hasDRe h z).fderiv
  have e2 : fderiv ℝ (qq L p) z = Complex.reCLM.comp ((∑ i, (ℓ i (z - p)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) i).restrictScalars ℝ) := by
    have a := Complex.reCLM.hasFDerivAt.comp z ((hqD z).restrictScalars ℝ)
    exact (a.congr_of_eventuallyEq (Eventually.of_forall hqq)).fderiv
  rw [e1, e2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e3 : (dRe h z - Complex.reCLM.comp ((∑ i, (ℓ i (z - p)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) i).restrictScalars ℝ)) v = (∑ i, ψ i z * v i).re := by
    show (dP h z v).re - ((∑ i, (ℓ i (z - p)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) i) v).re = _
    rw [← Complex.sub_re, dP_apply]
    congr 1
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hℓ, Pi.sub_apply, ψ, sub_mul, Finset.sum_sub_distrib]
  rw [e3, Real.norm_eq_abs]
  calc |(∑ i, ψ i z * v i).re| ≤ ‖∑ i, ψ i z * v i‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖ψ i z * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (d + 1), ε / (d + 1) * ‖z - p‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]; exact mul_le_mul (hz i) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
    _ = ε * ‖z - p‖ * ‖v‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp

end WLevel
end
end
