/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Count
public import Library.WeightedLevel.Points
public import Library.MilnorTools.MilnorOrlikCount

@[expose] public section

/-!
# The level of a weighted homogeneous polynomial in at least three variables

`weighted_level`: let `g` be weighted homogeneous of degree `N` in `d + 1 ≥ 3` variables with positive weights, and let 0 be its only critical point. Then `{g = 1}` is homotopy
equivalent to a wedge of `μ` spheres of dimension `d`, where `μ = dim ℂ[z]/(∂g) = ∏ (N - a_i)/a_i`.

HAND PROOF. By Sard's theorem there is a small `u` such that the Hessian of `g` is nondegenerate at all solutions of `∇g = u`. By `fin_eq` and `card_pts` the number of the solutions is
`dim ℂ[z]/(∂g)`; the regular sequence is from the proof of the theorem of Milnor and Orlik. By `exist_mod` there is a modified function, and `mod_wedge` gives the wedge.
-/

noncomputable section
open MvPolynomial Set Topology

namespace WLevel
variable {n : ℕ}

/-- Sard: a small value that is taken only at points with a nondegenerate Hessian -/
theorem sard (g : MvPolynomial (Fin n) ℂ) {τ : ℝ} (hτ : 0 < τ) : ∃ u : Fin n → ℂ, ‖u‖ < τ ∧ ∀ p, (∀ i, eval p (pderiv i g) = u i) → Nd g p := by
  let T : (Fin n → ℂ) → (Fin n → ℂ) := fun z i => eval z (pderiv i g)
  let T' : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := fun z => ContinuousLinearMap.pi fun i => (dP (pderiv i g) z).restrictScalars ℝ
  have hT : ∀ z, HasFDerivAt T (T' z) z := fun z => hasFDerivAt_pi.2 fun i => (hasD (pderiv i g) z).restrictScalars ℝ
  have h0 : MeasureTheory.volume (T '' {p | ¬ Nd g p}) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume (f' := T') (fun x _ => (hT x).hasFDerivWithinAt) fun x hx => ?_
    by_contra hd
    refine hx fun v hv => ?_
    have h1 : LinearMap.ker ((T' x : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) = ⊥ := by
      by_contra h2
      exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h2)
    refine (LinearMap.ker_eq_bot'.1 h1) v (funext fun i => ?_)
    show dP (pderiv i g) x v = 0
    rw [dP_apply]; exact hv i
  have h1 : 0 < MeasureTheory.volume (Metric.ball (0 : Fin n → ℂ) τ) := Metric.measure_ball_pos _ _ hτ
  obtain ⟨u, hu, hu2⟩ : ∃ u ∈ Metric.ball (0 : Fin n → ℂ) τ, u ∉ T '' {p | ¬ Nd g p} := by
    by_contra h
    push Not at h
    exact h1.ne' (MeasureTheory.measure_mono_null (fun u hu => h u hu) h0)
  refine ⟨u, mem_ball_zero_iff.1 hu, fun p hp => ?_⟩
  by_contra h
  exact hu2 ⟨p, h, funext hp⟩

theorem hfin (D : Dt n) : HasFiniteMilnorNumber D.g := by
  refine hasFiniteMilnorNumber_of_zeroLocus_subset_zero (K := ℂ) fun x hx => (D.hc x).1 fun i => ?_
  have h1 := hx (pderiv i D.g) (RingTheory.derivation_mem_jacobianIdeal _ D.g i)
  simpa [aeval_eq_eval] using h1

/-- the relations of the partial derivatives -/
theorem rels (D : Dt n) (h : Fin n → MvPolynomial (Fin n) ℂ) (hh : ∑ i, h i * pderiv i D.g = 0) :
    ∃ s : Fin n → Fin n → MvPolynomial (Fin n) ℂ, (∀ i j, s i j = -s j i) ∧ (∀ i, s i i = 0) ∧ ∀ i, h i = ∑ j, s i j * pderiv j D.g := by
  classical
  have hnt : Nontrivial (MilnorAlgebra D.g) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun htop => ?_
    have h1 : RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := ℂ)) D.g ≤ RingHom.ker (eval (0 : Fin n → ℂ)) :=
      RingTheory.jacobianIdeal_le_iff.2 fun i => (D.hc 0).2 rfl i
    have h2 : (1 : MvPolynomial (Fin n) ℂ) ∈ RingHom.ker (eval (0 : Fin n → ℂ)) := h1 (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h2
    exact one_ne_zero h2
  have hreg := isWeaklyRegular_pderiv_of_equiv D.ha D.hg (hfin D) hnt (finCongr (Fintype.card_fin n))
  let θ : ℕ → MvPolynomial (Fin n) ℂ := fun j => if hj : j < n then pderiv ⟨j, hj⟩ D.g else 0
  have hθ : ∀ i : Fin n, θ i = pderiv i D.g := fun i => by simp only [θ]; rw [dite_eq_left i.2]
  have hr : ∀ j < n, ∀ x, x * θ j ∈ Ideal.span (θ '' Set.Iio j) → x ∈ Ideal.span (θ '' Set.Iio j) := fun j hj x hx => by
    have h1 := (RingTheory.Sequence.isWeaklyRegular_iff_Fin _ _).1 hreg ⟨j, by simpa using hj⟩
    have h2 : Ideal.ofList ((List.ofFn fun i : Fin (Fintype.card (Fin n)) => pderiv (finCongr (Fintype.card_fin n) i) D.g).take j) = Ideal.span (θ '' Set.Iio j) := by
      unfold Ideal.ofList
      congr 1
      ext y
      simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.getElem_ofFn, List.length_ofFn, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi2 : i < n := by simp at hi; omega
        refine ⟨i, by simp at hi; omega, ?_⟩
        simp only [θ]; rw [dite_eq_left hi2]; rfl
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i, by simp; omega, ?_⟩
        simp only [θ]; rw [dite_eq_left (show i < n by omega)]; rfl
    have h3 : Submodule.Quotient.mk x = (0 : MvPolynomial (Fin n) ℂ ⧸ (Ideal.ofList ((List.ofFn fun i : Fin (Fintype.card (Fin n)) => pderiv (finCongr (Fintype.card_fin n) i) D.g).take j) • ⊤ : Submodule (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))) := by
      refine h1 ?_
      dsimp only
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      simp only [smul_eq_mul, Ideal.mul_top, h2, Fin.getElem_fin, List.getElem_ofFn]
      have h4 : pderiv (finCongr (Fintype.card_fin n) ⟨j, by simpa using hj⟩) D.g = θ j := by simp only [θ]; rw [dite_eq_left hj]; rfl
      rw [h4, mul_comm]; exact hx
    rw [Submodule.Quotient.mk_eq_zero] at h3
    simpa only [smul_eq_mul, Ideal.mul_top, h2] using h3
  let h' : ℕ → MvPolynomial (Fin n) ℂ := fun j => if hj : j < n then h ⟨j, hj⟩ else 0
  have hh' : ∀ i : Fin n, h' i = h i := fun i => by simp only [h']; rw [dite_eq_left i.2]
  obtain ⟨s, s1, s0, s2⟩ := syz θ n hr h' (by rw [Finset.sum_range]; simp only [hh', hθ]; exact hh)
  refine ⟨fun i j => s i j, fun i j => s1 i j, fun i => s0 i, fun i => ?_⟩
  rw [← hh' i, s2 i i.2, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [hθ]

theorem level_dt {d : ℕ} (D : Dt (d + 1)) (hd : 2 ≤ d) :
    Nonempty (ContinuousMap.HomotopyEquiv {z : Fin (d + 1) → ℂ // eval z D.g = 1}
      (TopCat.sphereWedge.{0} (fun _ : Fin (Module.finrank ℂ (MvPolynomial (Fin (d + 1)) ℂ ⧸ Ideal.span (Set.range fun i => pderiv i D.g))) => d))) := by
  have F0 : D.F 0 = 0 := by
    have hR : D.R 0 = 0 := by unfold Dt.R; simp [fun i => (D.k_pos i).ne']
    have h2 := eval_dl D.hg 0 (0 : Fin (d + 1) → ℂ)
    rw [dl_zero D.ha, zero_pow (by have := D.hN; omega), zero_mul] at h2
    rw [D.F_low (by rw [hR]; exact zero_le_one), h2]; rfl
  obtain ⟨ε0, e0, -, hr0⟩ := D.eps_ex
  have hr : ∀ z, -(2 * (ε0 / 2)) ≤ D.F z → D.F z ≤ 2 * (ε0 / 2) → fderiv ℝ D.F z = 0 → z = 0 := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hr0
  obtain ⟨τ, hτ, hex⟩ := exist_mod D (half_pos e0) F0 hr
  obtain ⟨u, hu, hN⟩ := sard D.g hτ
  have hf : Module.Finite ℂ (MvPolynomial (Fin (d + 1)) ℂ ⧸ Ideal.span (Set.range fun i => pderiv i D.g)) := (RingTheory.hasFiniteMilnorNumber_iff_finite _ D.g).mp (hfin D)
  obtain ⟨f1, f2⟩ := fin_eq (a := D.a) (θ := fun i => pderiv i D.g) (e := fun i => D.N - D.a i) (fun i => by have := D.haN i; omega) (fun i => D.hg.pderiv_nat i) u (rels D)
  have hder : ∀ i j, pderiv j (pderiv i D.g - C (u i)) = pderiv j (pderiv i D.g) := fun i j => by rw [map_sub, pderiv_C, sub_zero]
  have hz : ∀ z i, eval z (pderiv i D.g - C (u i)) = 0 ↔ eval z (pderiv i D.g) = u i := fun z i => by rw [map_sub, eval_C, sub_eq_zero]
  obtain ⟨S, hS, hc⟩ := card_pts (fun i => pderiv i D.g - C (u i)) fun z h v hv => hN z (fun i => (hz z i).1 (h i)) v fun i => by simpa only [hder] using hv i
  have hS' : ∀ z, z ∈ S ↔ ∀ i, eval z (pderiv i D.g) = u i := fun z => (hS z).trans (forall_congr' fun i => hz z i)
  obtain ⟨f, M⟩ := hex u hu S hS' fun p hp => hN p ((hS' p).1 hp)
  have w := mod_wedge D hd (half_pos e0) F0 hr M
  rwa [hc, f2] at w

/-- **The weighted level.** -/
theorem weighted_level {d N : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℕ} (ha : ∀ i, 0 < a i) {g : MvPolynomial (Fin (d + 1)) ℂ} (hg : IsWeightedHomogeneous a g N)
    (hc : ∀ x : Fin (d + 1) → ℂ, (∀ i, eval x (pderiv i g) = 0) ↔ x = 0) :
    ∃ μ : ℕ, 0 < μ ∧ (μ : ℚ) = ∏ i, ((N : ℚ) - a i) / a i ∧ 
      Nonempty (ContinuousMap.HomotopyEquiv {z : Fin (d + 1) → ℂ // eval z g = 1} (TopCat.sphereWedge.{0} (fun _ : Fin μ => d))) := by
  have hw := MilnorOrlikCount.weight_lt ha hg hc
  let D : Dt (d + 1) := ⟨a, N, g, ha, hw, by have := hw 0; have := ha 0; omega, hg, hc⟩
  have h1 := MilnorOrlikCount.count ha hg hc
  have h2 : ∏ i, ((N : ℚ) / a i - 1) = ∏ i, ((N : ℚ) - a i) / a i := Finset.prod_congr rfl fun i _ => by
    have : (a i : ℚ) ≠ 0 := by exact_mod_cast (ha i).ne'
    field_simp
  refine ⟨_, ?_, h1.trans h2, level_dt D hd⟩
  have h3 : (0 : ℚ) < ∏ i, ((N : ℚ) - a i) / a i := Finset.prod_pos fun i _ => by
    have h4 : (a i : ℚ) < N := by exact_mod_cast hw i
    have h5 : (0 : ℚ) < a i := by exact_mod_cast ha i
    exact div_pos (by linarith) h5
  rw [← h2, ← h1] at h3
  exact_mod_cast h3

end WLevel
end
end
