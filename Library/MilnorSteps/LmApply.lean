/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorSteps.OneZeNe

@[expose] public section

/-!
# The model fibre: two spheres, their dual maps, and the transport of a nearby fibre

HAND PROOF. (1) `model`: in the model fibre `t^D G(x, y) = 1` there are two maps `w_0, w_1` from the one-point compactification of a real space and two maps `q_0, q_1` back to it. `q_0 ∘ w_0` is bijective in homology, because the value 0 is taken at one point only and the map is a linear isomorphism to first order there (`val_loc`, `hh_simple`). The second pair is the first one moved by the symmetry `(x, y) ↦ (-ix, -y)` of order four, so `q_1 ∘ w_1` has the same property.
For a root of unity `c ≠ 1` the rotated sphere misses the value 0 of its own dual map, and for each `c` the rotated first sphere misses it for the second dual map (`val_one`, `val_two`). (2) The transport: let `d` be a small perturbation, `|d| ≤ κ/4`, and let `ξ` be a cut-off that is 1 where `|G| ≤ κ` and 0 where `|G| ≥ 2κ`. A weighted scaling by `λ`, with `λ⁴ = 1 + u` and `u (G + 1) = ξ d`, gives `G(λ·p) = G(p) + ξ d` (`Gs_Ps`), because `G + 1` is weighted homogeneous
of degree 4. The last coordinate is multiplied by a `D`-th root of `(G + d)/(G + ξd)`. This quotient has positive real part (`den_ne`), so the root exists and is continuous. So the map `Th` carries `t^D (G + d) = 1` into `t^D G = 1` (`Th_mem`). It is continuous (`Th_cont`), a point with a small image is in a bounded set (`Ps_small`), and where `|G| ≥ 2κ` it changes only the last coordinate (`Ps_far`).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

namespace PLTOP

open Topology OnePoint Set Filter Complex N3LAT

section model

variable {D m : ℕ}

/-- the map `(-x, y)` -/
noncomputable def Lm (m : ℕ) : Nn m ≃L[ℝ] Nn m := (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)

/-- the two spheres and the two dual maps of the model fibre -/
theorem model (hD : D ≠ 0) : ∃ (q : Fin 2 → C(Mo D m, OnePoint (Nn m))) (w : Fin 2 → C(OnePoint (Nn m), Mo D m)),
    (∀ i p, q i p ≠ ∞ → ‖p.1.1.1‖ ≤ 6 ∧ ∀ j, ‖p.1.1.2 j‖ ≤ 6) ∧ (∀ i k, Function.Bijective (hh k ((q i).comp (w i)))) ∧
    (∀ i (c : ℂ) (hc : c ^ D = 1), c ≠ 1 → ∀ v, q i (rot c hc (w i v)) ≠ ((0 : Nn m) : OnePoint (Nn m))) ∧
    (∀ (c : ℂ) (hc : c ^ D = 1), ∀ v, q 1 (rot c hc (w 0 v)) ≠ ((0 : Nn m) : OnePoint (Nn m))) := by
  have a1 : (-I) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num
  let Q0 : C(Mo D m, OnePoint (Nn m)) := ⟨q0 D m, q0_cont hD⟩
  let W0 : C(OnePoint (Nn m), Mo D m) := ⟨w0f hD, w0_cont hD⟩
  let R : C(Mo D m, Mo D m) := ⟨rho (-I) a1, rho_cont _ _⟩
  let R' : C(Mo D m, Mo D m) := ⟨rho I I_pow_four, rho_cont _ _⟩
  have hR : ∀ p, R (R' p) = p := fun p => Subtype.ext (Prod.ext (Prod.ext (by change -I * (I * p.1.1.1) = _; linear_combination -p.1.1.1 * I_sq) rfl) rfl)
  have hR2 : ∀ (c : ℂ) (hc : c ^ D = 1) p, R (rot c hc (R' p)) = rot c hc p := fun c hc p =>
    Subtype.ext (Prod.ext (Prod.ext (by change -I * (I * p.1.1.1) = p.1.1.1; linear_combination -p.1.1.1 * I_sq) rfl) rfl)
  have b0 : ∀ k, Function.Bijective (hh k (Q0.comp W0)) := fun k => by
    obtain ⟨r, hr, g, h1, h2, h3⟩ := val_loc (m := m) hD
    refine hh_simple (Q0.comp W0) (fun v h => ?_) hr g h1 h2 (Lm m) h3 k
    have h4 : rot 1 (one_pow D) (w0f hD v) = w0f hD v := Subtype.ext (Prod.ext rfl (one_mul _))
    exact (val_one hD (one_pow D) (v := v) (by rw [h4]; exact h)).1
  have b1 : (Q0.comp R).comp (R'.comp W0) = Q0.comp W0 := ContinuousMap.ext fun v => congrArg Q0 (hR (W0 v))
  refine ⟨![Q0, Q0.comp R], ![W0, R'.comp W0], ?_, ?_, ?_, ?_⟩
  · intro i p h
    fin_cases i
    · exact q0_supp hD h
    · have h1 := q0_supp hD (p := R p) h
      refine ⟨?_, h1.2⟩
      have h2 : ‖-I * p.1.1.1‖ ≤ 6 := h1.1
      rwa [norm_mul, norm_neg, Complex.norm_I, one_mul] at h2
  · intro i k
    fin_cases i
    · exact b0 k
    · change Function.Bijective (hh k ((Q0.comp R).comp (R'.comp W0)))
      rw [b1]; exact b0 k
  · intro i c hc hc1 v h
    fin_cases i
    · exact hc1 (val_one hD hc h).2
    · have h1 : q0 D m (R (rot c hc (R' (W0 v)))) = _ := h
      rw [hR2] at h1
      exact hc1 (val_one hD hc h1).2
  · intro c hc v h
    exact val_two hD hc a1 v h

end model

section move

variable {D m : ℕ}

/-- the cut-off function of the values near `0` -/
noncomputable def xi (κ : ℝ) (p : ℂ × (Fin m → ℂ)) : ℝ := max 0 (min 1 (2 - ‖Gs p‖ / κ))

theorem xi_cont (κ : ℝ) : Continuous (xi (m := m) κ) := by have := Gs_cont (m := m); unfold xi; fun_prop

theorem xi_mem (κ : ℝ) (p : ℂ × (Fin m → ℂ)) : 0 ≤ xi κ p ∧ xi κ p ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem xi_one {κ : ℝ} (hκ : 0 < κ) {p : ℂ × (Fin m → ℂ)} (h : ‖Gs p‖ ≤ κ) : xi κ p = 1 := by
  have : 1 ≤ 2 - ‖Gs p‖ / κ := by have := (div_le_one hκ).2 h; linarith
  rw [xi, min_eq_left this, max_eq_right zero_le_one]

theorem xi_zero {κ : ℝ} (hκ : 0 < κ) {p : ℂ × (Fin m → ℂ)} (h : 2 * κ ≤ ‖Gs p‖) : xi κ p = 0 := by
  have : 2 - ‖Gs p‖ / κ ≤ 0 := by have := (le_div_iff₀ hκ).2 h; linarith
  rw [xi, max_eq_left ((min_le_right _ _).trans this)]

variable (κ : ℝ) (d : ℂ × (Fin m → ℂ) → ℂ)

/-- the change of the fourth power of the scaling factor -/
noncomputable def uu (p : ℂ × (Fin m → ℂ)) : ℂ := xi κ p * d p * (starRingEnd ℂ (Gs p + 1) / ((max (‖Gs p + 1‖ ^ 2) (1 / 4) : ℝ) : ℂ))

/-- the scaling factor -/
noncomputable def la (p : ℂ × (Fin m → ℂ)) : ℂ := sq (sq (1 + uu κ d p))

/-- the weighted scaling -/
noncomputable def Ps (p : ℂ × (Fin m → ℂ)) : ℂ × (Fin m → ℂ) := (la κ d p * p.1, fun i => la κ d p ^ 2 * p.2 i)

/-- the factor of the last coordinate -/
noncomputable def ef (D : ℕ) (p : ℂ × (Fin m → ℂ)) : ℂ := exp (log ((Gs p + d p) / (Gs p + xi κ p * d p)) / D)

variable {κ d}

theorem uu_mul (hκ : 0 < κ) (hκ' : κ ≤ 1 / 8) (p : ℂ × (Fin m → ℂ)) : uu κ d p * (Gs p + 1) = xi κ p * d p := by
  by_cases h : 2 * κ ≤ ‖Gs p‖
  · rw [uu, xi_zero hκ h]; simp
  · have h1 : 3 / 4 ≤ ‖Gs p + 1‖ := by
      have := norm_sub_le (Gs p + 1) (Gs p)
      rw [add_sub_cancel_left, norm_one] at this
      linarith [not_le.1 h]
    have h2 : max (‖Gs p + 1‖ ^ 2) (1 / 4) = ‖Gs p + 1‖ ^ 2 := max_eq_left (by nlinarith)
    have h3 : (((‖Gs p + 1‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have h4 : starRingEnd ℂ (Gs p + 1) * (Gs p + 1) = ((‖Gs p + 1‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [uu, h2, mul_assoc, div_mul_eq_mul_div, h4, div_self h3, mul_one]

theorem uu_le (hκ' : κ ≤ 1 / 8) {p : ℂ × (Fin m → ℂ)} (hd : ‖d p‖ ≤ κ / 4) : ‖uu κ d p‖ ≤ 1 / 16 := by
  have h0 : 0 < max (‖Gs p + 1‖ ^ 2) (1 / 4) := lt_max_of_lt_right (by norm_num)
  have h1 : ‖Gs p + 1‖ / max (‖Gs p + 1‖ ^ 2) (1 / 4) ≤ 2 := by
    rw [div_le_iff₀ h0]
    by_cases h : ‖Gs p + 1‖ ≤ 1 / 2
    · linarith [le_max_right (‖Gs p + 1‖ ^ 2) (1 / 4)]
    · nlinarith [le_max_left (‖Gs p + 1‖ ^ 2) (1 / 4), norm_nonneg (Gs p + 1)]
  have h2 : ‖uu κ d p‖ = xi κ p * ‖d p‖ * (‖Gs p + 1‖ / max (‖Gs p + 1‖ ^ 2) (1 / 4)) := by
    rw [uu, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, RCLike.norm_conj, Real.norm_of_nonneg (xi_mem κ p).1, Real.norm_of_nonneg h0.le]
  rw [h2]
  have h3 : xi κ p * ‖d p‖ ≤ 1 * (1 / 32) := mul_le_mul (xi_mem κ p).2 (by linarith) (norm_nonneg _) zero_le_one
  calc _ ≤ 1 * (1 / 32) * (2 : ℝ) := mul_le_mul h3 h1 (by positivity) (by norm_num)
    _ = 1 / 16 := by norm_num

theorem one_uu (hκ' : κ ≤ 1 / 8) {p : ℂ × (Fin m → ℂ)} (hd : ‖d p‖ ≤ κ / 4) : 0 < (1 + uu κ d p).re := by
  have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (uu_le hκ' hd))).1
  rw [Complex.add_re, Complex.one_re]; linarith

theorem la_four (hκ' : κ ≤ 1 / 8) {p : ℂ × (Fin m → ℂ)} (hd : ‖d p‖ ≤ κ / 4) : la κ d p ^ 4 = 1 + uu κ d p := by
  have h := one_uu hκ' hd
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, la, sq_sq (sq_re h), sq_sq h]

theorem Gs_Ps (hκ : 0 < κ) (hκ' : κ ≤ 1 / 8) {p : ℂ × (Fin m → ℂ)} (hd : ‖d p‖ ≤ κ / 4) : Gs (Ps κ d p) = Gs p + xi κ p * d p := by
  have h1 := la_four hκ' hd
  have h2 := uu_mul (d := d) hκ hκ' p
  have h3 : Gs (Ps κ d p) = la κ d p ^ 4 * (Gs p + 1) - 1 := by
    unfold Gs Ps
    simp only [mul_pow, ← Finset.mul_sum]; ring
  rw [h3, h1]; linear_combination h2

theorem Ps_small (hκ' : κ ≤ 1 / 8) {p : ℂ × (Fin m → ℂ)} (hd : ‖d p‖ ≤ κ / 4) (h : ‖(Ps κ d p).1‖ ≤ 6 ∧ ∀ i, ‖(Ps κ d p).2 i‖ ≤ 6) : ‖p.1‖ < 9 ∧ ∀ i, ‖p.2 i‖ < 9 := by
  have h1 := congrArg norm (la_four hκ' hd)
  have h2 : 15 / 16 ≤ ‖1 + uu κ d p‖ := by
    have := norm_sub_le (1 + uu κ d p) (uu κ d p)
    rw [add_sub_cancel_right, norm_one] at this
    linarith [uu_le hκ' hd]
  rw [← h1, norm_pow] at h2
  set a := ‖la κ d p‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  have h3 : 9 / 10 ≤ a ^ 2 := by by_contra h; nlinarith [not_le.1 h, sq_nonneg a]
  have h4 : 9 / 10 ≤ a := by by_contra h; nlinarith [not_le.1 h]
  constructor
  · have h5 : a * ‖p.1‖ ≤ 6 := by rw [ha, ← norm_mul]; exact h.1
    nlinarith [norm_nonneg p.1]
  · intro i
    have h5 : a ^ 2 * ‖p.2 i‖ ≤ 6 := by rw [ha, ← norm_pow, ← norm_mul]; exact h.2 i
    nlinarith [norm_nonneg (p.2 i)]

theorem den_ne (hκ : 0 < κ) {p : ℂ × (Fin m → ℂ)} (hd : ‖d p‖ ≤ κ / 4) (h : Gs p + d p ≠ 0) :
    Gs p + xi κ p * d p ≠ 0 ∧ 0 < ((Gs p + d p) / (Gs p + xi κ p * d p)).re := by
  by_cases h1 : ‖Gs p‖ ≤ κ
  · rw [xi_one hκ h1, Complex.ofReal_one, one_mul, div_self h]; exact ⟨h, by simp⟩
  · have h2 : ‖(xi κ p : ℂ) * d p‖ ≤ κ / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (xi_mem κ p).1]
      nlinarith [xi_mem κ p, norm_nonneg (d p)]
    have h3 : 3 * κ / 4 ≤ ‖Gs p + xi κ p * d p‖ := by
      have := norm_sub_le (Gs p + xi κ p * d p) (xi κ p * d p)
      rw [add_sub_cancel_right] at this
      linarith [not_le.1 h1]
    have h4 : Gs p + xi κ p * d p ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨h4, ?_⟩
    have h5 : (Gs p + d p) / (Gs p + xi κ p * d p) = 1 + (d p - xi κ p * d p) / (Gs p + xi κ p * d p) := by
      rw [div_eq_iff h4, add_mul, one_mul, div_mul_cancel₀ _ h4]; ring
    have h6 : ‖(d p - xi κ p * d p) / (Gs p + xi κ p * d p)‖ ≤ 2 / 3 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h4)]
      have := norm_sub_le (d p) (xi κ p * d p)
      linarith
    rw [h5, Complex.add_re, Complex.one_re]
    linarith [(abs_le.1 ((Complex.abs_re_le_norm _).trans h6)).1]

theorem ef_pow (hD : D ≠ 0) (hκ : 0 < κ) {p : ℂ × (Fin m → ℂ)} (hd : ‖d p‖ ≤ κ / 4) (h : Gs p + d p ≠ 0) : ef κ d D p ^ D * (Gs p + xi κ p * d p) = Gs p + d p := by
  have h1 := den_ne hκ hd h
  have h3 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD
  rw [ef, ← Complex.exp_nat_mul, mul_div_cancel₀ _ h3, Complex.exp_log (div_ne_zero h h1.1), div_mul_cancel₀ _ h1.1]

variable (κ d) in
/-- the transport to the model fibre -/
noncomputable def Th (D : ℕ) (p : (ℂ × (Fin m → ℂ)) × ℂ) : (ℂ × (Fin m → ℂ)) × ℂ := (Ps κ d p.1, p.2 * ef κ d D p.1)

theorem Th_mem (hD : D ≠ 0) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 8) {p : (ℂ × (Fin m → ℂ)) × ℂ} (hd : ‖d p.1‖ ≤ κ / 4) (h : p.2 ^ D * (Gs p.1 + d p.1) = 1) :
    (Th κ d D p).2 ^ D * Gs (Th κ d D p).1 = 1 := by
  have h1 : Gs p.1 + d p.1 ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact zero_ne_one h
  change (p.2 * ef κ d D p.1) ^ D * Gs (Ps κ d p.1) = 1
  rw [Gs_Ps hκ hκ' hd, mul_pow, mul_assoc, ef_pow hD hκ hd h1, h]

theorem Th_cont (hκ : 0 < κ) (hκ' : κ ≤ 1 / 8) {A : Set (ℂ × (Fin m → ℂ))} (hA : ContinuousOn d A) (hd : ∀ p ∈ A, ‖d p‖ ≤ κ / 4) :
    ContinuousOn (Th κ d D) {p | p.1 ∈ A ∧ Gs p.1 + d p.1 ≠ 0} := by
  have hG := Gs_cont (m := m)
  have hx := xi_cont (m := m) κ
  have h1 : ContinuousOn (uu κ d) A := by
    refine ContinuousOn.mul ((Complex.continuous_ofReal.comp hx).continuousOn.mul hA) (Continuous.continuousOn ?_)
    refine Continuous.div (Complex.continuous_conj.comp (hG.add continuous_const)) (by fun_prop) fun p => Complex.ofReal_ne_zero.2 (ne_of_gt (lt_max_of_lt_right (by norm_num)))
  have h2 : ContinuousOn (la κ d) A := by
    have e1 : ContinuousOn (fun p => sq (1 + uu κ d p)) A := Complex.continuous_exp.comp_continuousOn (((continuousOn_const.add h1).clog fun p hp => Or.inl (one_uu hκ' (hd p hp))).div_const 2)
    exact Complex.continuous_exp.comp_continuousOn ((e1.clog fun p hp => Or.inl (sq_re (one_uu hκ' (hd p hp)))).div_const 2)
  have h3 : ContinuousOn (Ps κ d) A := (h2.mul continuousOn_fst).prodMk (continuousOn_pi.2 fun i => (h2.pow 2).mul (by fun_prop))
  have h4 : ContinuousOn (ef κ d D) (A ∩ {p | Gs p + d p ≠ 0}) := by
    have hA' := hA.mono (inter_subset_left (t := {p | Gs p + d p ≠ 0}))
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.div_const (ContinuousOn.clog (ContinuousOn.div (hG.continuousOn.add hA') (hG.continuousOn.add ((Complex.continuous_ofReal.comp hx).continuousOn.mul hA')) ?_) ?_) _)
    · exact fun p hp => (den_ne hκ (hd p hp.1) hp.2).1
    · exact fun p hp => Or.inl (den_ne hκ (hd p hp.1) hp.2).2
  have h5 : MapsTo (Prod.fst : (ℂ × (Fin m → ℂ)) × ℂ → _) {p | p.1 ∈ A ∧ Gs p.1 + d p.1 ≠ 0} A := fun p hp => hp.1
  have h6 : MapsTo (Prod.fst : (ℂ × (Fin m → ℂ)) × ℂ → _) {p | p.1 ∈ A ∧ Gs p.1 + d p.1 ≠ 0} (A ∩ {p | Gs p + d p ≠ 0}) := fun p hp => hp
  exact (h3.comp continuousOn_fst h5).prodMk (continuousOn_snd.mul (h4.comp continuousOn_fst h6))

/-- away from the zero set the transport changes the last coordinate only -/
theorem Ps_far (hκ : 0 < κ) {p : ℂ × (Fin m → ℂ)} (h : 2 * κ ≤ ‖Gs p‖) : Ps κ d p = p := by
  have h1 : uu κ d p = 0 := by rw [uu, xi_zero hκ h]; simp
  have h2 : sq 1 = 1 := by simp [sq]
  have h3 : la κ d p = 1 := by rw [la, h1, add_zero, h2, h2]
  unfold Ps; rw [h3]; simp

end move

end PLTOP
