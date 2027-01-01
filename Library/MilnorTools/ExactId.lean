/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DerivZeroOfIm

@[expose] public section

/-!
# The derivative of the period form of type D_n along a flat field is exact

HAND PROOF. (1) `exact_id` is an identity of rational functions. The double sum over `(j, k)` is made symmetric (`sum_sym`), which cancels the denominators `z_k
∓ z_j`. The terms with `j = k` are taken apart. The rest is a computation in the field of fractions.

(2) `rr` is the product of the principal square roots of `(p² - z'_k²)/(p² - z_k²)`, to the power `m`. In the region `|z'_k² - z_k²| < |p² - z_k²|` each ratio
is in the slit plane, so `rr` is differentiable. `rr_dp` and `rr_dt` are its logarithmic derivatives in `p` and in the parameter `t`.

(3) `form_dt`: by the product rule, the flatness of the field and (1), the derivative in `t` of the form is `rr (E' + L E)`, with `L` the logarithmic derivative
of `rr` in `p`. This is the derivative in `p` of `rr E`, up to the constant factor at the base point (`EE_dp`). So the derivative of the form is exact.

FIDELITY. Support file: it states no printed result of a paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

/-- `v_k = ∂_{z_k} log g`. -/
noncomputable def vk (m : ℕ) (z : Fin n → ℂ) (p : ℂ) (k : Fin n) : ℂ := -(m * z k) / (p ^ 2 - z k ^ 2)

/-- the kernel of the functional `l` -/
noncomputable def kk (m : ℕ) (z l : Fin n → ℂ) (p : ℂ) : ℂ := ∑ k, l k * vk m z p k

/-- the logarithmic derivative of `g` in `p` -/
noncomputable def LL (m : ℕ) (z : Fin n → ℂ) (p : ℂ) : ℂ := -(m / p) + ∑ k, m * p / (p ^ 2 - z k ^ 2)

/-- the exact part -/
noncomputable def EE (m : ℕ) (z ξ l : Fin n → ℂ) (p : ℂ) : ℂ := ∑ k, ξ k * l k * (m * p / (p ^ 2 - z k ^ 2))

noncomputable def EE' (m : ℕ) (z ξ l : Fin n → ℂ) (p : ℂ) : ℂ := ∑ k, ξ k * l k * (m * (1 / (p ^ 2 - z k ^ 2) - 2 * p ^ 2 / (p ^ 2 - z k ^ 2) ^ 2))

/-- The connection form of type `D_n` in the coordinates of `ℂⁿ`: `m ∑_(b > 0) b(ξ)/b(z) · b(W)/2 · b`. -/
noncomputable def OmD (m : ℕ) (z ξ W : Fin n → ℂ) (k : Fin n) : ℂ :=
  ∑ j, if j = k then 0 else (m / 2 : ℂ) * ((ξ k - ξ j) / (z k - z j) * (W k - W j) + (ξ k + ξ j) / (z k + z j) * (W k + W j))

theorem sum_sym {f g : Fin n → Fin n → ℂ} (h : ∀ i j, f i j + f j i = g i j + g j i) : ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  have h1 : ∀ f : Fin n → Fin n → ℂ, 2 * ∑ i, ∑ j, f i j = ∑ i, ∑ j, (f i j + f j i) := fun f => by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => f j i)]; ring
  have h2 : 2 * ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, g i j := by rw [h1, h1]; simp only [h]
  exact mul_left_cancel₀ two_ne_zero h2

/-- **The exactness identity**: the derivative of the period form along a flat dual field is exact. -/
theorem exact_id (m : ℕ) {z ξ l : Fin n → ℂ} {p : ℂ} (hp : p ≠ 0) (h0 : ∀ k, p ^ 2 - z k ^ 2 ≠ 0)
    (h1 : ∀ j k, j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0) :
    (∑ j, ξ j * vk m z p j) * kk m z l p + ∑ k, l k * (ξ k * (-(m / (p ^ 2 - z k ^ 2)) - 2 * m * z k ^ 2 / (p ^ 2 - z k ^ 2) ^ 2))
        - ∑ k, OmD m z ξ l k * vk m z p k
      = EE' m z ξ l p + LL m z p * EE m z ξ l p := by
  have hT : ∑ k, OmD m z ξ l k * vk m z p k = ∑ k, ∑ j, if j = k then 0 else
      -(m : ℂ) ^ 2 / ((p ^ 2 - z k ^ 2) * (p ^ 2 - z j ^ 2)) * (p ^ 2 * (ξ k * l k) - z k * z j * (ξ k * l j)) := by
    simp only [OmD, Finset.sum_mul]
    refine sum_sym fun i j => ?_
    by_cases hij : j = i
    · subst hij; simp
    have hji : i ≠ j := fun h => hij h.symm
    simp only [hij, hji, if_false]
    obtain ⟨h2, h3⟩ := h1 j i hij
    have h2' : z j - z i ≠ 0 := fun h => h2 (by linear_combination -h)
    have h3' : z j + z i ≠ 0 := fun h => h3 (by linear_combination h)
    have h4 := h0 i; have h5 := h0 j
    simp only [vk]
    rw [show z j - z i = -(z i - z j) by ring, show z j + z i = z i + z j by ring]
    generalize ha : z i - z j = a at *
    generalize hb : z i + z j = b at *
    have hb1 : z i = (a + b) / 2 := by rw [← ha, ← hb]; ring
    have hb2 : z j = (b - a) / 2 := by rw [← ha, ← hb]; ring
    generalize hc : p ^ 2 - z i ^ 2 = c at *
    generalize hd : p ^ 2 - z j ^ 2 = d at *
    field_simp
    rw [← hc, ← hd, hb1, hb2]
    ring
  rw [hT]
  have h2 : (∑ j, ξ j * vk m z p j) * kk m z l p = ∑ k, ∑ j, (m : ℂ) ^ 2 * (z k * z j * (ξ k * l j)) / ((p ^ 2 - z k ^ 2) * (p ^ 2 - z j ^ 2)) := by
    simp only [kk, Finset.sum_mul_sum, vk]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have h4 := h0 k; have h5 := h0 j
    field_simp
  have h3 : LL m z p * EE m z ξ l p = -(m / p) * EE m z ξ l p + ∑ k, ∑ j, (m : ℂ) ^ 2 * p ^ 2 * (ξ k * l k) / ((p ^ 2 - z k ^ 2) * (p ^ 2 - z j ^ 2)) := by
    simp only [LL, EE, add_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm (f := fun i j => m * p / (p ^ 2 - z i ^ 2) * (ξ j * l j * (m * p / (p ^ 2 - z j ^ 2))))]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have h4 := h0 k; have h5 := h0 j
    field_simp
  rw [h2, h3]
  simp only [EE, EE', Finset.mul_sum]
  rw [← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), ← Finset.add_sum_erase Finset.univ (fun j => if j = k then (0 : ℂ) else _) (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun j => (m : ℂ) ^ 2 * p ^ 2 * (ξ k * l k) / ((p ^ 2 - z k ^ 2) * (p ^ 2 - z j ^ 2))) (Finset.mem_univ k)]
  have h6 : ∑ j ∈ Finset.univ.erase k, (m : ℂ) ^ 2 * (z k * z j * (ξ k * l j)) / ((p ^ 2 - z k ^ 2) * (p ^ 2 - z j ^ 2))
      - ∑ j ∈ Finset.univ.erase k, (if j = k then 0 else -(m : ℂ) ^ 2 / ((p ^ 2 - z k ^ 2) * (p ^ 2 - z j ^ 2)) * (p ^ 2 * (ξ k * l k) - z k * z j * (ξ k * l j)))
      = ∑ j ∈ Finset.univ.erase k, (m : ℂ) ^ 2 * p ^ 2 * (ξ k * l k) / ((p ^ 2 - z k ^ 2) * (p ^ 2 - z j ^ 2)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
    ring
  rw [← h6]
  simp only [if_true]
  have h4 := h0 k
  have h7 : p ^ 2 = (p ^ 2 - z k ^ 2) + z k ^ 2 := by ring
  generalize hc : p ^ 2 - z k ^ 2 = c at *
  field_simp
  rw [h7]
  ring

theorem prod_log {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {ι : Type*} (s : Finset ι) {f : ι → 𝕜 → ℂ} {c : ι → ℂ} {t : 𝕜}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f i t * c i) t) : HasDerivAt (fun t => ∏ i ∈ s, f i t) ((∏ i ∈ s, f i t) * ∑ i ∈ s, c i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ((h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr_deriv ?_
    ring

theorem pow_log {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {f : 𝕜 → ℂ} {c : ℂ} {t : 𝕜} (h : HasDerivAt f (f t * c) t) (m : ℕ) :
    HasDerivAt (fun t => f t ^ m) (f t ^ m * (m * c)) t := by
  refine (h.fun_pow m).congr_deriv ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- the ratio of the square roots at `z'` and `z` -/
noncomputable def rr (m : ℕ) (z z' : Fin n → ℂ) (p : ℂ) : ℂ := ∏ k, (((p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2)) ^ (1 / 2 : ℂ)) ^ m

theorem rr_self (m : ℕ) {z : Fin n → ℂ} {p : ℂ} (h0 : ∀ k, p ^ 2 - z k ^ 2 ≠ 0) : rr m z z p = 1 := by
  unfold rr; refine Finset.prod_eq_one fun k _ => ?_
  rw [div_self (h0 k)]; simp

theorem rr_sq (m : ℕ) (z z' : Fin n → ℂ) (p : ℂ) : rr m z z' p ^ 2 = ∏ k, ((p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2)) ^ m := by
  unfold rr
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul, mul_comm m 2, pow_mul, ← Complex.cpow_mul_nat]; norm_num

theorem half_log {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {f : 𝕜 → ℂ} {c : ℂ} {t : 𝕜} (h : HasDerivAt f (f t * c) t) (hs : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun t => f t ^ (1 / 2 : ℂ)) (f t ^ (1 / 2 : ℂ) * (c / 2)) t := by
  have h1 : HasDerivAt (fun u : ℂ => u ^ (1 / 2 : ℂ)) ((1 / 2 : ℂ) * (f t) ^ ((1 / 2 : ℂ) - 1) * 1) (f t) := (hasDerivAt_id (f t)).cpow_const hs
  have h2 := h1.scomp t h
  have h3 : f t ≠ 0 := Complex.slitPlane_ne_zero hs
  refine h2.congr_deriv ?_
  rw [Complex.cpow_sub _ _ h3, Complex.cpow_one, smul_eq_mul]
  field_simp

/-- The good region of `p`. -/
def Good (z z' : Fin n → ℂ) (p : ℂ) : Prop := p ≠ 0 ∧ ∀ k, ‖z' k ^ 2 - z k ^ 2‖ < ‖p ^ 2 - z k ^ 2‖

theorem Good.ne {z z' : Fin n → ℂ} {p : ℂ} (h : Good z z' p) (k : Fin n) : p ^ 2 - z k ^ 2 ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (h.2 k))

theorem Good.ne' {z z' : Fin n → ℂ} {p : ℂ} (h : Good z z' p) (k : Fin n) : p ^ 2 - z' k ^ 2 ≠ 0 := fun h0 => by
  have h1 := h.2 k
  rw [show z' k ^ 2 = p ^ 2 by linear_combination -h0] at h1; exact lt_irrefl _ h1

theorem Good.slit {z z' : Fin n → ℂ} {p : ℂ} (h : Good z z' p) (k : Fin n) : (p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2) ∈ Complex.slitPlane := by
  refine Complex.ball_one_subset_slitPlane ?_
  have h1 := h.ne k
  rw [mem_ball, dist_eq_norm, show (p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2) - 1 = -(z' k ^ 2 - z k ^ 2) / (p ^ 2 - z k ^ 2) by field_simp; ring, norm_div, norm_neg,
    div_lt_one (norm_pos_iff.2 h1)]
  exact h.2 k

theorem rr_dp (m : ℕ) {z z' : Fin n → ℂ} {p : ℂ} (h : Good z z' p) : HasDerivAt (rr m z z') (rr m z z' p * (LL m z' p - LL m z p)) p := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (fun p => (((p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2)) ^ (1 / 2 : ℂ)) ^ m)
      ((((p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2)) ^ (1 / 2 : ℂ)) ^ m * (m * p / (p ^ 2 - z' k ^ 2) - m * p / (p ^ 2 - z k ^ 2))) p := by
    intro k _
    have h2 := h.ne k; have h3 := h.ne' k
    have h4 : ∀ a : ℂ, HasDerivAt (fun p : ℂ => p ^ 2 - a) (2 * p) p := fun a => by simpa using ((hasDerivAt_id p).fun_pow 2).sub_const a
    have h5 : HasDerivAt (fun p : ℂ => (p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2)) ((p ^ 2 - z' k ^ 2) / (p ^ 2 - z k ^ 2) * (2 * p / (p ^ 2 - z' k ^ 2) - 2 * p / (p ^ 2 - z k ^ 2))) p := by
      refine ((h4 _).div (h4 _) h2).congr_deriv ?_
      generalize p ^ 2 - z k ^ 2 = c at *
      generalize p ^ 2 - z' k ^ 2 = d at *
      field_simp
    refine (pow_log (half_log h5 (h.slit k)) m).congr_deriv ?_
    ring
  refine (prod_log _ h1).congr_deriv ?_
  simp only [rr, LL, Finset.sum_sub_distrib]; ring

theorem rr_dt (m : ℕ) {z : Fin n → ℂ} {ζ : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} {t : ℝ} {p : ℂ} (hζ : ∀ k, HasDerivAt (fun t => ζ t k) (ξ k) t) (h : Good z (ζ t) p) :
    HasDerivAt (fun t => rr m z (ζ t) p) (rr m z (ζ t) p * ∑ k, ξ k * vk m (ζ t) p k) t := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (fun t => (((p ^ 2 - ζ t k ^ 2) / (p ^ 2 - z k ^ 2)) ^ (1 / 2 : ℂ)) ^ m)
      ((((p ^ 2 - ζ t k ^ 2) / (p ^ 2 - z k ^ 2)) ^ (1 / 2 : ℂ)) ^ m * (ξ k * vk m (ζ t) p k)) t := by
    intro k _
    have h2 := h.ne k; have h3 := h.ne' k
    have h5 : HasDerivAt (fun t => (p ^ 2 - ζ t k ^ 2) / (p ^ 2 - z k ^ 2)) ((p ^ 2 - ζ t k ^ 2) / (p ^ 2 - z k ^ 2) * (-(2 * ζ t k * ξ k) / (p ^ 2 - ζ t k ^ 2))) t := by
      refine ((((hζ k).fun_pow 2).const_sub (p ^ 2)).div_const _).congr_deriv ?_
      generalize p ^ 2 - z k ^ 2 = c at *
      generalize p ^ 2 - ζ t k ^ 2 = d at *
      field_simp
      simp
      ring
    refine (pow_log (half_log h5 (h.slit k)) m).congr_deriv ?_
    simp only [vk]; ring
  exact prod_log _ h1

theorem vk_dt (m : ℕ) {ζ : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} {t : ℝ} {p : ℂ} {k : Fin n} (hζ : HasDerivAt (fun t => ζ t k) (ξ k) t) (h : p ^ 2 - ζ t k ^ 2 ≠ 0) :
    HasDerivAt (fun t => vk m (ζ t) p k) (ξ k * (-(m / (p ^ 2 - ζ t k ^ 2)) - 2 * m * ζ t k ^ 2 / (p ^ 2 - ζ t k ^ 2) ^ 2)) t := by
  unfold vk
  refine ((hζ.const_mul (m : ℂ)).fun_neg.div ((hζ.fun_pow 2).const_sub (p ^ 2)) h).congr_deriv ?_
  field_simp
  push_cast
  ring

/-- **The derivative of the period form along a flat dual field.** -/
theorem form_dt (m : ℕ) {z : Fin n → ℂ} {ζ l : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} {t : ℝ} {p : ℂ} (hζ : ∀ k, HasDerivAt (fun t => ζ t k) (ξ k) t)
    (hl : ∀ k, HasDerivAt (fun t => l t k) (-OmD m (ζ t) ξ (l t) k) t) (h : Good z (ζ t) p) (h1 : ∀ j k, j ≠ k → ζ t k - ζ t j ≠ 0 ∧ ζ t k + ζ t j ≠ 0) :
    HasDerivAt (fun t => rr m z (ζ t) p * kk m (ζ t) (l t) p) (rr m z (ζ t) p * (EE' m (ζ t) ξ (l t) p + LL m (ζ t) p * EE m (ζ t) ξ (l t) p)) t := by
  have h2 : HasDerivAt (fun t => kk m (ζ t) (l t) p)
      (∑ k, l t k * (ξ k * (-(m / (p ^ 2 - ζ t k ^ 2)) - 2 * m * ζ t k ^ 2 / (p ^ 2 - ζ t k ^ 2) ^ 2)) - ∑ k, OmD m (ζ t) ξ (l t) k * vk m (ζ t) p k) t := by
    unfold kk
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hl k).mul (vk_dt m (hζ k) (h.ne' k))).congr_deriv ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ((rr_dt m hζ h).mul h2).congr_deriv ?_
  rw [← exact_id m h.1 h.ne' h1]; ring

theorem EE_dp (m : ℕ) {z ξ l : Fin n → ℂ} {p : ℂ} (h : ∀ k, p ^ 2 - z k ^ 2 ≠ 0) : HasDerivAt (EE m z ξ l) (EE' m z ξ l p) p := by
  unfold EE EE'
  refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
  have h4 : HasDerivAt (fun p : ℂ => p ^ 2 - z k ^ 2) (2 * p) p := by simpa using ((hasDerivAt_id p).fun_pow 2).sub_const (z k ^ 2)
  refine (((hasDerivAt_id p).const_mul (m : ℂ)).div h4 (h k)).congr_deriv ?_
  have := h k
  simp only [id]
  field_simp

end DNPOS
