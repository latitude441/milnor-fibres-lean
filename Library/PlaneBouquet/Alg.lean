/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.WeightedLevel.Taylor

@[expose] public section

/-!
# A smooth plane curve as a family of monic polynomials

STATEMENT (`family`). Let `f` be a polynomial in two variables over `ℂ` that is not constant, such that no point of `{f = 0}` is a critical point of `f`. Then there are `λ ∈ ℂ` and `Q ∈ ℂ[x][z]`, monic in `z` of degree
`m ≥ 1`, and a constant `c ≠ 0` with `f(x + λ z, z) = c Q(x, z)`, and `Q(x, ·)` is separable for all but finitely many `x`.

HAND PROOF. Let `m` be the total degree of `f` and `f_m = ∑ c_i X^i Y^(m-i)` its part of degree `m`. The coefficient of `z^m` in `f(x + λ z, z)` is `c = ∑ c_i λ^i`, a polynomial in `λ` that is not 0, so `c ≠ 0` for some `λ`; no higher power
of `z` occurs. `Q` is squarefree in `ℂ[x][z]`: if `h^2` divides `Q` and `h` is not a unit, then `h` has positive degree in `z` and its leading coefficient is a unit, so `h(0, z0) = 0` for some `z0`, and the point `(λ z0, z0)` is a zero and a critical point of `f`.
By the lemma of Gauss `Q` is squarefree over the field `ℂ(x)`, so it is separable there: `A Q + B Q' = d` with `A, B ∈ ℂ[x][z]` and `0 ≠ d ∈ ℂ[x]`. If `d(x) ≠ 0`, then `Q(x, ·)` is separable.
-/

noncomputable section
open Polynomial

namespace WLevel

/-- a monic squarefree polynomial over `ℂ[x]` has separable values at all but finitely many points -/
theorem sep_fin {Q : ℂ[X][X]} (hQ : Q.Monic) (hsq : Squarefree Q) : ∃ D : Finset ℂ, ∀ x ∉ D, (Q.map (evalRingHom x)).Separable := by
  classical
  let K := FractionRing ℂ[X]
  have h1 : Squarefree (Q.map (algebraMap ℂ[X] K)) := by
    intro h hh
    have hQ0 : Q.map (algebraMap ℂ[X] K) ≠ 0 := (hQ.map _).ne_zero
    have h0 : h ≠ 0 := by rintro rfl; rw [zero_mul, zero_dvd_iff] at hh; exact hQ0 hh
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hQ (dvd_of_mul_left_dvd hh)
    have hl : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
    have hgm : g.Monic := by
      have h2 : (g.map (algebraMap ℂ[X] K)).leadingCoeff = 1 := by
        have h3 := congrArg leadingCoeff hg
        rw [leadingCoeff_mul, leadingCoeff_C] at h3
        exact mul_right_cancel₀ hl (by rw [h3, one_mul])
      exact monic_of_injective (IsFractionRing.injective ℂ[X] K) h2
    have hgg : g * g ∣ Q := by
      refine hQ.dvd_of_fraction_map_dvd_fraction_map (K := K) (hgm.mul hgm) ?_
      rw [Polynomial.map_mul]
      refine dvd_trans ?_ hh
      have h3 : g.map (algebraMap ℂ[X] K) ∣ h := ⟨_, hg.symm⟩
      exact mul_dvd_mul h3 h3
    have hu := hsq g hgg
    have hg1 : g = 1 := hgm.eq_one_of_isUnit hu
    rw [hg1, Polynomial.map_one, one_mul] at hg
    rw [← hg]
    exact (isUnit_iff_ne_zero.2 hl).map C
  have h2 : (Q.map (algebraMap ℂ[X] K)).Separable := PerfectField.separable_iff_squarefree.2 h1
  obtain ⟨a, b, hab⟩ := h2
  obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) a
  obtain ⟨db, hdb, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) b
  set a' := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a with ha'
  set b' := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) b with hb'
  have key : C db * a' * Q + C da * b' * derivative Q = C (da * db) := by
    apply Polynomial.map_injective (algebraMap ℂ[X] K) (IsFractionRing.injective ℂ[X] K)
    have e : ∀ (r : ℂ[X]) (p : K[X]), r • p = C (algebraMap ℂ[X] K r) * p := fun r p => by
      rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
    have ha2 : a'.map (algebraMap ℂ[X] K) = C (algebraMap ℂ[X] K da) * a := by rw [ha, ← e]
    have hb2 : b'.map (algebraMap ℂ[X] K) = C (algebraMap ℂ[X] K db) * b := by rw [hb, ← e]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_C, ha2, hb2, map_mul, C_mul, ← derivative_map]
    linear_combination (C (algebraMap ℂ[X] K da) * C (algebraMap ℂ[X] K db)) * hab
  have hd : da * db ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb)
  refine ⟨(da * db).roots.toFinset, fun x hx => ?_⟩
  have hx' : (da * db).eval x ≠ 0 := fun h => hx (by rw [Multiset.mem_toFinset, mem_roots hd]; exact h)
  have h3 := congrArg (Polynomial.map (evalRingHom x)) key
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul (q := derivative Q), map_C, ← derivative_map] at h3
  refine ⟨C ((da * db).eval x)⁻¹ * (C db * a').map (evalRingHom x), C ((da * db).eval x)⁻¹ * (C da * b').map (evalRingHom x), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h3, coe_evalRingHom, ← C_mul, inv_mul_cancel₀ hx', C_1]

/-- `f(x + λ z, z)` as a polynomial in `z` over `ℂ[x]` -/
def sh (l : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X][X] := MvPolynomial.aeval ![C X + C (C l) * X, X]

theorem sh_eval (l : ℂ) (f : MvPolynomial (Fin 2) ℂ) (x z : ℂ) : ((sh l f).map (evalRingHom x)).eval z = MvPolynomial.eval ![x + l * z, z] f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : sh l (MvPolynomial.C a) = C (C a) := by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    rw [this]; simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, eval_mul, hp, map_mul]
    congr 1
    fin_cases i <;> simp [sh]

/-- the coefficients of `f(x + λ z, z)` in top degree -/
theorem sh_coeff (l : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    (sh l f).natDegree ≤ f.totalDegree ∧ (sh l f).coeff f.totalDegree = C (∑ d ∈ f.support, if d 0 + d 1 = f.totalDegree then f.coeff d * l ^ d 0 else 0) := by
  have hlin : (C X + C (C l) * X : ℂ[X][X]).natDegree ≤ 1 := by compute_degree
  have hmon : ∀ d : Fin 2 →₀ ℕ, sh l (MvPolynomial.monomial d (f.coeff d)) = C (C (f.coeff d)) * ((C X + C (C l) * X) ^ d 0 * X ^ d 1) := fun d => by
    rw [sh, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    rfl
  have hdeg : ∀ d : Fin 2 →₀ ℕ, (C (C (f.coeff d)) * ((C X + C (C l) * X) ^ d 0 * X ^ d 1) : ℂ[X][X]).natDegree ≤ d 0 + d 1 := fun d => by
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    refine add_le_add ((natDegree_pow_le).trans ?_) (natDegree_X_pow_le _)
    calc d 0 * _ ≤ d 0 * 1 := Nat.mul_le_mul_left _ hlin
      _ = d 0 := mul_one _
  have hsup : ∀ d ∈ f.support, d 0 + d 1 ≤ f.totalDegree := fun d hd => by
    have h1 := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
  have hsum : sh l f = ∑ d ∈ f.support, C (C (f.coeff d)) * ((C X + C (C l) * X) ^ d 0 * X ^ d 1) := by
    conv_lhs => rw [f.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => hmon d
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact natDegree_sum_le_of_forall_le _ _ fun d hd => (hdeg d).trans (hsup d hd)
  · rw [hsum, finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · have e1 : ((C X + C (C l) * X : ℂ[X][X]) ^ d 0).coeff (d 0) = C (l ^ d 0) := by
        have e2 := coeff_pow_of_natDegree_le (m := d 0) hlin
        rw [mul_one] at e2
        rw [e2]; simp
      have e3 : ((C X + C (C l) * X : ℂ[X][X]) ^ d 0).natDegree ≤ d 0 := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d 0) hlin)
      rw [← h, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le e3 (natDegree_X_pow_le _), coeff_X_pow_self, mul_one, e1, C_mul]
    · rw [C_0]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg d) (lt_of_le_of_ne (hsup d hd) h))

/-- **The family.** -/
theorem family (f : MvPolynomial (Fin 2) ℂ) (hf : 0 < f.totalDegree) (hns : ∀ v : Fin 2 → ℂ, MvPolynomial.eval v f = 0 → ∃ i, MvPolynomial.eval v (MvPolynomial.pderiv i f) ≠ 0) :
    ∃ (l : ℂ) (Q : ℂ[X][X]) (D : Finset ℂ), Q.Monic ∧ 0 < Q.natDegree ∧ (∀ x z, (Q.map (evalRingHom x)).eval z = 0 ↔ MvPolynomial.eval ![x + l * z, z] f = 0) ∧
      ∀ x ∉ D, (Q.map (evalRingHom x)).Separable := by
  classical
  set m := f.totalDegree with hm
  -- the choice of `λ`
  have hl : ∃ l : ℂ, (∑ d ∈ f.support, if d 0 + d 1 = m then f.coeff d * l ^ d 0 else 0) ≠ 0 := by
    let p : ℂ[X] := ∑ d ∈ f.support, if d 0 + d 1 = m then monomial (d 0) (f.coeff d) else 0
    have hp : p ≠ 0 := by
      have hne : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
        rintro rfl; simp at hm; omega
      obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_eq_sup f.support hne fun s => s.sum fun _ e => e
      have hd1 : d 0 + d 1 = m := by
        have h1 : m = d.sum fun _ e => e := hd'
        rw [h1, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      intro h0
      have h1 := congrArg (fun p => coeff p (d 0)) h0
      simp only [p, finsetSum_coeff, coeff_zero] at h1
      rw [Finset.sum_eq_single_of_mem d hd fun e _ hne' => ?_] at h1
      · rw [ite_eq_left hd1, coeff_monomial, ite_eq_left rfl] at h1
        exact MvPolynomial.mem_support_iff.1 hd h1
      · split_ifs with he
        · rw [coeff_monomial, ite_eq_right]
          intro h3
          apply hne'
          ext i
          fin_cases i
          · exact h3
          · show e 1 = d 1
            omega
        · rw [coeff_zero]
    obtain ⟨l, hl⟩ : ∃ l, p.eval l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hp (Polynomial.funext fun x => by rw [hcon x, eval_zero])
    refine ⟨l, ?_⟩
    convert hl using 1
    simp only [p, eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  obtain ⟨l, hl⟩ := hl
  obtain ⟨h1, h2⟩ := sh_coeff l f
  rw [← hm] at h1 h2
  set c := ∑ d ∈ f.support, if d 0 + d 1 = m then f.coeff d * l ^ d 0 else 0 with hc
  let Q : ℂ[X][X] := C (C c⁻¹) * sh l f
  have hQc : Q.coeff m = 1 := by rw [coeff_C_mul, h2, ← C_mul, inv_mul_cancel₀ hl, C_1]
  have hQd : Q.natDegree ≤ m := (natDegree_C_mul_le _ _).trans h1
  have hQm : Q.Monic := monic_of_natDegree_le_of_coeff_eq_one m hQd hQc
  have hQn : Q.natDegree = m := le_antisymm hQd (le_natDegree_of_ne_zero (by rw [hQc]; exact one_ne_zero))
  have hQe : ∀ x z, (Q.map (evalRingHom x)).eval z = c⁻¹ * MvPolynomial.eval ![x + l * z, z] f := fun x z => by
    rw [Polynomial.map_mul, eval_mul, sh_eval]; simp
  have hsq : Squarefree Q := by
    intro h hh
    have hlc : IsUnit h.leadingCoeff := by
      have h3 : h ∣ Q := dvd_of_mul_left_dvd hh
      obtain ⟨g, hg⟩ := h3
      have h4 := congrArg leadingCoeff hg
      rw [hQm.leadingCoeff, leadingCoeff_mul] at h4
      exact IsUnit.of_mul_eq_one _ h4.symm
    by_contra hnu
    have hdeg : 0 < h.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at hnu hlc
      rw [leadingCoeff_C] at hlc
      exact hnu (hlc.map C)
    have hne : (evalRingHom (0 : ℂ)) h.leadingCoeff ≠ 0 := (hlc.map (evalRingHom (0 : ℂ))).ne_zero
    have hdeg' : (h.map (evalRingHom 0)).degree ≠ 0 := by
      have h3 : (h.map (evalRingHom (0 : ℂ))).natDegree = h.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hne
      intro h4
      have := natDegree_eq_zero_iff_degree_le_zero.2 h4.le
      omega
    obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root _ hdeg'
    obtain ⟨g, hg⟩ := hh
    -- the function `f` and its derivatives at the point
    let H : ℂ × ℂ → ℂ := fun q => (h.map (evalRingHom q.1)).eval q.2
    let G : ℂ × ℂ → ℂ := fun q => (g.map (evalRingHom q.1)).eval q.2
    have hfH : ∀ x z, MvPolynomial.eval ![x + l * z, z] f = c * (H (x, z) * H (x, z) * G (x, z)) := fun x z => by
      have h3 := hQe x z
      rw [hg, Polynomial.map_mul, Polynomial.map_mul, eval_mul, eval_mul] at h3
      show _ = c * _
      rw [h3, mul_inv_cancel_left₀ hl]
    have hH0 : H (0, z0) = 0 := hz0
    -- continuity and differentiability of polynomial functions on `ℂ × ℂ`
    have hdiff : ∀ p : ℂ[X][X], Differentiable ℂ fun q : ℂ × ℂ => (p.map (evalRingHom q.1)).eval q.2 := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.map_add, eval_add]; exact hp.add hq
      | monomial n a =>
        simp only [map_monomial, eval_monomial, coe_evalRingHom]
        exact (a.differentiable.comp differentiable_fst).mul (differentiable_snd.pow n)
    have hder : HasFDerivAt (fun q : ℂ × ℂ => MvPolynomial.eval ![q.1 + l * q.2, q.2] f) (0 : ℂ × ℂ →L[ℂ] ℂ) (0, z0) := by
      have e : (fun q : ℂ × ℂ => MvPolynomial.eval ![q.1 + l * q.2, q.2] f) = fun q => c * (H q * H q * G q) := funext fun q => hfH q.1 q.2
      rw [e]
      have d1 : HasFDerivAt H (fderiv ℂ H (0, z0)) (0, z0) := (hdiff h (0, z0)).hasFDerivAt
      have d2 : HasFDerivAt G (fderiv ℂ G (0, z0)) (0, z0) := (hdiff g (0, z0)).hasFDerivAt
      have d3 := ((d1.mul d1).mul d2).const_mul c
      have hzero : c • ((H * H) (0, z0) • fderiv ℂ G (0, z0) + G (0, z0) • (H (0, z0) • fderiv ℂ H (0, z0) + H (0, z0) • fderiv ℂ H (0, z0))) = 0 :=
        ContinuousLinearMap.ext fun v => by simp [Pi.mul_apply, hH0]
      rw [hzero] at d3
      exact d3
    obtain ⟨i, hi⟩ := hns ![0 + l * z0, z0] (by rw [hfH, hH0]; ring)
    apply hi
    -- the chain rule
    let L : ℂ × ℂ →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ + l • ContinuousLinearMap.snd ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ]
    have hL : ∀ q : ℂ × ℂ, L q = ![q.1 + l * q.2, q.2] := fun q => by ext k; fin_cases k <;> simp [L]
    have h5 := hasD f (L (0, z0))
    have h6 := (h5.comp (0, z0) L.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      show MvPolynomial.eval ![q.1 + l * q.2, q.2] f = MvPolynomial.eval (L q) f
      rw [hL])
    have h7 := hder.unique h6
    have h8 : ∀ w : Fin 2 → ℂ, dP f (L (0, z0)) w = 0 := fun w => by
      have h9 := congrArg (fun T : ℂ × ℂ →L[ℂ] ℂ => T (w 0 - l * w 1, w 1)) h7
      have h10 : L (w 0 - l * w 1, w 1) = w := by rw [hL]; ext k; fin_cases k <;> simp
      simpa [h10] using h9.symm
    have h11 := h8 (Pi.single i 1)
    rw [hL, dP_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (by simp), Pi.single_eq_same, mul_one] at h11
    exact h11
  obtain ⟨D, hD⟩ := sep_fin hQm hsq
  exact ⟨l, Q, D, hQm, by omega, fun x z => by rw [hQe, mul_eq_zero, or_iff_right (inv_ne_zero hl)], hD⟩

end WLevel
end
end
