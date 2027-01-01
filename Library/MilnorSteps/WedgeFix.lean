/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FermatFibBouquet

@[expose] public section

/-!
# Good forms with real coefficients, and the criterion with a form that has a positive real part

HAND PROOF. A good form is homogeneous of degree `D`, invariant, and has 0 as its only critical point. (1) `near_all`: if `Q` is good and `P` is homogeneous and invariant, then `P + tQ` is good for all but finitely many `t`: write it as `t(Q + t⁻¹P)` and use that a pencil through a good form has finitely many bad members (`bad_fin`). (2) `real_good`: let `P` be good, with the conjugate form `P̄`, which is also good. By (1) there is a real `θ` so that `P + e^(iθ) P̄` is good. A suitable constant multiple of this form is equal to its conjugate, so it has real coefficients. (3) `exist`: a good form exists for the degree `mh + 2` (`good_ex`), so by (2) there is one with real coefficients. (4) `near_pos`: on the closed cone set, where `P` has a positive real part, also `P + tQ` has a positive real part for small `t`, by compactness and homogeneity (`pos_open`). (5) `criterion`: let `P₀` be homogeneous and invariant with a positive real part on this set, and let a good form `Q` exist. By (4) and (1) some `P₀ + tQ` is good and has a positive real part there. For each such form the map `x ↦ P(x)^(-1/D) x` is an equivariant homotopy equivalence to the level set, and each good form has the stated equivariant model; both are the general theorem on such forms, applied to `P` and to `P₀`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

noncomputable section

open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MvPolynomial (eval pderiv)

open Topology Module

open scoped ContinuousMap ComplexConjugate

namespace Z2CRIT

section Grp

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem near_all {D : ℕ} (hD : D ≠ 0) {P Q : MvPolynomial B ℂ} (h1 : P.IsHomogeneous D) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) (hQ : MILROT.IsGood cs D Q) :
    {t : ℂ | ¬ MILROT.IsGood cs D (P + MvPolynomial.C t * Q)}.Finite := by
  haveI : NeZero D := ⟨hD⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD
  obtain ⟨p, hp, ep⟩ := MILROT.polF (G := MILROT.GG cs (k + 1)) h1
  obtain ⟨q, hq, eq⟩ := MILROT.polF (G := MILROT.GG cs (k + 1)) hQ.hom
  have hbad := N3RATL.bad_fin hq hp ((N3RATL.nd_iff eq).1 (MILROT.fdE (hQ.goodF hD)))
  have h3 : {t : ℂ | t⁻¹ ∈ {z : ℂ | ¬ N3LAST.OnlyZero (N3LAST.grad (q + MvPolynomial.C z * p))}}.Finite := hbad.preimage inv_injective.injOn
  refine (h3.insert 0).subset fun t ht => ?_
  by_contra hcon
  rw [Set.mem_insert_iff, not_or] at hcon
  obtain ⟨ht0, hcon⟩ := hcon
  have ht2 : N3LAST.OnlyZero (N3LAST.grad (q + MvPolynomial.C t⁻¹ * p)) := not_not.1 hcon
  refine ht ?_
  have e1 : ∀ x : MILROT.Eu (MILROT.GG cs (k + 1)) B, MILROT.evE (MILROT.GG cs (k + 1)) (Q + MvPolynomial.C t⁻¹ * P) x = eval (N3RATL.crd _ x) (q + MvPolynomial.C t⁻¹ * p) := fun x => by
    have a3 : MILROT.evE (MILROT.GG cs (k + 1)) (Q + MvPolynomial.C t⁻¹ * P) x = MILROT.evE (MILROT.GG cs (k + 1)) Q x + t⁻¹ * MILROT.evE (MILROT.GG cs (k + 1)) P x := MILROT.ev_lin Q P t⁻¹ (MILROT.euL x)
    rw [a3, ep, eq, MILROT.ev_lin]
  have h5 := MILROT.crit_of (MILROT.GG cs (k + 1)) _ ((N3RATL.nd_iff e1).2 ht2)
  refine ⟨h1.add (by simpa using (MvPolynomial.isHomogeneous_C B t).mul hQ.hom), fun w z => by simp only [map_add, map_mul, h2, hQ.inv, MvPolynomial.eval_C], fun x hx => h5 x fun i => ?_⟩
  have h6 := hx i
  have h7 : P + MvPolynomial.C t * Q = MvPolynomial.C t * (Q + MvPolynomial.C t⁻¹ * P) := by
    rw [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ ht0, MvPolynomial.C_1, one_mul, add_comm]
  rw [h7, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C] at h6
  exact (mul_eq_zero.1 h6).resolve_left ht0

/-- a multiple of a good form is good -/
theorem good_mul {D : ℕ} {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) {a : ℂ} (ha : a ≠ 0) : MILROT.IsGood cs D (MvPolynomial.C a * P) where
  hom := by simpa using (MvPolynomial.isHomogeneous_C B a).mul hP.hom
  inv w z := by rw [map_mul, map_mul, hP.inv, MvPolynomial.eval_C, MvPolynomial.eval_C]
  crit x hx := hP.crit x fun i => by
    have h6 := hx i
    rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C] at h6
    exact (mul_eq_zero.1 h6).resolve_left ha

/-- a good form gives a good form with real coefficients -/
theorem real_good {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
    ∃ Q : MvPolynomial B ℝ, MILROT.IsGood cs D (MvPolynomial.map (algebraMap ℝ ℂ) Q) := by
  have hbad := near_all hD hP.hom hP.inv hP.cj
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, MILROT.IsGood cs D (P + MvPolynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * MILROT.cjP P) := by
    by_contra h
    push_neg at h
    have h1 : (Set.Ioc (-Real.pi) Real.pi).Infinite := Set.Ioc_infinite (by linarith [Real.pi_pos])
    have h2 : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := fun θ hθ => by
      rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hθ]
    have h3 : Set.InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ioc (-Real.pi) Real.pi) := fun a ha b hb e => by
      rw [← h2 a ha, ← h2 b hb]; exact congrArg Complex.arg e
    exact h1 (Set.Finite.of_finite_image (hbad.subset (by rintro _ ⟨θ, -, rfl⟩; exact h θ)) h3)
  obtain ⟨a, ha, h2⟩ : ∃ a : ℂ, a ≠ 0 ∧ a * Complex.exp ((θ : ℂ) * Complex.I) = conj a := by
    refine ⟨Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I), Complex.exp_ne_zero _, ?_⟩
    rw [← Complex.exp_add, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  have hR := good_mul hθ ha
  set R := MvPolynomial.C a * (P + MvPolynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * MILROT.cjP P) with hRd
  have hR2 : R = MvPolynomial.C a * P + MvPolynomial.C (conj a) * MILROT.cjP P := by
    rw [hRd, mul_add, ← mul_assoc, ← MvPolynomial.C_mul, h2]
  have hc : ∀ d, conj (R.coeff d) = R.coeff d := fun d => by
    have e1 : (MILROT.cjP P).coeff d = conj (P.coeff d) := MvPolynomial.coeff_map _ _ _
    have e2 : R.coeff d = a * P.coeff d + conj a * conj (P.coeff d) := by
      rw [hR2, ← e1, ← MvPolynomial.coeff_C_mul, ← MvPolynomial.coeff_C_mul]; rfl
    rw [e2, map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, add_comm]
  refine ⟨∑ d ∈ R.support, MvPolynomial.monomial d (R.coeff d).re, ?_⟩
  have h3 : MvPolynomial.map (algebraMap ℝ ℂ) (∑ d ∈ R.support, MvPolynomial.monomial d (R.coeff d).re) = R := by
    rw [map_sum]
    conv_rhs => rw [← R.support_sum_monomial_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.map_monomial]
    congr 1
    exact Complex.conj_eq_iff_re.1 (hc d)
  rw [h3]; exact hR

end Grp

section Per

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem exist (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
    ∃ Q : MvPolynomial B ℝ, MILROT.IsGood cs (m * χ.order + 2) (MvPolynomial.map (algebraMap ℝ ℂ) Q) := by
  obtain ⟨P, hP⟩ := OddJoin.good_ex χ m hM hm
  exact real_good (by omega) hP

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
theorem near_pos {P Q : MvPolynomial B ℂ} (h1 : P.IsHomogeneous (m * χ.order + 2)) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q)
    (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) : ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z (P + MvPolynomial.C t * Q)).re :=
  SETCMP.pos_open h1 (MILROT.KC_closed hM χ hm2 hst hH) (fun r hr z hz => MILROT.KC_real hM χ hm2 hst hH hr hz) (fun z hz => hz.1) hpos Q hQ.hom

include hM hm2 hst hH in
theorem criterion {P₀ : MvPolynomial B ℂ} (h1 : P₀.IsHomogeneous (m * χ.order + 2)) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀)
    (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) (hex : ∃ Q : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) Q) :
    ((∃ P : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) P ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
      ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
        ∃ f : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x, (f x : B → ℂ) = (eval (x : B → ℂ) P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (x : B → ℂ)) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) f) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev := by
  have hne : ∀ z ∈ SETCMP.KC cs χ st m Φ', eval z P₀ ≠ 0 := fun z hz h => by have := hpos z hz; rw [h] at this; simp at this
  have hU := unitProof_MILROTRED_free B W M cs hM χ m hm2 st hst Φ' hH
  refine ⟨⟨?_, fun P hP hp => ?_⟩, fun Q hQ s => ?_⟩
  · obtain ⟨Q, hQ⟩ := hex
    obtain ⟨ε, hε, hs⟩ := near_pos hM χ hm2 hst hH h1 hQ hpos
    obtain ⟨t, ht, hg⟩ := MILROT.near_good (cs := cs) (by omega) h1 h2 hQ hε
    exact ⟨_, hg, hs t ht⟩
  · obtain ⟨f, h3, h4⟩ := (hU P hP.hom hP.inv fun z hz h => by have := hp z hz; rw [h] at this; simp at this).2.2.1 hP hp
    exact ⟨f, fun x => h3 x, h4⟩
  · exact ((hU P₀ h1 h2 hne).2.2.2 (Or.inr (Or.inr hpos)) Q hQ).2 s

end Per

end Z2CRIT

end
