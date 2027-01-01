/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.ShapeTools
public import Library.MilnorSteps.WedgeFix

@[expose] public section

/-!
# A good form that is a rational combination of averages of monomials

HAND PROOF. (1) `far_all`: a pencil `Q + tP` with `Q` good has finitely many members that are not good; this is the known statement for `P + sQ`, with `s = 1/t`. (2) For a monomial `x^d` let `av(d)` be the sum of its translates by `W`. An
invariant form `P` is the combination of the `av(d)` with the coefficients `P_d / |W|` (`av_expand`): sum `P(wz) = P(z)` over `W`. (3) `rat_good`: change these coefficients to rational numbers one at a time. At each step the form
`P + (q - c) av(d)` runs over a pencil through a good form, so all but finitely many `q` keep it good; take a rational `q`. (4) `ent_alg`: a simple reflection has the entries `-2 B(α_i, α_l) = 2 cos(π/m_il)`, `0` and `±1`, which are
algebraic. By induction on the length each entry of a matrix of `W` is algebraic.

FIDELITY. This is a support file; it states no printed result.
-/

noncomputable section

open F1 F16

open MvPolynomial (eval pderiv C X)

open Module

namespace CONN

section Good

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a pencil Q + t P with a good form Q has finitely many members that are not good -/
theorem far_all {D : ℕ} (hD : D ≠ 0) {Q P : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (h1 : P.IsHomogeneous D) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) :
    {t : ℂ | ¬ MILROT.IsGood cs D (Q + C t * P)}.Finite := by
  have h := Z2CRIT.near_all hD h1 h2 hQ
  refine ((h.preimage (f := fun t => t⁻¹) inv_injective.injOn).insert 0).subset fun t ht => ?_
  by_contra hc
  rw [Set.mem_insert_iff, not_or] at hc
  have h3 : MILROT.IsGood cs D (P + C t⁻¹ * Q) := not_not.1 hc.2
  refine ht ?_
  have := Z2CRIT.good_mul h3 hc.1
  have e : C t * (P + C t⁻¹ * Q) = Q + C t * P := by
    rw [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc.1, MvPolynomial.C_1, one_mul, add_comm]
  rwa [e] at this

/-- the entries of the matrix of w in the basis of the simple roots -/
def ent (cs : CoxeterSystem M W) (w : W) (l j : B) : ℝ := F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot l) j

theorem gC_ent (w : W) (z : B → ℂ) (j : B) : LINEZ.gC cs w z j = ∑ l, ((ent cs w l j : ℝ) : ℂ) * z l := by
  rw [OddJoin.gC_app]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- the sum of the monomial of d over the group -/
def av (cs : CoxeterSystem M W) (d : B →₀ ℕ) : MvPolynomial B ℂ :=
  letI := Fintype.ofFinite W; ∑ w : W, ∏ j, (∑ l, C ((ent cs w l j : ℝ) : ℂ) * X l) ^ d j

theorem av_eval (d : B →₀ ℕ) (z : B → ℂ) : eval z (av cs d) = (letI := Fintype.ofFinite W; ∑ w : W, ∏ j, (LINEZ.gC cs w z j) ^ d j) := by
  unfold av
  simp only [map_sum, map_prod, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, gC_ent]

theorem av_hom {D : ℕ} {d : B →₀ ℕ} (hd : d.degree = D) : (av cs d).IsHomogeneous D := by
  unfold av
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ => ?_
  have h1 : ∀ j ∈ (Finset.univ : Finset B), ((∑ l, C ((ent cs w l j : ℝ) : ℂ) * X l : MvPolynomial B ℂ) ^ d j).IsHomogeneous (d j) := fun j _ => by
    have h2 : (∑ l, C ((ent cs w l j : ℝ) : ℂ) * X l : MvPolynomial B ℂ).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => by simpa using (MvPolynomial.isHomogeneous_C B _).mul (MvPolynomial.isHomogeneous_X ℂ l)
    simpa using h2.pow (d j)
  have h3 := MvPolynomial.IsHomogeneous.prod Finset.univ _ _ h1
  have h4 : ∑ j, d j = D := by rw [← hd, Finsupp.degree_eq_sum]
  rwa [h4] at h3

theorem av_inv (d : B →₀ ℕ) (w : W) (z : B → ℂ) : eval (LINEZ.gC cs w z) (av cs d) = eval z (av cs d) := by
  let _ := Fintype.ofFinite W
  rw [av_eval, av_eval]
  have h : ∀ u : W, LINEZ.gC cs u (LINEZ.gC cs w z) = LINEZ.gC cs (u * w) z := fun u => by rw [LINEZ.gC_mul]
  simp only [h]
  exact Equiv.sum_comp (Equiv.mulRight w) fun u => ∏ j, (LINEZ.gC cs u z j) ^ d j

/-- an invariant polynomial is a combination of the averages of its monomials -/
theorem av_expand {P : MvPolynomial B ℂ} (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) : ∑ d ∈ P.support, C (P.coeff d * (Nat.card W : ℂ)⁻¹) * av cs d = P := by
  let _ := Fintype.ofFinite W
  refine MvPolynomial.funext fun z => ?_
  have hW : (Nat.card W : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h3 : ∑ w : W, eval (LINEZ.gC cs w z) P = (Nat.card W : ℂ) * eval z P := by
    rw [Finset.sum_congr rfl fun w _ => h2 w z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, av_eval]
  have h4 : ∀ w : W, eval (LINEZ.gC cs w z) P = ∑ d ∈ P.support, P.coeff d * ∏ j, (LINEZ.gC cs w z j) ^ d j := fun w => MvPolynomial.eval_eq' _ _
  rw [Finset.sum_congr rfl fun w _ => h4 w, Finset.sum_comm] at h3
  have h5 : eval z P = (Nat.card W : ℂ)⁻¹ * ∑ d ∈ P.support, ∑ w : W, P.coeff d * ∏ j, (LINEZ.gC cs w z j) ^ d j := by rw [h3, inv_mul_cancel_left₀ hW]
  rw [h5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]; ring

theorem rat_good {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
    ∃ (S : Finset (B →₀ ℕ)) (r : (B →₀ ℕ) → ℚ), MILROT.IsGood cs D (∑ d ∈ S, C ((r d : ℚ) : ℂ) * av cs d) := by
  classical
  have hdeg : ∀ d ∈ P.support, d.degree = D := fun d hd => by
    by_contra h
    exact MvPolynomial.mem_support_iff.1 hd (hP.hom.coeff_eq_zero h)
  have key : ∀ T : Finset (B →₀ ℕ), T ⊆ P.support → ∃ c : (B →₀ ℕ) → ℂ, (∀ d ∈ T, ∃ q : ℚ, c d = q) ∧ MILROT.IsGood cs D (∑ d ∈ P.support, C (c d) * av cs d) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨fun d => P.coeff d * (Nat.card W : ℂ)⁻¹, fun d hd => absurd hd (Finset.notMem_empty d), by rw [av_expand hP.inv]; exact hP⟩
    | insert a T ha ih =>
      intro hT
      obtain ⟨c, h1, h2⟩ := ih fun d hd => hT (Finset.mem_insert_of_mem hd)
      have haS := hT (Finset.mem_insert_self a T)
      have hbad := far_all hD h2 (av_hom (cs := cs) (hdeg a haS)) (av_inv a)
      have hinf : (Set.range fun q : ℚ => (q : ℂ) - c a).Infinite := Set.infinite_range_of_injective fun q q' h => by
        have : (q : ℂ) = q' := by simpa using h
        exact_mod_cast this
      obtain ⟨t, ⟨q, rfl⟩, ht⟩ := (hinf.sdiff hbad).nonempty
      have ht' : MILROT.IsGood cs D (∑ d ∈ P.support, C (c d) * av cs d + C ((q : ℂ) - c a) * av cs a) := not_not.1 ht
      refine ⟨Function.update c a q, fun d hd => ?_, ?_⟩
      · by_cases h : d = a
        · exact ⟨q, by rw [h, Function.update_self]⟩
        · rw [Function.update_of_ne h]; exact h1 d ((Finset.mem_insert.1 hd).resolve_left h)
      · have e : ∑ d ∈ P.support, C (Function.update c a (q : ℂ) d) * av cs d = ∑ d ∈ P.support, C (c d) * av cs d + C ((q : ℂ) - c a) * av cs a := by
          rw [← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase _ _ haS, Function.update_self]
          have : ∑ d ∈ P.support.erase a, C (Function.update c a (q : ℂ) d) * av cs d = ∑ d ∈ P.support.erase a, C (c d) * av cs d :=
            Finset.sum_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
          rw [this, MvPolynomial.C_sub]; ring
        rwa [e]
  obtain ⟨c, h1, h2⟩ := key P.support subset_rfl
  choose! r hr using h1
  refine ⟨P.support, r, ?_⟩
  rwa [Finset.sum_congr rfl fun d hd => by rw [← hr d hd]]

/-- the entries of the matrices of W are algebraic numbers -/
theorem ent_alg (w : W) (l j : B) : IsAlgebraic ℚ (ent cs w l j) := by
  have key : ∀ w : W, ∀ v : B →₀ ℝ, (∀ j, IsAlgebraic ℚ (v j)) → ∀ j, IsAlgebraic ℚ (F16.CoxeterSystem.geometricRepresentation cs w v j) := by
    intro w
    induction w using cs.simple_induction_left with
    | one => intro v hv j; rw [map_one]; exact hv j
    | mul_simple_left w i ih =>
      intro v hv j
      rw [map_mul, Module.End.mul_apply]
      have h1 := ih v hv
      set u := F16.CoxeterSystem.geometricRepresentation cs w v
      rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, CLHALF.form_coord]
      have h2 : ∀ k : B, IsAlgebraic ℚ ((simpleRoot i : B →₀ ℝ) k) := fun k => by
        unfold simpleRoot
        rw [Finsupp.single_apply]; split_ifs
        exacts [isAlgebraic_one, isAlgebraic_zero]
      have h3 : IsAlgebraic ℚ (∑ l, u l * -Real.cos (Real.pi / M i l)) := Finset.sum_induction _ (IsAlgebraic ℚ) (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun l _ => (h1 l).mul (alg_cos _).neg
      exact (h1 j).sub (((show IsAlgebraic ℚ (2 : ℝ) from by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2).mul h3).mul (h2 j))
  refine key w _ (fun k => ?_) j
  unfold simpleRoot
  rw [Finsupp.single_apply]; split_ifs
  exacts [isAlgebraic_one, isAlgebraic_zero]

end Good

end CONN

end
