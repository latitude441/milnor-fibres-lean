/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step59.BaseApi
public import Library.ParkingComplex.Step59.Orb

@[expose] public section

/-!
# The order of the Coxeter element, and the Coxeter system of a set of nodes

HAND PROOF. (1) `prod_coeff`: the product `c_b` of the reflections of one colour changes only the coordinates `j` of this colour, by `-2 B(α_j, v)`;
and `c_b α_k = -α_k` for `k` of the colour `b`. (2) `three_le_order`: if the Coxeter graph has an edge `p – q`, then the order `h` of the Coxeter
element is at least `3`. If `h < 3`, then `c² = 1`, so the two colour products commute. Apply both orders to `α_p`, with `p` white and `q` black, and
compare the coordinate at `q`: the two values have opposite signs, so `B(α_q, α_p) = 0`; but for an edge this number is at most `-1/2`. (3) For a set
`K` of nodes, the parabolic subgroup `W_K` is a Coxeter group with the restricted matrix, by an earlier file, and the colouring of the nodes gives a
colouring of `K`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F59.OppAux

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Toolbox

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mapDomain_neg' {α β : Type} (f : α → β) (v : α →₀ ℝ) :
    Finsupp.mapDomain f (-v) = -Finsupp.mapDomain f v := by
  rw [← neg_one_smul ℝ v, Finsupp.mapDomain_smul, neg_one_smul]

theorem mapDomain_simpleRoot {α β : Type} (θ : α → β) (i : α) :
    Finsupp.mapDomain θ (F16.simpleRoot i : α →₀ ℝ) = F16.simpleRoot (θ i) := by
  unfold F16.simpleRoot
  rw [Finsupp.mapDomain_single]

/-- coordinates of `σ(c_b) v`. -/
theorem prod_coeff [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) (j : B) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) j =
      v j - (if χ.colour j = b then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v else 0) := by
  rw [F49.BaseApi.prod_apply16 cs χ b v, Finsupp.sub_apply, Finset.sum_apply']
  congr 1
  by_cases hj : χ.colour j = b
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp [hj, simpleRoot]
    · intro i _ hij
      simp [simpleRoot, Finsupp.single_apply, hij]
    · intro hnot
      exact absurd (by simp [hj]) hnot
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := by
      rintro rfl
      exact hj (Finset.mem_filter.mp hi).2
    simp [simpleRoot, Finsupp.single_apply, hij]

/-- `σ(c_e) α_k = -α_k` for `k` of colour `e`. -/
theorem prod_simpleRoot_same [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {e : Bool} {k : B} (hk : χ.colour k = e) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot k) = -simpleRoot k := by
  rw [F49.BaseApi.prod_apply16 cs χ e (simpleRoot k)]
  rw [Finset.sum_eq_single k]
  · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro i hi hik
    have h0 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) = 0 :=
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hik
        (by rw [hk]; exact (Finset.mem_filter.mp hi).2)
    rw [h0]; simp
  · intro hnot
    exact absurd (by simp [hk]) hnot

end Toolbox

section Irr

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem simpleRoot_inj {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := by
  unfold simpleRoot at h
  exact (Finsupp.single_left_inj one_ne_zero).mp h

theorem three_le_order_wb [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {p q : B} (hp : χ.colour p = false) (hq : χ.colour q = true)
    (hadj : (coxeterGraph M).Adj p q) : 3 ≤ χ.order := by
  by_contra hlt
  have hlt' : χ.order < 3 := by omega
  have hpq : p ≠ q ∧ M p q ≠ 2 := (F13.Glue.coxeterGraph_adj_iff M p q).mp hadj
  have hpos : 0 < χ.order := orderOf_pos _
  have h2 : χ.order ∣ 2 := by
    have : χ.order = 1 ∨ χ.order = 2 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  have hCC : (χ.prod true * χ.prod false) * (χ.prod true * χ.prod false) = 1 := by
    rw [← pow_two]
    exact orderOf_dvd_iff_pow_eq_one.mp h2
  have hbb := F49.BaseApi.prod_mul_self16 cs χ true
  have hww := F49.BaseApi.prod_mul_self16 cs χ false
  have hcomm : χ.prod true * χ.prod false = χ.prod false * χ.prod true := by
    have h1 : (χ.prod true * χ.prod false)⁻¹ = χ.prod true * χ.prod false :=
      inv_eq_of_mul_eq_one_right hCC
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hww, inv_eq_of_mul_eq_one_right hbb] at h1
    exact h1.symm
  have hq0 : (simpleRoot p : B →₀ ℝ) q = 0 := by simp [simpleRoot, Finsupp.single_apply, hpq.1]
  have hBle : F16.CoxeterMatrix.geometricForm M (simpleRoot p) (simpleRoot q) ≤ -(1 / 2) :=
    F13.Glue.geometricForm_simpleRoot_le_neg_half hpq.1 hpq.2
  have hBc : F16.CoxeterMatrix.geometricForm M (simpleRoot q) (simpleRoot p) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot p) (simpleRoot q) := F16.Glue.geometricForm_comm _ _
  have hL : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (simpleRoot p)) q =
      2 * F16.CoxeterMatrix.geometricForm M (simpleRoot q) (simpleRoot p) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, prod_simpleRoot_same χ hp, map_neg, Finsupp.neg_apply,
      prod_coeff χ true (simpleRoot p) q, if_pos hq, hq0]
    ring
  have hR : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (simpleRoot p)) q =
      -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot q) (simpleRoot p)) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, prod_coeff χ false _ q, if_neg (by simp [hq]),
      prod_coeff χ true (simpleRoot p) q, if_pos hq, hq0]
    ring
  rw [hcomm] at hL
  linarith

theorem three_le_order [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {p q : B} (hadj : (coxeterGraph M).Adj p q) : 3 ≤ χ.order := by
  have hne := F16.Glue.colour_ne_of_adj χ hadj
  cases hp : χ.colour p <;> cases hq : χ.colour q
  · exact absurd (hp.trans hq.symm) hne
  · exact three_le_order_wb χ hp hq hadj
  · exact three_le_order_wb χ hq hp hadj.symm
  · exact absurd (hp.trans hq.symm) hne

end Irr

section Comp

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def compCs [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    CoxeterSystem (F13.restrictMatrix M K) (F13.parabolic cs K) :=
  Classical.choose (F13.parabolicCoxeter_fact cs K)

theorem compCs_simple [Finite W] (cs : CoxeterSystem M W) (K : Set B) (i : K) :
    ((compCs cs K).simple i : W) = cs.simple i :=
  (Classical.choose_spec (F13.parabolicCoxeter_fact cs K)).1 i

noncomputable def compChi [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) :
    Bicolouring (compCs cs K) where
  colour k := χ.colour k.1
  comm i k h := by
    show (compCs cs K).simple i * (compCs cs K).simple k = (compCs cs K).simple k * (compCs cs K).simple i
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, compCs_simple cs K i, compCs_simple cs K k]
    exact χ.comm i.1 k.1 h

end Comp

end F59.OppAux
