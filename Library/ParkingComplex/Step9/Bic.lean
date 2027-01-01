/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Defs

@[expose] public section

/-!
# Products of simple reflections of one colour

HAND PROOF. Simple roots of one colour are orthogonal and their reflections commute. (1) The product of the reflections of one colour is an
involution. (2) It acts by `v ↦ v - ∑ 2 B(α_i, v) α_i`, with the sum over the nodes of this colour. For a finite set of such nodes this is proved by
induction on the set: the next reflection `s_a` changes only the term of `α_a`, because `α_a` is orthogonal to the others.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.Bic

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Internal: for a finite set `S` of nodes of one colour `b` (any commutation proof), the product of the
`s_i`, `i ∈ S`, acts by `v ↦ v - Σ_{i ∈ S} 2 B(α_i, v) α_i` (the `α_i`, `i ∈ S`, are pairwise orthogonal). -/
theorem noncommProd_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (S : Finset B) (hS : ∀ i ∈ S, χ.colour i = b)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Glue.geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have hS' : ∀ i ∈ S, χ.colour i = b := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h0 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have hcol : χ.colour a = χ.colour i :=
        (hS a (Finset.mem_insert_self a S)).trans (hS i (Finset.mem_insert_of_mem hi)).symm
      rw [map_smul, Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hai hcol, smul_zero]
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) =
          CoxeterMatrix.geometricForm M (simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, Glue.geometricRepresentation_mul_apply,
      ih hS', Glue.geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

/-- A class product is an involution: `χ.prod b * χ.prod b = 1` (a product of pairwise commuting involutions). -/
theorem prod_mul_self' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  exact F7.CC.prod_mul_self (Glue.toF7 χ) b

/-- `σ(χ.prod b) v = v - Σ_{colour i = b} 2 B(α_i, v) α_i` (the simple roots of one colour are pairwise
orthogonal, `Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq`). -/
theorem prod_apply' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  unfold Bicolouring.prod
  exact noncommProd_apply cs χ b v _ (fun i hi => (Finset.mem_filter.mp hi).2) _

end F9.Bic
