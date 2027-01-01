/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.KappaOneNobranch
public import Library.MilnorTools.TradeReflEqFpp
public import Library.MilnorTools.CosNonnegOfNeOne

@[expose] public section

/-!
# The diagrams of the types `A`, `B`, `F₄`, `H₃`, `H₄`, `I₂` have no branch node

HAND PROOF. A branch node has at least three neighbours. (1) A new numbering of the nodes carries neighbours to neighbours, so it keeps the branch nodes. (2) `not_branch_of_path`: if each neighbour of the node `b` of a diagram on `0, …, r-1` is `b - 1` or `b + 1`, then `b` has at most two neighbours, so it is not a branch node.
(3) `listed_nobranch` applies (2) to each type of the list. In `A_n` and `B_n` the definition of the matrix shows that two nodes with an entry that is not `2` are consecutive (`adjA`, `adjB`). In rank 2 there are only two nodes. For `F₄`, `H₃`, `H₄` the condition is a finite check of all the pairs of nodes. The types `D` and `E` are not in the list.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P4L7

open UCore F16

/-- The types listed in Theorem 6.1: `A_n`, `B_n`, `F_4`, `H_3`, `H_4`, `I_2(m)` (`G_2 = I_2(6)`). -/
def Listed : TypeName → Prop
  | .A _ => True
  | .B _ => True
  | .I2 _ => True
  | .F4 => True
  | .H3 => True
  | .H4 => True
  | .D _ => False
  | .E6 => False
  | .E7 => False
  | .E8 => False

end P4L7

namespace HXP4L7Aux

open UCore F16

/-- Relabelling carries the neighbour set. -/
theorem nbr_reindex {B B' : Type} (M : CoxeterMatrix B) (e : B ≃ B') (b : B) :
    (F26.coxeterGraph (CoxeterMatrix.reindex e M)).neighborSet (e b) =
      e '' (F26.coxeterGraph M).neighborSet b := by
  ext j
  simp only [SimpleGraph.mem_neighborSet, F26.coxeterGraph, SimpleGraph.fromRel_adj, Set.mem_image,
    CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm j, ⟨fun h => h1 (by rw [h, Equiv.apply_symm_apply]), h2⟩, Equiv.apply_symm_apply e j⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨fun h => h1 (e.injective h), h2⟩

theorem isBranch_reindex_iff {B B' : Type} (M : CoxeterMatrix B) (e : B ≃ B') (b : B) :
    D1.IsBranch (CoxeterMatrix.reindex e M) (e b) ↔ D1.IsBranch M b := by
  unfold D1.IsBranch
  rw [nbr_reindex, Set.ncard_image_of_injective _ e.injective]

/-- A node all of whose neighbours are consecutive to it is not a branch node. -/
theorem not_branch_of_path {r : ℕ} (N : CoxeterMatrix (Fin r)) (b : Fin r)
    (h : ∀ j : Fin r, b ≠ j → (N b j ≠ 2 ∨ N j b ≠ 2) → ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)) :
    ¬ D1.IsBranch N b := by
  unfold D1.IsBranch
  intro h3
  let S1 : Set (Fin r) := {j | (j : ℕ) + 1 = b}
  let S2 : Set (Fin r) := {j | (b : ℕ) + 1 = j}
  have hsub : (F26.coxeterGraph N).neighborSet b ⊆ S1 ∪ S2 := by
    intro j hj
    simp only [SimpleGraph.mem_neighborSet, F26.coxeterGraph, SimpleGraph.fromRel_adj] at hj
    rcases h j hj.1 hj.2 with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  have hS1 : ∀ x ∈ S1, ∀ y ∈ S1, x = y := fun x hx y hy => by
    simp only [S1, Set.mem_setOf_eq] at hx hy
    exact Fin.ext (by omega)
  have hS2 : ∀ x ∈ S2, ∀ y ∈ S2, x = y := fun x hx y hy => by
    simp only [S2, Set.mem_setOf_eq] at hx hy
    exact Fin.ext (by omega)
  have h1 : S1.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr hS1
  have h2 : S2.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr hS2
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le S1 S2)
  omega

theorem adjA (n : ℕ) (i j : Fin n) (hij : i ≠ j) (h : CoxeterMatrix.A n i j ≠ 2) :
    (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := by
  simp only [CoxeterMatrix.A, Matrix.of_apply] at h
  split_ifs at h with h1 h2
  · exact absurd h1 hij
  · exact h2
  · exact absurd rfl h

theorem adjB (n : ℕ) (i j : Fin n) (hij : i ≠ j) (h : CoxeterMatrix.B n i j ≠ 2) :
    (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [CoxeterMatrix.B, Matrix.of_apply] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h1 hij
  · omega
  · exact h3
  · exact absurd rfl h

/-- No listed type has a branch node. -/
theorem listed_nobranch (T : TypeName) (hL : P4L7.Listed T) (N : CoxeterMatrix (Fin T.rank))
    (hE : HasEntries T N) : ∀ b, ¬ D1.IsBranch N b := by
  cases T with
  | A n =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.A n b j := hE b j
    have e2 : N j b = CoxeterMatrix.A n j b := hE j b
    rw [e1, e2] at hj
    rcases hj with hj | hj
    · exact adjA n b j hbj hj
    · exact (adjA n j b (Ne.symm hbj) hj).symm
  | B n =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.B n b j := hE b j
    have e2 : N j b = CoxeterMatrix.B n j b := hE j b
    rw [e1, e2] at hj
    rcases hj with hj | hj
    · exact adjB n b j hbj hj
    · exact (adjB n j b (Ne.symm hbj) hj).symm
  | I2 k =>
    intro b
    apply not_branch_of_path
    intro j hbj _
    have hb := b.isLt
    have hj := j.isLt
    have hne : (b : ℕ) ≠ j := fun h => hbj (Fin.ext h)
    change (b : ℕ) < 2 at hb
    change (j : ℕ) < 2 at hj
    omega
  | F4 =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.F₄ b j := hE b j
    have e2 : N j b = CoxeterMatrix.F₄ j b := hE j b
    rw [e1, e2] at hj
    clear e1 e2 hE
    revert b j
    first
      | decide
      | (change ∀ (b j : Fin 4), b ≠ j → (CoxeterMatrix.F₄.M b j ≠ 2 ∨ CoxeterMatrix.F₄.M j b ≠ 2) →
            ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)
         decide)
      | (intro b j hbj hj
         fin_cases b <;> fin_cases j <;> revert hbj hj <;> first | decide | decide +kernel)
  | H3 =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.H₃ b j := hE b j
    have e2 : N j b = CoxeterMatrix.H₃ j b := hE j b
    rw [e1, e2] at hj
    clear e1 e2 hE
    revert b j
    first
      | decide
      | (change ∀ (b j : Fin 3), b ≠ j → (CoxeterMatrix.H₃.M b j ≠ 2 ∨ CoxeterMatrix.H₃.M j b ≠ 2) →
            ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)
         decide)
      | (intro b j hbj hj
         fin_cases b <;> fin_cases j <;> revert hbj hj <;> first | decide | decide +kernel)
  | H4 =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.H₄ b j := hE b j
    have e2 : N j b = CoxeterMatrix.H₄ j b := hE j b
    rw [e1, e2] at hj
    clear e1 e2 hE
    revert b j
    first
      | decide
      | (change ∀ (b j : Fin 4), b ≠ j → (CoxeterMatrix.H₄.M b j ≠ 2 ∨ CoxeterMatrix.H₄.M j b ≠ 2) →
            ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)
         decide)
      | (intro b j hbj hj
         fin_cases b <;> fin_cases j <;> revert hbj hj <;> first | decide | decide +kernel)
  | D n => exact hL.elim
  | E6 => exact hL.elim
  | E7 => exact hL.elim
  | E8 => exact hL.elim

end HXP4L7Aux
