/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Basic
public import Library.MilnorTools.TEEqNegSimpleRoot

@[expose] public section

/-!
# Relabelling of a two-coloured Coxeter system, and the entries of type `D_n`

HAND PROOF.
1. `order_re`. A relabelling `e : B ≃ B'` carries the product of the reflections of each colour to the product of the reflections of the same colour (`prod_reindexCol`). So it carries the product of the two colour elements to the product of the two colour elements, and the order does not change.
2. `hasEntries_D`. Take the Coxeter matrix on `{0, ..., n-1}` with the entry `3` at the bonds of `D_n` and `2` at the other pairs of different indices. The bonds are the pairs of consecutive indices of the chain `0, ..., n-2` and the pair `(n-3, n-1)`. This matrix has the entries of type `D_n`. The proof is by cases on the definition of the entry and by arithmetic of the indices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace SIGN1JOIN

open F1 F16 F74 UCore RELABELAux

open HXT41 (levIdx)

open F79 (winLift elapsed MSign)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Relabel

variable {B B' W : Type} [Fintype B] [Fintype B'] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B')

/-- The Coxeter number does not change. -/
theorem order_re : (reindexCol χ e).order = χ.order := by
  unfold Bicolouring.order
  rw [prod_reindexCol, prod_reindexCol]

end Relabel

theorem hasEntries_D {n : ℕ} (M : CoxeterMatrix (Fin n))
    (h3 : ∀ i j : Fin n, ((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ i.val + 1 < n ∧ j.val + 1 < n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) → M.M i j = 3)
    (h2 : ∀ i j : Fin n, i ≠ j → ¬ (((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ i.val + 1 < n ∧ j.val + 1 < n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)) → M.M i j = 2) : HasEntries (.D n) M := by
  intro (i : Fin n) (j : Fin n)
  show M.M i j = dEntry n i j
  have hi := i.isLt
  have hj := j.isLt
  unfold dEntry
  split_ifs with h h'
  · rw [h]; exact M.diagonal j
  · exact h3 i j (by omega)
  · exact h2 i j h (by omega)

end SIGN1JOIN
