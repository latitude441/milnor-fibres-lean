/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step26.Defs
public import Library.ParkingComplex.Step26.HFZ
public import Library.ParkingComplex.Step26.Crit
public import Library.ParkingComplex.Step26.Word
public import Library.ParkingComplex.Step26.PlanePos
public import Library.ParkingComplex.Step26.Seq

@[expose] public section

/-!
# The alternating word of `h` colour classes is reduced

HAND PROOF. `hred`: let `W` be finite and irreducible with a bicolouring, and let `h` be the order
of `c_b c_w`. The word that has all letters of one colour, then all letters of the other colour, and
so on, with `h` classes, is reduced, for both choices of the first colour.

The proof: a word is reduced exactly when all its inversion roots are positive (`reduced_iff`). A
letter of a class fixes the simple roots of the other letters of this class, so the inversion roots
of the word are the vectors `(c_e c_(-e) c_e ⋯) α_i` with `k < h` factors and `i` of the colour of
the next class. They are positive by a computation in the Coxeter plane (`awList_inv_pos`).

The file also states, from earlier files, that a root whose support has no edge is simple up to the
sign (`hsc`) and the properties of the compatibility degree (`hfz_fzDC`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

attribute [local instance high] Finset.decidableDforallFinset

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem hsc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  exact F19.supp_c cs

theorem hfz_fzDC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ i, ∀ β ∈ aPos cs, fzDC χ (-simpleRoot i) β = max (β i) 0) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, fzDC χ a b = fzDC χ b a) ∧
      (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, fzDC χ (tauC χ e a) (tauC χ e b) = fzDC χ a b) := by
  exact HFZ.hfz_fzDC cs χ

theorem reduced_iff (cs : CoxeterSystem M W) (l : List B) :
    cs.IsReduced l ↔ ∀ j (hj : j < l.length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
        positiveRoots cs := by
  exact Crit.reduced_iff cs l

theorem awList_inv_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ e, ∀ j (hj : j < (awList χ e χ.order).length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ((awList χ e χ.order).take j))
        (simpleRoot (awList χ e χ.order)[j]) ∈ positiveRoots cs := by
  exact Word.awList_inv_pos cs χ (PlanePos.planePos cs hirr χ Seq.seqPos (Seq.pairPos cs))

theorem hred [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ e, cs.IsReduced (awList χ e χ.order) := by
  intro e
  exact (reduced_iff cs _).2 (awList_inv_pos cs hirr χ e)

end CORE

end F26
