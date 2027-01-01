/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step32.Basic
public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step26.Main

@[expose] public section

/-!
# The two inputs for the walks of roots, proved

HAND PROOF. The statements on the walks of almost positive roots have two hypotheses: a root whose
support has no edge is simple up to the sign (`hsc20`), and the alternating word of `h` colour
classes is reduced (`hred20`). Both are theorems of earlier files. This file changes them to the
definitions that the statements on the walks use, and shows that the walks and the alternating words
are the same in the copies of the definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F32

namespace Glue

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def toF20 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def toF26 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩

section Transport

set_option linter.unusedSimpArgs false

variable [Fintype B] {cs : CoxeterSystem M W}

theorem qWalk_eq (χ : F32.Bicolouring cs) : F32.qWalk χ = F20.qWalk (toF20 χ) := by
  funext t k
  induction k with
  | zero => rfl
  | succ k ih => simp only [F32.qWalk, F20.qWalk, ih]; rfl

theorem awList20_26 (χ : F20.Bicolouring cs) :
    F20.awList χ = F26.awList (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) := by
  funext e k
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [F20.awList, F26.awList, ih]; rfl

end Transport

theorem hsc20 [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ F20.roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (F20.coxeterGraph M).Adj i j) →
      ∃ k, β = F20.simpleRoot k ∨ β = -F20.simpleRoot k :=
  F26.hsc cs

theorem hred20 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F20.IsIrreducible M)
    (χ : F20.Bicolouring cs) : ∀ e, cs.IsReduced (F20.awList χ e χ.order) := by
  rw [awList20_26]
  exact F26.hred cs hirr ⟨χ.colour, χ.comm⟩

end Glue

end F32
