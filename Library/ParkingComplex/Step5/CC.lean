/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step5.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.Defs

@[expose] public section

/-!
# The homology is zero in a degree without faces

HAND PROOF. If a complex has no faces of dimension `n`, then its homology in the degree `n` has at most one element. The chains of this degree are
functions on the empty set, so all are equal, and so are all classes. This is the only statement of the file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F5.CC

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

theorem homology_subsingleton_of_isEmpty (Δ : Finset (Finset V)) (n : ℤ) [IsEmpty (faces Δ n)] :
    Subsingleton (homology Δ n) := by
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  funext x
  exact isEmptyElim x

end F5.CC
