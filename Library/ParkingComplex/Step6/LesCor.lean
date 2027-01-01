/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step6.Defs
public import Library.ParkingComplex.Step5.Cor

@[expose] public section

/-!
# When the homology of a complex vanishes, by the connecting maps

HAND PROOF. Let `A ⊆ B` be complexes. The theorem says that `H_n(B) = 0` exactly when the connecting map `H_(n+1)(B, A) → H_n(A)` is surjective and
the connecting map `H_n(B, A) → H_(n-1)(A)` is injective. The exactness of the long sequence of the pair at `H_n(A)`, `H_n(B)` and `H_n(B, A)` is
taken as a hypothesis here, and the statement is then the algebraic lemma `subsingleton_iff_of_exact` for five terms of an exact sequence.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F6.LesCor

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

theorem vanish_iff_conn' (hE1 : ExactBaseProp V) (hE2 : ExactTotalProp V) (hE3 : ExactRelProp V)
    (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    Subsingleton (homology B n) ↔
      (Function.Surjective (connHom B A (n + 1) n) ∧ Function.Injective (connHom B A n (n - 1))) := by
  exact F5.Cor.subsingleton_iff_of_exact (connHom B A (n + 1) n) (inclHom A B n) (relProjHom B A n)
    (connHom B A n (n - 1)) (hE1 A B hA hB hAB n) (hE2 A B hA hB hAB n).symm (hE3 A B hA hB hAB n)

end F6.LesCor
