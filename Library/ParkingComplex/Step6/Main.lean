/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step6.Defs
public import Library.ParkingComplex.Step6.RelChain
public import Library.ParkingComplex.Step1.Chain
public import Library.ParkingComplex.Step4.RelChain
public import Mathlib.LinearAlgebra.Isomorphisms
public import Library.ParkingComplex.Step6.LesMaps
public import Library.ParkingComplex.Step6.LesExact
public import Library.ParkingComplex.Step6.LesCor

@[expose] public section

/-!
# The long exact homology sequence of a pair of complexes

HAND PROOF. For complexes `A ⊆ B` the sequence `H_(n+1)(B, A) → H_n(A) → H_n(B) → H_n(B, A) → H_(n-1)(A)` of reduced integral homology is exact at
`H_n(A)`, `H_n(B)` and `H_n(B, A)`. The proofs join the other files of this folder: `∂∂ = 0` and the rules for chains (`RelChain`), the values of the
maps on classes (`LesMaps`) and the six inclusions (`LesExact`). The last theorem, `vanish_iff_conn`, follows by algebra: `H_n(B) = 0` exactly when
the connecting map into `H_n(A)` is surjective and the connecting map out of `H_n(B, A)` is injective.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F6

open F1

attribute [local instance high] Finset.decidableDforallFinset

section LES

variable {V : Type} [LinearOrder V]

theorem exact_at_base (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (connHom B A (n + 1) n) = LinearMap.ker (inclHom A B n) := by
  exact LesExact.exactBase_of RelChain.bdBd RelChain.sesFacts
    (LesMaps.lesMapFacts_of RelChain.bdBd RelChain.sesFacts) A B hA hB hAB n

theorem exact_at_total (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) : LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n) := by
  exact LesExact.exactTotal_of RelChain.bdBd RelChain.sesFacts
    (LesMaps.lesMapFacts_of RelChain.bdBd RelChain.sesFacts) A B hA hB hAB n

theorem exact_at_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1)) := by
  exact LesExact.exactRel_of RelChain.bdBd RelChain.sesFacts
    (LesMaps.lesMapFacts_of RelChain.bdBd RelChain.sesFacts) A B hA hB hAB n

theorem vanish_iff_conn (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) :
    Subsingleton (homology B n) ↔
      (Function.Surjective (connHom B A (n + 1) n) ∧ Function.Injective (connHom B A n (n - 1))) := by
  exact LesCor.vanish_iff_conn' (exact_at_base (V := V)) (exact_at_total (V := V))
    (exact_at_rel (V := V)) A B hA hB hAB n

end LES

end F6
