/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step13.Iotap
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Library.ParkingComplex.Step13.CC

@[expose] public section

/-!
# The longest element of a parabolic subgroup and the simple roots

HAND PROOF. `w₀(K) α_i = -α_(i')` for `i ∈ K`, where `i' ∈ K` is given by `w₀(K) s_i w₀(K) =
s_(i')`. Both `-w₀(K) α_i` and `α_(i')` are positive roots, and both have the reflection `s_(i')`; a
reflection belongs to exactly one positive root. The proof is in the file `Iotap` of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F13

attribute [local instance high] Finset.decidableDforallFinset

section IOTAP

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot_parabolic (cs : CoxeterSystem M W) (K : Set B)
    (hK : Finite (parabolic cs K)) {i : B} (hi : i ∈ K) :
    opp cs K i ∈ K ∧
      CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) =
        -simpleRoot (opp cs K i) := by
  exact Iotap.longest_simpleRoot_parabolic cs K hK hi

end IOTAP

end F13
