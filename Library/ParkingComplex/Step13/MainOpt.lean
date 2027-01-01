/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step13.Glue

@[expose] public section

/-!
# A parabolic subgroup is a Coxeter system

HAND PROOF. For each set `K` of simple reflections of a Coxeter system, the subgroup `W_K` is a
Coxeter system with the restricted matrix, its simple reflections are the `s_i` with `i ∈ K`, and
its length function is the restriction of the length function of `W`. The proof is in the file
`Para` of this folder: the abstract Coxeter group of the restricted matrix maps onto `W_K`, and it
maps injectively because its geometric representation is faithful and is a part of the geometric
representation of `W`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F13

attribute [local instance high] Finset.decidableDforallFinset

section OPT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem parabolicCoxeter_fact (cs : CoxeterSystem M W) (K : Set B) : ParabolicCoxeter cs K := by
  exact Para.parabolicCoxeter_fact cs K

end OPT

end F13
