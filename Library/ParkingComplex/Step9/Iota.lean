/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Defs

@[expose] public section

/-!
# The longest element and the opposition of the nodes

HAND PROOF. Let `w_0` be the longest element of a finite group. (1) `w_0 α_i = -α_(i')`, where `i ↦ i'` is the opposition of the nodes. By an earlier
result `w_0 α_i` is `-α_j` for some `j`; that is, the image is the same as that of `α_j` under `s_j`. Elements that send simple roots to the same root
conjugate the simple reflections to the same reflection, so `w_0 s_i w_0 = s_j`, and `j = i'` by the definition of the opposition. (2) The opposition
is an involution and keeps the Coxeter matrix; both are parts of an earlier result.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.Iota

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot' [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) := by
  obtain ⟨j, hj⟩ := (Glue.longest_roots_univ cs).2 i
  have h1 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot j) := by
    rw [hj, Glue.geometricRepresentation_simple_simpleRoot]
  have h2 := Glue.conj_eq_of_root_eq cs h1
  rw [Glue.longest_inv, (Glue.opp_univ_spec cs).2.1 i, CoxeterSystem.inv_simple,
    CoxeterSystem.simple_mul_simple_self, one_mul] at h2
  rw [hj, Glue.simple_injective cs h2]

theorem opp_univ_involutive' [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j := by
  exact ⟨(Glue.opp_univ_spec cs).1, (Glue.opp_univ_spec cs).2.2⟩

end F9.Iota
