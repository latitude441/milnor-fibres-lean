/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.Nest
public import Library.ParkingComplex.Step73.Tripod

@[expose] public section

/-!
# Nested stabilisers and branch nodes: collected statements

HAND PROOF. This file collects three results of the files of this folder; each proof is one reference. `nested_fixer_conj`: for subspaces `H ⊆ E` the
stabiliser of `E` is in that of `H`, and one element conjugates them to parabolic subgroups `W_L ⊆ W_K`. `component_of_nested_fixer`: a component of
the roots for `H` that is orthogonal to `E` is a component of the roots for `E`. `para_one_branch`: in an irreducible group, the canonical simple
roots of the stabiliser of a subspace contain at most one root that is not orthogonal to three others.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73

open F1 F16

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem nested_fixer_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (H E : Submodule ℝ (B →₀ ℝ)) (hHE : H ≤ E) :
    fixer cs E ≤ fixer cs H ∧ ∃ (x : W) (L K : Set B), L ⊆ K ∧
      fixer cs E = (parabolic cs L).map (MulAut.conj x).toMonoidHom ∧
      fixer cs H = (parabolic cs K).map (MulAut.conj x).toMonoidHom := by
  exact Nest.nested_fixer_conj cs H E hHE

theorem component_of_nested_fixer [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (H E : Submodule ℝ (B →₀ ℝ)) (hHE : H ≤ E) (C : Set (B →₀ ℝ)) (hC : IsRootComponent cs (fixer cs H) C)
    (hCE : ∀ b ∈ C, ∀ y ∈ E, F16.CoxeterMatrix.geometricForm M b y = 0) :
    IsRootComponent cs (fixer cs E) C := by
  exact Nest.component_of_nested_fixer cs H E hHE C hC hCE

theorem para_one_branch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (U : Submodule ℝ (B →₀ ℝ)) (b b' : B →₀ ℝ)
    (hb : b ∈ canonSimple cs (fixer cs U)) (hb' : b' ∈ canonSimple cs (fixer cs U))
    (h3 : 3 ≤ {c | c ∈ canonSimple cs (fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard)
    (h3' : 3 ≤ {c | c ∈ canonSimple cs (fixer cs U) ∧ c ≠ b' ∧ F16.CoxeterMatrix.geometricForm M b' c ≠ 0}.ncard) :
    b = b' := by
  exact Tripod.para_one_branch cs hirr U b b' hb hb' h3 h3'

end OPT

end F73
