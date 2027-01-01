/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.Basic
public import Library.ParkingComplex.Step73.Defs
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step73.Fix
public import Library.ParkingComplex.Step73.Supp
public import Library.ParkingComplex.Step73.Canon
public import Library.ParkingComplex.Step73.All3

@[expose] public section

/-!
# Reflection subgroups and their canonical simple roots: collected statements

HAND PROOF. This file collects the results of the files of this folder; each proof is one reference. The pointwise stabiliser of a subspace is a
conjugate of a parabolic subgroup, and by a suitable choice of the conjugating element its canonical simple roots are the images of the simple roots
of the parabolic subgroup; an element of it that keeps its positive roots positive is the identity; for the fixed space of an element, the roots span
the orthogonal space. A root is in a parabolic subgroup `W_J` exactly when its coordinates are in `J`; the support of a root is connected in the
Coxeter graph; different components of the roots of a subgroup are orthogonal. For labels `2` and `3` roots have integer coordinates, and on a path a
positive root is the sum over an interval.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73

open F1 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_fixer (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (g : W) :
    g ∈ fixer cs U ↔ ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs g x = x := by
  exact Defs.mem_fixer cs U g

theorem canonSimple_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    canonSimple cs ⊤ = Set.range (simpleRoot : B → B →₀ ℝ) := by
  exact Defs.canonSimple_top cs

end Defs

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem fixer_conj_parabolic [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) :
    (∃ (x : W) (K : Set B), fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom) ∧
      ∀ b ∈ roots cs, (rootRefl cs b ∈ fixer cs U ↔
        ∀ y ∈ U, F16.CoxeterMatrix.geometricForm M b y = 0) := by
  exact Fix.fixer_conj_parabolic cs U

theorem fixer_rootspan [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (a : W) :
    (∀ y, (∀ g ∈ fixer cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)),
        F16.CoxeterSystem.geometricRepresentation cs g y = y) ↔
      y ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)) ∧
    Submodule.span ℝ (rootsIn cs (fixer cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)))) =
      LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M)
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)) := by
  exact Fix.fixer_rootspan cs a

theorem root_support_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Set B) (b : B →₀ ℝ)
    (hb : b ∈ roots cs) :
    (∀ i, i ∉ J → b i = 0) ↔ b ∈ rootsIn cs (parabolic cs J) := by
  exact Supp.root_support_iff cs J b hb

theorem simple_mem_canonSimple [Finite W] (cs : CoxeterSystem M W) (P : Subgroup W) (i : B)
    (hi : simpleRoot i ∈ rootsIn cs P) :
    simpleRoot i ∈ canonSimple cs P := by
  exact Supp.simple_mem_canonSimple cs P i hi

theorem rootComponent_orth (cs : CoxeterSystem M W) (P : Subgroup W) (C C' : Set (B →₀ ℝ))
    (hC : IsRootComponent cs P C) (hC' : IsRootComponent cs P C') (hne : C ≠ C')
    (b c : B →₀ ℝ) (hb : b ∈ C) (hc : c ∈ C') :
    F16.CoxeterMatrix.geometricForm M b c = 0 := by
  exact Supp.rootComponent_orth cs P C C' hC hC' hne b c hb hc

theorem root_support_connected [Fintype B] [Finite W] (cs : CoxeterSystem M W) (b : B →₀ ℝ) (hb : b ∈ roots cs) :
    ((coxeterGraph M).induce {i | b i ≠ 0}).Connected := by
  exact Supp.root_support_connected cs b hb

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem canon_simple_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) :
    ∃ (x : W) (K : Set B), fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom ∧
      canonSimple cs (fixer cs U) =
        (⇑(F16.CoxeterSystem.geometricRepresentation cs x)) '' (simpleRoot '' K) := by
  exact Canon.canon_simple_conj cs U

theorem inner_pos_preserving_trivial [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) (g : W) (hg : g ∈ fixer cs U)
    (hpos : ∀ b ∈ rootsIn cs (fixer cs U), b ∈ positiveRoots cs →
      F16.CoxeterSystem.geometricRepresentation cs g b ∈ positiveRoots cs) :
    g = 1 := by
  exact Canon.inner_pos_preserving_trivial cs U g hg hpos

theorem all3_integral [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Set B)
    (h3 : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → M i j = 2 ∨ M i j = 3)
    (b : B →₀ ℝ) (hb : b ∈ roots cs) (hsupp : ∀ i, i ∉ J → b i = 0) (i : B) :
    ∃ n : ℤ, b i = n := by
  exact All3.all3_integral cs J h3 b hb hsupp i

theorem all3_path_interval [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) (p : Fin m → B)
    (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (b : B →₀ ℝ) (hb : b ∈ positiveRoots cs) (hsupp : ∀ i, i ∉ Set.range p → b i = 0) :
    ∃ s t : ℕ, s ≤ t ∧ t < m ∧ ∀ k : Fin m, b (p k) = if s ≤ k.val ∧ k.val ≤ t then 1 else 0 := by
  exact All3.all3_path_interval cs m p hp hadj hfar b hb hsupp

end CORE2

end F73
