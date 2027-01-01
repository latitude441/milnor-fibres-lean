/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Algebra.Homology.Curved.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Abelian
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Biproduct
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.ClosedCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cokernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Basic
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangle
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.DGCategory
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Exact
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Frobenius
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Graded
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.HomComplex
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Homotopy
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Kernel
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Shift
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Stable
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Suspension
import all Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Triangulated
import all Library.ThirdParty.Algebra.Homology.DG.Algebra.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Composition
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Defs
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Basic
import all Library.ThirdParty.Algebra.Homology.DG.Module.Right.Hom.Complex
import all Library.ThirdParty.Algebra.Homology.Ginzburg.Basic
import all Library.ThirdParty.Algebra.Homology.Ginzburg.ThreeDimensional
import all Library.ThirdParty.Algebra.Homology.Monoidal.Summand
import all Library.ThirdParty.Algebra.Homology.Monoidal.Tensor.Differential
import all Library.ThirdParty.Algebra.Homology.SquareZero
import all Library.ThirdParty.RepresentationTheory.Quiver.FirstArrow
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Cyclic.Derivative
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Derivation
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Grading
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.Map
import all Library.ThirdParty.RepresentationTheory.Quiver.PathAlgebra.TrivialCoeff
import all Library.ThirdParty.RepresentationTheory.Quiver.Preprojective.Basic
import all Library.ThirdParty.RepresentationTheory.Quiver.Symmetrify
public import Library.MilnorTools.IsQInv

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace TWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG VIII10C.CatStab MulOpposite SIMPLES TauCeti.PathAlgebra

section Quiver

attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the elements `x` of degree `-1 - n` with `x e_i = x` and `dx ∈ M J` -/
def BXn (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) : Prop := x ∈ M.grading (-1 - n) ∧ op (ei i) • x = x ∧ M.differential x ∈ UJ (JI i) M

/-- the map `β_n(x) : S_i[n] → M J`, `(w, u) ↦ x w + (-1)^n dx u`, as a statement on the values -/
def IsBn (i : Q) (M : Mdl (gam Q)) (n : ℤ) (x : M) (g : Cl ((Sm i).shift n) (GM (JI i) M)) : Prop :=
  ∀ (w : Im i) (u : Pm i), (closedHom g ((w, u) : Im i × Pm i)).1 = op w.1 • x + n.negOnePow • op u.1 • M.differential x

/-- `m ∈ M J + dM` -/
def InB (i : Q) (M : Mdl (gam Q)) (m : M) : Prop := ∃ a ∈ UJ (JI i) M, ∃ y, m = a + M.differential y

/-- step 9 (a) for all shifts: `β_n` is onto up to homotopy, and `β_n(x)` is homotopic to 0 if and only if `x ∈ M J + dM` -/
def BetN (i : Q) (M : Mdl (gam Q)) : Prop := ∀ n : ℤ,
  (∀ g : Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M), ∃ (x : M) (b : Cl ((Sm i).shift n) (GM (JI i) M)), BXn i M n x ∧ IsBn i M n x b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = g) ∧
  ∀ x : M, BXn i M n x → ∃ b : Cl ((Sm i).shift n) (GM (JI i) M), IsBn i M n x b ∧ (Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = 0 ↔ InB i M x)

/-- the finite homogeneous basis for all shifts: a basis `β_n(x n k)` of each `Hom(S_i[n], M J)`, finitely many vectors in all, such that the `x n k` are a basis of `{m : dm ∈ M J} / (M J + dM)` -/
def FamAt (i : Q) (M : Mdl (gam Q)) : Prop :=
  ∃ (d : ℤ → ℕ) (B : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (Hof ((Sm i).shift n) ⟶ Hof (GM (JI i) M))) (x : ∀ n : ℤ, Fin (d n) → M),
    {n | d n ≠ 0}.Finite ∧ (∀ n k, BXn i M n (x n k) ∧ ∃ b, IsBn i M n (x n k) b ∧ Hm (M := (Sm i).shift n) (N := GM (JI i) M) b = B n k) ∧
    ∀ [Fintype (Σ n : ℤ, Fin (d n))],
      (∀ m : M, M.differential m ∈ UJ (JI i) M → ∃ c : (Σ n : ℤ, Fin (d n)) → ℂ, InB i M (m - ∑ p, c p • x p.1 p.2)) ∧
      ∀ c : (Σ n : ℤ, Fin (d n)) → ℂ, InB i M (∑ p, c p • x p.1 p.2) → ∀ p, c p = 0

variable (Q) in
/-- FAM: if `BetN i M` holds and the cone of `M J → M` has finite-dimensional cohomology, then `FamAt i M` holds -/
def FAM : Prop := ∀ (i : Q) (M : Mdl (gam Q)), BetN i M → FinCoh (gam Q) (Hof (cone (Gi (JI i) M))) → FamAt i M

end Quiver

end TWIST

end
