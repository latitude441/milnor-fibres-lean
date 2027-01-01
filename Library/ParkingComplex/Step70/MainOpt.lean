/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step70.Ncp
public import Library.ParkingComplex.Step70.Para
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step59.BaseApi
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step13.MainOpt
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step36.Basic
public import Library.ParkingComplex.Step36.Glue
public import Library.ParkingComplex.Step27.Basic
public import Library.ParkingComplex.Step25.TVGraph
public import Library.ParkingComplex.Step25.Forest
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step27.Glue
public import Library.ParkingComplex.Step27.Irred
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Library.ParkingComplex.Step36.Cryst
public import Library.ParkingComplex.Step16.Main
public import Mathlib.LinearAlgebra.Trace
public import Library.ParkingComplex.Step70.ParaSet
public import Library.ParkingComplex.Step49.MainOpt

@[expose] public section

/-!
# The stabiliser of a set acts simply transitively on the choices of signs: collected statement

HAND PROOF. The theorem repeats `ParaSet.stab_posSys_simply_transitive_set`. Let `U` be a set of vectors, and let `y`, `y'` be vectors that are not
orthogonal to any root `β` that is orthogonal to `U`. Then exactly one element `g` fixes `U` pointwise and sends the roots orthogonal to `U` that are
positive on `y` to those that are positive on `y'`. The proof is in that file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F70

open F1 F16

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem stab_posSys_simply_transitive_set [Fintype B] [Finite W] (cs : CoxeterSystem M W) (U : Set (B →₀ ℝ))
    (y y' : B →₀ ℝ)
    (hy : ∀ β ∈ F16.roots cs, (∀ x ∈ U, F16.CoxeterMatrix.geometricForm M β x = 0) →
      F16.CoxeterMatrix.geometricForm M β y ≠ 0)
    (hy' : ∀ β ∈ F16.roots cs, (∀ x ∈ U, F16.CoxeterMatrix.geometricForm M β x = 0) →
      F16.CoxeterMatrix.geometricForm M β y' ≠ 0) :
    ∃! g : W, (∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs g x = x) ∧
      ∀ β ∈ F16.roots cs, (∀ x ∈ U, F16.CoxeterMatrix.geometricForm M β x = 0) →
        (0 < F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g β) y' ↔
          0 < F16.CoxeterMatrix.geometricForm M β y) := by
  exact F70.ParaSet.stab_posSys_simply_transitive_set cs U y y' hy hy'

end OPT

end F70
