/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.ParkingComplex.Step59.Basic
import Library.ParkingComplex.Step1.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Group.Conj
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
import Library.ParkingComplex.Step70.Ncp
import Library.ParkingComplex.Step70.Para
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step59.BaseApi
import Library.MilnorBase.RootSystem.Main
import Library.ParkingComplex.Step13.MainOpt
import Library.ParkingComplex.Step13.Main
import Library.ParkingComplex.Step36.Basic
import Library.ParkingComplex.Step36.Glue
import Library.ParkingComplex.Step27.Basic
import Library.ParkingComplex.Step25.TVGraph
import Library.ParkingComplex.Step25.Forest
import Library.ParkingComplex.Step16.MainOpt
import Library.ParkingComplex.Step27.Glue
import Library.ParkingComplex.Step27.Irred
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Library.ParkingComplex.Step36.Cryst
import Library.ParkingComplex.Step16.Main
import Mathlib.LinearAlgebra.Trace
import Library.ParkingComplex.Step70.ParaSet
import Library.ParkingComplex.Step49.MainOpt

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
