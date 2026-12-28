/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations) from the Tau Ceti project, or follow its proofs:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
-/
import Library.ParkingComplex.Step1.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Even
import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

namespace F36

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Coxeter graph of `M`: vertices `B`, `i ~ j` iff `i ≠ j` and `m_ij ≠ 2` (i.e. `m_ij ≥ 3` or
`m_ij = ∞`, encoded `0`). -/
def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end Roots

end F36
