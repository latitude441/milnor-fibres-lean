/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations) from the Tau Ceti project, or follow its proofs:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.GroupTheory.Index
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation

@[expose] public section

namespace F37

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the
index set: the symmetric form whose Gram matrix in the basis of simple roots has entries
`-cos (π / M i i')`. The diagonal entries are `-cos π = 1`, and a pair of indices with no
relation between them (`M i i' = 0`, read as `∞`) contributes `-cos 0 = -1`. -/
noncomputable def geometricForm : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i ↦
    Finsupp.linearCombination ℝ fun i' ↦ -cos (π / M i i')

end CoxeterMatrix

end GeomRep

section Vocab

variable {B : Type*}

/-- The Coxeter graph of `M`: vertices `B`, `i ~ j` iff `i ≠ j` and `m_ij ≠ 2` (i.e. `m_ij ≥ 3` or
`m_ij = ∞`, encoded `0`). -/
def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

/-- The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

end Vocab

end F37
