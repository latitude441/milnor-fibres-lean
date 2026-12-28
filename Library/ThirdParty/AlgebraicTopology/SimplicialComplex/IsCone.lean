/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialComplex/IsCone.lean). -/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {v : ι}

/-- `K` is a **cone with apex `v`** when `v` is a vertex of `K` and adjoining `v` to a face of
`K` again gives a face of `K`.
This is the internal form of the cone condition: the apex is a vertex of the ambient type of
`K` itself, so a complex can be recognised as a cone without changing its vertex type.  The
`cone` construction satisfies it at its apex (`isCone_cone`). -/
structure IsCone (K : PreAbstractSimplicialComplex ι) (v : ι) : Prop where
  /-- The apex is a vertex of the complex. -/
  apex_mem : ({v} : Finset ι) ∈ K
  /-- Adjoining the apex to a face gives a face. -/
  insert_mem : ∀ ⦃σ : Finset ι⦄, σ ∈ K → insert v σ ∈ K

end PreAbstractSimplicialComplex
