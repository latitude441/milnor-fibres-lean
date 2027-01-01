/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations) from the Tau Ceti project, or follow its proofs:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step24.Basic

@[expose] public section

namespace F24

attribute [local instance high] Finset.decidableDforallFinset

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and
`M i j ≠ 2`) is connected. -/
def IsIrreducible (M : CoxeterMatrix B) : Prop :=
  Nonempty B ∧ (coxeterGraph M).Connected

end NewDefs

open F1

section Iso

variable {V : Type*} [LinearOrder V]

/-- The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`. (The vertex
type may contain elements that are not vertices.) -/
def verts (X : Finset (Finset V)) : Finset V :=
  (X.biUnion id).filter (fun v => ({v} : Finset V) ∈ X)

/-- The image `e(s) ⊆ W` of a set `s ⊆ V` under a bijection `e : verts X ≃ verts Y` (the elements of
`s` that are not vertices of `X` are dropped; for a face `s` of `X` there are none). -/
def imageFace {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y) (s : Finset V) : Finset W :=
  ((s.subtype (· ∈ verts X)).map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y))

end Iso

section NewF24

noncomputable def gram {B : Type*} (M : CoxeterMatrix B) : Matrix B B ℝ :=
  Matrix.of fun i j => CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)

end NewF24

end F24
