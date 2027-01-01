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
public import Library.MilnorBase.RootSystem.FormB

@[expose] public section

namespace F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Iso

variable {V : Type*} [LinearOrder V]

/-- The image `e(s) ⊆ W` of a set `s ⊆ V` under a bijection `e : verts X ≃ verts Y` (the elements of
`s` that are not vertices of `X` are dropped; for a face `s` of `X` there are none). -/
def imageFace {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y) (s : Finset V) : Finset W :=
  ((s.subtype (· ∈ verts X)).map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y))

end Iso

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

end F16
