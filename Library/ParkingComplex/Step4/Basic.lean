/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

namespace F4

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Defs

variable {V : Type*} [LinearOrder V]

/-- The relabelled complex `e(Δ) = {e(s) : s ∈ Δ}` for a bijection `e : V ≃ V'` (no compatibility with
the orders of `V` and `V'` is assumed; the orientation signs of `e(Δ)` come from the order of `V'`). -/
def relabel {V' : Type*} [LinearOrder V'] (e : V ≃ V') (Δ : Finset (Finset V)) :
    Finset (Finset V') :=
  Δ.image (Finset.map e.toEmbedding)

end Defs

end F4
