/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step39.Basic

@[expose] public section

/-!
# The definition of an atom, written out

HAND PROOF. A set `s` is an atom of `(Y, T)` exactly when it is a non-empty face with `T(s) = s`,
and each non-empty face `t ⊆ s` with `T(t) = t` is `s`. This is the definition.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F39

namespace Shared

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Orbit

variable {V : Type*} [LinearOrder V]

theorem mem_atoms {Y : Finset (Finset V)} {T : V → V} {s : Finset V} :
    s ∈ atoms Y T ↔ s ∈ Y ∧ s.Nonempty ∧ s.image T = s ∧
      ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s := by
  unfold F16.atoms
  rw [Finset.mem_filter]

end Orbit

end Shared

end F39
