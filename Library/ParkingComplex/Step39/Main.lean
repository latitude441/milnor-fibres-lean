/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.Vtx
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main

@[expose] public section

/-!
# The three kinds of atoms

HAND PROOF. Let `T` be a map on the vertices of a complex `Y`. An atom is a minimal non-empty face
`α` with `T(α) = α`. The file states when an atom has one of the three kinds: kind `C` exactly when
it has two vertices; kind `A`, or `B`, exactly when it is one vertex `v` with `T v = v` for which
the relation `E v 1`, or `E v (-1)`, holds. The proof is in the file `Vtx` of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F39

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Core1

variable {V : Type*} [LinearOrder V]

theorem hasKind_atom (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (E : V → ℝ → Prop)
    (α : Finset V) (hα : α ∈ atoms Y T) :
    (HasKind T E α Kind.C ↔ α.card = 2) ∧
      (HasKind T E α Kind.A ↔ ∃ v, α = {v} ∧ T v = v ∧ E v 1) ∧
      (HasKind T E α Kind.B ↔ ∃ v, α = {v} ∧ T v = v ∧ E v (-1)) := by
  exact F39.Vtx.hasKind_atom Y hY T E α hα

end Core1

end F39
