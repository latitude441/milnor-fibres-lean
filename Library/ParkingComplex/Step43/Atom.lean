/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# Two different atoms are disjoint

HAND PROOF. Let `a` and `b` be atoms of `(Y, T)`, that is, minimal non-empty faces that `T` maps
onto themselves. If they are not disjoint, then `T` maps `a ∩ b` into itself. The intersection is
finite and `T` is injective on `a`, since it maps the finite set `a` onto itself; so `T(a ∩ b) = a ∩
b`. This is a non-empty invariant face in `a` and in `b`, so by minimality `a = a ∩ b = b`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F43

namespace Atom

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

theorem atoms_disjoint (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) {a b : Finset V}
    (ha : a ∈ atoms Y T) (hb : b ∈ atoms Y T) (hab : a ≠ b) : Disjoint a b := by
  rw [Finset.disjoint_left]
  intro v hva hvb
  exact hab (F16.OrbitApi.atom_eq_of_mem hY ha hb hva hvb)

end Exports

end Atom

end F43
