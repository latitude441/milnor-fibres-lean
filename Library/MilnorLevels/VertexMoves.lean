/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step52.Shared

@[expose] public section

/-!
# The two reflections of the cluster complex keep the vertices

HAND PROOF. The maps `S` and `SR` are vertex maps of automorphisms of the cluster complex (`F44.jvtgt`), so they take vertices to vertices.

FIDELITY. This is a support file; it states no printed result.
-/

namespace F52

namespace Shared

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

theorem fx_mem_verts (Q : CoxFactor) (F : F16.Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F v ∈ verts (cpf Q.cs Q.chi) :=
  (F44.jvtgt Q F).1.1.mapsTo hv

theorem sx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Sx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  fx_mem_verts Q F16.Refl.S hv

theorem srx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    SRx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  fx_mem_verts Q F16.Refl.SR hv

end Exports

end Shared

end F52
