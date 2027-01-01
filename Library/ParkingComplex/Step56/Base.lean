/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step20.Glue

@[expose] public section

/-!
# Basic rules for the parking complex of one factor

HAND PROOF. The file restates, for a Coxeter system with a colouring packed as one object, facts that are proved in earlier files: the levels divide
the almost positive roots; the two reflections of the parking complex are automorphisms, commute with the group and are involutions; group elements
and the rotation send vertices to vertices. The last statement, that each power of the rotation sends vertices to vertices, is an induction on the
exponent.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F56

namespace Base

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem levelsL1_47 (Q : CoxFactor) : F47.LevelsL1 Q.chi :=
  F44.levels_L1 Q

theorem levelsL1_44 (Q : CoxFactor) : F44.LevelsL1 Q.chi :=
  F44.levels_L1 Q

theorem jvtgt_at (Q : CoxFactor) (F : Refl) :
    IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) ∧
      (∀ u : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (act Q.cs u v) = act Q.cs u (Fx Q.chi F v)) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (Fx Q.chi F v) = v :=
  F44.jvtgt Q F

theorem fx_isSimpAut (Q : CoxFactor) (F : Refl) : IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) :=
  (jvtgt_at Q F).1

theorem fx_fx (Q : CoxFactor) (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F (Fx Q.chi F v) = v :=
  (jvtgt_at Q F).2.2 v hv

theorem act_mem_verts (Q : CoxFactor) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs u v ∈ verts (cpf Q.cs Q.chi) :=
  F44.Vert.act_mem_verts Q.cs Q.chi u hv

theorem rx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  F47.OptApi.rx_mem_verts Q.cs Q.chi hv

theorem iterate_rx_mem_verts (Q : CoxFactor) (n : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[n] v ∈ verts (cpf Q.cs Q.chi) := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (rx_mem_verts Q hv)

end Base

end F56
