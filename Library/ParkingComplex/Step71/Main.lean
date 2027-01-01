/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step71.Basic
public import Library.ParkingComplex.Step71.Dim
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step4.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step1.Sphere

@[expose] public section

/-!
# The dimension of isomorphic complexes: collected statement

HAND PROOF. The theorem repeats `Dim.dim_eq_of_simpIso`: two isomorphic complexes have the same dimension, because an isomorphism keeps the number of
vertices of each face.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Bridge

theorem dim_eq_of_simpIso {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (h : SimpIso X Y) : dim X = dim Y := by
  exact Dim.dim_eq_of_simpIso X Y h

end Bridge

end F71
