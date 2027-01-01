/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step71.Basic
public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# The dimension of isomorphic complexes

HAND PROOF. Two isomorphic complexes have the same dimension. This is the first part of an earlier theorem on isomorphic complexes, which also
compares the homology. An isomorphism is a bijection of the vertices that keeps faces, so it keeps the number of vertices of each face.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

namespace Dim

theorem dim_eq_of_simpIso {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (h : SimpIso X Y) : dim X = dim Y := by
  exact (F16.Glue.simpIso_homIso X Y h).1

end Dim

end F71
