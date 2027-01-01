/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step62.Basic
public import Library.ParkingComplex.Step62.Shared
public import Library.ParkingComplex.Step62.Iso
public import Library.ParkingComplex.Step62.Exch
public import Library.ParkingComplex.Step62.Piece
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step39.Shared
public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# The orbit complexes of the two colourings: collected statement

HAND PROOF. The theorem `cswap_piece` repeats `Piece.cswap_piece`: the change of the sign of the points carries the map "diagram automorphism, then
group element, then the reflection `F`" for one colouring to the same map with the other reflection `F'` for the exchanged colouring. So the two orbit
complexes of these maps are isomorphic. The proof is in that file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F62

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE2

theorem cswap_piece (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    (∀ v ∈ verts (cpf Q.cs Q.chi),
        negPt (pieceT Q (some F) u δ v) = pieceT (qSwap Q) (some F') u δ (negPt v)) ∧
      SimpIso (piece Q (some F) u δ) (piece (qSwap Q) (some F') u δ) := by
  exact F62.Piece.cswap_piece Q F F' hF u δ hδ

end CORE2

end F62
