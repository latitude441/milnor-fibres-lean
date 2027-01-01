/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step62.Basic
public import Library.ParkingComplex.Step62.Shared
public import Library.ParkingComplex.Step62.Iso
public import Library.ParkingComplex.Step62.Exch
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main

@[expose] public section

/-!
# The orbit complexes of the two colourings

HAND PROOF. Let `T = F u δ` be a map of the parking complex: first a diagram automorphism `δ` that keeps the colours, then a group element `u`, then
one of the two reflections `F`. Let `ν` be the change of the sign of the points and `F'` the other reflection. Then `ν T = T' ν`, where `T' = F' u δ`
for the exchanged colouring (`piece_conj`): `ν` commutes with `u` and `δ`, because both act linearly on the points, and it exchanges the two
reflections by `cswap_exch`. As `ν` is an isomorphism of the two parking complexes (`bijOn_negPt`, `face_iff`) and `T` sends vertices to vertices, the
complexes of the orbits of `T` and `T'` are isomorphic, by the general transport of orbit complexes along an isomorphism.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F62

namespace Piece

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

theorem pieceT_mapsTo (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) :
    Set.MapsTo (pieceT Q (some F) u δ) (verts (cpf Q.cs Q.chi) : Set (CPFVtx Q.B))
      (verts (cpf Q.cs Q.chi) : Set (CPFVtx Q.B)) := by
  intro v hv
  have h1 : dact δ v ∈ verts (cpf Q.cs Q.chi) := (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1.1.mapsTo hv
  have h2 := Shared.act_mem_verts Q.cs Q.chi u _ h1
  exact (F44.jvtgt Q F).1.1.mapsTo h2

theorem piece_conj (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      negPt (pieceT Q (some F) u δ v) = pieceT (qSwap Q) (some F') u δ (negPt v) := by
  intro v hv
  have h1 : dact δ v ∈ verts (cpf Q.cs Q.chi) := (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1.1.mapsTo hv
  have h2 : act Q.cs u (dact δ v) ∈ verts (cpf Q.cs Q.chi) := Shared.act_mem_verts Q.cs Q.chi u _ h1
  have hw : negPt (act Q.cs u (dact δ v)) = act Q.cs u (dact δ (negPt v)) := by
    rw [Shared.negPt_act, Shared.negPt_dact]
  have hx := Exch.cswap_exch Q _ h2
  cases F <;> cases F'
  · exact absurd rfl hF
  · show negPt (Sx Q.chi (act Q.cs u (dact δ v))) = SRx (swapChi Q.chi) (act Q.cs u (dact δ (negPt v)))
    rw [hx.1, hw]
  · show negPt (SRx Q.chi (act Q.cs u (dact δ v))) = Sx (swapChi Q.chi) (act Q.cs u (dact δ (negPt v)))
    rw [hx.2, hw]
  · exact absurd rfl hF

theorem cswap_piece (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    (∀ v ∈ verts (cpf Q.cs Q.chi),
        negPt (pieceT Q (some F) u δ v) = pieceT (qSwap Q) (some F') u δ (negPt v)) ∧
      SimpIso (piece Q (some F) u δ) (piece (qSwap Q) (some F') u δ) :=
  ⟨piece_conj Q F F' hF u δ hδ,
    F43.orbitC_transport (cpf Q.cs Q.chi) (cpf (qSwap Q).cs (qSwap Q).chi) _ _ negPt
      (F16.cpf_isComplex Q.cs Q.chi) (F16.cpf_isComplex (qSwap Q).cs (qSwap Q).chi) (pieceT_mapsTo Q F u δ hδ)
      (Iso.bijOn_negPt Q.cs Q.chi) (Iso.face_iff Q.cs Q.chi) (piece_conj Q F F' hF u δ hδ)⟩

end Exports

end Piece

end F62
