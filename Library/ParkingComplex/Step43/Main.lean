/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# The complex of the atoms: links and isomorphisms

HAND PROOF. `link_orbitC`: the link of a face `s` in the complex `O_T(Y)` of the atoms is the
complex of the atoms of the link of `τ` in `Y`, where `τ` is the union of the atoms in `s`.
`orbitC_transport`: let `Ψ` be a bijection from the vertices of `Y` to those of `Y'` that respects
the faces and satisfies `Ψ T = T' Ψ`. Then `O_T(Y)` and `O_T'(Y')` are isomorphic, by the map that
sends an atom `a` to `Ψ(a)`. The proofs are in the files `LinkOrbit` and `Transport` of this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F43

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section General

variable {V : Type*} [LinearOrder V]

theorem link_orbitC (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) (s : Finset (AtomOf V))
    (hs : s ∈ orbitC Y T) : link (orbitC Y T) s = orbitC (link Y (s.biUnion AtomOf.val)) T := by
  exact LinkOrbit.link_orbitC Y T hY s hs

theorem orbitC_transport {V' : Type*} [LinearOrder V'] (Y : Finset (Finset V)) (Y' : Finset (Finset V'))
    (T : V → V) (T' : V' → V') (Ψ : V → V') (hY : IsComplex Y) (hY' : IsComplex Y')
    (hTm : Set.MapsTo T ↑(verts Y) ↑(verts Y))
    (hbij : Set.BijOn Ψ ↑(verts Y) ↑(verts Y'))
    (hface : ∀ t ⊆ verts Y, t ∈ Y ↔ t.image Ψ ∈ Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v)) :
    SimpIso (orbitC Y T) (orbitC Y' T') := by
  obtain ⟨hbij', hface', -⟩ := Transport.vmap_orbitC Y Y' T T' Ψ hY hY' hTm hbij hface hT
  exact Shared.simpIso_of_vmap (orbitC Y T) (orbitC Y' T') (F16.orbitC_isComplex Y T hY)
    (F16.orbitC_isComplex Y' T' hY') (Shared.amap Ψ) hbij' hface'

end General

end F43
