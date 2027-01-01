/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step18.StabApi
public import Library.ParkingComplex.Step18.PieceFix
public import Library.ParkingComplex.Step18.PieceA
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.RkPiece

@[expose] public section

/-!
# Orbit complexes over a parabolic subgroup: collected statements

HAND PROOF. Let `P` be a product of irreducible Coxeter groups `P_1, …, P_r`. The complex `CPF(P)`
is the join of the complexes `CPF(P_j)`. The file collects statements that are proved in the other
files of this folder: the faces and the vertices of a join; an element of `W` that maps a face of
`CPF(W)` to itself fixes each vertex of the face, because the vertices of a face have different
roots and `W` does not change the root; and two statements on the complex `K(P, T)` of the invariant
faces of `CPF(P)`.

(1) `memberK_orbit_join`: if `T` permutes the factors by `π` and `T²` acts by an element of `P`,
then each atom is over one orbit `{j, π(j)}`, and a set of atoms is a face exactly when its part
over each such orbit is a face. (2) `orbPart_fixed`: for `π(j) = j` the part over `j` is isomorphic
to the complex of the invariant faces of `CPF(P_j)` for the map that `T` induces there.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F18

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section APIa

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

theorem joinF_isComplex (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) :
    IsComplex (joinF X) := by
  exact JoinApi.joinF_isComplex X hX

theorem mem_joinF_iff (X : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j, V j)) :
    s ∈ joinF X ↔ ∀ j, ∃ t ∈ X j, ∀ v : V j, toLex (⟨j, v⟩ : Σ j, V j) ∈ s ↔ v ∈ t := by
  exact JoinApi.mem_joinF_iff X s

theorem mem_verts_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r) (v : V j) :
    toLex (⟨j, v⟩ : Σ j, V j) ∈ verts (joinF X) ↔ v ∈ verts (X j) := by
  exact JoinApi.mem_verts_joinF X hX j v

end APIa

section APIb

variable {B W : Type} [Group W]

theorem cpfP_isComplex (pres : ParaPres B W) : IsComplex (cpfP pres) := by
  exact joinF_isComplex _ fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi

end APIb

theorem isSimpAut_faces {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) (hX : IsComplex X)
    (hT : IsSimpAut X T) : (∀ s ∈ X, s.image T ∈ X) ∧ ∀ t ∈ X, ∃ s ∈ X, s.image T = t := by
  exact JoinApi.isSimpAut_faces X T hX hT

section APIc

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_stabF_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) (hs : s ∈ cpf cs χ) (u : W) :
    u ∈ stabF cs s ↔ ∀ v ∈ s, act cs u v = v := by
  exact StabApi.mem_stabF_iff cs χ s hs u

end APIc

theorem memberK_orbit_join {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) :
    (∀ a ∈ atoms (cpfP pres) T, ∃ j, fibIdx a ⊆ {j, π j}) ∧
      ∀ A ⊆ verts (memberK pres T),
        (A ∈ memberK pres T ↔ ∀ j, A.filter (fun a => fibIdx a.val ⊆ {j, π j}) ∈ orbPart pres T π j) := by
  exact PieceA.memberK_orbit_join pres T π g2 hT hA0 hA2

theorem orbPart_fixed {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (j : Fin pres.r) (hj : π j = j) (F : Option F16.Refl) (u : (pres.Q j).G)
    (δ : Equiv.Perm (pres.Q j).B)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩) :
    SimpIso (orbPart pres T π j) (piece (pres.Q j) F u δ) ∧
      (IsColDiag (pres.Q j) δ → δ * δ = 1 → InPStar (orbPart pres T π j)) := by
  exact PieceFix.orbPart_fixed pres T π j hj F u δ hTj

end F18
