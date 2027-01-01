/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step58.BaseApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.XjApi
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step58.LinkJ0Api
public import Library.ParkingComplex.Step58.ProjApi
public import Library.ParkingComplex.Step58.LinkDescApi
public import Library.ParkingComplex.Step58.PsiApi
public import Library.ParkingComplex.Step58.EqvApi
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# The projection of a link commutes with the group: collected statement

HAND PROOF. The theorem `psi_equiv` repeats `EqvApi.psi_equiv`: the projection `ψ` from the link of the face of negative simple roots `-α_i`, `i ∈
J_0`, of one colour, to the parking complex of the smaller Coxeter group commutes with the action of the smaller group, which acts on the link through
the stabiliser of the face. The proof is in that file: each vertex of the link is `(e_* b, z q z⁻¹ x_(e_* b))`, and `ψ` sends it to `(b, q x_b)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem psi_equiv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) :
    let σ : Finset (CPFVtx B) := J0.image fun i => ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩
    let z : W := if b then 1 else (J0.toList.map cs.simple).prod
    (∀ q' : W', ∀ b' ∈ aPos cs',
      psiJ0 cs e J0 b ⟨Finsupp.mapDomain e b',
          F16.CoxeterSystem.geometricRepresentation cs (z * ι q' * z⁻¹) (xv χ (Finsupp.mapDomain e b'))⟩ =
        ⟨b', F16.CoxeterSystem.geometricRepresentation cs' q' (xv χ' b')⟩) ∧
      ∀ q' : W', ∀ v ∈ verts (link (cpf cs χ) σ),
        psiJ0 cs e J0 b (act cs (z * ι q' * z⁻¹) v) = act cs' q' (psiJ0 cs e J0 b v) := by
  exact EqvApi.psi_equiv cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι

end CORE2

end F58
