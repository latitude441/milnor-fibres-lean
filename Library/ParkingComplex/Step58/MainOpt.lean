/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step58.TransApi

@[expose] public section

/-!
# The link of a translated face: collected statement

HAND PROOF. The theorem `psi_translate` repeats `TransApi.psi_translate`: for a translate `g σ` of the face `σ` of negative simple roots of one
colour, the map `v ↦ ψ(g⁻¹ v)` is an isomorphism from the link of `g σ` to the parking complex of the smaller Coxeter group, and it respects the
roots. The proof is in that file: `g⁻¹` is an automorphism of the complex and sends the link of `g σ` to the link of `σ`, where `ψ` is an isomorphism.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem psi_translate [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (g : W) :
    let σg : Finset (CPFVtx B) := (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)).image (act cs g)
    Set.BijOn (fun v => psiJ0 cs e J0 b (act cs g⁻¹ v)) ↑(verts (link (cpf cs χ) σg)) ↑(verts (cpf cs' χ')) ∧
      (∀ t ⊆ verts (link (cpf cs χ) σg), t ∈ link (cpf cs χ) σg ↔
        t.image (fun v => psiJ0 cs e J0 b (act cs g⁻¹ v)) ∈ cpf cs' χ') ∧
      ∀ v ∈ verts (link (cpf cs χ) σg), Finsupp.mapDomain e (psiJ0 cs e J0 b (act cs g⁻¹ v)).root = v.root := by
  exact TransApi.psi_translate cs χ J0 b hJ0 cs' χ' e he hrange hM hc g

end OPT

end F58
