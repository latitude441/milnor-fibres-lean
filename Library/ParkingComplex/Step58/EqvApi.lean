/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step58.BaseApi
public import Library.ParkingComplex.Step58.XjApi
public import Library.ParkingComplex.Step58.ProjApi
public import Library.ParkingComplex.Step58.LinkDescApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# The projection of a link commutes with the group

HAND PROOF. Let `J_0` be a set of nodes of one colour, `σ` the face of the vertices `(-α_i, x_(-α_i))`, `i ∈ J_0`, and `ψ` the projection of the link
of `σ` to the parking complex of the smaller Coxeter group on the other nodes. By `psi_record`, `ψ` sends the vertex `(e_* b, z q z⁻¹ x_(e_* b))` to
`(b, q x_b)`, for `b` an almost positive root and `q` an element of the smaller group; `z` is `1` for the black colour and the product of the
reflections of `J_0` for the white one. By `link_verts`, each vertex of the link has this form. An element `z q z⁻¹` of the stabiliser of `σ` acts on
the link, and the product of two such elements is again of this form; so the formula says that `ψ` of the translate is the translate by `q` of `ψ`
(`psi_equiv`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

namespace EqvApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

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
  intro σ z
  refine ⟨fun q' b' _ => ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι q' b', ?_⟩
  intro q' v hv
  obtain ⟨b', hb', q0, rfl⟩ := (LinkDescApi.link_verts cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι v).1 hv
  have hg : z * ι q' * z⁻¹ * (z * ι q0 * z⁻¹) = z * ι (q' * q0) * z⁻¹ := by
    rw [map_mul]
    group
  have h1 : act cs (z * ι q' * z⁻¹) (⟨Finsupp.mapDomain e b', F16.CoxeterSystem.geometricRepresentation cs
      (z * ι q0 * z⁻¹) (xv χ (Finsupp.mapDomain e b'))⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain e b', F16.CoxeterSystem.geometricRepresentation cs (z * ι (q' * q0) * z⁻¹)
        (xv χ (Finsupp.mapDomain e b'))⟩ := by
    unfold act
    rw [← F16.Glue.geometricRepresentation_mul_apply, hg]
  rw [h1, ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι,
    ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι]
  unfold act
  rw [F16.Glue.geometricRepresentation_mul_apply]

end Exports

end EqvApi

end F58
