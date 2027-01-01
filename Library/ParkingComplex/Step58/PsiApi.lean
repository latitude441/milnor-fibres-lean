/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step58.BaseApi
public import Library.ParkingComplex.Step58.XjApi
public import Library.ParkingComplex.Step58.ProjApi
public import Library.ParkingComplex.Step58.LinkJ0Api
public import Library.ParkingComplex.Step58.LinkDescApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# The link of a face of negative simple roots is a smaller parking complex

HAND PROOF. Let `σ` be the face with the vertices `(-α_i, x_(-α_i))`, `i ∈ J_0`, all of one colour. The theorem `psi_iso` says that the projection `ψ`
is an isomorphism from the link of `σ` to the parking complex of the Coxeter group on the other nodes, that it respects the roots, and that the
numbers add up: `σ` has `|J_0|` vertices and `|J_0|` plus the smaller rank is the rank. By `link_verts` and `link_faces` the vertices of the link are
`(e_* b, z q z⁻¹ x_(e_* b))`, and its faces are given by a compatible set and one `q`. By `psi_record`, `ψ` sends the vertex to `(b, q x_b)`, and
these are all the vertices, and with one `q` all the faces, of the smaller complex. The map is injective, because `(b, q x_b)` determines `(e_* b, z q
z⁻¹ x_(e_* b))` (`key_eq`, by the formula of `act_formula`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

namespace PsiApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem key_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k))
    (b1 b2 : B' →₀ ℝ) (q1 q2 : W')
    (h : (⟨b1, F16.CoxeterSystem.geometricRepresentation cs' q1 (xv χ' b1)⟩ : CPFVtx B') =
      ⟨b2, F16.CoxeterSystem.geometricRepresentation cs' q2 (xv χ' b2)⟩) :
    (⟨Finsupp.mapDomain e b1, F16.CoxeterSystem.geometricRepresentation cs
        ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q1 *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹)
        (xv χ (Finsupp.mapDomain e b1))⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain e b2, F16.CoxeterSystem.geometricRepresentation cs
        ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q2 *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹)
        (xv χ (Finsupp.mapDomain e b2))⟩ := by
  rw [F16.CPFVtx.mk.injEq] at h
  obtain ⟨hb, h2⟩ := h
  subst hb
  rw [F16.CPFVtx.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [ProjApi.act_formula cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι q1 _,
    ProjApi.act_formula cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι q2 _, h2]

theorem mem_verts_cpf_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : CPFVtx B) :
    w ∈ verts (cpf cs χ) ↔
      w.root ∈ aPos cs ∧ ∃ u : W, w.pt = F16.CoxeterSystem.geometricRepresentation cs u (xv χ w.root) :=
  (F18.JoinApi.mem_verts_iff (cpf cs χ) w).trans (F16.singleton_mem_cpf cs χ w)

/-- The vertices `(-α_i, x_{-α_i})` of `σ_J0` are pairwise distinct (their roots are). -/
theorem sigma_vertex_injective [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Injective (fun i : B => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) := by
  intro i j hij
  have h1 : -simpleRoot i = -simpleRoot j := congrArg CPFVtx.root hij
  have h2 : simpleRoot i = simpleRoot j := neg_inj.1 h1
  exact (Finsupp.single_left_inj (one_ne_zero : (1 : ℝ) ≠ 0)).1 h2

/-- The rank count of the presentation: `|B'| + |J0| = |B|` (`e` is a bijection `B' → S - J0`). -/
theorem card_add_card [Fintype B] (J0 : Finset B) {B' : Type} [Fintype B'] (e : B' → B)
    (he : Function.Injective e) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) :
    Fintype.card B' + J0.card = Fintype.card B := by
  classical
  have h1 : (Finset.univ.image e : Finset B) = J0ᶜ := by
    ext k
    rw [Finset.mem_image, Finset.mem_compl, hrange k]
    constructor
    · rintro ⟨a, -, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, Finset.mem_univ a, rfl⟩
  have h2 : (Finset.univ.image e : Finset B).card = Fintype.card B' := by
    rw [Finset.card_image_of_injective _ he, Finset.card_univ]
  rw [← h2, h1, Finset.card_compl]
  exact Nat.sub_add_cancel (Finset.card_le_univ J0)

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem psi_iso [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    let σ : Finset (CPFVtx B) := J0.image fun i => ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩
    Set.BijOn (psiJ0 cs e J0 b) ↑(verts (link (cpf cs χ) σ)) ↑(verts (cpf cs' χ')) ∧
      (∀ t ⊆ verts (link (cpf cs χ) σ), t ∈ link (cpf cs χ) σ ↔ t.image (psiJ0 cs e J0 b) ∈ cpf cs' χ') ∧
      (∀ v ∈ verts (link (cpf cs χ) σ), Finsupp.mapDomain e (psiJ0 cs e J0 b v).root = v.root) ∧
      σ.card = J0.card ∧ Fintype.card B' + J0.card = Fintype.card B := by
  intro σ
  obtain ⟨ι, hι⟩ := F49.BaseApi.exists_lift cs cs' e hM
  have hverts := fun v => LinkDescApi.link_verts cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι v
  have hfaces := fun t => LinkDescApi.link_faces cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι t
  have hrec := fun q' v' => ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι q' v'
  have hK := key_eq cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  ·
    intro v hv
    obtain ⟨b', hb', q', rfl⟩ := (hverts v).1 (Finset.mem_coe.1 hv)
    rw [Finset.mem_coe, hrec q' b', mem_verts_cpf_iff]
    exact ⟨hb', q', rfl⟩
  ·
    intro v1 hv1 v2 hv2 h
    obtain ⟨b1, -, q1, rfl⟩ := (hverts v1).1 (Finset.mem_coe.1 hv1)
    obtain ⟨b2, -, q2, rfl⟩ := (hverts v2).1 (Finset.mem_coe.1 hv2)
    rw [hrec q1 b1, hrec q2 b2] at h
    exact hK b1 b2 q1 q2 h
  ·
    intro w hw
    obtain ⟨hr, u, hu⟩ := (mem_verts_cpf_iff cs' χ' w).1 (Finset.mem_coe.1 hw)
    refine ⟨⟨Finsupp.mapDomain e w.root, F16.CoxeterSystem.geometricRepresentation cs
      ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι u *
        (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹)
      (xv χ (Finsupp.mapDomain e w.root))⟩, Finset.mem_coe.2 ((hverts _).2 ⟨w.root, hr, u, rfl⟩), ?_⟩
    rw [hrec u w.root]
    exact congrArg (fun p => (⟨w.root, p⟩ : CPFVtx B')) hu.symm
  ·
    intro t ht
    constructor
    · intro htl
      obtain ⟨f', hf', q', rfl⟩ := (hfaces t).1 htl
      rw [Finset.image_image, F16.CpfApi.mem_cpf_iff]
      refine ⟨f', hf', q', fun w => ?_⟩
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, (hrec q' a).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, hrec q' a⟩
    · intro hti
      rw [F16.CpfApi.mem_cpf_iff] at hti
      obtain ⟨f', hf', u', hw⟩ := hti
      refine (hfaces t).2 ⟨f', hf', u', ?_⟩
      ext v
      rw [Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨b1, -, q1, rfl⟩ := (hverts v).1 (ht hv)
        obtain ⟨a, ha, hga⟩ := (hw _).1 (Finset.mem_image_of_mem (psiJ0 cs e J0 b) hv)
        rw [hrec q1 b1] at hga
        exact ⟨a, ha, hK a b1 u' q1 hga⟩
      · rintro ⟨a, ha, hav⟩
        obtain ⟨v0, hv0, hpsi⟩ := Finset.mem_image.1
          ((hw ⟨a, F16.CoxeterSystem.geometricRepresentation cs' u' (xv χ' a)⟩).2 ⟨a, ha, rfl⟩)
        obtain ⟨b1, -, q1, rfl⟩ := (hverts v0).1 (ht hv0)
        rw [hrec q1 b1] at hpsi
        have h3 := hK b1 a q1 u' hpsi
        rw [h3] at hv0
        rw [← hav]
        exact hv0
  ·
    intro v hv
    obtain ⟨b', -, q', hv'⟩ := (hverts v).1 hv
    have hr : Finsupp.mapDomain e b' = v.root := by subst hv'; rfl
    rw [ProjApi.psi_root cs e he J0 b v b' hr]
    exact hr
  ·
    exact Finset.card_image_of_injective J0 (sigma_vertex_injective cs χ)
  ·
    exact card_add_card J0 e he hrange

end Exports

end PsiApi

end F58
