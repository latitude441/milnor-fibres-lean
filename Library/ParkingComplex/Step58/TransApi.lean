/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step58.BaseApi
public import Library.ParkingComplex.Step58.LinkDescApi
public import Library.ParkingComplex.Step58.PsiApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main

@[expose] public section

/-!
# Links of translated faces

HAND PROOF. The theorem `psi_translate` says that for each group element `g` the map `v ↦ ψ(g⁻¹ v)` is an isomorphism from the link of `g σ` to the
smaller parking complex, where `σ` is the face of negative simple roots `-α_i`, `i ∈ J_0`, of one colour. The group acts on the complex by
automorphisms, so `g⁻¹` is injective and a set is a face exactly when its image under `g⁻¹` is. An injective map with this property sends the link of
a face to the link of the image (`link_image`). So `g⁻¹` sends the link of `g σ` to the link of `σ`. Then `PsiApi.psi_iso` gives the isomorphism `ψ`.
The root of a vertex does not change under `g⁻¹`, so the statement about roots also holds.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

namespace TransApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Aux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_verts_iff {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (v : V) :
    v ∈ verts Y ↔ ({v} : Finset V) ∈ Y := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨{v}, h, by simp⟩, h⟩

theorem link_image {V : Type} [LinearOrder V] (X : Finset (Finset V)) (H : V → V)
    (hH : Function.Injective H) (hX : ∀ s : Finset V, s ∈ X ↔ s.image H ∈ X) (σ t : Finset V) :
    t ∈ link X σ ↔ t.image H ∈ link X (σ.image H) := by
  unfold link
  rw [Finset.mem_filter, Finset.mem_filter, Finset.disjoint_image hH, ← Finset.image_union, ← hX t,
    ← hX (t ∪ σ)]

theorem act_act [Fintype B] (cs : CoxeterSystem M W) (u w : W) (v : CPFVtx B) :
    act cs u (act cs w v) = act cs (u * w) v := by
  unfold act
  simp only [CPFVtx.mk.injEq, true_and]
  rw [F16.Glue.geometricRepresentation_mul_apply]

theorem act_one [Fintype B] (cs : CoxeterSystem M W) (v : CPFVtx B) : act cs 1 v = v := by
  unfold act
  simp only [F16.Glue.geometricRepresentation_one_apply]

theorem act_inv_act [Fintype B] (cs : CoxeterSystem M W) (g : W) (v : CPFVtx B) :
    act cs g⁻¹ (act cs g v) = v := by
  rw [act_act, inv_mul_cancel, act_one]

theorem act_act_inv [Fintype B] (cs : CoxeterSystem M W) (g : W) (v : CPFVtx B) :
    act cs g (act cs g⁻¹ v) = v := by
  rw [act_act, mul_inv_cancel, act_one]

theorem act_injective [Fintype B] (cs : CoxeterSystem M W) (g : W) : Function.Injective (act cs g : CPFVtx B → CPFVtx B) :=
  fun a b h => by simpa only [act_inv_act] using congrArg (act cs g⁻¹) h

theorem cpf_image_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W)
    (s : Finset (CPFVtx B)) : s ∈ cpf cs χ ↔ s.image (act cs g⁻¹) ∈ cpf cs χ := by
  constructor
  · exact fun h => act_mem_cpf cs χ s h g⁻¹
  · intro h
    have := act_mem_cpf cs χ _ h g
    rwa [Finset.image_image, show (act cs g ∘ act cs g⁻¹ : CPFVtx B → CPFVtx B) = id from funext (act_act_inv cs g),
      Finset.image_id] at this

end Aux

section Exports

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
  intro σg
  set σ : Finset (CPFVtx B) := J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) with hσdef
  have hI := PsiApi.psi_iso cs χ J0 b hJ0 cs' χ' e he hrange hM hc
  obtain ⟨hbij, hface, hroot, -, -⟩ := hI
  set H : CPFVtx B → CPFVtx B := act cs g⁻¹ with hHdef
  have hHinj : Function.Injective H := act_injective cs g⁻¹
  have hX := cpf_image_iff cs χ g
  have hσ : σ = σg.image H := by
    show σ = (σ.image (act cs g)).image (act cs g⁻¹)
    rw [Finset.image_image, show (act cs g⁻¹ ∘ act cs g : CPFVtx B → CPFVtx B) = id from funext (act_inv_act cs g),
      Finset.image_id]
  have hlink : ∀ t : Finset (CPFVtx B), t ∈ link (cpf cs χ) σg ↔ t.image H ∈ link (cpf cs χ) σ := by
    intro t
    rw [hσ]
    exact link_image (cpf cs χ) H hHinj hX σg t
  have hvert : ∀ v : CPFVtx B, v ∈ verts (link (cpf cs χ) σg) ↔ H v ∈ verts (link (cpf cs χ) σ) := by
    intro v
    rw [mem_verts_iff, mem_verts_iff, hlink, Finset.image_singleton]
  have hHbij : Set.BijOn H ↑(verts (link (cpf cs χ) σg)) ↑(verts (link (cpf cs χ) σ)) := by
    refine ⟨fun v hv => ?_, hHinj.injOn, fun w hw => ?_⟩
    · exact (hvert v).1 hv
    · refine ⟨act cs g w, ?_, act_inv_act cs g w⟩
      rw [Finset.mem_coe, hvert, show H (act cs g w) = w from act_inv_act cs g w]
      exact hw
  refine ⟨hbij.comp hHbij, fun t ht => ?_, fun v hv => ?_⟩
  · rw [hlink]
    have hsub : t.image H ⊆ verts (link (cpf cs χ) σ) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact (hvert v).1 (ht hv)
    rw [hface _ hsub, Finset.image_image]
    rfl
  · have := hroot (H v) ((hvert v).1 hv)
    exact this

end Exports

end TransApi

end F58
