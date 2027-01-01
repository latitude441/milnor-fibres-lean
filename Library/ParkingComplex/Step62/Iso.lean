/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step62.Basic
public import Library.ParkingComplex.Step62.Shared
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Shared

@[expose] public section

/-!
# The parking complexes of the two colourings are isomorphic

HAND PROOF. Let `χ'` be the colouring with the two colours exchanged. The map `ν` changes the sign of the point of a vertex: `(a, p) ↦ (a, -p)`. The
vectors for `χ'` are `x'_a = -c x_a`, so `-u x_a = u c⁻¹ x'_a`. So `ν` sends the face with the roots `f` and the element `u` to the set with the roots
`f` and the element `u c⁻¹`. The compatible sets are the same for both colourings (`gammaC_swapChi`), so this is a face for `χ'`. As `ν² = 1` and `χ''
= χ`, `ν` is a bijection of the vertices (`bijOn_negPt`), and a set is a face exactly when its image is (`face_iff`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F62

namespace Iso

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem negPt_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : CPFVtx B)
    (hv : v ∈ verts (cpf cs χ)) : negPt v ∈ verts (cpf cs (swapChi χ)) := by
  rw [F18.JoinApi.mem_verts_iff, F16.singleton_mem_cpf] at hv ⊢
  obtain ⟨ha, u, hu⟩ := hv
  refine ⟨ha, u * (χ.prod true * χ.prod false)⁻¹, ?_⟩
  rw [Shared.negPt_root, Shared.negPt_pt, Shared.act_xv_swapChi, hu]

theorem image_negPt_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) (hs : s ∈ cpf cs χ) : s.image negPt ∈ cpf cs (swapChi χ) := by
  rw [F16.CpfApi.mem_cpf_iff] at hs ⊢
  obtain ⟨f, hf, u, hu⟩ := hs
  refine ⟨f, by rw [Shared.gammaC_swapChi]; exact hf, u * (χ.prod true * χ.prod false)⁻¹, fun w => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hu v).1 hv
    exact ⟨a, ha, by rw [Shared.act_xv_swapChi]; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩, (hu _).2 ⟨a, ha, rfl⟩, ?_⟩
    rw [Shared.act_xv_swapChi]
    rfl

theorem bijOn_negPt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (negPt (B := B)) (verts (cpf cs χ) : Set (CPFVtx B)) (verts (cpf cs (swapChi χ)) : Set (CPFVtx B)) := by
  refine ⟨fun v hv => negPt_mem_verts cs χ v hv, fun v _ w _ h => Shared.negPt_injective h, fun w hw => ?_⟩
  have h := negPt_mem_verts cs (swapChi χ) w hw
  rw [Shared.swapChi_swapChi] at h
  exact ⟨negPt w, h, Shared.negPt_negPt w⟩

theorem face_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s : Finset (CPFVtx B), s ⊆ verts (cpf cs χ) →
      (s ∈ cpf cs χ ↔ s.image negPt ∈ cpf cs (swapChi χ)) := by
  intro s _
  refine ⟨image_negPt_mem_cpf cs χ s, fun h => ?_⟩
  have h2 := image_negPt_mem_cpf cs (swapChi χ) _ h
  rw [Shared.swapChi_swapChi, Finset.image_image] at h2
  have h3 : (negPt ∘ negPt : CPFVtx B → CPFVtx B) = id := funext Shared.negPt_negPt
  rw [h3, Finset.image_id] at h2
  exact h2

end Exports

end Iso

end F62
