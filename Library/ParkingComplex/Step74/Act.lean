/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.Def

@[expose] public section

/-!
# The group action on mixed adjacency, and the facets of the parking complex

HAND PROOF. (1) The relation `mixedAdj` between two vertices asks for a group element that moves their points into a given position. If `g` does this
for `v`, `v'`, then `g u⁻¹` does it for `u v`, `u v'`; so the relation does not change under the group. (2) `mem_facets_cpf_iff`: the facets of the
parking complex are the sets `{(a, u x_a) : a ∈ C}` with `C` a facet of the cluster complex and `u` a group element. The map `a ↦ (a, u x_a)` is
injective, a face is given by a compatible set and one `u`, and a larger compatible set gives a larger face with the same `u`; the sizes are then
compared. (3) Each face lies in a facet: take a face of greatest size that contains it.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.Act

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Act

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem mixedAdj_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (u : W) (v v' : CPFVtx B) :
    mixedAdj cs χ ω k (act cs u v) (act cs u v') ↔ mixedAdj cs χ ω k v v' := by
  have key : ∀ (g : W) (x : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (g * u⁻¹)
      (CoxeterSystem.geometricRepresentation cs u x) = CoxeterSystem.geometricRepresentation cs g x := by
    intro g x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  constructor
  · rintro ⟨g, i, j, t, s, ht, hs, h1, h2⟩
    refine ⟨g * u, i, j, t, s, ht, hs, ?_, ?_⟩
    · rw [map_mul, Module.End.mul_apply]
      exact h1
    · rw [map_mul, Module.End.mul_apply]
      exact h2
  · rintro ⟨g, i, j, t, s, ht, hs, h1, h2⟩
    refine ⟨g * u⁻¹, i, j, t, s, ht, hs, ?_, ?_⟩
    · show CoxeterSystem.geometricRepresentation cs (g * u⁻¹)
        (CoxeterSystem.geometricRepresentation cs u v.pt) = _
      rw [key]
      exact h1
    · show CoxeterSystem.geometricRepresentation cs (g * u⁻¹)
        (CoxeterSystem.geometricRepresentation cs u v'.pt) = _
      rw [key]
      exact h2

theorem mem_facets_cpf_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : Finset (CPFVtx B)) :
    s ∈ F1.facets (cpf cs χ) ↔ ∃ C, IsCluster χ C ∧ ∃ u : W,
      s = C.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) := by
  have hinj : ∀ u : W, Function.Injective
      (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) := by
    intro u a b h
    exact congrArg CPFVtx.root h
  have hface : ∀ (f : Finset (B →₀ ℝ)) (u : W), f ∈ gammaC χ →
      f.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) ∈ cpf cs χ := by
    intro f u hf
    rw [F16.CpfApi.mem_cpf_iff]
    exact ⟨f, hf, u, fun v => Finset.mem_image⟩
  have hcpf : ∀ t ∈ cpf cs χ, ∃ D ∈ gammaC χ, ∃ u' : W,
      t = D.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u' (xv χ a)⟩ : CPFVtx B)) := by
    intro t ht
    obtain ⟨D, hD, u', h⟩ := (F16.CpfApi.mem_cpf_iff cs χ t).1 ht
    refine ⟨D, hD, u', ?_⟩
    ext v
    rw [h v, Finset.mem_image]
  unfold F1.facets
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hs, hmax⟩
    obtain ⟨f, hf, u, rfl⟩ := hcpf s hs
    refine ⟨f, ⟨hf, fun D hD hfD => ?_⟩, u, rfl⟩
    have h1 := hmax _ (hface D u hD) (Finset.image_subset_image hfD)
    exact Finset.image_injective (hinj u) h1
  · rintro ⟨C, ⟨hC, hCmax⟩, u, rfl⟩
    refine ⟨hface C u hC, fun t ht hst => ?_⟩
    obtain ⟨D, hD, u', rfl⟩ := hcpf t ht
    have hCD : C ⊆ D := by
      intro a ha
      have hv : (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) ∈
          D.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u' (xv χ a)⟩ : CPFVtx B)) :=
        hst (Finset.mem_image_of_mem _ ha)
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hv
      have hab : b = a := congrArg CPFVtx.root hba
      rwa [hab] at hb
    have hCeq : C = D := hCmax D hD hCD
    subst hCeq
    refine Finset.eq_of_subset_of_card_le hst ?_
    have e1 := Finset.card_image_of_injective C (hinj u)
    have e2 := Finset.card_image_of_injective C (hinj u')
    exact (e2.trans e1.symm).le

theorem exists_facet_cpf (cs : CoxeterSystem M W) (χ : Bicolouring cs) {s : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) : ∃ p ∈ F1.facets (cpf cs χ), s ⊆ p := by
  obtain ⟨t, ht, hmax⟩ :=
    Finset.exists_max_image ((cpf cs χ).filter (fun u => s ⊆ u)) Finset.card
      ⟨s, Finset.mem_filter.2 ⟨hs, subset_refl s⟩⟩
  rw [Finset.mem_filter] at ht
  refine ⟨t, ?_, ht.2⟩
  unfold F1.facets
  rw [Finset.mem_filter]
  refine ⟨ht.1, fun u hu htu => ?_⟩
  have hle := hmax u (Finset.mem_filter.2 ⟨hu, ht.2.trans htu⟩)
  exact Finset.eq_of_subset_of_card_le htu hle

end Act

end F74.Act
