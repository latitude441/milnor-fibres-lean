/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.Act

@[expose] public section

/-!
# The faces of the doubled complex inside one copy

HAND PROOF. The theorem `xi_half_faces` says that a set of vertices in one copy is a face of the doubled complex exactly when it is a face of the
parking complex. If it is a face, it lies in a facet, and the part of the facet in this copy is a facet of the parking complex; the parking complex is
closed under subsets. In the other direction take a face `s` of the parking complex. It lies in a facet `{(a, u x_a) : a ∈ C}` for a cluster `C`. By
the hypothesis (for each two clusters some group element makes all mixed pairs adjacent) there is a facet of the parking complex over a cluster such
that all pairs of vertices of the two facets are adjacent; move this pair with `u`, which does not change adjacency. The two facets together are a
facet of the doubled complex that contains `s`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.RowFaces

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Helpers

variable {B : Type}

theorem mk_injective (b : Bool) : Function.Injective (XiVtx.mk (B := B) b) := by
  intro x y h
  exact (XiVtx.mk.inj h).2

theorem mem_of_mk_mem_union {b : Bool} {x : CPFVtx B} {s₀ s₁ : Finset (CPFVtx B)}
    (h : XiVtx.mk b x ∈ s₀.image (XiVtx.mk false) ∪ s₁.image (XiVtx.mk true)) :
    x ∈ (if b then s₁ else s₀) := by
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    obtain ⟨hb, hxy⟩ := XiVtx.mk.inj hyx
    subst hb
    subst hxy
    simpa using hy
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    obtain ⟨hb, hxy⟩ := XiVtx.mk.inj hyx
    subst hb
    subst hxy
    simpa using hy

end Helpers

section RowFaces

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_half_faces (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (b : Bool)
    (s : Finset (CPFVtx B)) : s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ := by
  classical
  constructor
  ·
    intro hs
    unfold Xi at hs
    obtain ⟨f, hf, hsf⟩ := Finset.mem_biUnion.1 hs
    have hsf' : s.image (XiVtx.mk b) ⊆ f := Finset.mem_powerset.1 hsf
    unfold xiFacets at hf
    obtain ⟨p, hp, hpf⟩ := Finset.mem_image.1 hf
    subst hpf
    have hp' := (Finset.mem_filter.1 hp).1
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp'
    have h1 : p.1 ∈ cpf cs χ := by
      unfold F1.facets at hp1
      exact (Finset.mem_filter.1 hp1).1
    have h2 : p.2 ∈ cpf cs χ := by
      unfold F1.facets at hp2
      exact (Finset.mem_filter.1 hp2).1
    have hsub : s ⊆ (if b then p.2 else p.1) := by
      intro x hx
      exact mem_of_mk_mem_union (hsf' (Finset.mem_image_of_mem (XiVtx.mk b) hx))
    have hmem : (if b then p.2 else p.1) ∈ cpf cs χ := by
      cases b
      · simpa using h1
      · simpa using h2
    exact (cpf_isComplex cs χ).2 _ hmem s hsub
  ·
    intro hs
    obtain ⟨p, hp, hsp⟩ := F74.Act.exists_facet_cpf cs χ hs
    obtain ⟨C, hC, u, hpC⟩ := (F74.Act.mem_facets_cpf_iff cs χ p).1 hp
    subst hpC
    obtain ⟨r, hr⟩ := hU1 C C hC hC
    have hfac : ∀ g : W, C.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ : CPFVtx B)) ∈
        F1.facets (cpf cs χ) :=
      fun g => (F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨C, hC, g, rfl⟩
    have hadj : ∀ g : W,
        ∀ v ∈ C.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ : CPFVtx B)),
        ∀ v' ∈ C.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ a)⟩ : CPFVtx B)),
          mixedAdj cs χ ω k v v' := by
      intro g v hv v' hv'
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 hv
      obtain ⟨a', ha', hav'⟩ := Finset.mem_image.1 hv'
      have e1 : v = act cs g ⟨a, xv χ a⟩ := hav.symm
      have e2 : v' = act cs g ⟨a', CoxeterSystem.geometricRepresentation cs r (xv χ a')⟩ := by
        rw [← hav']
        exact (F74.Def.act_mul cs g r ⟨a', xv χ a'⟩).symm
      rw [e1, e2, F74.Act.mixedAdj_act]
      exact hr a ha a' ha'
    have hpair : ∀ g : W,
        (C.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ : CPFVtx B))).image
            (XiVtx.mk false) ∪
          (C.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ a)⟩ : CPFVtx B))).image
            (XiVtx.mk true) ∈ xiFacets cs χ ω k := by
      intro g
      unfold xiFacets
      exact Finset.mem_image.2 ⟨(_, _), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hfac g, hfac (g * r)⟩,
        hadj g⟩, rfl⟩
    unfold Xi
    cases b
    · refine Finset.mem_biUnion.2 ⟨_, hpair u, Finset.mem_powerset.2 ?_⟩
      exact (Finset.image_subset_image hsp).trans Finset.subset_union_left
    · refine Finset.mem_biUnion.2 ⟨_, hpair (u * r⁻¹), Finset.mem_powerset.2 ?_⟩
      rw [inv_mul_cancel_right]
      exact (Finset.image_subset_image hsp).trans Finset.subset_union_right

end RowFaces

end F74.RowFaces
