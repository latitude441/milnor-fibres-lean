/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step4.Defs
public import Library.ParkingComplex.Step2.CsContract

@[expose] public section

/-!
# The count of the vertices in a facet

HAND PROOF. Let `Δ` be a homology sphere of dimension `N`, and let `d_1` and `d_2` be the dimensions
of the subcomplexes induced on `W` and on its complement, with `d_1 + d_2 ≤ N - 1`. For each face
`s` the set `s ∩ W` is a face of the first subcomplex and `s ∖ W` is a face of the second. So `|s ∩
W| ≤ d_1 + 1` and `|s ∖ W| ≤ d_2 + 1`.

Each facet `s` of a homology sphere has `N + 1` vertices. So `N + 1 = |s ∩ W| + |s ∖ W| ≤ d_1 + d_2
+ 2 ≤ N + 1`, and all inequalities are equalities. As a facet exists, `d_1 + d_2 = N - 1`. Also `Δ`
has dimension `N` and is pure.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F4.Purity

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- Internal (suggested): THEOREM C (a) for one sphere (the body of `completionFacetsProp`). -/
theorem completion_facets_aux [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    IsPure Δ ∧ dim Δ = N ∧ dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 ∧
      ∀ s ∈ facets Δ, ((s ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
        ((s \ W).card : ℤ) = dim (induced Δ Wᶜ) + 1 := by
  have hC := hΔ.1
  have hfac := F2.CsContract.card_facet_of_sphere Δ N hΔ
  have hW : ∀ s ∈ Δ, ((s ∩ W).card : ℤ) ≤ dim (induced Δ W) + 1 := by
    intro s hs
    apply F2.CsContract.card_le_dim_add_one
    rw [F1.Sphere.mem_induced]
    exact ⟨hC.2 s hs _ Finset.inter_subset_left, Finset.inter_subset_right⟩
  have hWc : ∀ s ∈ Δ, ((s \ W).card : ℤ) ≤ dim (induced Δ Wᶜ) + 1 := by
    intro s hs
    apply F2.CsContract.card_le_dim_add_one
    rw [F1.Sphere.mem_induced]
    refine ⟨hC.2 s hs _ Finset.sdiff_subset, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_compl.2 hx.2
  have hsplit : ∀ s : Finset V, ((s ∩ W).card : ℤ) + ((s \ W).card : ℤ) = s.card := by
    intro s
    have := Finset.card_inter_add_card_sdiff s W
    exact_mod_cast this
  obtain ⟨s0, hs0, -, hmax0⟩ := F1.Sphere.exists_maximal Δ ∅ hC.1
  have hs0f : s0 ∈ facets Δ := by
    rw [F1.Glue.mem_facets_iff]
    exact ⟨hs0, fun t ht hst => (hmax0 t ht hst).symm⟩
  have hc0 := hfac s0 hs0f
  have hW0 := hW s0 hs0
  have hWc0 := hWc s0 hs0
  have hsp0 := hsplit s0
  have heq : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 := by omega
  have hdimΔ : dim Δ = N := by
    obtain ⟨t, ht, htc⟩ := F2.CsContract.exists_card_eq_dim_add_one Δ ⟨∅, hC.1⟩
    have h1 := F1.Sphere.sphere_card_le Δ N hΔ t ht
    have h2 := F2.CsContract.card_le_dim_add_one Δ s0 hs0
    omega
  refine ⟨?_, hdimΔ, heq, ?_⟩
  · intro s hs
    have := hfac s hs
    omega
  · intro s hs
    have hsΔ := (F1.Glue.mem_facets_iff.1 hs).1
    have hc := hfac s hs
    have h1 := hW s hsΔ
    have h2 := hWc s hsΔ
    have h3 := hsplit s
    constructor <;> omega

theorem completionFacetsProp [Fintype V] : CompletionFacetsProp V := by
  exact fun Δ N W hΔ hdim => completion_facets_aux Δ N W hΔ hdim

end F4.Purity
