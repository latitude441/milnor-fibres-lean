/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.LinkStar

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialComplex/Pure.lean). -/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} {K : PreAbstractSimplicialComplex ι} {n : ℕ} {σ : Finset ι}

/-- A complex is pure of dimension `n` when every face extends to a face with `n + 1`
vertices. The void complex satisfies this condition in every dimension. -/
def IsPure (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∀ ⦃σ⦄, σ ∈ K → ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = n + 1

/-- The coface characterization of purity. -/
theorem isPure_iff : IsPure K n ↔ ∀ σ ∈ K, ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = n + 1 :=
  ⟨fun h _ hσ => h hσ, fun h _ hσ => h _ hσ⟩

/-- Every face of a pure `n`-complex has at most `n + 1` vertices. -/
theorem IsPure.card_le (h : IsPure K n) (hσ : σ ∈ K) : σ.card ≤ n + 1 := by
  obtain ⟨τ, -, hστ, hτ⟩ := h hσ
  exact hτ ▸ card_le_card hστ

/-- Injective relabeling preserves and reflects purity, including for infinite vertex types. -/
@[simp]
theorem isPure_map_iff [DecidableEq κ] (f : ι → κ) (hf : Function.Injective f) :
    IsPure (K.map f) n ↔ IsPure K n := by
  constructor
  · intro h σ hσ
    obtain ⟨ω, hω, hσω, hcard⟩ := h (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hω
    refine ⟨τ, hτ, (image_subset_image_iff hf).mp hσω, ?_⟩
    rwa [card_image_iff.mpr hf.injOn] at hcard
  · intro h ω hω
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hω
    obtain ⟨τ, hτ, hστ, hcard⟩ := h hσ
    exact ⟨τ.image f, mem_map_iff.mpr ⟨τ, hτ, rfl⟩,
      image_subset_image hστ, by rwa [card_image_iff.mpr hf.injOn]⟩

end PreAbstractSimplicialComplex
