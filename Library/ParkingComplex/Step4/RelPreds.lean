/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step4.Defs
public import Library.ParkingComplex.Step1.Main

@[expose] public section

/-!
# Properties of complexes do not change when the vertices get new names

HAND PROOF. Let `e` be a bijection of the vertex sets, and let `e(Δ)` be the set of the images of
the faces of `Δ`. A set `e(s)` is in `e(Δ)` exactly when `s ∈ Δ`, and each set of new vertices is
some `e(s)`. So `e(Δ)` is a complex exactly when `Δ` is, both have the same dimension, and the link
of `e(s)` in `e(Δ)` is the image of the link of `s`. With the hypothesis that the homology groups of
a complex and of its image are isomorphic (proved in another file), the condition on the homology of
the links also agrees; so `e(Δ)` is Cohen-Macaulay exactly when `Δ` is.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F4.RelPreds

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V V' : Type*} [LinearOrder V] [LinearOrder V'] (e : V ≃ V')

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal: `e⁻¹(e(s)) = s`. -/
theorem map_symm_map (s : Finset V) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext x
  simp [Finset.mem_map_equiv]

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal: `e(e⁻¹(t)) = t`. -/
theorem map_map_symm (t : Finset V') :
    (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
  ext x
  simp [Finset.mem_map_equiv]

omit [LinearOrder V] in
/-- Internal (suggested): membership in a relabelled complex. -/
theorem mem_relabel (Δ : Finset (Finset V)) (t : Finset V') :
    t ∈ relabel e Δ ↔ t.map e.symm.toEmbedding ∈ Δ := by
  unfold relabel
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rwa [map_symm_map]
  · intro h
    exact ⟨_, h, map_map_symm e t⟩

omit [LinearOrder V] in
/-- Internal: `e(s) ∈ e(Δ) ↔ s ∈ Δ`. -/
theorem mem_relabel_map (Δ : Finset (Finset V)) (s : Finset V) :
    s.map e.toEmbedding ∈ relabel e Δ ↔ s ∈ Δ := by
  rw [mem_relabel, map_symm_map]

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal: two complexes on `V'` are equal once they agree on every `e(s)`. -/
theorem relabel_ext {Δ₁ Δ₂ : Finset (Finset V')}
    (h : ∀ s : Finset V, s.map e.toEmbedding ∈ Δ₁ ↔ s.map e.toEmbedding ∈ Δ₂) : Δ₁ = Δ₂ := by
  ext t
  have := h (t.map e.symm.toEmbedding)
  rwa [map_map_symm] at this

theorem relabel_isComplex' (Δ : Finset (Finset V)) : IsComplex (relabel e Δ) ↔ IsComplex Δ := by
  unfold IsComplex
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun s hs t hts => ?_⟩
    · rw [mem_relabel] at h0
      simpa using h0
    · rw [← mem_relabel_map e]
      exact h1 _ ((mem_relabel_map e Δ s).2 hs) _ (Finset.map_subset_map.2 hts)
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun s hs t hts => ?_⟩
    · rw [mem_relabel]
      simpa using h0
    · rw [mem_relabel] at hs ⊢
      exact h1 _ hs _ (Finset.map_subset_map.2 hts)

theorem relabel_dim' (Δ : Finset (Finset V)) : dim (relabel e Δ) = dim Δ := by
  have h : (Finset.card ∘ Finset.map e.toEmbedding : Finset V → ℕ) = Finset.card := by
    funext s
    simp [Finset.card_map]
  unfold dim relabel
  rw [Finset.sup_image, h]

theorem relabel_link' (Δ : Finset (Finset V)) (s : Finset V) :
    link (relabel e Δ) (s.map e.toEmbedding) = relabel e (link Δ s) := by
  apply relabel_ext e
  intro t
  rw [F1.Glue.mem_link_iff, mem_relabel_map, mem_relabel_map, F1.Glue.mem_link_iff,
    Finset.disjoint_map, ← Finset.map_union, mem_relabel_map]

/-- Internal: a vanishing group transfers along relabelling. -/
theorem subsingleton_homology_iff (hH : RelHomologyProp V V') (Δ : Finset (Finset V)) (i : ℤ) :
    Subsingleton (homology (relabel e Δ) i) ↔ Subsingleton (homology Δ i) := by
  obtain ⟨φ⟩ := hH e Δ i
  exact ⟨fun h => @Equiv.subsingleton _ _ φ.toEquiv h,
    fun h => @Equiv.subsingleton _ _ φ.symm.toEquiv h⟩

theorem relabel_isCM' (hH : RelHomologyProp V V') (Δ : Finset (Finset V)) :
    IsCM (relabel e Δ) ↔ IsCM Δ := by
  unfold IsCM
  rw [relabel_isComplex']
  refine and_congr Iff.rfl ?_
  constructor
  · intro h s hs i hi
    have := h (s.map e.toEmbedding) ((mem_relabel_map e Δ s).2 hs) i
    rw [relabel_link', relabel_dim', subsingleton_homology_iff e hH] at this
    exact this hi
  · intro h t ht i hi
    rw [mem_relabel] at ht
    rw [← map_map_symm e t] at hi ⊢
    rw [relabel_link', relabel_dim'] at hi
    rw [relabel_link', subsingleton_homology_iff e hH]
    exact h _ ht i hi

end F4.RelPreds
