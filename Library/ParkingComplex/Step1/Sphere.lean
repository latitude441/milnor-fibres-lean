/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs

@[expose] public section

/-!
# Links in a homology sphere

HAND PROOF. A complex `Δ` is a homology `d`-sphere if the link of each face `s` has `H~_i = ℤ` for
`i = d - |s|` and `H~_i = 0` for the other `i`. The link of `t` in the link of `s` is the link of `s
∪ t` (`link_link`), so the link of a face `s` is a homology `(d - |s|)`-sphere (`sphere_link`).
Links and induced subcomplexes commute for `s ⊆ W` (`link_induced`).

Size of the facets: the link of a maximal face `t` is `{∅}`, and `H~_{-1}({∅}) = ℤ` is not `0`. So
`-1 = d - |t|`, that is, `|t| = d + 1` (`card_maximal`). Each face is in a maximal face. So each
face has at most `d + 1` vertices and is in a face with exactly `d + 1` vertices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Sphere

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

theorem mem_link (Δ : Finset (Finset V)) (s t : Finset V) :
    t ∈ link Δ s ↔ t ∈ Δ ∧ Disjoint t s ∧ t ∪ s ∈ Δ := by
  simp [link]

theorem mem_induced (Δ : Finset (Finset V)) (A t : Finset V) :
    t ∈ induced Δ A ↔ t ∈ Δ ∧ t ⊆ A := by
  simp [induced]

omit [LinearOrder V] in
theorem mem_faces (Δ : Finset (Finset V)) (n : ℤ) (s : Finset V) :
    s ∈ faces Δ n ↔ s ∈ Δ ∧ (s.card : ℤ) = n + 1 := by
  simp [faces]

/-- No faces below dimension `-1`. -/
theorem isEmpty_faces_of_lt (Δ : Finset (Finset V)) (n : ℤ) (hn : n < -1) : IsEmpty (faces Δ n) :=
  ⟨fun ⟨s, hs⟩ => by rw [mem_faces] at hs; omega⟩

@[instance_reducible] def uniqueFacesEmpty : Unique (faces ({∅} : Finset (Finset V)) (-1)) where
  default := ⟨∅, by simp [faces]⟩
  uniq := by
    rintro ⟨s, hs⟩
    simp [faces] at hs
    simp [hs]

attribute [local instance] uniqueFacesEmpty

theorem homology_empty_neg1 : Nonempty (homology ({∅} : Finset (Finset V)) (-1) ≃ₗ[ℤ] ℤ) := by
  set K : Finset (Finset V) := {∅}
  have : IsEmpty (faces K (-1 - 1)) := isEmpty_faces_of_lt K _ (by norm_num)
  have : IsEmpty (faces K 0) := ⟨fun ⟨s, hs⟩ => by simp [K, faces] at hs; simp [hs.1] at hs⟩
  have hker : LinearMap.ker (bd K (-1) (-1 - 1)) = ⊤ := by
    ext c; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]; funext x; exact isEmptyElim x
  have hbot : (LinearMap.range (bd K (-1 + 1) (-1))).comap (LinearMap.ker (bd K (-1) (-1 - 1))).subtype = ⊥ := by
    ext ⟨c, hc⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      show c = 0
      have h1 : IsEmpty (faces K (-1 + 1)) :=
        ⟨fun ⟨s, hs⟩ => by simp [K, faces] at hs; simp [hs.1] at hs⟩
      have : y = 0 := by funext x; exact isEmptyElim x
      rw [← hy, this, map_zero]
    · intro h
      refine ⟨0, ?_⟩
      have := congrArg Subtype.val h
      simp at this
      simp [this]
  exact ⟨(Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofTop _ hker).trans (LinearEquiv.funUnique (faces K (-1)) ℤ ℤ))⟩

theorem homology_empty_neg1_not_subsingleton :
    ¬ Subsingleton (homology ({∅} : Finset (Finset V)) (-1)) := by
  intro h
  obtain ⟨e⟩ := homology_empty_neg1 (V := V)
  have h1 : e.symm 1 = e.symm 0 := Subsingleton.elim _ _
  exact one_ne_zero (e.symm.injective h1)

theorem isComplex_link (Δ : Finset (Finset V)) (s : Finset V) (hΔ : IsComplex Δ) (hs : s ∈ Δ) :
    IsComplex (link Δ s) := by
  refine ⟨?_, ?_⟩
  · rw [mem_link]
    exact ⟨hΔ.1, Finset.disjoint_empty_left s, by rw [Finset.empty_union]; exact hs⟩
  · intro t ht u hu
    rw [mem_link] at ht ⊢
    exact ⟨hΔ.2 t ht.1 u hu, Finset.disjoint_of_subset_left hu ht.2.1,
      hΔ.2 _ ht.2.2 _ (Finset.union_subset_union hu (subset_refl s))⟩

theorem isComplex_induced (Δ : Finset (Finset V)) (A : Finset V) (hΔ : IsComplex Δ) :
    IsComplex (induced Δ A) := by
  refine ⟨?_, ?_⟩
  · rw [mem_induced]
    exact ⟨hΔ.1, Finset.empty_subset A⟩
  · intro t ht u hu
    rw [mem_induced] at ht ⊢
    exact ⟨hΔ.2 t ht.1 u hu, hu.trans ht.2⟩

theorem link_empty (Δ : Finset (Finset V)) : link Δ ∅ = Δ := by
  ext s; simp [link]

theorem link_link (Δ : Finset (Finset V)) (s t : Finset V) (hΔ : IsComplex Δ) (ht : t ∈ link Δ s) :
    link (link Δ s) t = link Δ (s ∪ t) := by
  rw [mem_link] at ht
  obtain ⟨_, hts, _⟩ := ht
  have e : ∀ u : Finset V, u ∪ t ∪ s = u ∪ (s ∪ t) := fun u => by
    rw [Finset.union_assoc, Finset.union_comm t s]
  ext u
  simp only [mem_link]
  constructor
  · rintro ⟨⟨huΔ, hus, _⟩, hut, ⟨_, _, hutsΔ⟩⟩
    exact ⟨huΔ, Finset.disjoint_union_right.2 ⟨hus, hut⟩, (e u) ▸ hutsΔ⟩
  · rintro ⟨huΔ, hust, hustΔ⟩
    have hus : Disjoint u s := Finset.disjoint_of_subset_right Finset.subset_union_left hust
    have hut : Disjoint u t := Finset.disjoint_of_subset_right Finset.subset_union_right hust
    refine ⟨⟨huΔ, hus, hΔ.2 _ hustΔ _ ?_⟩, hut, ⟨hΔ.2 _ hustΔ _ ?_,
      Finset.disjoint_union_left.2 ⟨hus, hts⟩, (e u).symm ▸ hustΔ⟩⟩
    · exact Finset.union_subset_union (subset_refl u) Finset.subset_union_left
    · exact Finset.union_subset_union (subset_refl u) Finset.subset_union_right

theorem link_induced (Δ : Finset (Finset V)) (W s : Finset V) (hs : s ⊆ W) :
    link (induced Δ W) s = induced (link Δ s) W := by
  ext t
  simp only [mem_link, mem_induced]
  constructor
  · rintro ⟨⟨htΔ, htW⟩, hts, htsΔ, _⟩
    exact ⟨⟨htΔ, hts, htsΔ⟩, htW⟩
  · rintro ⟨⟨htΔ, hts, htsΔ⟩, htW⟩
    exact ⟨⟨htΔ, htW⟩, hts, htsΔ, Finset.union_subset htW hs⟩

theorem sphere_link (Δ : Finset (Finset V)) (d : ℤ) (s : Finset V) (hΔ : IsHomologySphere Δ d)
    (hs : s ∈ Δ) : IsHomologySphere (link Δ s) (d - s.card) := by
  refine ⟨isComplex_link Δ s hΔ.1 hs, ?_⟩
  intro t ht i
  have hst := (mem_link Δ s t).1 ht
  rw [link_link Δ s t hΔ.1 ht]
  have hmem : s ∪ t ∈ Δ := by rw [Finset.union_comm]; exact hst.2.2
  have hcard : ((s ∪ t).card : ℤ) = s.card + t.card := by
    rw [Finset.card_union_of_disjoint hst.2.1.symm]; push_cast; ring
  have key := hΔ.2 (s ∪ t) hmem i
  rw [hcard] at key
  have e : d - (s.card : ℤ) - (t.card : ℤ) = d - ((s.card : ℤ) + (t.card : ℤ)) := by ring
  rw [e]
  exact key

/-- Every face lies in a face that is maximal in `Δ`. -/
theorem exists_maximal (Δ : Finset (Finset V)) (s : Finset V) (hs : s ∈ Δ) :
    ∃ t ∈ Δ, s ⊆ t ∧ ∀ u ∈ Δ, t ⊆ u → u = t := by
  obtain ⟨t, ht, hmax⟩ :=
    Finset.exists_max_image (Δ.filter (fun u => s ⊆ u)) Finset.card
      ⟨s, Finset.mem_filter.2 ⟨hs, subset_refl s⟩⟩
  rw [Finset.mem_filter] at ht
  refine ⟨t, ht.1, ht.2, fun u hu htu => ?_⟩
  have hle := hmax u (Finset.mem_filter.2 ⟨hu, ht.2.trans htu⟩)
  exact (Finset.eq_of_subset_of_card_le htu hle).symm

/-- The link of a maximal face is `{∅}`. -/
theorem link_maximal (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (t : Finset V) (ht : t ∈ Δ)
    (hmax : ∀ u ∈ Δ, t ⊆ u → u = t) : link Δ t = {∅} := by
  ext u
  rw [mem_link, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hut, hutΔ⟩
    have h1 : u ∪ t = t := hmax _ hutΔ Finset.subset_union_right
    have h2 : u ⊆ t := fun x hx => by rw [← h1]; exact Finset.mem_union_left t hx
    exact Finset.subset_empty.1 (fun x hx => absurd (h2 hx) (Finset.disjoint_left.1 hut hx))
  · rintro rfl
    exact ⟨hΔ.1, Finset.disjoint_empty_left t, by rw [Finset.empty_union]; exact ht⟩

/-- A maximal face of a homology `d`-sphere has `d + 1` vertices. -/
theorem card_maximal (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) (t : Finset V)
    (ht : t ∈ Δ) (hmax : ∀ u ∈ Δ, t ⊆ u → u = t) : (t.card : ℤ) = d + 1 := by
  have hl := link_maximal Δ hΔ.1 t ht hmax
  by_contra hne
  have hsub := (hΔ.2 t ht (-1)).2 (by omega)
  rw [hl] at hsub
  exact homology_empty_neg1_not_subsingleton hsub

theorem sphere_card_le (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) :
    ∀ s ∈ Δ, (s.card : ℤ) ≤ d + 1 := by
  intro s hs
  obtain ⟨t, ht, hst, hmax⟩ := exists_maximal Δ s hs
  have h1 := card_maximal Δ d hΔ t ht hmax
  have h2 := Finset.card_le_card hst
  omega

theorem sphere_facet (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) :
    ∀ s ∈ Δ, ∃ F ∈ Δ, s ⊆ F ∧ (F.card : ℤ) = d + 1 := by
  intro s hs
  obtain ⟨t, ht, hst, hmax⟩ := exists_maximal Δ s hs
  exact ⟨t, ht, hst, card_maximal Δ d hΔ t ht hmax⟩

variable [Fintype V]

theorem sphereFacts : SphereFacts V :=
  ⟨isComplex_link, isComplex_induced, link_empty, link_link, link_induced, sphere_link,
    sphere_card_le, sphere_facet⟩

end F1.Sphere
