/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Defs
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step4.RelChain
public import Mathlib.Data.Finset.Preimage

@[expose] public section

/-!
# Stellar subdivision and order embeddings

HAND PROOF. `mem_stellar'` lists the faces of the stellar subdivision directly from the definition.
For `stellar_isComplex'` let `t` be a subset of a face. If the face is old, `t` is old and does not
contain `τ`. If the face is `n ∪ α ∪ β` with `α` a proper subset of `τ` and `β` in the link of `τ`,
then for `n ∈ t` the set `t` is `n` with `t ∩ τ` and the rest of `t`; for `n ∉ t` it is a subset of
`α ∪ β`, a face of `Δ` that does not contain `τ`.

The other part moves a complex along an order embedding `f : W → V`. The images of the faces form a
complex `push f K`. As `f` keeps the order, it keeps the signs (`sign_map`), so the chain complexes
of `K` and `push f K` are isomorphic, with equal boundary matrices (`bdMatrix_push`). Links and
stellar subdivisions commute with `push`. So `K` and `push f K` have the same homology, the same
dimension, and they are at the same time homology spheres or Cohen-Macaulay complexes. A complex
with all its vertices in a finite set `S` is the image of a complex on `S` (`exists_pull_aux`). So
statements for finite vertex types apply to all finite complexes. `pushFacts` collects these
statements.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F10.Stellar

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- Internal: membership in a link. -/
theorem mem_link_iff {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (s t : Finset V) :
    t ∈ link Δ s ↔ t ∈ Δ ∧ Disjoint t s ∧ t ∪ s ∈ Δ := by
  unfold link
  exact Finset.mem_filter

/-- Internal: membership in an induced subcomplex. -/
theorem mem_induced_iff {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (A t : Finset V) :
    t ∈ induced Δ A ↔ t ∈ Δ ∧ t ⊆ A := by
  unfold induced
  exact Finset.mem_filter

omit [LinearOrder V] in
/-- Internal: a proper subset is a subset. -/
theorem ssub_sub {α τ : Finset V} (h : α ⊂ τ) : α ⊆ τ :=
  (Finset.ssubset_iff_subset_ne.1 h).1

omit [LinearOrder V] in
/-- Internal: a proper subset does not contain the whole set. -/
theorem ssub_not {α τ : Finset V} (h : α ⊂ τ) (h' : τ ⊆ α) : False :=
  (Finset.ssubset_iff_subset_ne.1 h).2 (Finset.Subset.antisymm (ssub_sub h) h')

theorem mem_stellar' (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (ρ : Finset V) :
    ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β) := by
  unfold stellar
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (h | ⟨⟨a, b⟩, hp, rfl⟩)
    · exact Or.inl h
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
      exact Or.inr ⟨a, Finset.ssubset_iff_subset_ne.2 hp.1, b, hp.2, rfl⟩
  · rintro (h | ⟨a, ha, b, hb, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(a, b), ?_, rfl⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.ssubset_iff_subset_ne.1 ha, hb⟩

theorem stellar_isComplex' (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (hΔ : IsComplex Δ)
    (hτ : τ ∈ Δ) (hne : τ.Nonempty) (hn : ∀ s ∈ Δ, n ∉ s) : IsComplex (stellar Δ τ n) := by
  refine ⟨(mem_stellar' Δ τ n ∅).2 (Or.inl ⟨hΔ.1, fun h => hne.ne_empty (Finset.subset_empty.1 h)⟩),
    fun s hs t hts => ?_⟩
  rw [mem_stellar'] at hs ⊢
  rcases hs with ⟨hs, hτs⟩ | ⟨α, hα, β, hβ, rfl⟩
  · exact Or.inl ⟨hΔ.2 s hs t hts, fun h => hτs (h.trans hts)⟩
  · rw [mem_link_iff] at hβ
    obtain ⟨hβΔ, hβτ, hβτΔ⟩ := hβ
    have hnτ : n ∉ τ := hn τ hτ
    have hαβ : α ∪ β ⊆ β ∪ τ := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_right _ (ssub_sub hα h)
      · exact Finset.mem_union_left _ h
    by_cases hnt : n ∈ t
    · refine Or.inr ⟨t ∩ τ, ?_, (t.erase n) \ τ, ?_, ?_⟩
      · refine Finset.ssubset_of_subset_of_ssubset (fun x hx => ?_) hα
        rw [Finset.mem_inter] at hx
        rcases Finset.mem_insert.1 (hts hx.1) with h | h
        · exact absurd (h ▸ hx.2) hnτ
        · rcases Finset.mem_union.1 h with h | h
          · exact h
          · exact absurd hx.2 (Finset.disjoint_left.1 hβτ h)
      · have hsub : (t.erase n) \ τ ⊆ β := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_erase] at hx
          rcases Finset.mem_insert.1 (hts hx.1.2) with h | h
          · exact absurd h hx.1.1
          · rcases Finset.mem_union.1 h with h | h
            · exact absurd (ssub_sub hα h) hx.2
            · exact h
        rw [mem_link_iff]
        refine ⟨hΔ.2 β hβΔ _ hsub, Finset.sdiff_disjoint, hΔ.2 _ hβτΔ _ ?_⟩
        exact Finset.union_subset_union hsub (Finset.Subset.refl τ)
      · ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_erase]
        by_cases hx : x = n
        · subst hx
          simp [hnt]
        · by_cases hxt : x ∈ τ <;> simp [hx, hxt]
    · have htαβ : t ⊆ α ∪ β := by
        intro x hx
        rcases Finset.mem_insert.1 (hts hx) with h | h
        · exact absurd (h ▸ hx) hnt
        · exact h
      refine Or.inl ⟨hΔ.2 _ hβτΔ _ (htαβ.trans hαβ), fun hτt => ssub_not hα ?_⟩
      intro x hx
      rcases Finset.mem_union.1 (htαβ (hτt hx)) with h | h
      · exact h
      · exact absurd hx (Finset.disjoint_left.1 hβτ h)

/-- Internal (suggested): `sign` is preserved by an order embedding. -/
theorem sign_map {W : Type} [LinearOrder W] (f : W ↪o V) (s : Finset W) (v : W) :
    sign (s.map f.toEmbedding) (f v) = sign s v := by
  unfold sign
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  exact Finset.filter_congr (fun u _ => by simp)

section PushAux

variable {W : Type} [LinearOrder W]

/-- Internal: membership in `push f K`. -/
theorem mem_push_iff (f : W ↪o V) (K : Finset (Finset W)) (t : Finset V) :
    t ∈ push f K ↔ ∃ s ∈ K, s.map f.toEmbedding = t := by
  unfold push
  exact Finset.mem_image

/-- Internal: `f(s) ∈ push f K ↔ s ∈ K`. -/
theorem map_mem_push_iff (f : W ↪o V) (K : Finset (Finset W)) (s : Finset W) :
    s.map f.toEmbedding ∈ push f K ↔ s ∈ K := by
  rw [mem_push_iff]
  constructor
  · rintro ⟨s', hs', h⟩
    rw [Finset.map_inj] at h
    exact h ▸ hs'
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- Internal: `push` preserves and reflects being a complex. -/
theorem push_isComplex_iff (f : W ↪o V) (K : Finset (Finset W)) :
    IsComplex (push f K) ↔ IsComplex K := by
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨(map_mem_push_iff f K ∅).1 (by rw [Finset.map_empty]; exact h0), fun s hs t hts => ?_⟩
    exact (map_mem_push_iff f K t).1
      (hd _ ((map_mem_push_iff f K s).2 hs) _ (Finset.map_subset_map.2 hts))
  · rintro ⟨h0, hd⟩
    refine ⟨by rw [← Finset.map_empty f.toEmbedding]; exact (map_mem_push_iff f K ∅).2 h0,
      fun s' hs' t ht => ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K s').1 hs'
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 ht
    exact (map_mem_push_iff f K u).2 (hd s hs u hu)

/-- Internal: the link of `f(s)` in `push f K` is the push of the link of `s` in `K`. -/
theorem push_link_eq (f : W ↪o V) (K : Finset (Finset W)) (s : Finset W) :
    link (push f K) (s.map f.toEmbedding) = push f (link K s) := by
  ext u
  rw [mem_link_iff]
  constructor
  · rintro ⟨hu, hd, hun⟩
    obtain ⟨t, ht, rfl⟩ := (mem_push_iff f K u).1 hu
    rw [Finset.disjoint_map] at hd
    rw [← Finset.map_union, map_mem_push_iff] at hun
    exact (mem_push_iff f _ _).2 ⟨t, (mem_link_iff K s t).2 ⟨ht, hd, hun⟩, rfl⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := (mem_push_iff f _ u).1 hu
    rw [mem_link_iff] at ht
    refine ⟨(map_mem_push_iff f K t).2 ht.1, (Finset.disjoint_map _).2 ht.2.1, ?_⟩
    rw [← Finset.map_union, map_mem_push_iff]
    exact ht.2.2

/-- Internal: the image of an `n`-face is an `n`-face of the push. -/
theorem map_mem_faces_push (f : W ↪o V) {K : Finset (Finset W)} {n : ℤ} {s : Finset W}
    (hs : s ∈ faces K n) : s.map f.toEmbedding ∈ faces (push f K) n := by
  unfold faces at hs ⊢
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨(map_mem_push_iff f K s).2 hs.1, by rw [Finset.card_map]; exact hs.2⟩

/-- Internal: the faces of dimension `n` of `K` and of `push f K` correspond by `s ↦ f(s)`. -/
noncomputable def pfaceEquiv (f : W ↪o V) (K : Finset (Finset W)) (n : ℤ) :
    faces K n ≃ faces (push f K) n :=
  Equiv.ofBijective (fun s => ⟨(s : Finset W).map f.toEmbedding, map_mem_faces_push f s.2⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (Finset.map_inj.1 (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      have ht' := ht
      unfold faces at ht'
      rw [Finset.mem_filter] at ht'
      obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K t).1 ht'.1
      refine ⟨⟨s, ?_⟩, rfl⟩
      unfold faces
      rw [Finset.mem_filter]
      exact ⟨hs, by rw [Finset.card_map] at ht'; exact ht'.2⟩)

/-- Internal: the chain isomorphism `c ↦ c ∘ φ_n` (no sign twist: `f` preserves the order). -/
noncomputable def pchainEquiv (f : W ↪o V) (K : Finset (Finset W)) (n : ℤ) :
    Chains (push f K) n ≃ₗ[ℤ] Chains K n where
  toFun c s := c (pfaceEquiv f K n s)
  invFun d t := d ((pfaceEquiv f K n).symm t)
  map_add' c d := rfl
  map_smul' r c := rfl
  left_inv c := by
    funext t
    simp only [Equiv.apply_symm_apply]
  right_inv d := by
    funext s
    simp only [Equiv.symm_apply_apply]

/-- Internal: the boundary-matrix sum for `f(S)`, `f(T)` equals the one for `S`, `T`. -/
theorem bdSum_map (f : W ↪o V) (S T : Finset W) :
    (∑ v ∈ S.map f.toEmbedding,
        if (S.map f.toEmbedding).erase v = T.map f.toEmbedding then sign (S.map f.toEmbedding) v
        else 0) =
      ∑ v ∈ S, if S.erase v = T then sign S v else 0 := by
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← Finset.map_erase, Finset.map_inj]
  split_ifs
  · exact sign_map f S v
  · rfl

/-- Internal: the boundary matrix of `push f K` at `(f t, f s)` is that of `K` at `(t, s)`. -/
theorem bdMatrix_push (f : W ↪o V) (K : Finset (Finset W)) (m n : ℤ) (t : faces K n)
    (s : faces K m) :
    bdMatrix (push f K) m n (pfaceEquiv f K n t) (pfaceEquiv f K m s) = bdMatrix K m n t s := by
  unfold bdMatrix
  exact bdSum_map f (s : Finset W) (t : Finset W)

/-- Internal: the chain isomorphism commutes with the boundary, in every pair of degrees. -/
theorem bd_pchainEquiv (f : W ↪o V) (K : Finset (Finset W)) (m n : ℤ) (x : Chains (push f K) m) :
    pchainEquiv f K n (bd (push f K) m n x) = bd K m n (pchainEquiv f K m x) := by
  funext t
  show bd (push f K) m n x (pfaceEquiv f K n t) = _
  rw [F4.RelChain.bd_apply_sum, F4.RelChain.bd_apply_sum, ← (pfaceEquiv f K m).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [bdMatrix_push]
  rfl

/-- Internal: `push` preserves reduced homology, for every Finset `K`. -/
theorem push_homology_equiv (f : W ↪o V) (K : Finset (Finset W)) (i : ℤ) :
    Nonempty (homology (push f K) i ≃ₗ[ℤ] homology K i) :=
  F4.RelChain.homologyLike_equiv _ _ _ _ (pchainEquiv f K (i + 1)) (pchainEquiv f K i)
    (pchainEquiv f K (i - 1)) (fun x => bd_pchainEquiv f K (i + 1) i x)
    (fun y => bd_pchainEquiv f K i (i - 1) y)

/-- Internal: `push` preserves the dimension. -/
theorem dim_push (f : W ↪o V) (K : Finset (Finset W)) : dim (push f K) = dim K := by
  have h : (push f K).sup Finset.card = K.sup Finset.card := by
    unfold push
    rw [Finset.sup_image]
    exact Finset.sup_congr rfl (fun s _ => Finset.card_map _)
  unfold dim
  rw [h]

/-- Internal: `push` preserves and reflects being a homology sphere. -/
theorem push_isHomologySphere_iff (f : W ↪o V) (K : Finset (Finset W)) (d : ℤ) :
    IsHomologySphere (push f K) d ↔ IsHomologySphere K d := by
  unfold IsHomologySphere
  rw [push_isComplex_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h s hs i
    have h' := h _ ((map_mem_push_iff f K s).2 hs) i
    rw [Finset.card_map, push_link_eq] at h'
    obtain ⟨e⟩ := push_homology_equiv f (link K s) i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨g⟩ := h'.1 hi
      exact ⟨e.symm.trans g⟩
    · have := h'.2 hi
      exact e.symm.toEquiv.subsingleton
  · intro h s' hs' i
    obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K s').1 hs'
    rw [Finset.card_map, push_link_eq]
    obtain ⟨e⟩ := push_homology_equiv f (link K s) i
    have h' := h s hs i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨g⟩ := h'.1 hi
      exact ⟨e.trans g⟩
    · have := h'.2 hi
      exact e.toEquiv.subsingleton

/-- Internal: `push` preserves and reflects the Cohen-Macaulay property. -/
theorem push_isCM_iff (f : W ↪o V) (K : Finset (Finset W)) : IsCM (push f K) ↔ IsCM K := by
  unfold IsCM
  rw [push_isComplex_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h s hs i hi
    have h' := h _ ((map_mem_push_iff f K s).2 hs) i
    rw [push_link_eq, dim_push] at h'
    obtain ⟨e⟩ := push_homology_equiv f (link K s) i
    have := h' hi
    exact e.symm.toEquiv.subsingleton
  · intro h s' hs' i hi
    obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K s').1 hs'
    rw [push_link_eq, dim_push] at hi
    rw [push_link_eq]
    obtain ⟨e⟩ := push_homology_equiv f (link K s) i
    have := h s hs i hi
    exact e.toEquiv.subsingleton

/-- Internal: `push` commutes with stellar subdivision. -/
theorem push_stellar_eq (f : W ↪o V) (K : Finset (Finset W)) (τ : Finset W) (m : W) :
    stellar (push f K) (τ.map f.toEmbedding) (f m) = push f (stellar K τ m) := by
  ext ρ
  rw [mem_stellar', push_link_eq]
  constructor
  · rintro (⟨hρ, hτρ⟩ | ⟨α, hα, β, hβ, rfl⟩)
    · obtain ⟨t, ht, rfl⟩ := (mem_push_iff f K ρ).1 hρ
      exact (map_mem_push_iff f _ t).2
        ((mem_stellar' K τ m t).2 (Or.inl ⟨ht, fun h => hτρ (Finset.map_subset_map.2 h)⟩))
    · obtain ⟨α', -, rfl⟩ := Finset.subset_map_iff.1 (ssub_sub hα)
      obtain ⟨β', hβ', rfl⟩ := (mem_push_iff f _ β).1 hβ
      have hins : insert (f m) (α'.map f.toEmbedding ∪ β'.map f.toEmbedding) =
          (insert m (α' ∪ β')).map f.toEmbedding := by
        rw [Finset.map_insert, Finset.map_union]
        rfl
      rw [hins, map_mem_push_iff, mem_stellar']
      exact Or.inr ⟨α', Finset.map_ssubset_map.1 hα, β', hβ', rfl⟩
  · intro hρ
    obtain ⟨s, hs, rfl⟩ := (mem_push_iff f _ ρ).1 hρ
    rcases (mem_stellar' K τ m s).1 hs with ⟨hs, hτs⟩ | ⟨α, hα, β, hβ, rfl⟩
    · exact Or.inl ⟨(map_mem_push_iff f K s).2 hs, fun h => hτs (Finset.map_subset_map.1 h)⟩
    · refine Or.inr ⟨α.map f.toEmbedding, Finset.map_ssubset_map.2 hα, β.map f.toEmbedding,
        (map_mem_push_iff f _ β).2 hβ, ?_⟩
      rw [Finset.map_insert, Finset.map_union]
      rfl

end PushAux

/-- Internal: every complex with its vertices in `S` is a push from `{x // x ∈ S}`. -/
theorem exists_pull_aux (Δ : Finset (Finset V)) (S : Finset V) (hS : ∀ s ∈ Δ, s ⊆ S) :
    ∃ K : Finset (Finset {x // x ∈ S}), push (OrderEmbedding.subtype (fun x => x ∈ S)) K = Δ := by
  refine ⟨Δ.image (fun s => s.subtype (fun x => x ∈ S)), ?_⟩
  unfold push
  rw [Finset.image_image]
  refine (Finset.image_congr fun s hs => ?_).trans Finset.image_id
  have he : (OrderEmbedding.subtype (fun x => x ∈ S)).toEmbedding =
      Function.Embedding.subtype (fun x => x ∈ S) := rfl
  simp only [Function.comp_apply, id_eq]
  rw [he, Finset.subtype_map, Finset.filter_true_of_mem (hS s hs)]

theorem pushFacts : PushFacts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W V _ _ f K
    exact push_isComplex_iff f K
  · intro W V _ _ f K s
    exact push_link_eq f K s
  · intro W V _ _ f K i
    exact push_homology_equiv f K i
  · intro W V _ _ f K d
    exact push_isHomologySphere_iff f K d
  · intro W V _ _ f K
    exact push_isCM_iff f K
  · intro W V _ _ f K τ m
    exact push_stellar_eq f K τ m
  · intro V _ Δ S hS
    exact exists_pull_aux Δ S hS

end F10.Stellar
