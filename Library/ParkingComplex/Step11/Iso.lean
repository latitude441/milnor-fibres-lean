/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step11.Defs
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step4.RelPreds
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step1.Sphere

@[expose] public section

/-!
# Isomorphisms of simplicial complexes

HAND PROOF. A simplicial isomorphism `X ≅ Y` is a bijection of the vertices that carries faces to
faces in both directions. Each complex `X` is the image of a complex `res X` on its own set of
vertices (`push_res`), under an embedding that keeps the order. In this form an isomorphism is a
relabelling: `X ≅ Y` holds exactly when some bijection `e` of the vertex sets carries `res X` to
`res Y` (`isSimpIsoMap_iff_relabel`).

So the relation is symmetric and transitive, by the inverse and the composition of bijections, and
an injective map of vertices gives an isomorphism onto the image (`simpIso_image`); reflexivity is
the case of the identity. Homology, dimension, the property of being a complex and the
Cohen-Macaulay property do not change under an order embedding or under a relabelling, so they do
not change under an isomorphism. The link of a face `s` of `X` and the link of its image in `Y` are
both isomorphic to the link in `res X`, so they are isomorphic (`link_map_of_map`). `siFacts`
collects these statements.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F11.Iso

open F1 F11

attribute [local instance high] Finset.decidableDforallFinset

variable {V W : Type} [LinearOrder V] [LinearOrder W]

/-- Internal (suggested): the restriction of `X` to its vertex subtype (faces not inside `verts X` lose their
non-vertices; for a complex there are none). -/
def res (X : Finset (Finset V)) : Finset (Finset (verts X)) :=
  X.image (fun s => s.subtype (· ∈ verts X))

/-- Internal: `v` is a vertex of `X` iff `{v}` is a face. -/
theorem mem_verts (X : Finset (Finset V)) (v : V) : v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

/-- Internal (suggested): every face of a complex is a set of vertices. -/
theorem subset_verts_of_isComplex (X : Finset (Finset V)) (hX : IsComplex X) : ∀ s ∈ X, s ⊆ verts X := by
  intro s hs v hv
  exact (mem_verts X v).2 (hX.2 s hs {v} (Finset.singleton_subset_iff.2 hv))

omit [LinearOrder V] in
/-- Internal: a subset of `S`, moved to the subtype and back. -/
theorem map_subtype_of_subset [DecidableEq V] {S s : Finset V} (h : s ⊆ S) :
    (s.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = s :=
  Finset.subtype_map_of_mem (fun _ hx => h hx)

omit [LinearOrder V] in
/-- Internal: a set of elements of the subtype, moved to the base type and back. -/
theorem subtype_map_sub [DecidableEq V] {S : Finset V} (w : Finset S) :
    (w.map (Function.Embedding.subtype (· ∈ S))).subtype (· ∈ S) = w := by
  ext x
  simp [Finset.mem_subtype]

/-- Internal: membership in the restriction. -/
theorem mem_res (X : Finset (Finset V)) (hX : ∀ s ∈ X, s ⊆ verts X) (w : Finset (verts X)) :
    w ∈ res X ↔ w.map (Function.Embedding.subtype (· ∈ verts X)) ∈ X := by
  unfold res
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [map_subtype_of_subset (hX t ht)]
    exact ht
  · intro h
    exact ⟨_, h, subtype_map_sub w⟩

/-- Internal (suggested): `X` is the push of its restriction along the subtype order embedding. -/
theorem push_res (X : Finset (Finset V)) (hX : ∀ s ∈ X, s ⊆ verts X) :
    F10.push (OrderEmbedding.subtype (fun x => x ∈ verts X)) (res X) = X := by
  ext t
  rw [F10.Stellar.mem_push_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_res X hX w).1 hw
  · intro ht
    refine ⟨t.subtype (· ∈ verts X), (mem_res X hX _).2 ?_, map_subtype_of_subset (hX t ht)⟩
    rw [map_subtype_of_subset (hX t ht)]
    exact ht

/-- Internal (suggested): a simplicial isomorphism map is a relabelling of the restrictions. -/
theorem isSimpIsoMap_iff_relabel (X : Finset (Finset V)) (Y : Finset (Finset W)) (e : verts X ≃ verts Y) :
    IsSimpIsoMap X Y e ↔
      (∀ s ∈ X, s ⊆ verts X) ∧ (∀ t ∈ Y, t ⊆ verts Y) ∧ F4.relabel e (res X) = res Y := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, F4.RelPreds.relabel_ext e (fun s => ?_)⟩
    rw [F4.RelPreds.mem_relabel_map, mem_res X h1, mem_res Y h2]
    exact h3 s
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s => ?_⟩
    rw [← mem_res X h1, ← mem_res Y h2, ← h3, F4.RelPreds.mem_relabel_map]

/-- Internal: relabelling back. -/
theorem relabel_symm_relabel {A B : Type} [LinearOrder A] [LinearOrder B] (e : A ≃ B)
    (K : Finset (Finset A)) : F4.relabel e.symm (F4.relabel e K) = K := by
  ext t
  rw [F4.RelPreds.mem_relabel, Equiv.symm_symm, F4.RelPreds.mem_relabel_map]

/-- Internal: relabelling twice. -/
theorem relabel_trans {A B C : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C] (e₁ : A ≃ B)
    (e₂ : B ≃ C) (K : Finset (Finset A)) :
    F4.relabel (e₁.trans e₂) K = F4.relabel e₂ (F4.relabel e₁ K) := by
  unfold F4.relabel
  rw [Finset.image_image]
  congr 1
  funext s
  rw [Function.comp_apply, Finset.map_map]
  rfl

/-- Internal: symmetry. -/
theorem simpIso_symm (X : Finset (Finset V)) (Y : Finset (Finset W)) : SimpIso X Y → SimpIso Y X := by
  rintro ⟨e, he⟩
  obtain ⟨h1, h2, h3⟩ := (isSimpIsoMap_iff_relabel X Y e).1 he
  exact ⟨e.symm, (isSimpIsoMap_iff_relabel Y X e.symm).2 ⟨h2, h1, by rw [← h3, relabel_symm_relabel]⟩⟩

/-- Internal: transitivity. -/
theorem simpIso_trans {U : Type} [LinearOrder U] {X : Finset (Finset V)} {Y : Finset (Finset W)}
    {Z : Finset (Finset U)} : SimpIso X Y → SimpIso Y Z → SimpIso X Z := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
  obtain ⟨h1, h2, h3⟩ := (isSimpIsoMap_iff_relabel X Y e₁).1 he₁
  obtain ⟨_, h2', h3'⟩ := (isSimpIsoMap_iff_relabel Y Z e₂).1 he₂
  exact ⟨e₁.trans e₂, (isSimpIsoMap_iff_relabel X Z _).2 ⟨h1, h2', by rw [relabel_trans, h3, h3']⟩⟩

/-- Internal: a complex is isomorphic to its image under an injective map of vertex types. -/
theorem simpIso_image (f : V ↪ W) (X : Finset (Finset V)) (hX : IsComplex X) :
    SimpIso X (X.image (Finset.map f)) := by
  have hv : ∀ v : verts X, f v.1 ∈ verts (X.image (Finset.map f)) := by
    intro v
    rw [mem_verts, Finset.mem_image]
    exact ⟨{v.1}, (mem_verts X v.1).1 v.2, by simp⟩
  let g : verts X → verts (X.image (Finset.map f)) := fun v => ⟨f v.1, hv v⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply f.injective
      exact congrArg Subtype.val hab
    · rintro ⟨w, hw⟩
      have hw' := hw
      rw [mem_verts, Finset.mem_image] at hw'
      obtain ⟨u, hu, hue⟩ := hw'
      have hwu : w ∈ u.map f := by
        rw [hue]
        exact Finset.mem_singleton_self w
      obtain ⟨v, hvu, rfl⟩ := Finset.mem_map.1 hwu
      exact ⟨⟨v, (mem_verts X v).2 (hX.2 u hu {v} (Finset.singleton_subset_iff.2 hvu))⟩, rfl⟩
  refine ⟨Equiv.ofBijective g hg, subset_verts_of_isComplex X hX, ?_, fun s => ?_⟩
  · intro t ht x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hx
    exact hv ⟨v, subset_verts_of_isComplex X hX u hu hv'⟩
  · have key : (s.map (Equiv.ofBijective g hg).toEmbedding).map
        (Function.Embedding.subtype (· ∈ verts (X.image (Finset.map f)))) =
        (s.map (Function.Embedding.subtype (· ∈ verts X))).map f := by
      rw [Finset.map_map, Finset.map_map]
      congr 1
    rw [key, Finset.mem_image]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨u, hu, hue⟩
      rwa [Finset.map_injective f hue] at hu

/-- Internal: reflexivity. -/
theorem simpIso_refl (X : Finset (Finset V)) (hX : IsComplex X) : SimpIso X X := by
  have h := simpIso_image (Function.Embedding.refl V) X hX
  have he : X.image (Finset.map (Function.Embedding.refl V)) = X := by
    rw [← Finset.image_id (s := X)]
    rw [Finset.image_image]
    congr 1
    funext s
    exact Finset.map_refl
  rwa [he] at h

/-- Internal: `IsSimpIsoMap` maps faces onto faces, preserving cardinality. -/
theorem faces_onto_of_map (X : Finset (Finset V)) (Y : Finset (Finset W)) (e : verts X ≃ verts Y)
    (he : IsSimpIsoMap X Y e) :
    (∀ s ∈ X, imageFace X Y e s ∈ Y ∧ (imageFace X Y e s).card = s.card) ∧
      ∀ t ∈ Y, ∃ s ∈ X, imageFace X Y e s = t := by
  obtain ⟨h1, h2, h3⟩ := (isSimpIsoMap_iff_relabel X Y e).1 he
  refine ⟨fun s hs => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · unfold imageFace
    rw [← mem_res Y h2, ← h3, F4.RelPreds.mem_relabel_map, mem_res X h1, map_subtype_of_subset (h1 s hs)]
    exact hs
  · unfold imageFace
    rw [Finset.card_map, Finset.card_map]
    conv_rhs => rw [← map_subtype_of_subset (h1 s hs)]
    rw [Finset.card_map]
  · obtain ⟨u, rfl⟩ : ∃ u : Finset (verts Y), u.map (Function.Embedding.subtype (· ∈ verts Y)) = t :=
      ⟨_, map_subtype_of_subset (h2 t ht)⟩
    have huY : u ∈ res Y := (mem_res Y h2 u).2 ht
    rw [← h3, F4.RelPreds.mem_relabel] at huY
    refine ⟨(u.map e.symm.toEmbedding).map (Function.Embedding.subtype _), (mem_res X h1 _).1 huY, ?_⟩
    unfold imageFace
    rw [subtype_map_sub, F4.RelPreds.map_map_symm]

/-- Internal. -/
theorem homIso_symm' {A B : Type} [LinearOrder A] [LinearOrder B] {K : Finset (Finset A)}
    {L : Finset (Finset B)} (h : HomIso K L) : HomIso L K :=
  ⟨h.1.symm, fun i => let ⟨φ⟩ := h.2 i; ⟨φ.symm⟩⟩

/-- Internal. -/
theorem homIso_trans' {A B C : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]
    {K : Finset (Finset A)} {L : Finset (Finset B)} {M : Finset (Finset C)} (h : HomIso K L)
    (h' : HomIso L M) : HomIso K M :=
  ⟨h.1.trans h'.1, fun i => let ⟨φ⟩ := h.2 i; let ⟨ψ⟩ := h'.2 i; ⟨φ.trans ψ⟩⟩

/-- Internal. -/
theorem homIso_push {A B : Type} [LinearOrder A] [LinearOrder B] (f : A ↪o B) (K : Finset (Finset A)) :
    HomIso (F10.push f K) K :=
  ⟨F10.Stellar.dim_push f K, F10.Stellar.push_homology_equiv f K⟩

/-- Internal. -/
theorem homIso_relabel {A B : Type} [LinearOrder A] [LinearOrder B] (e : A ≃ B) (K : Finset (Finset A)) :
    HomIso K (F4.relabel e K) :=
  ⟨(F4.RelPreds.relabel_dim' e K).symm, F4.RelChain.relabel_homology' e K⟩

/-- Internal: a simplicial isomorphism map gives a homology isomorphism. -/
theorem homIso_of_map (X : Finset (Finset V)) (Y : Finset (Finset W)) (e : verts X ≃ verts Y)
    (he : IsSimpIsoMap X Y e) : HomIso X Y := by
  obtain ⟨h1, h2, h3⟩ := (isSimpIsoMap_iff_relabel X Y e).1 he
  have a := homIso_push (OrderEmbedding.subtype (fun x => x ∈ verts X)) (res X)
  rw [push_res X h1] at a
  have b := homIso_push (OrderEmbedding.subtype (fun x => x ∈ verts Y)) (res Y)
  rw [push_res Y h2] at b
  have c := homIso_relabel e (res X)
  rw [h3] at c
  exact homIso_trans' a (homIso_trans' c (homIso_symm' b))

/-- Internal. -/
theorem lv_of_homIso {A B : Type} [LinearOrder A] [LinearOrder B] {K : Finset (Finset A)}
    {L : Finset (Finset B)} (h : HomIso K L) (hK : LowerVanishing K) : LowerVanishing L := by
  intro i hi
  obtain ⟨φ⟩ := h.2 i
  have := hK i (by rw [h.1]; exact hi)
  exact φ.symm.toEquiv.subsingleton

/-- Internal. -/
theorem isComplex_of_map (X : Finset (Finset V)) (Y : Finset (Finset W)) (e : verts X ≃ verts Y)
    (he : IsSimpIsoMap X Y e) : IsComplex X ↔ IsComplex Y := by
  obtain ⟨h1, h2, h3⟩ := (isSimpIsoMap_iff_relabel X Y e).1 he
  have a := F10.Stellar.push_isComplex_iff (OrderEmbedding.subtype (fun x => x ∈ verts X)) (res X)
  rw [push_res X h1] at a
  have b := F10.Stellar.push_isComplex_iff (OrderEmbedding.subtype (fun x => x ∈ verts Y)) (res Y)
  rw [push_res Y h2] at b
  have c := F4.RelPreds.relabel_isComplex' e (res X)
  rw [h3] at c
  rw [a, b, c]

/-- Internal. -/
theorem isCM_of_map (X : Finset (Finset V)) (Y : Finset (Finset W)) (e : verts X ≃ verts Y)
    (he : IsSimpIsoMap X Y e) : IsCM X ↔ IsCM Y := by
  obtain ⟨h1, h2, h3⟩ := (isSimpIsoMap_iff_relabel X Y e).1 he
  have a := F10.Stellar.push_isCM_iff (OrderEmbedding.subtype (fun x => x ∈ verts X)) (res X)
  rw [push_res X h1] at a
  have b := F10.Stellar.push_isCM_iff (OrderEmbedding.subtype (fun x => x ∈ verts Y)) (res Y)
  rw [push_res Y h2] at b
  have c := F4.RelPreds.relabel_isCM' e F4.RelChain.relHomologyProp (res X)
  rw [h3] at c
  rw [a, b, c]

/-- Internal: a simplicial isomorphism map induces isomorphisms of links. -/
theorem link_map_of_map (X : Finset (Finset V)) (Y : Finset (Finset W)) (hX : IsComplex X)
    (e : verts X ≃ verts Y) (he : IsSimpIsoMap X Y e) (s : Finset V) (hs : s ∈ X) :
    SimpIso (link X s) (link Y (imageFace X Y e s)) := by
  obtain ⟨h1, h2, h3⟩ := (isSimpIsoMap_iff_relabel X Y e).1 he
  have hK : IsComplex (res X) :=
    (F10.Stellar.push_isComplex_iff (OrderEmbedding.subtype (fun x => x ∈ verts X)) (res X)).1
      (by rw [push_res X h1]; exact hX)
  have hs' : (s.subtype (· ∈ verts X)).map (Function.Embedding.subtype (· ∈ verts X)) = s :=
    map_subtype_of_subset (h1 s hs)
  have hsK : s.subtype (· ∈ verts X) ∈ res X := (mem_res X h1 _).2 (by rw [hs']; exact hs)
  have hL : IsComplex (link (res X) (s.subtype (· ∈ verts X))) := F1.Sphere.isComplex_link _ _ hK hsK
  have eq1 : link X s = (link (res X) (s.subtype (· ∈ verts X))).image
      (Finset.map (OrderEmbedding.subtype (fun x => x ∈ verts X)).toEmbedding) := by
    have h := F10.Stellar.push_link_eq (OrderEmbedding.subtype (fun x => x ∈ verts X)) (res X)
      (s.subtype (· ∈ verts X))
    rw [push_res X h1] at h
    rw [show (s.subtype (· ∈ verts X)).map (OrderEmbedding.subtype (fun x => x ∈ verts X)).toEmbedding = s
      from hs'] at h
    exact h
  have eq2 : link Y (imageFace X Y e s) = (link (res X) (s.subtype (· ∈ verts X))).image
      (Finset.map (e.toEmbedding.trans (OrderEmbedding.subtype (fun x => x ∈ verts Y)).toEmbedding)) := by
    have h := F10.Stellar.push_link_eq (OrderEmbedding.subtype (fun x => x ∈ verts Y)) (res Y)
      ((s.subtype (· ∈ verts X)).map e.toEmbedding)
    rw [push_res Y h2, ← h3, F4.RelPreds.relabel_link'] at h
    show link Y (((s.subtype (· ∈ verts X)).map e.toEmbedding).map
      (OrderEmbedding.subtype (fun x => x ∈ verts Y)).toEmbedding) = _
    rw [h]
    ext u
    simp only [F10.push, F4.relabel, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by rw [Finset.map_map]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by rw [Finset.map_map]⟩
  rw [eq1, eq2]
  exact simpIso_trans (simpIso_symm _ _ (simpIso_image _ _ hL)) (simpIso_image _ _ hL)

theorem siFacts : SIFacts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ X hX
    exact simpIso_refl X hX
  · intro V W _ _ X Y h
    exact simpIso_symm X Y h
  · intro V W U _ _ _ X Y Z h₁ h₂
    exact simpIso_trans h₁ h₂
  · intro V W _ _ X Y e he
    exact faces_onto_of_map X Y e he
  · rintro V W _ _ X Y ⟨e, he⟩
    exact isComplex_of_map X Y e he
  · rintro V W _ _ X Y ⟨e, he⟩
    exact homIso_of_map X Y e he
  · rintro V W _ _ X Y ⟨e, he⟩
    exact ⟨lv_of_homIso (homIso_of_map X Y e he), lv_of_homIso (homIso_symm' (homIso_of_map X Y e he))⟩
  · rintro V W _ _ X Y ⟨e, he⟩
    exact isCM_of_map X Y e he
  · intro V W _ _ X Y hX e he s hs
    exact link_map_of_map X Y hX e he s hs
  · intro V W _ _ f X hX
    exact simpIso_image f X hX

end F11.Iso
