/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# Joins of complexes, and invariant faces of two complexes

HAND PROOF. Joins: the join of `X_1, …, X_r` has the pairs `(j, v)` as vertices, with `v` a vertex
of `X_j`, and a set is a face exactly when each fibre over `j` is a face of `X_j` (`mem_joinF_iff`).
So the join of complexes is a complex, and `(j, v)` is a vertex of the join exactly when `v` is a
vertex of `X_j` (take the empty face in the other fibres).

Automorphisms: if `T` is a bijection of the vertices of `X` that respects faces in both directions,
each face is the image of a face, namely of its preimage (`isSimpAut_faces`).

Transport (`simpIso_orbitC_of_atoms`): let `φ` be an injection from the atoms of `(Y, T)` onto the
atoms of `(Y', T')` with a property `P`, such that a set of atoms has a face as its union exactly
when the union of the images is a face. Then `φ` is an isomorphism from `O_T(Y)` to the subcomplex
of `O_T'(Y')` on the atoms with `P`. The proof builds the isomorphism from a map of the vertices
that is injective, surjective and respects faces (`simpIso_of_bijOn`). `orbitC_transport` is the
case of an embedding `e` of `Y` into `Y'` that respects faces and commutes with `T` and `T'`: then
`e(a)` is an atom exactly when `a` is one.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F18

namespace JoinApi

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Internal

section Generic

variable {V : Type*} [LinearOrder V]

/-- (I1) `v` is a vertex of `X` iff `{v}` is a face of `X`. -/
theorem mem_verts_iff (X : Finset (Finset V)) (v : V) : v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

/-- (I1) Every face of a complex is a set of its vertices. -/
theorem face_subset_verts_aux (X : Finset (Finset V)) (hX : IsComplex X) : ∀ s ∈ X, s ⊆ verts X := by
  intro s hs v hv
  exact (mem_verts_iff X v).2 (hX.2 s hs {v} (Finset.singleton_subset_iff.2 hv))

/-- (I2) A simplicial isomorphism from a vertex map `f` that maps `verts X` bijectively onto `verts Y` with
`s ∈ X ↔ f(s) ∈ Y` for every set `s` of vertices of `X` (faces of both complexes inside their vertex sets). -/
theorem simpIso_of_bijOn {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hX : ∀ s ∈ X, s ⊆ verts X) (hY : ∀ t ∈ Y, t ⊆ verts Y) (f : V → W)
    (hmaps : ∀ v ∈ verts X, f v ∈ verts Y)
    (hinj : ∀ v ∈ verts X, ∀ v' ∈ verts X, f v = f v' → v = v')
    (hsurj : ∀ w ∈ verts Y, ∃ v ∈ verts X, f v = w)
    (hface : ∀ s ⊆ verts X, (s ∈ X ↔ s.image f ∈ Y)) : SimpIso X Y := by
  let g : verts X → verts Y := fun v => ⟨f v.1, hmaps v.1 v.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact Subtype.ext (hinj a.1 a.2 b.1 b.2 (congrArg Subtype.val hab))
    · rintro ⟨w, hw⟩
      obtain ⟨v, hv, rfl⟩ := hsurj w hw
      exact ⟨⟨v, hv⟩, rfl⟩
  refine ⟨Equiv.ofBijective g hg, hX, hY, fun s => ?_⟩
  have key : (s.map (Equiv.ofBijective g hg).toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) =
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image f := by
    ext w
    simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
  rw [key]
  apply hface
  intro v hv
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hv
  exact x.2

end Generic

section JoinInt

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

omit [∀ j, LinearOrder (V j)] in
/-- (I4) Two vertices `(j, v)`, `(j, w)` over the same index are equal iff `v = w`. -/
theorem toLex_mk_inj_same {j : Fin r} {v w : V j} :
    toLex (⟨j, v⟩ : Σ j, V j) = toLex (⟨j, w⟩ : Σ j, V j) ↔ v = w := by
  rw [toLex_inj, Sigma.mk.inj_iff]
  simp only [true_and, heq_iff_eq]

omit [∀ j, LinearOrder (V j)] in
/-- (I4) Vertices over different indices differ. -/
theorem toLex_mk_ne {j k : Fin r} (hjk : j ≠ k) (v : V j) (w : V k) :
    toLex (⟨j, v⟩ : Σ j, V j) ≠ toLex (⟨k, w⟩ : Σ j, V j) := by
  intro h
  exact hjk (Sigma.mk.inj_iff.1 (toLex_inj.1 h)).1

omit [∀ j, LinearOrder (V j)] in
/-- (I4) Membership of `toLex x` in the `toLex`-image of a finite set of pairs. -/
theorem toLex_mem_map_iff {s : Finset (Σ j, V j)} {x : Σ j, V j} :
    toLex x ∈ s.map (toLex : (Σ j, V j) ≃ Lex (Σ j, V j)).toEmbedding ↔ x ∈ s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyx' : toLex y = toLex x := hyx
    rw [← toLex_inj.1 hyx']
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- (I4) Faces of `joinF X`: the fibre over every `j` is a face of `X j` (no hypothesis). -/
theorem mem_joinF_iff_aux (X : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j, V j)) :
    s ∈ joinF X ↔ ∀ j, ∃ t ∈ X j, ∀ v : V j, toLex (⟨j, v⟩ : Σ j, V j) ∈ s ↔ v ∈ t := by
  unfold joinF
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩ j
    refine ⟨t j, Fintype.mem_piFinset.1 ht j, fun v => ?_⟩
    rw [toLex_mem_map_iff, Finset.mem_sigma]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  · intro h
    choose t ht hts using h
    refine ⟨t, Fintype.mem_piFinset.2 ht, ?_⟩
    ext x
    rw [← toLex_ofLex x]
    generalize ofLex x = y
    obtain ⟨j, v⟩ := y
    rw [toLex_mem_map_iff, Finset.mem_sigma, hts j v]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩

/-- (I4) The join of complexes is a complex. -/
theorem joinF_isComplex_aux (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) :
    IsComplex (joinF X) := by
  refine ⟨?_, ?_⟩
  · rw [mem_joinF_iff_aux]
    intro j
    refine ⟨∅, (hX j).1, fun v => ?_⟩
    simp only [Finset.notMem_empty, iff_self]
  · intro s hs s' hs'
    rw [mem_joinF_iff_aux] at hs ⊢
    intro j
    obtain ⟨t, ht, hts⟩ := hs j
    refine ⟨t.filter (fun v => toLex (⟨j, v⟩ : Σ j, V j) ∈ s'),
      (hX j).2 t ht _ (Finset.filter_subset _ _), fun v => ?_⟩
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨(hts v).1 (hs' h), h⟩, fun h => h.2⟩

/-- (I4) The vertices of a join of complexes. -/
theorem mem_verts_joinF_aux (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r)
    (v : V j) : toLex (⟨j, v⟩ : Σ j, V j) ∈ verts (joinF X) ↔ v ∈ verts (X j) := by
  rw [mem_verts_iff, mem_verts_iff, mem_joinF_iff_aux]
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := h j
    have htv : t = {v} := by
      ext w
      rw [← hts w, Finset.mem_singleton, Finset.mem_singleton, toLex_mk_inj_same]
    rw [htv] at ht
    exact ht
  · intro h k
    by_cases hk : k = j
    · subst hk
      refine ⟨{v}, h, fun w => ?_⟩
      rw [Finset.mem_singleton, Finset.mem_singleton, toLex_mk_inj_same]
    · refine ⟨∅, (hX k).1, fun w => ?_⟩
      rw [Finset.mem_singleton]
      simp only [Finset.notMem_empty, iff_false]
      exact toLex_mk_ne hk w v

end JoinInt

section OrbitInt

variable {V : Type*} [LinearOrder V]

/-- (I5) The vertices of `O_T(Y)` are its atoms (as `AtomOf` values). -/
theorem mem_verts_orbitC_iff (Y : Finset (Finset V)) (T : V → V) (x : AtomOf V) :
    x ∈ verts (orbitC Y T) ↔ x.val ∈ atoms Y T := by
  rw [verts_orbitC, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨x.val, h, rfl⟩

/-- (I5) Every face of `O_T(Y)` is a set of its vertices (no hypothesis). -/
theorem orbitC_face_subset (Y : Finset (Finset V)) (T : V → V) :
    ∀ A ∈ orbitC Y T, A ⊆ verts (orbitC Y T) := by
  intro A hA
  rw [verts_orbitC]
  exact (F16.OrbitApi.mem_orbitC_iff.1 hA).1

end OrbitInt

section TransportInt

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in
/-- (I6) A subset of the image of an embedding is the image of its preimage. -/
theorem map_preimage_of_subset (e : V ↪ V') {t' : Finset V'} {s : Finset V} (h : t' ⊆ s.map e) :
    (t'.preimage e e.injective.injOn).map e = t' := by
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact Finset.mem_preimage.1 hv
  · intro hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (h hx)
    exact ⟨v, Finset.mem_preimage.2 hx, rfl⟩

/-- (I6) `T'(e(s)) = e(T(s))` for a set `s` on which `e` intertwines `T` and `T'`. -/
theorem image_map_comm (e : V ↪ V') (T : V → V) (T' : V' → V') {S : Finset V}
    (hT : ∀ v ∈ S, T' (e v) = e (T v)) {s : Finset V} (hs : s ⊆ S) :
    (s.map e).image T' = (s.image T).map e := by
  ext x
  rw [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨T v, Finset.mem_image_of_mem T hv, (hT v (hs hv)).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨e v, Finset.mem_map_of_mem e hv, hT v (hs hv)⟩

/-- (I6) `e(s)` is `T'`-invariant iff `s` is `T`-invariant. -/
theorem map_invariant_iff (e : V ↪ V') (T : V → V) (T' : V' → V') {S : Finset V}
    (hT : ∀ v ∈ S, T' (e v) = e (T v)) {s : Finset V} (hs : s ⊆ S) :
    (s.map e).image T' = s.map e ↔ s.image T = s := by
  rw [image_map_comm e T T' hT hs, Finset.map_inj]

/-- (I6) Atoms correspond along `e`: for a set `a` of vertices of `Y`, `e(a)` is an atom of `Y'` under `T'` iff
`a` is an atom of `Y` under `T`. -/
theorem map_mem_atoms_iff (Y : Finset (Finset V)) (T : V → V) (Y' : Finset (Finset V')) (T' : V' → V')
    (e : V ↪ V') (hface : ∀ s : Finset V, s ∈ Y ↔ s.map e ∈ Y')
    (hT : ∀ v ∈ verts Y, T' (e v) = e (T v)) {a : Finset V} (ha : a ⊆ verts Y) :
    a.map e ∈ atoms Y' T' ↔ a ∈ atoms Y T := by
  rw [F16.OrbitApi.mem_atoms_iff, F16.OrbitApi.mem_atoms_iff, ← hface, Finset.map_nonempty,
    map_invariant_iff e T T' hT ha]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun t ht hta htne htT => ?_⟩
    have hts : t ⊆ verts Y := hta.trans ha
    exact Finset.map_injective e (h4 (t.map e) ((hface t).1 ht) (Finset.map_subset_map.2 hta)
      (Finset.map_nonempty.2 htne) ((map_invariant_iff e T T' hT hts).2 htT))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun t' ht' hta' htne' htT' => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t : Finset V, t.map e = t' := ⟨_, map_preimage_of_subset e hta'⟩
    have hta : t ⊆ a := Finset.map_subset_map.1 hta'
    have hts : t ⊆ verts Y := hta.trans ha
    rw [h4 t ((hface t).2 ht') hta (Finset.map_nonempty.1 htne')
      ((map_invariant_iff e T T' hT hts).1 htT')]

/-- (I6) The union of the images is the image of the union. -/
theorem biUnion_image_map (e : V ↪ V') (A : Finset (Finset V)) :
    (A.image (Finset.map e)).biUnion id = (A.biUnion id).map e := by
  ext x
  rw [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨v, Finset.mem_biUnion.2 ⟨a, ha, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
    exact ⟨a.map e, Finset.mem_image_of_mem _ ha, Finset.mem_map_of_mem e hva⟩

end TransportInt

end Internal

section Exports

theorem face_subset_verts {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) :
    ∀ s ∈ X, s ⊆ verts X := by
  exact face_subset_verts_aux X hX

section APIa

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

theorem joinF_isComplex (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) :
    IsComplex (joinF X) := by
  exact joinF_isComplex_aux X hX

theorem mem_joinF_iff (X : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j, V j)) :
    s ∈ joinF X ↔ ∀ j, ∃ t ∈ X j, ∀ v : V j, toLex (⟨j, v⟩ : Σ j, V j) ∈ s ↔ v ∈ t := by
  exact mem_joinF_iff_aux X s

theorem mem_verts_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r) (v : V j) :
    toLex (⟨j, v⟩ : Σ j, V j) ∈ verts (joinF X) ↔ v ∈ verts (X j) := by
  exact mem_verts_joinF_aux X hX j v

end APIa

theorem isSimpAut_faces {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) (hX : IsComplex X)
    (hT : IsSimpAut X T) : (∀ s ∈ X, s.image T ∈ X) ∧ ∀ t ∈ X, ∃ s ∈ X, s.image T = t := by
  refine ⟨fun s hs => (hT.2 s (face_subset_verts X hX s hs)).1 hs, fun t ht => ?_⟩
  have htv : t ⊆ verts X := face_subset_verts X hX t ht
  have himg : ((verts X).filter fun v => T v ∈ t).image T = t := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.1 hv).2
    · intro hx
      obtain ⟨v, hv, hvx⟩ := hT.1.surjOn (Finset.mem_coe.2 (htv hx))
      refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hv, ?_⟩, hvx⟩
      rw [hvx]
      exact hx
  refine ⟨(verts X).filter fun v => T v ∈ t, ?_, himg⟩
  rw [hT.2 _ (Finset.filter_subset _ _), himg]
  exact ht

theorem simpIso_orbitC_of_atoms {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (Y : Finset (Finset V)) (T : V → V) (Y' : Finset (Finset V')) (T' : V' → V')
    (hY : IsComplex Y) (hY' : IsComplex Y') (P : Finset V' → Prop) [DecidablePred P]
    (φ : Finset V → Finset V') (hinj : Set.InjOn φ ↑(atoms Y T))
    (hmaps : ∀ a ∈ atoms Y T, φ a ∈ atoms Y' T' ∧ P (φ a))
    (hsurj : ∀ a' ∈ atoms Y' T', P a' → ∃ a ∈ atoms Y T, φ a = a')
    (hface : ∀ A ⊆ atoms Y T, (A.biUnion id ∈ Y ↔ (A.image φ).biUnion id ∈ Y')) :
    SimpIso (orbitC Y T) ((orbitC Y' T').filter fun A => ∀ a ∈ A, P a.val) := by
  have hmemZ : ∀ A : Finset (AtomOf V'), A ∈ (orbitC Y' T').filter (fun A => ∀ a ∈ A, P a.val) ↔
      (A ⊆ (atoms Y' T').map (AtomOf.emb V') ∧ A.biUnion AtomOf.val ∈ Y') ∧ ∀ a ∈ A, P a.val := by
    intro A
    rw [Finset.mem_filter, F16.OrbitApi.mem_orbitC_iff]
  have hvZ : ∀ x : AtomOf V', x ∈ verts ((orbitC Y' T').filter (fun A => ∀ a ∈ A, P a.val)) ↔
      x.val ∈ atoms Y' T' ∧ P x.val := by
    intro x
    rw [mem_verts_iff, hmemZ]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      refine ⟨?_, h3 x (Finset.mem_singleton_self x)⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (h1 (Finset.mem_singleton_self x))
      exact ha
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨x.val, h1, rfl⟩), ?_⟩, ?_⟩
      · rw [Finset.singleton_biUnion]
        exact (atoms_spec Y' T' x.val h1).1
      · intro a ha
        rw [Finset.mem_singleton.1 ha]
        exact h2
  refine simpIso_of_bijOn (orbitC Y T) _ (orbitC_face_subset Y T) ?_ (fun A => AtomOf.mk (φ A.val))
    ?_ ?_ ?_ ?_
  · intro A hA x hx
    rw [hvZ]
    obtain ⟨⟨h1, -⟩, h3⟩ := (hmemZ A).1 hA
    refine ⟨?_, h3 x hx⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (h1 hx)
    exact ha
  · intro A hA
    rw [mem_verts_orbitC_iff] at hA
    rw [hvZ]
    exact hmaps A.val hA
  · intro A hA A' hA' h
    rw [mem_verts_orbitC_iff] at hA hA'
    have h' : A.val = A'.val := hinj hA hA' (AtomOf.mk.inj h)
    exact congrArg AtomOf.mk h'
  · intro x hx
    rw [hvZ] at hx
    obtain ⟨a, ha, hax⟩ := hsurj x.val hx.1 hx.2
    refine ⟨AtomOf.mk a, (mem_verts_orbitC_iff Y T _).2 ha, ?_⟩
    show AtomOf.mk (φ a) = x
    rw [hax]
  · intro S hS
    rw [F16.OrbitApi.mem_orbitC_iff, hmemZ]
    have hSv : S ⊆ (atoms Y T).map (AtomOf.emb V) := by
      rw [← verts_orbitC]
      exact hS
    have hA : S.image AtomOf.val ⊆ atoms Y T := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact (mem_verts_orbitC_iff Y T x).1 (hS hx)
    have hmA : ∀ x ∈ S, φ x.val ∈ atoms Y' T' ∧ P (φ x.val) := fun x hx =>
      hmaps x.val (hA (Finset.mem_image_of_mem _ hx))
    have e1 : S.biUnion AtomOf.val = (S.image AtomOf.val).biUnion id := by
      ext v
      rw [Finset.mem_biUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨x, hx, hv⟩
        exact ⟨x.val, Finset.mem_image_of_mem _ hx, hv⟩
      · rintro ⟨a, ha, hv⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨x, hx, hv⟩
    have e2 : (S.image fun A => AtomOf.mk (φ A.val)).biUnion AtomOf.val =
        ((S.image AtomOf.val).image φ).biUnion id := by
      ext v
      rw [Finset.mem_biUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨y, hy, hv⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨φ x.val, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx), hv⟩
      · rintro ⟨b, hb, hv⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨AtomOf.mk (φ x.val), Finset.mem_image_of_mem _ hx, hv⟩
    rw [e1, e2]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨⟨?_, (hface _ hA).1 h⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_map.2 ⟨φ x.val, (hmA x hx).1, rfl⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact (hmA x hx).2
    · rintro ⟨⟨-, h⟩, -⟩
      exact ⟨hSv, (hface _ hA).2 h⟩

theorem orbitC_transport {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (Y : Finset (Finset V)) (T : V → V) (Y' : Finset (Finset V')) (T' : V' → V')
    (hY : IsComplex Y) (hY' : IsComplex Y') (e : V ↪ V')
    (hface : ∀ s : Finset V, s ∈ Y ↔ s.map e ∈ Y')
    (hT : ∀ v ∈ verts Y, T' (e v) = e (T v)) :
    SimpIso (orbitC Y T) ((orbitC Y' T').filter fun A => ∀ a ∈ A, a.val ⊆ (verts Y).map e) := by
  have hYv : ∀ a ∈ atoms Y T, a ⊆ verts Y := fun a ha =>
    face_subset_verts Y hY a (atoms_spec Y T a ha).1
  exact simpIso_orbitC_of_atoms Y T Y' T' hY hY' (fun a' => a' ⊆ (verts Y).map e) (Finset.map e)
    (Finset.map_injective e).injOn
    (fun a ha => ⟨(map_mem_atoms_iff Y T Y' T' e hface hT (hYv a ha)).2 ha,
      Finset.map_subset_map.2 (hYv a ha)⟩)
    (fun a' ha' hP => by
      obtain ⟨a, rfl⟩ : ∃ a : Finset V, a.map e = a' := ⟨_, map_preimage_of_subset e hP⟩
      exact ⟨a, (map_mem_atoms_iff Y T Y' T' e hface hT (Finset.map_subset_map.1 hP)).1 ha', rfl⟩)
    (fun A _ => by rw [biUnion_image_map e A, ← hface])

end Exports

end JoinApi

end F18
