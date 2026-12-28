/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Union

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialComplex/Basic.lean). -/

public section

namespace TauCeti.SetLike

/-- A face of a set-like collection of finite sets, bundled with its membership proof. -/
abbrev Face {ι S : Type*} [_root_.SetLike S (Finset ι)] (K : S) := {σ : Finset ι // σ ∈ K}

end TauCeti.SetLike

namespace AbstractSimplicialComplex

/-- A finite set is a face of the underlying precomplex exactly when it is a face of the abstract
simplicial complex itself. This is the single place where the two `SetLike` instances are
identified. -/
@[simp]
theorem mem_toPreAbstractSimplicialComplex {ι : Type*} {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} : σ ∈ K.toPreAbstractSimplicialComplex ↔ σ ∈ K :=
  Iff.rfl

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}

/-- A finite set belongs to the underlying face set of a precomplex exactly when it is a face of
the precomplex. -/
theorem mem_faces : σ ∈ K.faces ↔ σ ∈ K :=
  Iff.rfl

/-- A face belongs to the image complex exactly when it is the image of a face of the source
complex. -/
theorem mem_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    {τ : Finset κ} : τ ∈ K.map f ↔ ∃ σ, σ ∈ K ∧ σ.image f = τ :=
  Iff.rfl

/-- The face set of an image complex is the direct image of the source face set. -/
theorem faces_map {κ : Type*} [DecidableEq κ] (f : ι → κ) :
    (K.map f).faces = (fun σ : Finset ι => σ.image f) '' K.faces :=
  rfl

/-- Successive vertex maps agree with mapping by their composite. -/
@[simp]
theorem map_map {κ μ : Type*} [DecidableEq κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ) :
    (K.map f).map g = K.map (g ∘ f) := by
  apply PreAbstractSimplicialComplex.ext
  simp only [faces_map, Set.image_image, Finset.image_image, Function.comp_def]

/-- The identity vertex map leaves a complex unchanged. -/
@[simp]
theorem map_id [DecidableEq ι] : K.map id = K := by
  refine SetLike.ext fun τ => ?_
  simp [mem_map_iff]

/-- A finite set is a face of an intersection of two precomplexes exactly when it is a face of
both. -/
@[simp]
theorem mem_inf {ρ : Finset ι} : ρ ∈ K ⊓ L ↔ ρ ∈ K ∧ ρ ∈ L :=
  Iff.rfl

/-- Every vertex of a face spans a singleton face. -/
theorem singleton_mem_of_mem (hσ : σ ∈ K) (hv : v ∈ σ) : ({v} : Finset ι) ∈ K :=
  (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

/-- Under an injective vertex map, the image of a finite set is a face of the image complex
exactly when the set is a face. -/
@[simp]
theorem image_mem_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : σ.image f ∈ K.map f ↔ σ ∈ K := by
  refine ⟨fun h => ?_, fun h => mem_map_iff.mpr ⟨σ, h, rfl⟩⟩
  obtain ⟨ρ, hρ, hρσ⟩ := mem_map_iff.mp h
  rwa [← Finset.image_injective hf hρσ]

/-- The image of the void complex is void. -/
@[simp]
theorem map_bot {κ : Type*} [DecidableEq κ] (f : ι → κ) :
    (⊥ : PreAbstractSimplicialComplex ι).map f = ⊥ :=
  eq_bot_iff.mpr fun _ hτ => by
    obtain ⟨_, hρ, -⟩ := mem_map_iff.mp hτ
    exact hρ.elim

/-- The image of a precomplex under any vertex map is void if and only if the source precomplex is
void. -/
@[simp]
theorem map_eq_bot_iff {κ : Type*} [DecidableEq κ] (f : ι → κ) :
    K.map f = ⊥ ↔ K = ⊥ := by
  constructor
  · intro h
    refine SetLike.ext fun σ => ⟨fun hσ => ?_, False.elim⟩
    have hmem : σ.image f ∈ K.map f := mem_map_iff.mpr ⟨σ, hσ, rfl⟩
    rw [h] at hmem
    exact hmem
  · rintro rfl
    exact map_bot f

/-- The finite set of all vertices occurring in faces of a finite-face precomplex. -/
noncomputable def faceUnion [DecidableEq ι] (hK : K.faces.Finite) : Finset ι :=
  hK.toFinset.biUnion id

/-- A vertex belongs to `faceUnion hK` if and only if its singleton is a face of `K`. -/
@[simp]
theorem mem_faceUnion [DecidableEq ι] (hK : K.faces.Finite) :
    v ∈ faceUnion hK ↔ ({v} : Finset ι) ∈ K := by
  simp only [faceUnion, Finset.mem_biUnion, Set.Finite.mem_toFinset, id_eq, mem_faces]
  exact ⟨fun ⟨σ, hσ, hv⟩ => singleton_mem_of_mem hσ hv,
    fun hv => ⟨{v}, hv, Finset.mem_singleton_self v⟩⟩

/-- The vertex finset of a finite-face precomplex is empty if and only if the precomplex is
void. -/
@[simp]
theorem faceUnion_eq_empty_iff [DecidableEq ι] (hK : K.faces.Finite) :
    faceUnion hK = ∅ ↔ K = ⊥ := by
  rw [Finset.eq_empty_iff_forall_notMem, eq_bot_iff]
  refine ⟨fun h σ hσ => ?_, fun h v hv => h ((mem_faceUnion hK).mp hv)⟩
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact h v ((mem_faceUnion hK).mpr (singleton_mem_of_mem hσ hv))

/-- The vertex finset of the void precomplex is empty. -/
@[simp]
theorem faceUnion_bot [DecidableEq ι]
    (h : (⊥ : PreAbstractSimplicialComplex ι).faces.Finite) :
    faceUnion h = ∅ :=
  (faceUnion_eq_empty_iff h).mpr rfl

end PreAbstractSimplicialComplex

namespace TauCeti.PreAbstractSimplicialComplex

/-- The precomplex generated by a family of finite sets: its faces are exactly the nonempty
subsets of the generators. The generators need not be maximal, and may be empty. -/
def ofGenerators {ι : Type*} (T : Set (Finset ι)) : _root_.PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∃ t ∈ T, σ ⊆ t}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, t, ht, hσt⟩
    exact ⟨hσ, fun τ hτσ hτ => ⟨hτ, t, ht, hτσ.trans hσt⟩⟩

/-- Faces of a generated precomplex are precisely the nonempty subsets of its generators. -/
@[simp]
theorem mem_ofGenerators {ι : Type*} {T : Set (Finset ι)} {σ : Finset ι} :
    σ ∈ ofGenerators T ↔ σ.Nonempty ∧ ∃ t ∈ T, σ ⊆ t :=
  (Iff.rfl)

/-- Every nonempty generator is a face of the generated precomplex. -/
theorem mem_ofGenerators_of_mem {ι : Type*} {T : Set (Finset ι)} {t : Finset ι} (ht : t ∈ T)
    (hne : t.Nonempty) : t ∈ ofGenerators T :=
  mem_ofGenerators.mpr ⟨hne, t, ht, subset_rfl⟩

/-- A generated precomplex lies in a precomplex exactly when every nonempty generator is a
face. -/
@[simp]
theorem ofGenerators_le_iff {ι : Type*} {T : Set (Finset ι)}
    {K : _root_.PreAbstractSimplicialComplex ι} :
    ofGenerators T ≤ K ↔ ∀ t ∈ T, t.Nonempty → t ∈ K := by
  constructor
  · intro h t ht hne
    exact h (mem_ofGenerators_of_mem ht hne)
  · intro h σ hσ
    obtain ⟨hne, t, ht, hσt⟩ := mem_ofGenerators.mp hσ
    exact (K.isRelLowerSet_faces (h t ht (hne.mono hσt))).2 hσt hne

end TauCeti.PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

/-- The complex generated by a family of finite sets covering all vertices: the precomplex
`TauCeti.PreAbstractSimplicialComplex.ofGenerators T`, which contains every singleton. -/
def ofGenerators {ι : Type*} (T : Set (Finset ι)) (hcover : ∀ v, ∃ t ∈ T, v ∈ t) :
    _root_.AbstractSimplicialComplex ι :=
  _root_.PreAbstractSimplicialComplex.toAbstractSimplicialComplex ι
    (PreAbstractSimplicialComplex.ofGenerators T) fun v => by
    obtain ⟨t, ht, hv⟩ := hcover v
    exact ⟨Finset.singleton_nonempty v, t, ht, Finset.singleton_subset_iff.mpr hv⟩

/-- The underlying precomplex of a generated complex is the generated precomplex. -/
@[simp]
theorem toPreAbstractSimplicialComplex_ofGenerators {ι : Type*} {T : Set (Finset ι)}
    {hcover : ∀ v, ∃ t ∈ T, v ∈ t} :
    (ofGenerators T hcover).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofGenerators T :=
  (rfl)

/-- Faces of a generated complex are precisely the nonempty subsets of its generators. -/
@[simp]
theorem mem_ofGenerators {ι : Type*} {T : Set (Finset ι)}
    {hcover : ∀ v, ∃ t ∈ T, v ∈ t} {σ : Finset ι} :
    σ ∈ ofGenerators T hcover ↔ σ.Nonempty ∧ ∃ t ∈ T, σ ⊆ t :=
  (Iff.rfl)

/-- A generated complex lies in a complex exactly when every nonempty generator is a face. -/
@[simp]
theorem ofGenerators_le_iff {ι : Type*} {T : Set (Finset ι)}
    {hcover : ∀ v, ∃ t ∈ T, v ∈ t} {K : _root_.AbstractSimplicialComplex ι} :
    ofGenerators T hcover ≤ K ↔ ∀ t ∈ T, t.Nonempty → t ∈ K :=
  PreAbstractSimplicialComplex.ofGenerators_le_iff (K := K.toPreAbstractSimplicialComplex)

/-- A finite set belongs to the full abstract simplicial complex exactly when it is nonempty. -/
theorem mem_top_iff {ι : Type*} {σ : Finset ι} :
    σ ∈ (⊤ : _root_.AbstractSimplicialComplex ι) ↔ σ.Nonempty :=
  Iff.rfl

/-- The faces of the bottom abstract complex are exactly the singletons. -/
@[simp]
theorem mem_bot {ι : Type*} {σ : Finset ι} :
    σ ∈ (⊥ : _root_.AbstractSimplicialComplex ι) ↔ ∃ v, σ = {v} :=
  Iff.rfl

end TauCeti.AbstractSimplicialComplex
