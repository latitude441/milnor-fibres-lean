/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Category.TopPair
public import Library.ThirdParty.Topology.Category.TopCat.Fiber

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Category/TopPair.lean). -/

public section

open CategoryTheory

universe u

namespace TopPair

/-- The ambient component of the identity map of a topological pair is the identity. -/
@[simp]
lemma Hom.fst_id (P : TopPair.{u}) : Hom.fst (𝟙 P) = 𝟙 P.fst := (rfl)

/-- The ambient component of a composite map of topological pairs is the composite of the
ambient components. -/
@[simp]
lemma Hom.fst_comp {P Q S : TopPair.{u}} (f : P ⟶ Q) (g : Q ⟶ S) :
    Hom.fst (f ≫ g) = Hom.fst f ≫ Hom.fst g := (rfl)

/-- The topological pair `(t, s)` determined by nested subsets `s ⊆ t` of a topological space,
with the inclusion of `s` into `t` as its embedding. -/
abbrev ofInclusion {X : TopCat.{u}} {s t : Set X} (h : s ⊆ t) : TopPair.{u} :=
  TopPair.of (A := TopCat.of s) (X := TopCat.of t)
    (TopCat.ofHom (ContinuousMap.inclusion h)) (Topology.IsEmbedding.inclusion h)

variable {X Y Z : TopCat.{u}} (g : X ⟶ Y) (g' : Y ⟶ Z) {B : Set X} {B' : Set Y} {B'' : Set Z}
  (hB : Set.MapsTo g B B') (hB' : Set.MapsTo g' B' B'')

/-- The embedding of the pair `(X, B)` has range `B`. -/
lemma range_ofSubset_map : Set.range (ofSubset B).map = B :=
  Subtype.range_coe

/-- A continuous map `g : X ⟶ Y` carrying `B` into `B'` induces a map of pairs
`(X, B) ⟶ (Y, B')`. -/
def ofSubsetMap : ofSubset B ⟶ ofSubset B' :=
  TopPair.ofHom g (TopCat.ofHom ⟨hB.restrict, g.hom.continuous.restrict hB⟩)

@[simp]
lemma ofSubsetMap_fst_apply (x : (ofSubset B).fst) : Hom.fst (ofSubsetMap g hB) x = g x := (rfl)

lemma ofSubsetMap_fst : Hom.fst (ofSubsetMap g hB) = g := (rfl)

@[simp]
lemma ofSubsetMap_snd_apply (x : (ofSubset B).snd) :
    (Hom.snd (ofSubsetMap g hB) x).1 = g x.1 := (rfl)

@[simp]
lemma ofSubsetMap_id (h : Set.MapsTo (𝟙 X) B B) : ofSubsetMap (𝟙 X) h = 𝟙 (ofSubset B) := by
  ext : 2 <;> rfl

@[reassoc]
lemma ofSubsetMap_comp (h : Set.MapsTo (g ≫ g') B B'') :
    ofSubsetMap (g ≫ g') h = ofSubsetMap g hB ≫ ofSubsetMap g' hB' := by
  ext : 2 <;> rfl

variable {g g'} in
/-- Two maps of pairs induced by continuous maps compose to the map induced by any continuous map
equal to their composite. -/
lemma ofSubsetMap_comp_ofSubsetMap_of_comp_eq {g'' : X ⟶ Z} (h : Set.MapsTo g'' B B'')
    (hg : g ≫ g' = g'') : ofSubsetMap g hB ≫ ofSubsetMap g' hB' = ofSubsetMap g'' h := by
  subst hg
  exact (ofSubsetMap_comp _ _ _ _ _).symm

variable {g g'} in
/-- Two composites of maps of pairs induced by continuous maps agree when the composites of the
underlying continuous maps agree. -/
lemma ofSubsetMap_comp_ofSubsetMap_eq {Y' : TopCat.{u}} {S' : Set Y'} {a' : X ⟶ Y'}
    {b' : Y' ⟶ Z} (ha' : Set.MapsTo a' B S') (hb' : Set.MapsTo b' S' B'')
    (h : g ≫ g' = a' ≫ b') :
    ofSubsetMap g hB ≫ ofSubsetMap g' hB' = ofSubsetMap a' ha' ≫ ofSubsetMap b' hb' := by
  rw [ofSubsetMap_comp_ofSubsetMap_of_comp_eq hB hB' (hB'.comp hB) rfl,
    ofSubsetMap_comp_ofSubsetMap_of_comp_eq ha' hb' (hB'.comp hB) h.symm]

/-- A homeomorphism `e : X ≃ₜ Y` carrying `B` onto `B'` induces an isomorphism of pairs
`(X, B) ≅ (Y, B')`. -/
def ofSubsetIso (e : X ≃ₜ Y) (h : ∀ x, x ∈ B ↔ e x ∈ B') : ofSubset B ≅ ofSubset B' where
  hom := ofSubsetMap (TopCat.ofHom e) fun x ↦ (h x).1
  inv := ofSubsetMap (TopCat.ofHom e.symm) fun y hy ↦ (h _).2 (by simpa using hy)
  hom_inv_id := by
    ext a : 2
    · exact Subtype.ext (e.symm_apply_apply a.1)
    · exact e.symm_apply_apply a
  inv_hom_id := by
    ext a : 2
    · exact Subtype.ext (e.apply_symm_apply a.1)
    · exact e.apply_symm_apply a

@[simp]
lemma ofSubsetIso_hom (e : X ≃ₜ Y) (h : ∀ x, x ∈ B ↔ e x ∈ B') :
    (ofSubsetIso e h).hom = ofSubsetMap (TopCat.ofHom e) fun x ↦ (h x).1 := (rfl)

@[simp]
lemma ofSubsetIso_inv (e : X ≃ₜ Y) (h : ∀ x, x ∈ B ↔ e x ∈ B') :
    (ofSubsetIso e h).inv =
      ofSubsetMap (TopCat.ofHom e.symm) fun y hy ↦ (h _).2 (by simpa using hy) := (rfl)

/-- A homotopy between maps `X ⟶ Y` which keeps `B` inside `B'` at every time induces a homotopy
between the induced maps of pairs `(X, B) ⟶ (Y, B')`. -/
def ofSubsetHomotopy {g₀ g₁ : X ⟶ Y} (F : g₀.hom.Homotopy g₁.hom)
    (hF : ∀ (τ : unitInterval) (x : X), x ∈ B → F (τ, x) ∈ B') :
    Homotopy (ofSubsetMap g₀ fun x hx ↦ F.apply_zero x ▸ hF 0 x hx)
      (ofSubsetMap g₁ fun x hx ↦ F.apply_one x ▸ hF 1 x hx) where
  fst := F
  snd :=
    { toFun (p : unitInterval × B) := ⟨F (p.1, p.2), hF p.1 _ p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left x := Subtype.ext (F.apply_zero x.1)
      map_one_left x := Subtype.ext (F.apply_one x.1) }

section ofInclusion

variable {X Y Z : TopCat.{u}} {s t : Set X} {s' t' : Set Y} {s'' t'' : Set Z}
  (hst : s ⊆ t) (hst' : s' ⊆ t') (hst'' : s'' ⊆ t'')

/-- A continuous map `g : t → t'` carrying `s` into `s'` induces a map of pairs
`(t, s) ⟶ (t', s')`. -/
def ofInclusionMap (g : C(t, t')) (hg : ∀ x : t, (x : X) ∈ s → (g x : Y) ∈ s') :
    ofInclusion hst ⟶ ofInclusion hst' :=
  TopPair.ofHom (TopCat.ofHom g)
    (TopCat.ofHom ⟨fun x ↦ ⟨g ⟨x, hst x.2⟩, hg _ x.2⟩, by fun_prop⟩)

variable {hst hst'}

@[simp]
lemma ofInclusionMap_fst_apply (g : C(t, t')) (hg : ∀ x : t, (x : X) ∈ s → (g x : Y) ∈ s')
    (x : t) : Hom.fst (ofInclusionMap hst hst' g hg) x = g x := (rfl)

@[simp]
lemma ofInclusionMap_snd_apply (g : C(t, t')) (hg : ∀ x : t, (x : X) ∈ s → (g x : Y) ∈ s')
    (x : s) : (Hom.snd (ofInclusionMap hst hst' g hg) x).1 = (g ⟨x.1, hst x.2⟩).1 := (rfl)

@[simp]
lemma ofInclusionMap_id :
    ofInclusionMap hst hst (ContinuousMap.id t) (fun _ hx ↦ hx) = 𝟙 (ofInclusion hst) := by
  ext : 2 <;> rfl

@[reassoc]
lemma ofInclusionMap_comp (g : C(t, t')) (g' : C(t', t''))
    (hg : ∀ x : t, (x : X) ∈ s → (g x : Y) ∈ s')
    (hg' : ∀ x : t', (x : Y) ∈ s' → (g' x : Z) ∈ s'') :
    ofInclusionMap hst hst'' (g'.comp g) (fun x hx ↦ hg' (g x) (hg x hx)) =
      ofInclusionMap hst hst' g hg ≫ ofInclusionMap hst' hst'' g' hg' := by
  ext : 2 <;> rfl

/-- A homotopy between maps `t → t'` which keeps `s` inside `s'` at every time induces a homotopy
between the induced maps of pairs `(t, s) ⟶ (t', s')`. -/
def ofInclusionHomotopy {g₀ g₁ : C(t, t')} (F : g₀.Homotopy g₁)
    (hF : ∀ (τ : unitInterval) (x : t), (x : X) ∈ s → (F (τ, x) : Y) ∈ s') :
    Homotopy (ofInclusionMap hst hst' g₀ fun x hx ↦ F.apply_zero x ▸ hF 0 x hx)
      (ofInclusionMap hst hst' g₁ fun x hx ↦ F.apply_one x ▸ hF 1 x hx) where
  fst := F
  snd :=
    { toFun (p : unitInterval × s) := ⟨F (p.1, ⟨p.2.1, hst p.2.2⟩), hF p.1 _ p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left x := Subtype.ext (congrArg Subtype.val (F.apply_zero ⟨x.1, hst x.2⟩) :)
      map_one_left x := Subtype.ext (congrArg Subtype.val (F.apply_one ⟨x.1, hst x.2⟩) :) }

variable (hst) in
/-- The pair of `t` and the preimage of `s` in `t` is isomorphic to the pair `(t, s)`: the two
pairs have the same ambient space, and their subspaces are identified by the coercion to `X`. -/
def ofSubsetPreimageValIso :
    ofSubset (X := TopCat.of t) (Subtype.val ⁻¹' s) ≅ ofInclusion hst where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩)
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨⟨x.1, hst x.2⟩, x.2⟩, by fun_prop⟩)
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

@[simp]
lemma ofSubsetPreimageValIso_hom_fst_apply (x : t) :
    Hom.fst (ofSubsetPreimageValIso hst).hom x = x := (rfl)

@[simp]
lemma ofSubsetPreimageValIso_hom_snd_apply (x : (Subtype.val ⁻¹' s : Set t)) :
    (Hom.snd (ofSubsetPreimageValIso hst).hom x).1 = x.1.1 := (rfl)

@[simp]
lemma ofSubsetPreimageValIso_inv_fst_apply (x : t) :
    Hom.fst (ofSubsetPreimageValIso hst).inv x = x := (rfl)

@[simp]
lemma ofSubsetPreimageValIso_inv_snd_apply (x : s) :
    (Hom.snd (ofSubsetPreimageValIso hst).inv x).1 = ⟨x.1, hst x.2⟩ := (rfl)

variable (hst) in
/-- When `t` contains every point of `X`, the pair `(t, s)` is the pair `(X, s')` for any `s'` with
the same points as `s`. -/
def ofInclusionIsoOfSubset (ht : ∀ x, x ∈ t) {s₀ : Set X} (hs : ∀ x, x ∈ s ↔ x ∈ s₀) :
    ofInclusion hst ≅ ofSubset s₀ where
  hom := TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1, (hs _).1 x.2⟩, by fun_prop⟩)
  inv := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, ht x⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1, (hs _).2 x.2⟩, by fun_prop⟩)
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

@[simp]
lemma ofInclusionIsoOfSubset_hom_fst_apply (ht : ∀ x, x ∈ t) {s₀ : Set X}
    (hs : ∀ x, x ∈ s ↔ x ∈ s₀) (x : t) :
    Hom.fst (ofInclusionIsoOfSubset hst ht hs).hom x = x.1 := (rfl)

@[simp]
lemma ofInclusionIsoOfSubset_hom_snd_apply (ht : ∀ x, x ∈ t) {s₀ : Set X}
    (hs : ∀ x, x ∈ s ↔ x ∈ s₀) (x : s) :
    (Hom.snd (ofInclusionIsoOfSubset hst ht hs).hom x).1 = x.1 := (rfl)

end ofInclusion

section isIso

variable {P Q : TopPair.{u}} (f : P ⟶ Q)

/-- A map of topological pairs is determined by its map of ambient spaces, because the subspace
of the target is embedded. -/
lemma hom_ext_of_fst {g : P ⟶ Q} (h : Hom.fst f = Hom.fst g) : f = g := by
  ext a : 2
  · exact Q.isEmbedding_map.injective (by rw [Hom.w_apply, Hom.w_apply, h])
  · exact ConcreteCategory.congr_hom h a

/-- A map of topological pairs which is an isomorphism of the ambient spaces and is surjective
on the subspaces is an isomorphism of pairs.  The inverse on the subspaces is continuous because
the subspace of the source is embedded in its ambient space. -/
lemma isIso_of_isIso_fst_of_surjective_snd [IsIso (Hom.fst f)]
    (hf : Function.Surjective (Hom.snd f)) : IsIso f := by
  let e := TopCat.homeoOfIso (asIso (Hom.fst f))
  let g : Q.snd → P.snd := Function.surjInv hf
  have hmap (b : Q.snd) : P.map (g b) = e.symm (Q.map b) :=
    (e.symm_apply_eq.2 ((congrArg Q.map (Function.surjInv_eq hf b)).symm.trans
      (Hom.w_apply f (g b)))).symm
  have hgc : Continuous g := by
    rw [P.isEmbedding_map.isInducing.continuous_iff, show P.map ∘ g = e.symm ∘ Q.map from
      funext hmap]
    fun_prop
  exact ⟨TopPair.ofHom (inv (Hom.fst f)) (TopCat.ofHom ⟨g, hgc⟩) (by ext b; exact hmap b),
    hom_ext_of_fst _ (IsIso.hom_inv_id _), hom_ext_of_fst _ (IsIso.inv_hom_id _)⟩

/-- A pair `(X, A)` is isomorphic, by the identity of `X`, to the pair of `X` and the range of the
embedding of `A`. -/
noncomputable def isoOfSubsetRange (P : TopPair.{u}) : P ≅ ofSubset (Set.range P.map) where
  hom := TopPair.ofHom (𝟙 P.fst) (TopCat.ofHom ⟨_, P.isEmbedding_map.toHomeomorph.continuous⟩)
    (by ext; rfl)
  inv := TopPair.ofHom (𝟙 P.fst)
    (TopCat.ofHom ⟨_, P.isEmbedding_map.toHomeomorph.symm.continuous⟩)
    (by ext y; exact congrArg Subtype.val (P.isEmbedding_map.toHomeomorph.apply_symm_apply y))
  hom_inv_id := hom_ext_of_fst _ (Category.id_comp _)
  inv_hom_id := hom_ext_of_fst _ (Category.id_comp _)

@[simp]
lemma isoOfSubsetRange_hom_fst_apply (P : TopPair.{u}) (x : P.fst) :
    Hom.fst (isoOfSubsetRange P).hom x = x := (rfl)

@[simp]
lemma isoOfSubsetRange_hom_snd_apply (P : TopPair.{u}) (x : P.snd) :
    (Hom.snd (isoOfSubsetRange P).hom x).1 = P.map x := (rfl)

@[simp]
lemma isoOfSubsetRange_inv_fst_apply (P : TopPair.{u}) (x : P.fst) :
    Hom.fst (isoOfSubsetRange P).inv x = x := (rfl)

@[simp]
lemma isoOfSubsetRange_inv_snd_apply (P : TopPair.{u}) (y : (ofSubset (Set.range P.map)).snd) :
    P.map (Hom.snd (isoOfSubsetRange P).inv y) = y.1 :=
  congrArg Subtype.val (P.isEmbedding_map.toHomeomorph.apply_symm_apply y)

end isIso

section sigma

open Limits

variable {ι : Type u}

/-- The disjoint union `∐ᵢ (Xᵢ, Aᵢ) = (Σ i, Xᵢ, Σ i, Aᵢ)` of a family of topological pairs, the
coproduct of the family in `TopPair` (`TopPair.sigmaCofanIsColimit`). -/
abbrev sigma (P : ι → TopPair.{u}) : TopPair.{u} :=
  TopPair.of (A := TopCat.of (Σ i, (P i).snd)) (X := TopCat.of (Σ i, (P i).fst))
    (TopCat.ofHom ⟨Sigma.map id fun i ↦ (P i).map,
      continuous_sigma_map.2 fun i ↦ (P i).map.hom.continuous⟩)
    ((Topology.isEmbedding_sigmaMap Function.injective_id).2 fun i ↦ (P i).isEmbedding_map :
      Topology.IsEmbedding (Sigma.map id fun i ↦ ⇑(P i).map : (Σ i, (P i).snd) → Σ i, (P i).fst))

variable (P : ι → TopPair.{u})

/-- The inclusion `(Xᵢ, Aᵢ) ⟶ ∐ᵢ (Xᵢ, Aᵢ)` of a summand into the disjoint union of a family of
topological pairs. -/
abbrev sigmaι (i : ι) : P i ⟶ sigma P :=
  TopPair.ofHom (TopCat.sigmaι (fun i ↦ (P i).fst) i) (TopCat.sigmaι (fun i ↦ (P i).snd) i)

/-- The cofan of a family of topological pairs given by their disjoint union. -/
abbrev sigmaCofan : Cofan P :=
  Cofan.mk (sigma P) (sigmaι P)

/-- The disjoint union of a family of topological pairs is their coproduct in `TopPair`. -/
def sigmaCofanIsColimit : IsColimit (sigmaCofan P) :=
  Cofan.IsColimit.mk _
    (fun s ↦ TopPair.ofHom
      (TopCat.ofHom ⟨fun x ↦ Hom.fst (s.inj x.1) x.2,
        continuous_sigma fun i ↦ (Hom.fst (s.inj i)).hom.continuous⟩)
      (TopCat.ofHom ⟨fun x ↦ Hom.snd (s.inj x.1) x.2,
        continuous_sigma fun i ↦ (Hom.snd (s.inj i)).hom.continuous⟩)
      (by
        ext ⟨i, x⟩
        exact Hom.w_apply (s.inj i) x))
    (fun s i ↦ by ext : 2 <;> rfl)
    (fun s m hm ↦ by
      ext ⟨i, x⟩ : 2
      · exact ConcreteCategory.congr_hom (congrArg Hom.snd (hm i)) x
      · exact ConcreteCategory.congr_hom (congrArg Hom.fst (hm i)) x)

end sigma

section prodLeft

open MonoidalCategory

/-- The product `X × (Y, B) = (X × Y, X × B)` of a topological space `X`, on the left, with a
topological pair `P = (Y, B)`. -/
abbrev prodLeft (P : TopPair.{u}) (X : TopCat.{u}) : TopPair.{u} :=
  TopPair.of (X ◁ P.map) (Topology.IsEmbedding.id.prodMap P.isEmbedding_map)

/-- The map of products `X × (Y, B) ⟶ X' × (Y', B')` induced by a map of spaces `g : X ⟶ X'` and a
map of pairs `f : (Y, B) ⟶ (Y', B')`. -/
abbrev prodLeftMap {P P' : TopPair.{u}} {X X' : TopCat.{u}} (f : P ⟶ P') (g : X ⟶ X') :
    P.prodLeft X ⟶ P'.prodLeft X' :=
  TopPair.ofHom (g ⊗ₘ Hom.fst f) (g ⊗ₘ Hom.snd f) (by
    ext x
    exact Prod.ext rfl (Hom.w_apply f x.2))

/-- The map of ambient spaces underlying `prodLeftMap f g` is the product `g × f` of the maps. -/
@[simp]
lemma prodLeftMap_fst {P P' : TopPair.{u}} {X X' : TopCat.{u}} (f : P ⟶ P') (g : X ⟶ X') :
    Hom.fst (prodLeftMap f g) = g ⊗ₘ Hom.fst f :=
  (rfl)

@[simp]
lemma prodLeftMap_id (P : TopPair.{u}) (X : TopCat.{u}) :
    prodLeftMap (𝟙 P) (𝟙 X) = 𝟙 (P.prodLeft X) :=
  hom_ext_of_fst _ (by ext; rfl)

@[simp]
lemma prodLeftMap_comp {P P' P'' : TopPair.{u}} {X X' X'' : TopCat.{u}} (f : P ⟶ P')
    (f' : P' ⟶ P'') (g : X ⟶ X') (g' : X' ⟶ X'') :
    prodLeftMap (f ≫ f') (g ≫ g') = prodLeftMap f g ≫ prodLeftMap f' g' :=
  hom_ext_of_fst _ (by ext; rfl)

variable {X Y : TopCat.{u}} (A : Set X) (B : Set Y)

/-- The inclusion of pairs `(X × Y, X × B) ⟶ (X × Y, A × Y ∪ X × B)`, with `X × B` the product of
`X` with the subspace `B` and `A × Y ∪ X × B` the union of the preimages of `A` and `B` under the
projections. -/
def prodLeftToPreimageUnion :
    (ofSubset B).prodLeft (ofSubset A).fst ⟶ ofSubset
      (CartesianMonoidalCategory.fst X Y ⁻¹' A ∪ CartesianMonoidalCategory.snd X Y ⁻¹' B) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨(x.1, x.2.1), Or.inr x.2.2⟩, by fun_prop⟩)
    (by ext; rfl)

/-- The inclusion `(X × Y, X × B) ⟶ (X × Y, A × Y ∪ X × B)` is the identity of `X × Y`. -/
@[simp]
theorem prodLeftToPreimageUnion_fst :
    Hom.fst (prodLeftToPreimageUnion A B) = 𝟙 (X ⊗ Y) :=
  (rfl)

end prodLeft

section liftSnd

variable (X : TopPair.{u}) {Z : Type*} [TopologicalSpace Z]

/-- A continuous map into the ambient space of a pair that takes values in the subspace, viewed
as a continuous map into the subspace. It is continuous because `X.map` is an embedding. -/
noncomputable def liftSnd (g : C(Z, X.fst)) (hg : ∀ z, g z ∈ Set.range X.map) : C(Z, X.snd) :=
  (X.isEmbedding_map.toHomeomorph.symm : C(Set.range X.map, X.snd)).comp
    ⟨fun z => ⟨g z, hg z⟩, by fun_prop⟩

variable {X}

@[simp]
theorem map_liftSnd (g : C(Z, X.fst)) (hg : ∀ z, g z ∈ Set.range X.map) (z : Z) :
    X.map (X.liftSnd g hg z) = g z :=
  congrArg Subtype.val (X.isEmbedding_map.toHomeomorph.apply_symm_apply ⟨g z, hg z⟩)

theorem liftSnd_apply_eq_iff (g : C(Z, X.fst)) (hg : ∀ z, g z ∈ Set.range X.map) (z : Z)
    (a : X.snd) : X.liftSnd g hg z = a ↔ g z = X.map a := by
  rw [← X.isEmbedding_map.injective.eq_iff, map_liftSnd]

end liftSnd

section prodRight

open MonoidalCategory

/-- The product `(X × Y, A × Y)` of a topological pair `P = (X, A)` with a space `Y`: its
embedding is `P.map ▷ Y`, the product of the embedding of `P` with the identity of `Y`. -/
abbrev prodRight (P : TopPair.{u}) (Y : TopCat.{u}) : TopPair.{u} :=
  TopPair.of (P.map ▷ Y) (P.isEmbedding_map.prodMap Topology.IsEmbedding.id)

/-- For the pair of a subset `A ⊆ X`, the product pair `(X × Y, A × Y)` is the pair of the
preimage of `A` under the first projection of `X × Y`. -/
def ofSubsetProdRightIso {X : TopCat.{u}} (A : Set X) (Y : TopCat.{u}) :
    (ofSubset A).prodRight Y ≅ ofSubset (X := TopCat.of (X × Y)) (Prod.fst ⁻¹' A) where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨(x.1.1, x.2), x.1.2⟩, by fun_prop⟩)
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ (⟨x.1.1, x.2⟩, x.1.2), by fun_prop⟩)
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

@[simp]
lemma ofSubsetProdRightIso_hom_fst_apply {X : TopCat.{u}} (A : Set X) (Y : TopCat.{u})
    (x : X × Y) : Hom.fst (ofSubsetProdRightIso A Y).hom x = x := (rfl)

@[simp]
lemma ofSubsetProdRightIso_inv_fst_apply {X : TopCat.{u}} (A : Set X) (Y : TopCat.{u})
    (x : X × Y) : Hom.fst (ofSubsetProdRightIso A Y).inv x = x := (rfl)

end prodRight

section prodSubspace

open MonoidalCategory Topology

variable (P Q : TopPair.{u})

/-- The subspace `A × Y ∪ X × B` of the product `X × Y` of the ambient spaces of two pairs
`P = (X, A)` and `Q = (Y, B)`: the union of the preimages of `A` and of `B` under the two
projections. -/
abbrev prodSubspace : Set ↑(P.fst ⊗ Q.fst : TopCat.{u}) :=
  CartesianMonoidalCategory.fst P.fst Q.fst ⁻¹' Set.range P.map ∪
    CartesianMonoidalCategory.snd P.fst Q.fst ⁻¹' Set.range Q.map

/-- The inclusion `A × Y ⟶ A × Y ∪ X × B`. -/
def prodSubspaceInl : P.snd ⊗ Q.fst ⟶ TopCat.of (P.prodSubspace Q) :=
  TopCat.ofHom ⟨fun x ↦ ⟨(P.map x.1, x.2), Or.inl ⟨x.1, rfl⟩⟩, by fun_prop⟩

/-- The inclusion `X × B ⟶ A × Y ∪ X × B`. -/
def prodSubspaceInr : P.fst ⊗ Q.snd ⟶ TopCat.of (P.prodSubspace Q) :=
  TopCat.ofHom ⟨fun x ↦ ⟨(x.1, Q.map x.2), Or.inr ⟨x.2, rfl⟩⟩, by fun_prop⟩

@[simp]
theorem coe_prodSubspaceInl_apply (x : ↑(P.snd ⊗ Q.fst : TopCat.{u})) :
    (P.prodSubspaceInl Q x : ↑(P.fst ⊗ Q.fst : TopCat.{u})) = (P.map x.1, x.2) :=
  (rfl)

@[simp]
theorem coe_prodSubspaceInr_apply (x : ↑(P.fst ⊗ Q.snd : TopCat.{u})) :
    (P.prodSubspaceInr Q x : ↑(P.fst ⊗ Q.fst : TopCat.{u})) = (x.1, Q.map x.2) :=
  (rfl)

theorem isEmbedding_prodSubspaceInr : IsEmbedding (P.prodSubspaceInr Q) :=
  IsEmbedding.subtypeVal.of_comp_iff.1 ((IsEmbedding.id (X := P.fst)).prodMap Q.isEmbedding_map)

/-- The pair `(A × Y ∪ X × B, X × B)`, the target of the excision map of the product pair. -/
abbrev prodExcisionPair : TopPair.{u} :=
  TopPair.of (P.prodSubspaceInr Q) (P.isEmbedding_prodSubspaceInr Q)

/-- The **excision map** `(A × Y, A × B) ⟶ (A × Y ∪ X × B, X × B)` of the product pair, given by
the inclusions. -/
def prodExcisionMap : Q.prodLeft P.snd ⟶ P.prodExcisionPair Q :=
  TopPair.ofHom (P.prodSubspaceInl Q) (P.map ▷ Q.snd) (by ext; rfl)

@[simp]
lemma prodExcisionMap_fst_apply (x : ↑(P.snd ⊗ Q.fst : TopCat.{u})) :
    Hom.fst (P.prodExcisionMap Q) x = P.prodSubspaceInl Q x := (rfl)

@[simp]
lemma prodExcisionMap_snd_apply (x : ↑(P.snd ⊗ Q.snd : TopCat.{u})) :
    Hom.snd (P.prodExcisionMap Q) x = (P.map x.1, x.2) := (rfl)

/-- The map of pairs `(X × Y, X × B) ⟶ (X × Y, A × Y ∪ X × B)` given by the identity of `X × Y`. -/
def prodLeftToProdSubspace : Q.prodLeft P.fst ⟶ ofSubset (P.prodSubspace Q) :=
  TopPair.ofHom (𝟙 _) (P.prodSubspaceInr Q) (by ext; rfl)

@[simp]
lemma prodLeftToProdSubspace_fst_apply (x : ↑(P.fst ⊗ Q.fst : TopCat.{u})) :
    Hom.fst (P.prodLeftToProdSubspace Q) x = x := (rfl)

@[simp]
lemma prodLeftToProdSubspace_snd_apply (x : ↑(P.fst ⊗ Q.snd : TopCat.{u})) :
    Hom.snd (P.prodLeftToProdSubspace Q) x = P.prodSubspaceInr Q x := (rfl)

/-- The map of pairs `(A × Y ∪ X × B, X × B) ⟶ (X × Y, X × B)` given by the inclusion. -/
def prodExcisionPairToProdLeft : P.prodExcisionPair Q ⟶ Q.prodLeft P.fst :=
  TopPair.ofHom (ofSubset (P.prodSubspace Q)).map (𝟙 _) (by ext; rfl)

@[simp]
lemma prodExcisionPairToProdLeft_fst_apply (x : P.prodSubspace Q) :
    Hom.fst (P.prodExcisionPairToProdLeft Q) x = x.1 := (rfl)

@[simp]
lemma prodExcisionPairToProdLeft_snd_apply (x : ↑(P.fst ⊗ Q.snd : TopCat.{u})) :
    Hom.snd (P.prodExcisionPairToProdLeft Q) x = x := (rfl)

end prodSubspace

end TopPair

namespace TopCat

open MonoidalCategory CartesianMonoidalCategory

/-- For `S ⊆ T`, the identity of `X` carries `X ∖ T` into `X ∖ S`. -/
lemma mapsTo_id_compl {X : TopCat.{u}} {S T : Set X} (h : S ⊆ T) : Set.MapsTo (𝟙 X) Tᶜ Sᶜ :=
  fun _ hx hS ↦ hx (h hS)

section RestrictPreimage

variable {X : TopCat.{u}} {Y : Type*} (π : X → Y) (Z : Set X)

/-- The inclusion `(π⁻¹ S, π⁻¹ S ∩ Z) ⟶ (X, Z)` of the restriction of the pair `(X, Z)` over a
subset `S` of the base of a map `π : X → Y`. -/
def restrictPreimagePairMap (S : Set Y) :
    TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S) ⟶ TopPair.ofSubset Z :=
  TopPair.ofHom (ofHom (ContinuousMap.subtypeVal _)) (ofHom ⟨fun x ↦ ⟨x.1, x.2.2⟩, by fun_prop⟩)
    (by ext; rfl)

@[simp]
lemma restrictPreimagePairMap_fst_apply (S : Set Y) (x : ↥(π ⁻¹' S)) :
    TopPair.Hom.fst (restrictPreimagePairMap π Z S) x = x.1 :=
  (rfl)

@[simp]
lemma restrictPreimagePairMap_snd_apply (S : Set Y) (x : ↥(π ⁻¹' S ∩ Z)) :
    TopPair.Hom.snd (restrictPreimagePairMap π Z S) x = ⟨x.1, x.2.2⟩ :=
  (rfl)

/-- For subsets `U` and `V` of the base, the union `(π⁻¹ U ∪ π⁻¹ V, π⁻¹ U ∩ Z ∪ π⁻¹ V ∩ Z)` of
the pairs over `U` and over `V` is the pair over `U ∪ V`. -/
def restrictPreimagePairUnionIso (U V : Set Y) :
    TopPair.ofInclusion (Set.union_subset_union
      (Set.inter_subset_left : π ⁻¹' U ∩ Z ⊆ π ⁻¹' U)
      (Set.inter_subset_left : π ⁻¹' V ∩ Z ⊆ π ⁻¹' V)) ≅
      TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' (U ∪ V) ∩ Z ⊆ π ⁻¹' (U ∪ V)) where
  hom := TopPair.ofHom (ofHom (ContinuousMap.inclusion fun _ h ↦ h))
    (ofHom (ContinuousMap.inclusion fun _ h ↦
      h.elim (fun h ↦ ⟨Or.inl h.1, h.2⟩) fun h ↦ ⟨Or.inr h.1, h.2⟩)) (by ext; rfl)
  inv := TopPair.ofHom (ofHom (ContinuousMap.inclusion fun _ h ↦ h))
    (ofHom (ContinuousMap.inclusion fun _ h ↦
      h.1.elim (fun h' ↦ Or.inl ⟨h', h.2⟩) fun h' ↦ Or.inr ⟨h', h.2⟩)) (by ext; rfl)
  hom_inv_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  inv_hom_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

@[simp]
lemma restrictPreimagePairUnionIso_hom_fst_apply (U V : Set Y) (x : ↥(π ⁻¹' U ∪ π ⁻¹' V)) :
    (TopPair.Hom.fst (restrictPreimagePairUnionIso π Z U V).hom x).1 = x.1 :=
  (rfl)

@[simp]
lemma restrictPreimagePairUnionIso_inv_fst_apply (U V : Set Y) (x : ↥(π ⁻¹' (U ∪ V))) :
    (TopPair.Hom.fst (restrictPreimagePairUnionIso π Z U V).inv x).1 = x.1 :=
  (rfl)

/-- For subsets `U` and `V` of the base, the intersection
`(π⁻¹ U ∩ π⁻¹ V, (π⁻¹ U ∩ Z) ∩ (π⁻¹ V ∩ Z))` of the pairs over `U` and over `V` is the pair over
`U ∩ V`. -/
def restrictPreimagePairInterIso (U V : Set Y) :
    TopPair.ofInclusion (Set.inter_subset_inter
      (Set.inter_subset_left : π ⁻¹' U ∩ Z ⊆ π ⁻¹' U)
      (Set.inter_subset_left : π ⁻¹' V ∩ Z ⊆ π ⁻¹' V)) ≅
      TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' (U ∩ V) ∩ Z ⊆ π ⁻¹' (U ∩ V)) where
  hom := TopPair.ofHom (ofHom (ContinuousMap.inclusion fun _ h ↦ h))
    (ofHom (ContinuousMap.inclusion fun _ h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)) (by ext; rfl)
  inv := TopPair.ofHom (ofHom (ContinuousMap.inclusion fun _ h ↦ h))
    (ofHom (ContinuousMap.inclusion fun _ h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩)) (by ext; rfl)
  hom_inv_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  inv_hom_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

@[simp]
lemma restrictPreimagePairInterIso_hom_fst_apply (U V : Set Y) (x : ↥(π ⁻¹' U ∩ π ⁻¹' V)) :
    (TopPair.Hom.fst (restrictPreimagePairInterIso π Z U V).hom x).1 = x.1 :=
  (rfl)

@[simp]
lemma restrictPreimagePairInterIso_inv_fst_apply (U V : Set Y) (x : ↥(π ⁻¹' (U ∩ V))) :
    (TopPair.Hom.fst (restrictPreimagePairInterIso π Z U V).inv x).1 = x.1 :=
  (rfl)

variable {S W : Set Y}

/-- For `S ⊆ W`, restricting the pair `(X, Z)` over `W` along `π`, and then the resulting pair over
the preimage of `S` in `W` along the restriction `π⁻¹ W → W` of `π`, is restricting `(X, Z)` over
`S`. -/
def restrictPreimagePairRestrictPreimageIso (hSW : S ⊆ W) :
    TopPair.ofInclusion (X := of ↥(π ⁻¹' W)) (Set.inter_subset_left :
      W.restrictPreimage π ⁻¹' ((↑) ⁻¹' S) ∩ ((↑) ⁻¹' (π ⁻¹' W ∩ Z)) ⊆
        W.restrictPreimage π ⁻¹' ((↑) ⁻¹' S)) ≅
      TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S) where
  hom := TopPair.ofHom (ofHom ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩)
    (ofHom ⟨fun x ↦ ⟨x.1.1, x.2.1, x.2.2.2⟩, by fun_prop⟩) (by ext; rfl)
  inv := TopPair.ofHom (ofHom ⟨fun x ↦ ⟨⟨x.1, hSW x.2⟩, x.2⟩, by fun_prop⟩)
    (ofHom ⟨fun x ↦ ⟨⟨x.1, hSW x.2.1⟩, x.2.1, hSW x.2.1, x.2.2⟩, by fun_prop⟩) (by ext; rfl)
  hom_inv_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  inv_hom_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

@[simp]
lemma restrictPreimagePairRestrictPreimageIso_hom_fst_apply (hSW : S ⊆ W)
    (x : ↥(W.restrictPreimage π ⁻¹' (((↑) : W → Y) ⁻¹' S))) :
    (TopPair.Hom.fst (restrictPreimagePairRestrictPreimageIso π Z hSW).hom x).1 = x.1.1 :=
  (rfl)

@[simp]
lemma restrictPreimagePairRestrictPreimageIso_inv_fst_apply (hSW : S ⊆ W) (x : ↥(π ⁻¹' S)) :
    ((TopPair.Hom.fst (restrictPreimagePairRestrictPreimageIso π Z hSW).inv x).1).1 = x.1 :=
  (rfl)

end RestrictPreimage

end TopCat

namespace TopCat.Hom

variable {E E' B : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B}

/-- The map of pairs `(p⁻¹(T), p⁻¹(S)) ⟶ (p'⁻¹(T), p'⁻¹(S))` induced by a map `f` over `B`, that is
with `f ≫ p' = p`, for nested subsets `S ⊆ T` of `B`. -/
def preimagePairMap (f : E ⟶ E') (hf : f ≫ p' = p) {S T : Set B} (hST : S ⊆ T) :
    TopPair.ofInclusion (X := E) (Set.preimage_mono (f := p) hST) ⟶
      TopPair.ofInclusion (X := E') (Set.preimage_mono (f := p') hST) :=
  TopPair.ofHom (f.preimageMap hf T) (f.preimageMap hf S) (by
    ext x
    exact Subtype.ext ((f.coe_preimageMap_apply hf S x).trans
      (f.coe_preimageMap_apply hf T (Set.inclusion (Set.preimage_mono hST) x)).symm))

@[simp]
lemma preimagePairMap_fst (f : E ⟶ E') (hf : f ≫ p' = p) {S T : Set B} (hST : S ⊆ T) :
    TopPair.Hom.fst (preimagePairMap f hf hST) = f.preimageMap hf T :=
  (rfl)

@[simp]
lemma preimagePairMap_snd (f : E ⟶ E') (hf : f ≫ p' = p) {S T : Set B} (hST : S ⊆ T) :
    TopPair.Hom.snd (preimagePairMap f hf hST) = f.preimageMap hf S :=
  (rfl)

@[simp]
lemma preimagePairMap_id (hf : 𝟙 E ≫ p = p) {S T : Set B} (hST : S ⊆ T) :
    preimagePairMap (𝟙 E) hf hST = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (preimageMap_id hf T)

end TopCat.Hom
