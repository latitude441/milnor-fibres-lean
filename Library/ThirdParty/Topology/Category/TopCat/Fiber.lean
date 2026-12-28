/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Topology.Category.TopCat.Basic
public import Library.ThirdParty.Topology.ContinuousMap.RestrictPreimage

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Category/TopCat/Fiber.lean). -/

public section

open CategoryTheory

universe u

namespace TopCat.Hom

variable {E B : TopCat.{u}}

/-- The fibre `p ⁻¹' {b}` of a morphism `p : E ⟶ B` over a point `b`, with the subspace
topology. -/
abbrev fiber (p : E ⟶ B) (b : B) : TopCat.{u} := TopCat.of (p ⁻¹' {b})

/-- The inclusion of the fibre of `p` over `b` into `E`. -/
def fiberι (p : E ⟶ B) (b : B) : p.fiber b ⟶ E := TopCat.ofHom ⟨Subtype.val, by fun_prop⟩

@[simp]
lemma fiberι_apply (p : E ⟶ B) (b : B) (x : p.fiber b) : p.fiberι b x = x.1 := (rfl)

/-- The morphism `p` sends every point of its fibre over `b` to `b`. -/
@[simp]
lemma apply_coe_fiber (p : E ⟶ B) (b : B) (x : p.fiber b) : p x.1 = b :=
  x.2

/-- The restriction `p⁻¹(S) ⟶ p'⁻¹(S)` of a map `f` over `B`, that is with `f ≫ p' = p`, to the
parts over a subset `S` of `B`: the morphism of `TauCeti.restrictPreimageMap`. -/
def preimageMap {E' : TopCat.{u}} (f : E ⟶ E') {p : E ⟶ B} {p' : E' ⟶ B}
    (hf : f ≫ p' = p) (S : Set B) : TopCat.of (p ⁻¹' S) ⟶ TopCat.of (p' ⁻¹' S) :=
  TopCat.ofHom (TauCeti.restrictPreimageMap S (congrArg TopCat.Hom.hom hf))

@[simp]
lemma coe_preimageMap_apply {E' : TopCat.{u}} (f : E ⟶ E') {p : E ⟶ B} {p' : E' ⟶ B}
    (hf : f ≫ p' = p) (S : Set B) (x : TopCat.of (p ⁻¹' S)) : (f.preimageMap hf S x : E') = f x :=
  TauCeti.coe_restrictPreimageMap S _ x

@[simp]
lemma preimageMap_id {p : E ⟶ B} (hf : 𝟙 E ≫ p = p) (S : Set B) :
    preimageMap (𝟙 E) hf S = 𝟙 _ :=
  congrArg TopCat.ofHom (TauCeti.restrictPreimageMap_id S)

end TopCat.Hom

namespace ContinuousMap

variable {E' B' : Type u} [TopologicalSpace E'] [TopologicalSpace B'] {Y : Set B'} {y : B'}

/-- The inclusion `p⁻¹(y) → p⁻¹(Y)` of the fibre over a point `y ∈ Y` into the preimage of `Y`. -/
def preimageInclusion (p : C(E', B')) (hy : y ∈ Y) :
    TopCat.of (p ⁻¹' {y}) ⟶ TopCat.of (p ⁻¹' Y) :=
  TopCat.ofHom (ContinuousMap.inclusion (Set.preimage_mono (Set.singleton_subset_iff.2 hy)))

@[simp]
theorem hom_preimageInclusion (p : C(E', B')) (hy : y ∈ Y) :
    (p.preimageInclusion hy).hom =
      ContinuousMap.inclusion (Set.preimage_mono (Set.singleton_subset_iff.2 hy)) :=
  (rfl)

/-- The fibre `p⁻¹(y)` is the fibre over `y` of the restriction `p⁻¹(Y) → Y`. -/
def preimageSingletonHomeomorphFiber (p : C(E', B')) (hy : y ∈ Y) :
    (p ⁻¹' {y}) ≃ₜ (p.restrictPreimage Y ⁻¹' {⟨y, hy⟩}) where
  toFun e := ⟨⟨e.1, Set.mem_preimage.2 ((Set.mem_singleton_iff.1 e.2).symm ▸ hy)⟩,
    Subtype.ext e.2⟩
  invFun e := ⟨e.1.1, congrArg Subtype.val e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem coe_coe_preimageSingletonHomeomorphFiber_apply (p : C(E', B')) (hy : y ∈ Y)
    (e : p ⁻¹' {y}) : ((p.preimageSingletonHomeomorphFiber hy e).1 : E') = e :=
  (rfl)

@[simp]
theorem coe_preimageSingletonHomeomorphFiber_symm_apply (p : C(E', B')) (hy : y ∈ Y)
    (e : p.restrictPreimage Y ⁻¹' {⟨y, hy⟩}) :
    ((p.preimageSingletonHomeomorphFiber hy).symm e : E') = e.1.1 :=
  (rfl)

end ContinuousMap

namespace CategoryTheory.CommSq

variable {E B E' B' E'' B'' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {p'' : E'' ⟶ B''}
  {f : E ⟶ E'} {g : B ⟶ B'} {f' : E' ⟶ E''} {g' : B' ⟶ B''}

/-- A map of fibrations, that is, a commutative square from `p` to `p'`, maps the fibre of `p`
over `b` to the fibre of `p'` over `g b`. -/
def fiberMap (sq : CommSq f p p' g) (b : B) : p.fiber b ⟶ p'.fiber (g b) :=
  TopCat.ofHom
    { toFun x := ⟨f x.1, by simpa using ConcreteCategory.congr_hom sq.w x.1⟩
      continuous_toFun := by fun_prop }

@[simp]
lemma fiberMap_apply_coe (sq : CommSq f p p' g) (b : B) (x : p.fiber b) :
    (sq.fiberMap b x : E') = f x.1 := (rfl)

/-- The identity square induces the identity on fibres. -/
@[simp]
lemma fiberMap_id (sq : CommSq (𝟙 E) p p (𝟙 B)) (b : B) : sq.fiberMap b = 𝟙 _ := (rfl)

end CategoryTheory.CommSq
