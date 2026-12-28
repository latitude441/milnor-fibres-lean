/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialSet/Restrict.lean). -/

public section

open CategoryTheory

universe w

namespace SSet.Subcomplex

variable {X Y : SSet.{w}} (S : X.Subcomplex) (p : Y ⟶ X)

instance [Mono p] : Mono (S.fromPreimage p) := mono_of_mono_fac (S.fromPreimage_ι p)

/-- A simplex of `S` lies in the image of the preimage of `S` under `p` exactly when it lies in
the image of `p`. -/
lemma mem_range_fromPreimage_app_iff {n : SimplexCategoryᵒᵖ} (x : (S : SSet).obj n) :
    x ∈ Set.range ((S.fromPreimage p).app n) ↔ x.1 ∈ Set.range (p.app n) :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, congr_arg Subtype.val ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨⟨a, by simp [ha]⟩, Subtype.ext ha⟩⟩

end SSet.Subcomplex

namespace SSetPair

variable (P : SSetPair.{w}) (S : P.right.Subcomplex)

/-- The restriction of a pair of simplicial sets `P` to a subcomplex `S` of its ambient simplicial
set: the pair `(S, S ∩ P.left)`, whose subcomplex is the preimage of `S` under `P.hom`. -/
abbrev restrict : SSetPair.{w} := SSetPair.of (S.fromPreimage P.hom)

/-- The inclusion of the restriction of a pair to a subcomplex into the pair. -/
def restrictι : P.restrict S ⟶ P :=
  SSetPair.homMk (S.preimage P.hom).ι S.ι

@[simp]
lemma restrictι_left : (P.restrictι S).left = (S.preimage P.hom).ι := (rfl)

@[simp]
lemma restrictι_right : (P.restrictι S).right = S.ι := (rfl)

/-- A simplex of the restricted pair comes from its subcomplex exactly when the underlying simplex
of `P` comes from the subcomplex of `P`. -/
lemma mem_range_restrict_hom_app_iff {n : SimplexCategoryᵒᵖ} (x : (P.restrict S).right.obj n) :
    x ∈ Set.range ((P.restrict S).hom.app n) ↔ x.1 ∈ Set.range (P.hom.app n) :=
  S.mem_range_fromPreimage_app_iff P.hom x

variable {P S} {P' : SSetPair.{w}} {S' : P'.right.Subcomplex} (f : P ⟶ P')
  (h : S ≤ S'.preimage f.right)

/-- A morphism of pairs `f : P ⟶ P'` carrying a subcomplex `S` of `P.right` into a subcomplex `S'`
of `P'.right` restricts to a morphism of the restricted pairs. -/
def restrictMap : P.restrict S ⟶ P'.restrict S' :=
  SSetPair.homMk
    (SSet.Subcomplex.lift ((S.preimage P.hom).ι ≫ f.left) (by
      have hw : f.left ≫ P'.hom = P.hom ≫ f.right := f.w
      rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff,
        ← SSet.Subcomplex.preimage_comp, hw]
      exact SSet.Subcomplex.preimage_monotone P.hom h))
    (SSet.Subcomplex.lift (S.ι ≫ f.right) (by
      rwa [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff]))
    (by ext n x; exact Subtype.ext congr($(f.w).app n x.1))

@[simp]
lemma restrictMap_left_app_coe {n : SimplexCategoryᵒᵖ} (x : (P.restrict S).left.obj n) :
    ((restrictMap f h).left.app n x).1 = f.left.app n x.1 := (rfl)

@[simp]
lemma restrictMap_right_app_coe {n : SimplexCategoryᵒᵖ} (x : (P.restrict S).right.obj n) :
    ((restrictMap f h).right.app n x).1 = f.right.app n x.1 := (rfl)

/-- The restriction of a morphism of pairs commutes with the inclusions of the restricted pairs. -/
@[reassoc (attr := simp)]
lemma restrictMap_comp_restrictι :
    restrictMap f h ≫ P'.restrictι S' = P.restrictι S ≫ f := by
  ext : 2 <;> rfl

variable (P S) in
/-- Restricting the identity of a pair gives the identity of the restricted pair. -/
@[simp]
lemma restrictMap_id (h : S ≤ S.preimage (𝟙 P.right)) :
    restrictMap (𝟙 P) h = 𝟙 (P.restrict S) := by
  ext : 2 <;> rfl

end SSetPair
