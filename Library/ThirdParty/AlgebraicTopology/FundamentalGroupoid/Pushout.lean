/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Basic
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Glue
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.InducedCategory

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/FundamentalGroupoid/Pushout.lean). -/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

namespace FundamentalGroupoid

open _root_.FundamentalGroupoid

section Glue

/-- The cover of `X` by `A` and `B`, indexed by `Bool`. -/
private abbrev twoCover (A B : Set X) : Bool → Set X := fun b ↦ Bool.rec B A b

private theorem exists_twoCover_mem_nhds (hCover : interior A ∪ interior B = univ) (y : X) :
    ∃ b, twoCover A B b ∈ 𝓝 y := by
  rcases (hCover ▸ mem_univ y : y ∈ interior A ∪ interior B) with hy | hy
  · exact ⟨true, mem_interior_iff_mem_nhds.1 hy⟩
  · exact ⟨false, mem_interior_iff_mem_nhds.1 hy⟩

private def swapInter : C(↥(B ∩ A), ↥(A ∩ B)) where
  toFun z := ⟨z.1, z.2.2, z.2.1⟩
  continuous_toFun := continuous_subtype_val.subtype_mk fun z ↦ ⟨z.2.2, z.2.1⟩

variable {D : Type*} [Category D]

/-- Functors out of the fundamental groupoids of `A` and `B` which agree on `A ∩ B`, as a family
indexed by `twoCover A B`, satisfy the compatibility hypothesis of the gluing theorem. -/
private theorem twoCover_compatibility (FA : FundamentalGroupoid A ⥤ D)
    (FB : FundamentalGroupoid B ⥤ D)
    (h : map (ContinuousMap.inclusion inter_subset_left) ⋙ FA =
      map (ContinuousMap.inclusion inter_subset_right) ⋙ FB) (i j : Bool) :
    map (ContinuousMap.inclusion
        (inter_subset_left : twoCover A B i ∩ twoCover A B j ⊆ twoCover A B i)) ⋙
        (Bool.rec FB FA i : FundamentalGroupoid (twoCover A B i) ⥤ D) =
      map (ContinuousMap.inclusion
        (inter_subset_right : twoCover A B i ∩ twoCover A B j ⊆ twoCover A B j)) ⋙
        (Bool.rec FB FA j : FundamentalGroupoid (twoCover A B j) ⥤ D) := by
  cases i <;> cases j
  · rfl
  ·
    have hr : map (ContinuousMap.inclusion (inter_subset_left : B ∩ A ⊆ B)) =
        map (swapInter (A := A) (B := B)) ⋙
          map (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B)) := by
      rw [← FundamentalGroupoid.map_comp]
      congr 1
    have hl : map (ContinuousMap.inclusion (inter_subset_right : B ∩ A ⊆ A)) =
        map (swapInter (A := A) (B := B)) ⋙
          map (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A)) := by
      rw [← FundamentalGroupoid.map_comp]
      congr 1
    rw [hr, hl]
    exact congrArg (map (swapInter (A := A) (B := B)) ⋙ ·) h.symm
  · exact h
  · rfl

variable (hCover : interior A ∪ interior B = univ) (FA : FundamentalGroupoid A ⥤ D)
  (FB : FundamentalGroupoid B ⥤ D)
  (h : map (ContinuousMap.inclusion inter_subset_left) ⋙ FA =
    map (ContinuousMap.inclusion inter_subset_right) ⋙ FB)

/-- **Gluing two functors out of fundamental groupoids.** If the interiors of `A` and `B` cover
`X`, and `FA` and `FB` are functors out of the fundamental groupoids of `A` and `B` which agree
on the fundamental groupoid of `A ∩ B`, this is the functor out of the fundamental groupoid of
`X` which restricts to `FA` and to `FB` (`map_subtypeVal_comp_glueTwo_left`,
`map_subtypeVal_comp_glueTwo_right`); it is the unique such functor (`eq_glueTwo`). -/
def glueTwo : FundamentalGroupoid X ⥤ D :=
  glue (exists_twoCover_mem_nhds hCover)
    (fun b ↦ (Bool.rec FB FA b : FundamentalGroupoid (twoCover A B b) ⥤ D))
    (twoCover_compatibility FA FB h)

/-- The glued functor restricts to `FA` on the fundamental groupoid of `A`. -/
@[simp]
theorem map_subtypeVal_comp_glueTwo_left :
    map (ContinuousMap.subtypeVal A) ⋙ glueTwo hCover FA FB h = FA :=
  map_subtypeVal_comp_glue (exists_twoCover_mem_nhds hCover) _ (twoCover_compatibility FA FB h)
    true

/-- The glued functor restricts to `FB` on the fundamental groupoid of `B`. -/
@[simp]
theorem map_subtypeVal_comp_glueTwo_right :
    map (ContinuousMap.subtypeVal B) ⋙ glueTwo hCover FA FB h = FB :=
  map_subtypeVal_comp_glue (exists_twoCover_mem_nhds hCover) _ (twoCover_compatibility FA FB h)
    false

end Glue

end FundamentalGroupoid

open _root_.FundamentalGroupoid

end TauCeti
