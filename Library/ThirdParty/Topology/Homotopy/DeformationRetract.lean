/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Homeomorph.Defs

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/DeformationRetract.lean). -/

public section

open Set Function

namespace ContinuousMap.HomotopicRel

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Compose the relative homotopies of two strong deformation retractions. The first
retraction must be a left inverse of its inclusion; no separation or closedness is needed. -/
theorem comp_retractions {i : C(Y, X)} {j : C(Z, Y)} {r : C(X, Y)} {s : C(Y, Z)}
    (hX : (ContinuousMap.id X).HomotopicRel (i.comp r) (range i))
    (hY : (ContinuousMap.id Y).HomotopicRel (j.comp s) (range j))
    (hr : LeftInverse r i) :
    (ContinuousMap.id X).HomotopicRel ((i.comp j).comp (s.comp r)) (range (i.comp j)) := by
  obtain ⟨H⟩ := hX
  obtain ⟨G⟩ := hY
  let H' : (ContinuousMap.id X).HomotopyRel (i.comp r) (range (i.comp j)) :=
    { H with prop' := fun t x hx => H.eq_fst t (by
        obtain ⟨z, rfl⟩ := hx
        exact mem_range_self (j z)) }
  let G' : (i.comp r).HomotopyRel ((i.comp j).comp (s.comp r))
      (range (i.comp j)) :=
    { toFun := fun p => i (G (p.1, r p.2))
      continuous_toFun := i.continuous.comp
        (G.continuous.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd)))
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := by
        rintro t x ⟨z, rfl⟩
        simpa only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, hr (j z),
          ContinuousMap.id_apply] using congrArg i (G.eq_fst t (mem_range_self z)) }
  exact ⟨H'.trans G'⟩

end ContinuousMap.HomotopicRel

namespace ContinuousMap.HomotopyEquiv

open scoped unitInterval

/-- **A deformation retraction gives a homotopy equivalence.** If `r : C(Z, Y)` is a left inverse
of `i : C(Y, Z)` and `i ∘ r` is homotopic to the identity of `Z`, then `i` is a homotopy
equivalence `Y ≃ₕ Z` with homotopy inverse `r`. -/
def ofDeformationRetraction {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) : Y ≃ₕ Z where
  toFun := i
  invFun := r
  left_inv :=
    have h : r.comp i = ContinuousMap.id Y := ContinuousMap.ext hri
    h ▸ ContinuousMap.Homotopic.refl _
  right_inv := hir

/-- The forward continuous map of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` is `i`. -/
@[simp]
theorem ofDeformationRetraction_toFun {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) :
    (ofDeformationRetraction i r hri hir).toFun = i :=
  (rfl)

/-- The inverse continuous map of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` is `r`. -/
@[simp]
theorem ofDeformationRetraction_invFun {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) :
    (ofDeformationRetraction i r hri hir).invFun = r :=
  (rfl)

/-- The homotopy inverse of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` acts on points
as `r`. -/
@[simp]
theorem ofDeformationRetraction_symm_apply {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) (z : Z) :
    (ofDeformationRetraction i r hri hir).symm z = r z :=
  (rfl)

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- **The inclusion of a weak deformation retract is a homotopy equivalence.** Let `A ⊆ B`, and
let `H : I × B → X` be a deformation of `B` within `B` which starts at the identity, ends inside
`A`, and keeps `A` inside `A` at all times. Then the inclusion `A → B` is a homotopy equivalence,
whose homotopy inverse is the end map of `H`. -/
def ofWeakDeformationRetraction (hAB : A ⊆ B) (H : I × B → X) (hH : Continuous H)
    (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) ∈ A)
    (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A) : A ≃ₕ B where
  toFun := ContinuousMap.inclusion hAB
  invFun := ⟨fun x ↦ ⟨H (1, x), h₁ x⟩, by fun_prop⟩
  left_inv := ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ ⟨H (p.1, ContinuousMap.inclusion hAB p.2), hHA p.1 _ p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun a ↦ Subtype.ext (h₀ _)
      map_one_left := fun _ ↦ rfl }⟩
  right_inv := ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ ⟨H p, hHB p⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (h₀ x)
      map_one_left := fun _ ↦ rfl }⟩

/-- The homotopy equivalence `ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction` is the
inclusion. -/
@[simp]
theorem coe_ofWeakDeformationRetraction_apply (hAB : A ⊆ B) (H : I × B → X) (hH : Continuous H)
    (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) ∈ A)
    (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A) (a : A) :
    (ofWeakDeformationRetraction hAB H hH hHB h₀ h₁ hHA a : X) = a :=
  (rfl)

/-- The homotopy inverse of `ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction` is the end
map of the deformation. -/
@[simp]
theorem coe_ofWeakDeformationRetraction_symm_apply (hAB : A ⊆ B) (H : I × B → X)
    (hH : Continuous H) (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) ∈ A)
    (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A) (x : B) :
    ((ofWeakDeformationRetraction hAB H hH hHB h₀ h₁ hHA).symm x : X) = H (1, x) :=
  (rfl)

/-- **The inclusion of a retract homotopic to the identity is a homotopy equivalence.** Let
`A ⊆ B` and let `r : B → A` be a retraction whose composite with the inclusion is homotopic to the
identity of `B`, as for a strong deformation retraction. Then the inclusion `A → B` is a homotopy
equivalence, whose homotopy inverse is `r`. -/
def ofRetraction (hAB : A ⊆ B) (r : C(B, A)) (hr : ∀ a, r (ContinuousMap.inclusion hAB a) = a)
    (G : ((ContinuousMap.inclusion hAB).comp r).Homotopy (ContinuousMap.id B)) : A ≃ₕ B where
  toFun := ContinuousMap.inclusion hAB
  invFun := r
  left_inv := (ContinuousMap.ext hr : r.comp (ContinuousMap.inclusion hAB) = .id A) ▸ .refl _
  right_inv := ⟨G⟩

/-- The homotopy equivalence `ContinuousMap.HomotopyEquiv.ofRetraction` is the inclusion. -/
@[simp]
theorem coe_ofRetraction_apply (hAB : A ⊆ B) (r : C(B, A))
    (hr : ∀ a, r (ContinuousMap.inclusion hAB a) = a)
    (G : ((ContinuousMap.inclusion hAB).comp r).Homotopy (ContinuousMap.id B)) (a : A) :
    (ofRetraction hAB r hr G a : X) = a :=
  (rfl)

/-- The homotopy inverse of `ContinuousMap.HomotopyEquiv.ofRetraction` is the retraction. -/
@[simp]
theorem coe_ofRetraction_symm_apply (hAB : A ⊆ B) (r : C(B, A))
    (hr : ∀ a, r (ContinuousMap.inclusion hAB a) = a)
    (G : ((ContinuousMap.inclusion hAB).comp r).Homotopy (ContinuousMap.id B)) (b : B) :
    (ofRetraction hAB r hr G).symm b = r b :=
  (rfl)

end ContinuousMap.HomotopyEquiv

namespace TauCeti

/-- A homotopy from the identity that fixes a subset `S` at all times and ends in `S` gives a
strong deformation retraction onto `S`: the retraction is the corestriction of the time-one
map. -/
theorem exists_strong_deformation_retraction_of_homotopy {X : Type*} [TopologicalSpace X]
    {S : Set X} {F : unitInterval × X → X} (hFc : Continuous F) (hzero : ∀ x, F (0, x) = x)
    (hone : ∀ x, F (1, x) ∈ S) (hfix : ∀ t, ∀ x ∈ S, F (t, x) = x) :
    ∃ r : C(X, S), (∀ x : S, r x = x) ∧ Nonempty
      ((ContinuousMap.id X).HomotopyRel ((ContinuousMap.subtypeVal S).comp r) S) := by
  let r : C(X, S) := ⟨fun x => ⟨F (1, x), hone x⟩,
    (hFc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, fun x => Subtype.ext (hfix 1 x.1 x.2), ⟨?_⟩⟩
  exact
    { toFun := F
      continuous_toFun := hFc
      map_zero_left := hzero
      map_one_left := fun _ => rfl
      prop' := hfix }

end TauCeti
