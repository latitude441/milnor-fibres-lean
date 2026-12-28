/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/HomologicalComplex/ZeroDifferential.lean). -/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] (c : ComplexShape ι)

/-- The homological complex with terms `E i` and zero differentials. -/
@[simps]
abbrev graded (E : ι → C) : HomologicalComplex C c where
  X := E
  d _ _ := 0

/-- The morphism between complexes with zero differentials induced degreewise by a family of
morphisms. -/
def gradedMap {E₁ E₂ : ι → C} (α : ∀ i, E₁ i ⟶ E₂ i) :
    graded c E₁ ⟶ graded c E₂ where
  f := α
  comm' _ _ _ := by simp

@[simp]
lemma gradedMap_f {E₁ E₂ : ι → C} (α : ∀ i, E₁ i ⟶ E₂ i) (i : ι) :
    (gradedMap c α).f i = α i := by
  rfl

/-- Applying `gradedMap c` to identity morphisms gives the identity morphism of `graded c E`. -/
@[simp]
lemma gradedMap_id (E : ι → C) :
    gradedMap c (fun i ↦ 𝟙 (E i)) = 𝟙 (graded c E) := by
  ext
  simp

/-- A complex with zero differentials has homology in every degree. -/
instance hasHomology_graded (E : ι → C) (i : ι) : (graded c E).HasHomology i :=
  ShortComplex.hasHomology_of_zeros _ _ _

variable {c}

/-- If the differentials into and out of degree `i` vanish, the term in degree `i` is isomorphic
to the homology in degree `i`: every element is a cycle, and none but zero is a boundary. -/
def XIsoHomologyOfDEqZero (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) : K.X i ≅ K.homology i :=
  (K.iCyclesIso i (c.next i) rfl h₂).symm ≪≫ K.isoHomologyπ (c.prev i) i rfl h₁

/-- The isomorphism `K.XIsoHomologyOfDEqZero i h₁ h₂` sends a term to the class of the
corresponding cycle. -/
@[reassoc, simp]
lemma XIsoHomologyOfDEqZero_hom (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    (K.XIsoHomologyOfDEqZero i h₁ h₂).hom = (K.iCyclesIso i (c.next i) rfl h₂).inv ≫
      K.homologyπ i := by
  simp [XIsoHomologyOfDEqZero]

/-- The inverse of `K.XIsoHomologyOfDEqZero i h₁ h₂` sends a homology class to its unique
representing cycle, viewed as a term. -/
@[reassoc, simp]
lemma XIsoHomologyOfDEqZero_inv (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    (K.XIsoHomologyOfDEqZero i h₁ h₂).inv = (K.isoHomologyπ (c.prev i) i rfl h₁).inv ≫
      K.iCycles i := by
  simp [XIsoHomologyOfDEqZero]

/-- The isomorphisms `XIsoHomologyOfDEqZero` are natural: in a degree where the differentials of
both complexes vanish, a morphism of complexes is its induced map on homology. -/
@[reassoc]
lemma XIsoHomologyOfDEqZero_hom_naturality {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι)
    [K.HasHomology i] [L.HasHomology i] (hK₁ : K.d (c.prev i) i = 0)
    (hK₂ : K.d i (c.next i) = 0) (hL₁ : L.d (c.prev i) i = 0) (hL₂ : L.d i (c.next i) = 0) :
    f.f i ≫ (L.XIsoHomologyOfDEqZero i hL₁ hL₂).hom =
      (K.XIsoHomologyOfDEqZero i hK₁ hK₂).hom ≫ homologyMap f i := by
  have : f.f i ≫ (L.iCyclesIso i (c.next i) rfl hL₂).inv =
      (K.iCyclesIso i (c.next i) rfl hK₂).inv ≫ cyclesMap f i := by
    simp [← cancel_mono (L.iCycles i)]
  simp [reassoc_of% this]

/-- A quasi-isomorphism between complexes with zero differentials is an isomorphism, since each
of its components is the induced map on homology. -/
lemma isIso_of_quasiIso_of_d_eq_zero {K L : HomologicalComplex C c} (f : K ⟶ L)
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i] [QuasiIso f] (hK : ∀ i j, K.d i j = 0)
    (hL : ∀ i j, L.d i j = 0) : IsIso f := by
  have (i : ι) : IsIso (f.f i) := by
    have h := XIsoHomologyOfDEqZero_hom_naturality f i (hK _ _) (hK _ _) (hL _ _) (hL _ _)
    rw [← Iso.eq_comp_inv] at h
    rw [h]
    infer_instance
  exact Hom.isIso_of_components f

section

variable (K : HomologicalComplex C c) [∀ i, K.HasHomology i] {E : ι → C}
  (e : ∀ i, E i ⟶ K.cycles i)

/-- The morphism to `K` from the complex with zero differentials on a family of objects mapping
to the cycles of `K`. -/
@[simps]
abbrev fromGraded : graded c E ⟶ K where
  f i := e i ≫ K.iCycles i
  comm' _ _ _ := by simp

end

end HomologicalComplex
