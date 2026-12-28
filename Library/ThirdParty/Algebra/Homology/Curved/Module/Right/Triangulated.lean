/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Suspension
public import Library.ThirdParty.CategoryTheory.Exact.Stable.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/Curved/Module/Right/Triangulated.lean). -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace TauCeti.CurvedDGRightModuleCat

universe u

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

/-- The curved homotopy category is pretriangulated: its distinguished triangles are the triangles
isomorphic to images of Happel's distinguished triangles under the equivalence with the
graded-split stable category. -/
noncomputable instance homotopyPretriangulated :
    Pretriangulated (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :=
  gradedSplitExact_isFrobenius.pretriangulatedOfCommShiftEquivalence
    gradedSplitStableToHomotopy gradedSplitStableToHomotopyCommShift

/-- **The homotopy category of curved right modules is triangulated**, with the shift by one given
by the cohomological shift. -/
instance homotopyIsTriangulated :
    IsTriangulated (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :=
  gradedSplitExact_isFrobenius.isTriangulated_ofCommShiftEquivalence
    gradedSplitStableToHomotopy gradedSplitStableToHomotopyCommShift

/-- **Graded-split conflations give distinguished triangles.** The image of the standard stable
triangle of a graded-split conflation of curved right modules is distinguished in the curved
homotopy category. -/
theorem map_stableConflationTriangle_mem_distTriang
    (S : ShortComplex (ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
      (CurvedDGRightModuleCat.{u, u, u} h)))
    (hS : (gradedSplitExact (h := h)).Conflation S) :
    letI := (gradedSplitExact_isFrobenius (h := h)).stableHasShift
    letI := gradedSplitStableToHomotopyCommShift (h := h)
    gradedSplitStableToHomotopy.mapTriangle.obj
        (gradedSplitExact_isFrobenius.stableConflationTriangle S hS) ∈
      distTriang (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :=
  gradedSplitExact_isFrobenius.map_stableConflationTriangle_mem_distTriang
    gradedSplitStableToHomotopy gradedSplitStableToHomotopyCommShift S hS

section Conflation

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying coneIdentityInjectivePresentation
  EnrichedFunctor.ofDGMap EnrichedFunctor.mapDGHomotopyCategory

variable {S : ShortComplex (ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
  (CurvedDGRightModuleCat.{u, u, u} h))}

/-- The identity-cone connecting map gives the transported stable conflation triangle. -/
private noncomputable def mapStableConflationTriangleIso
    (hS : (gradedSplitExact (h := h)).Conflation S)
    (a : S.X₂ ⟶ (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).I)
    (δ : S.X₃ ⟶ (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).K)
    (ha : S.f ≫ a = (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).i)
    (hδ : S.g ≫ δ = a ≫ (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).p) :
    letI := (gradedSplitExact_isFrobenius (h := h)).stableHasShift
    letI := gradedSplitStableToHomotopyCommShift (h := h)
    Triangle.mk ((dgClosedToHomotopy R).map S.f) ((dgClosedToHomotopy R).map S.g)
        ((dgClosedToHomotopy R).map δ ≫ eqToHom (by
          simp only [coneIdentityInjectivePresentation_K, dgClosedToHomotopy_obj,
            shiftFunctor_eq_homotopyShiftFunctor, homotopyShiftFunctor_obj_of,
            ForgetEnrichment.to_of])) ≅
      (gradedSplitStableToHomotopy (h := h)).mapTriangle.obj
        ((gradedSplitExact_isFrobenius (h := h)).stableConflationTriangle S hS) := by
  letI := (gradedSplitExact_isFrobenius (h := h)).stableHasShift
  letI := gradedSplitStableToHomotopyCommShift (h := h)
  have h₃ := gradedSplitStableToHomotopy_map_connectingMap hS a δ ha hδ
  rw [ExactStructure.IsFrobenius.stableConflationTriangle_eq_mk]
  refine Triangle.isoMk _ _ (eqToIso (by simp)) (eqToIso (by simp)) (eqToIso (by simp))
    ?_ ?_ ?_
  · simp [gradedSplitStableToHomotopy_map_projectiveStableFunctor_map]
  · simp [gradedSplitStableToHomotopy_map_projectiveStableFunctor_map]
  · simp only [Triangle.mk_obj₃, Functor.mapTriangle_obj, Triangle.mk_mor₃,
      Triangle.mk_obj₁, eqToIso.hom, Category.assoc]
    conv_rhs => arg 2; rw [h₃]
    simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A graded-split conflation gives a distinguished triangle whose third arrow is the class of
the cokernel map induced by an extension to the first object's identity cone. The canonical
suspension comparison gives this connecting arrow with positive sign. -/
theorem mk_distinguished_of_conflation
    (hS : (gradedSplitExact (h := h)).Conflation S)
    (a : S.X₂ ⟶ (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).I)
    (δ : S.X₃ ⟶ (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).K)
    (ha : S.f ≫ a = (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).i)
    (hδ : S.g ≫ δ = a ≫ (coneIdentityInjectivePresentation (ForgetEnrichment.to _ S.X₁)).p) :
    Triangle.mk ((dgClosedToHomotopy R).map S.f) ((dgClosedToHomotopy R).map S.g)
        ((dgClosedToHomotopy R).map δ ≫ eqToHom (by
          simp only [coneIdentityInjectivePresentation_K, dgClosedToHomotopy_obj,
            shiftFunctor_eq_homotopyShiftFunctor, homotopyShiftFunctor_obj_of,
            ForgetEnrichment.to_of])) ∈
      distTriang (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) := by
  let := (gradedSplitExact_isFrobenius (h := h)).stableHasShift
  let := gradedSplitStableToHomotopyCommShift (h := h)
  exact isomorphic_distinguished _ (map_stableConflationTriangle_mem_distTriang S hS) _
    (mapStableConflationTriangleIso hS a δ ha hδ)

end Conflation

end TauCeti.CurvedDGRightModuleCat
