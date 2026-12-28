/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Basic
public import Mathlib.CategoryTheory.Triangulated.Rotate

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/Curved/Module/Right/Cone/Triangle.lean). -/

public section

open CategoryTheory CategoryTheory.Pretriangulated

namespace TauCeti.CurvedDGRightModuleCat

universe u

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  EnrichedFunctor.ofDGMap EnrichedFunctor.mapDGHomotopyCategory
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {M N : CurvedDGRightModuleCat.{u, u, u} h}
  (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)

/-- The mapping-cone triangle with the negative projection as third arrow, compatible with the
canonical stable-suspension comparison on the curved homotopy category. -/
@[expose, implicit_reducible]
noncomputable def coneTriangle :
    Triangle (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :=
  Triangle.mk ((dgClosedToHomotopy R).map f)
    ((dgClosedToHomotopy R).map (coneInclusion f))
    (-((dgClosedToHomotopy R).map (coneProjection f)))

/-- The first arrow of the cone triangle is the homotopy class of the original map. -/
@[simp]
theorem coneTriangle_mor₁ : (coneTriangle f).mor₁ = (dgClosedToHomotopy R).map f :=
  rfl

/-- The second arrow of the cone triangle is the homotopy class of the cone inclusion. -/
@[simp]
theorem coneTriangle_mor₂ :
    (coneTriangle f).mor₂ = (dgClosedToHomotopy R).map (coneInclusion f) :=
  rfl

/-- The third arrow of the cone triangle is the negative class of the cone projection. -/
@[simp]
theorem coneTriangle_mor₃ :
    (coneTriangle f).mor₃ = -((dgClosedToHomotopy R).map (coneProjection f)) :=
  rfl

/-- Rotation gives the cone inclusion, negative projection, and negative shifted map. -/
theorem coneTriangle_rotate :
    (coneTriangle f).rotate =
      Triangle.mk ((dgClosedToHomotopy R).map (coneInclusion f))
        (-((dgClosedToHomotopy R).map (coneProjection f)))
        (-((dgClosedToHomotopy R).map ((closedShiftFunctor 1).map f))) := by
  change Triangle.mk ((dgClosedToHomotopy R).map (coneInclusion f))
    (-((dgClosedToHomotopy R).map (coneProjection f)))
    (-((homotopyShiftFunctor 1).map ((dgClosedToHomotopy R).map f))) = _
  rw [homotopyShiftFunctor_map_quotient]

variable {M' N' : CurvedDGRightModuleCat.{u, u, u} h}
  (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M' ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N')
  (a : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M')
  (b : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N')
  (k : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := N'.grading) (-1))
  (hsq : ∀ x : M, closedHom b (closedHom f x) - closedHom g (closedHom a x) =
    N'.differential (k.val x) + k.val (M.differential x))

/-- A homotopy-commutative square gives a morphism of the canonical cone triangles. -/
@[expose, simps hom₁ hom₂ hom₃]
noncomputable def coneTriangleMap : coneTriangle f ⟶ coneTriangle g where
  hom₁ := (dgClosedToHomotopy R).map a
  hom₂ := (dgClosedToHomotopy R).map b
  hom₃ := (dgClosedToHomotopy R).map (coneMap f g a b k hsq)
  comm₁ := by
    change (dgClosedToHomotopy R).map f ≫ (dgClosedToHomotopy R).map b =
      (dgClosedToHomotopy R).map a ≫ (dgClosedToHomotopy R).map g
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply (quotient_map_eq_iff_exists_homotopy _ _).mpr
    refine ⟨k, fun x ↦ ?_⟩
    simpa only [closedHom_comp, LinearMap.comp_apply] using hsq x
  comm₂ := by
    change (dgClosedToHomotopy R).map (coneInclusion f) ≫
        (dgClosedToHomotopy R).map (coneMap f g a b k hsq) =
      (dgClosedToHomotopy R).map b ≫ (dgClosedToHomotopy R).map (coneInclusion g)
    rw [← Functor.map_comp, ← Functor.map_comp, coneInclusion_comp_coneMap]
  comm₃ := by
    change (-((dgClosedToHomotopy R).map (coneProjection f))) ≫
        (homotopyShiftFunctor 1).map ((dgClosedToHomotopy R).map a) =
      (dgClosedToHomotopy R).map (coneMap f g a b k hsq) ≫
        (-((dgClosedToHomotopy R).map (coneProjection g)))
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    congr 1
    rw [homotopyShiftFunctor_map_quotient, ← Functor.map_comp, ← Functor.map_comp,
      coneMap_comp_coneProjection]

end TauCeti.CurvedDGRightModuleCat
