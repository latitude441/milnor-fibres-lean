/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Library.ThirdParty.Algebra.Homology.DG.Algebra.Defs
public import Library.ThirdParty.Algebra.Module.GradedModule.Internal

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/Curved/Algebra/Defs.lean). -/

public section

open DirectSum

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A **curved differential graded algebra**: an internally `ℤ`-graded `R`-algebra `𝒜` on a
carrier `A`, an `R`-linear map `d` which raises degree by one and satisfies the graded Leibniz rule
on a homogeneous left factor, and a curvature `w` of degree two killed by `d` such that
`d (d a) = a * w - w * a`. The sign `(-1) ^ p` is `Int.negOnePow p`, acting through the units of
`ℤ`. The commutator sign is the right-module convention: Positselski's curvature is `-w`. -/
structure IsCurvedDGAlgebra (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) (w : A) :
    Prop where
  /-- The differential raises the degree by one. -/
  map_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1)
  /-- The graded Leibniz rule for a left factor of degree `p`. -/
  leibniz : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → ∀ b : A,
    d (a * b) = d a * b + p.negOnePow • (a * d b)
  /-- The curvature has degree two. -/
  curvature_mem : w ∈ 𝒜 2
  /-- The square of the differential is the commutator with the curvature, in the right-module
  convention. -/
  sq_eq (a : A) : d (d a) = a * w - w * a
  /-- The differential annihilates the curvature. -/
  map_curvature : d w = 0

attribute [grind =>] IsCurvedDGAlgebra.map_mem

variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}

namespace IsCurvedDGAlgebra

/-- The differential commutes with homogeneous projections, up to the degree shift by one. -/
@[simp]
theorem map_decompose (h : IsCurvedDGAlgebra 𝒜 d w) (p : ℤ) (a : A) :
    d (DirectSum.decompose 𝒜 a p : A) = (DirectSum.decompose 𝒜 (d a) (p + 1) : A) :=
  (LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ h.map_mem ha).map_decompose p a

end IsCurvedDGAlgebra

/-- A differential graded algebra is a curved differential graded algebra of curvature zero. -/
theorem IsDGAlgebra.isCurvedDGAlgebra_zero (h : IsDGAlgebra 𝒜 d) :
    IsCurvedDGAlgebra 𝒜 d 0 where
  map_mem := h.map_mem
  leibniz := h.leibniz
  curvature_mem := zero_mem _
  sq_eq a := by rw [h.sq_zero, mul_zero, zero_mul, sub_zero]
  map_curvature := map_zero d

end TauCeti
