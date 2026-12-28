/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Library.ThirdParty.Algebra.DirectSum.Internal
public import Library.ThirdParty.Algebra.Module.GradedModule.Internal

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/DG/Algebra/Defs.lean). -/

public section

open DirectSum

namespace TauCeti

section NonUnital

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
  {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A}

/-- A **nonunital differential graded algebra**: an internally `ℤ`-graded nonunital
`R`-algebra `𝒜` on a carrier `A`, together with an `R`-linear map `d` which raises degree by
one, squares to zero, and satisfies the graded Leibniz rule on a homogeneous left factor. -/
structure IsNonUnitalDGAlgebra (𝒜 : ℤ → Submodule R A) [IsScalarTower R A A]
    [SMulCommClass R A A] [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
    (d : A →ₗ[R] A) : Prop where
  /-- The differential raises the degree by one. -/
  map_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1)
  /-- The differential squares to zero. -/
  sq_zero (a : A) : d (d a) = 0
  /-- The graded Leibniz rule for a left factor of degree `p`. -/
  leibniz : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → ∀ b : A,
    d (a * b) = d a * b + p.negOnePow • (a * d b)

attribute [grind =>] IsNonUnitalDGAlgebra.map_mem

namespace IsNonUnitalDGAlgebra

/-- The differential commutes with homogeneous projections, up to the degree shift by one. -/
@[simp]
theorem map_decompose (h : IsNonUnitalDGAlgebra 𝒜 d) (p : ℤ) (a : A) :
    d (DirectSum.decompose 𝒜 a p : A) =
      (DirectSum.decompose 𝒜 (d a) (p + 1) : A) :=
  (LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ h.map_mem ha).map_decompose p a

end IsNonUnitalDGAlgebra

end NonUnital

section Unital

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- A **differential graded algebra**: an internally `ℤ`-graded `R`-algebra `𝒜` on a carrier `A`
together with an `R`-linear map `d` which raises degree by one, squares to zero, and satisfies the
graded Leibniz rule on a homogeneous left factor.  The sign `(-1) ^ p` is `Int.negOnePow p`, acting
through the units of `ℤ`. -/
structure IsDGAlgebra (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) : Prop where
  /-- The differential raises the degree by one. -/
  map_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1)
  /-- The differential squares to zero. -/
  sq_zero (a : A) : d (d a) = 0
  /-- The graded Leibniz rule for a left factor of degree `p`. -/
  leibniz : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → ∀ b : A,
    d (a * b) = d a * b + p.negOnePow • (a * d b)

attribute [grind =>] IsDGAlgebra.map_mem

end Unital

end TauCeti
