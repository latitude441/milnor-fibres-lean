/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/Algebra/DirectSum/Internal.lean.
module

public import Mathlib
public import Library.ThirdParty.Algebra.DirectSum.Internal

@[expose] public section

section

open scoped DirectSum

namespace DirectSum.IsInternal

/-- Transporting an internal direct sum of submodules along a linear equivalence gives an internal
direct sum. -/
theorem map_linearEquiv {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [DecidableEq ι] {A : ι → Submodule R M}
    (h : IsInternal A) (e : M ≃ₗ[R] N) :
    IsInternal fun i => (A i).map e.toLinearMap := by
  -- For submodules, the additive recomposition map in `IsInternal` is the underlying function
  -- of the canonical linear recomposition map.
  have hA : Function.Bijective (coeLinearMap A) := h
  refine TauCeti.DirectSum.isInternal_of_lof
    (e := fun i => (A i).equivMapOfInjective e.toLinearMap e.injective)
    (E := (LinearEquiv.ofBijective (coeLinearMap A) hA).trans e) fun i x => ?_
  simp [coeLinearMap_lof]

end DirectSum.IsInternal

namespace DirectSum

variable {ι A M σA σM : Type*} [DecidableEq ι] [Add ι] [IsRightCancelAdd ι]
  [Semiring A] [AddCommMonoid M] [Module A M]
  [SetLike σA A] [AddSubmonoidClass σA A] (𝒜 : ι → σA) [Decomposition 𝒜]
  [SetLike σM M] [AddSubmonoidClass σM M] (ℳ : ι → σM) [Decomposition ℳ]
  [SetLike.GradedSMul 𝒜 ℳ]

end DirectSum

namespace DirectSum

section Module

variable {ι : Type*} (R : Type*) (M : ι → Type*) [DecidableEq ι] [Semiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

variable {R M}

end Module

end DirectSum

