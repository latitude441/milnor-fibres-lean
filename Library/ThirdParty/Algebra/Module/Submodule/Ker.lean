/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Span.Defs

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Module/Submodule/Ker.lean). -/

public section

namespace LinearMap

/-- A linear map `f` with `f ∘ d = e ∘ f` sends the kernel of `d` into the kernel of `e`. -/
theorem map_mem_ker_of_comp_eq {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {d : M →ₗ[R] M} {e : N →ₗ[R] N} (f : M →ₗ[R] N)
    (hf : f ∘ₗ d = e ∘ₗ f) {x : M} (hx : x ∈ ker d) : f x ∈ ker e := by
  rw [mem_ker, ← comp_apply e f, ← hf, comp_apply, mem_ker.mp hx, map_zero]

end LinearMap
