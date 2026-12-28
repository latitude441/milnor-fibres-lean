/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Ideal.Span

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Module/Equiv/SpanSingleton.lean). -/

public section

namespace LinearEquiv

/-- If a linear functional `Ψ` on a module `N ≃ₗ[K] K` takes the value `1` on `x`, then `e x` is a
unit of `K`, with inverse `Ψ (e⁻¹ 1)`. -/
theorem isUnit_apply_of_apply_eq_one {K N : Type*} [CommSemiring K] [AddCommMonoid N]
    [Module K N] (e : N ≃ₗ[K] K) (Ψ : N →ₗ[K] K) {x : N} (hx : Ψ x = 1) : IsUnit (e x) := by
  have hxe : x = e x • e.symm 1 := by simp [← map_smul]
  exact IsUnit.of_mul_eq_one (Ψ (e.symm 1)) <| by simpa [hx] using (congrArg Ψ hxe).symm

/-- **An element carried to a unit by an isomorphism with the base ring generates freely**: for
`e : M ≃ₗ[R] R`, if `e x` is a unit of `R`, then `a ↦ a • x` is a bijection `R → M`. -/
theorem bijective_smul_of_isUnit_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] R) {x : M} (hx : IsUnit (e x)) : Function.Bijective fun a : R ↦ a • x := by
  convert e.symm.bijective.comp (Units.mulRight hx.unit).bijective using 1
  funext a
  simp [← smul_eq_mul]

/-- If a linear functional `Ψ` on a module `N ≃ₗ[K] K` takes the value `1` on `x`, then
`a ↦ a • x` is bijective. -/
theorem bijective_smul_of_apply_eq_one {K N : Type*} [CommSemiring K] [AddCommMonoid N]
    [Module K N] (e : N ≃ₗ[K] K) (Ψ : N →ₗ[K] K) {x : N} (hx : Ψ x = 1) :
    Function.Bijective fun a : K ↦ a • x :=
  e.bijective_smul_of_isUnit_apply (e.isUnit_apply_of_apply_eq_one Ψ hx)

end LinearEquiv
