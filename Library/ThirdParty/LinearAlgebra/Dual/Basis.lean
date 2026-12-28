/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/LinearAlgebra/Dual/Basis.lean). -/

public section

namespace Module.Basis

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A basis `b` of `M` identifies the dual `Hom_R(M, R)`, as a left `Rᵐᵒᵖ`-module, with the
coordinate module `ι → Rᵐᵒᵖ`, by evaluating a functional at the basis vectors. -/
noncomputable def oppositeDualEquiv (b : Basis ι R M) :
    Module.Dual R M ≃ₗ[Rᵐᵒᵖ] (ι → Rᵐᵒᵖ) :=
  (b.constr Rᵐᵒᵖ (M' := R)).symm ≪≫ₗ .piCongrRight fun _ => MulOpposite.opLinearEquiv Rᵐᵒᵖ

/-- The coordinates of a functional are its values at the basis vectors. -/
@[simp]
theorem oppositeDualEquiv_apply (b : Basis ι R M) (φ : Module.Dual R M) (i : ι) :
    b.oppositeDualEquiv φ i = MulOpposite.op (φ (b i)) := (rfl)

/-- The functional with given coordinates takes those values at the basis vectors. -/
@[simp]
theorem oppositeDualEquiv_symm_apply_self (b : Basis ι R M) (v : ι → Rᵐᵒᵖ) (i : ι) :
    b.oppositeDualEquiv.symm v (b i) = (v i).unop := by
  simp [oppositeDualEquiv]

end Module.Basis

namespace TauCeti.Module

/-- A free module and its linear dual have the same `finrank`. If the module is not finite, both
`finrank`s are `0` by convention. Over a field this is `Subspace.dual_finrank_eq`. -/
@[simp]
theorem dual_finrank_eq (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] :
    Module.finrank R (Module.Dual R M) = Module.finrank R M := by
  classical
  by_cases hM : Module.Finite R M
  · exact (Module.Free.chooseBasis R M).toDualEquiv.finrank_eq.symm
  · rcases subsingleton_or_nontrivial R with hR | hR
    · have := Module.subsingleton R M
      exact absurd (Module.Finite.of_finite (R := R) (M := M)) hM
    · have : Infinite (Module.Free.ChooseBasisIndex R M) :=
        not_finite_iff_infinite.1 fun _ ↦ hM (Module.Finite.of_basis (Module.Free.chooseBasis R M))
      rw [(Module.Free.chooseBasis R M).linearIndependent_coord.finrank_eq_zero_of_infinite,
        _root_.Module.finrank_of_not_finite hM]

end TauCeti.Module
