/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.GradedModule
public import Library.ThirdParty.Algebra.DirectSum.Internal
public import Library.ThirdParty.Algebra.Homology.DG.Algebra.Defs
public import Library.ThirdParty.LinearAlgebra.Graded.LinearMap
public import Library.ThirdParty.Algebra.Module.GradedModule.Opposite

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/DG/Module/Right/Defs.lean). -/

public section

open DirectSum MulOpposite

namespace TauCeti

universe uR uA uM

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- A **differential graded right module** over the differential graded algebra `(𝒜, d)`.  The
right action by `a : A` is written `op a • x`.  The differential raises degree by one, squares to
zero, and obeys the right graded Leibniz rule on homogeneous module elements. -/
structure IsDGRightModule [IsScalarTower R Aᵐᵒᵖ M]
    (h : IsDGAlgebra 𝒜 d) (ℳ : ℤ → Submodule R M)
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
    [DirectSum.Decomposition ℳ]
    (dM : M →ₗ[R] M) : Prop where
  /-- The differential raises the degree by one. -/
  isHomogeneous : LinearMap.IsHomogeneous dM ℳ ℳ 1
  /-- The differential squares to zero. -/
  sq_zero (x : M) : dM (dM x) = 0
  /-- The graded right Leibniz rule for a module element of degree `q`. -/
  leibniz : ∀ {q : ℤ} {x : M}, x ∈ ℳ q → ∀ a : A,
    dM (op a • x) = op a • dM x + q.negOnePow • (op (d a) • x)

variable {h : IsDGAlgebra 𝒜 d} {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ]
  {dM : M →ₗ[R] M}

/-- A differential graded algebra is a differential graded right module over itself, the **free
rank-one** right module.  Its Leibniz rule is the algebra Leibniz rule, whose sign is carried by
the module element because that is the left-hand factor of the product. -/
theorem IsDGAlgebra.isDGRightModule (h : IsDGAlgebra 𝒜 d) : IsDGRightModule h 𝒜 d where
  isHomogeneous := LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ h.map_mem ha
  sq_zero := h.sq_zero
  leibniz {_ _} hx a := by
    simp only [op_smul_eq_mul]
    exact h.leibniz hx a

end TauCeti
