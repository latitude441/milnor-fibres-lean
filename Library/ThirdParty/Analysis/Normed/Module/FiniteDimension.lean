/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.LinearAlgebra.Basis.Defs

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Analysis/Normed/Module/FiniteDimension.lean). -/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In a one-dimensional real normed space, vectors of equal norm agree up to sign. -/
theorem eq_or_eq_neg_of_norm_eq_of_finrank_eq_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Module.finrank ℝ V = 1) {x y : V} (hn : ‖x‖ = ‖y‖) :
    x = y ∨ x = -y := by
  by_cases hy : y = 0
  · left
    simpa [hy] using hn
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hy x
  have hc : |c| = 1 := by
    simpa [norm_smul, Real.norm_eq_abs, norm_ne_zero_iff.mpr hy] using hn
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp hc with hc | hc <;>
    simp [hc]

end TauCeti

namespace ContinuousLinearEquiv

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

/-- The vector of a map out of a coordinate space lists its values on the standard basis. -/
@[simp] theorem piRing_apply (f : (ι → 𝕜) →L[𝕜] E) (i : ι) :
    piRing (𝕜 := 𝕜) (E := E) ι f i = f (Pi.single i 1) :=
  LinearEquiv.piRing_apply (R := 𝕜) (S := 𝕜) f.toLinearMap i

/-- The map out of a coordinate space with prescribed values on the standard basis. -/
@[simp] theorem piRing_symm_apply (f : ι → E) (v : ι → 𝕜) :
    (piRing (𝕜 := 𝕜) (E := E) ι).symm f v = ∑ i, v i • f i :=
  LinearEquiv.piRing_symm_apply (R := 𝕜) (S := 𝕜) f v

end ContinuousLinearEquiv

end
