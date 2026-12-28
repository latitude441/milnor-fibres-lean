/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Analysis/InnerProductSpace/OrthogonalLast.lean). -/

public section

open Module

namespace OrthonormalBasis

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

/-- The orthonormal basis of the orthogonal complement of the last vector of an orthonormal basis
`b`, given by the remaining vectors of `b` in their order: its `i`-th vector is `b i.castSucc`
(`OrthonormalBasis.coe_orthogonalLast_apply`). -/
noncomputable def orthogonalLast (b : OrthonormalBasis (Fin (n + 1)) 𝕜 E) :
    OrthonormalBasis (Fin n) 𝕜 (𝕜 ∙ b (Fin.last n))ᗮ :=
  have hon : Orthonormal 𝕜 fun i : Fin n ↦
      (⟨b i.castSucc, Submodule.mem_orthogonal_singleton_iff_inner_right.2 <|
        b.inner_eq_zero (Fin.castSucc_ne_last i).symm⟩ : (𝕜 ∙ b (Fin.last n))ᗮ) :=
    orthonormal_iff_ite.2 fun i j ↦ by simp [orthonormal_iff_ite.1 b.orthonormal]
  have : Fact (finrank 𝕜 E = n + 1) := ⟨by simp [finrank_eq_card_basis b.toBasis]⟩
  have : FiniteDimensional 𝕜 E := b.toBasis.finiteDimensional_of_finite
  OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin,
      Submodule.finrank_orthogonal_span_singleton (n := n) (b.orthonormal.ne_zero _)])).ge

/-- The `i`-th vector of `b.orthogonalLast` is `b i.castSucc`. -/
@[simp]
theorem coe_orthogonalLast_apply (b : OrthonormalBasis (Fin (n + 1)) 𝕜 E) (i : Fin n) :
    (b.orthogonalLast i : E) = b i.castSucc := by
  rw [orthogonalLast, OrthonormalBasis.coe_mk]

end OrthonormalBasis
