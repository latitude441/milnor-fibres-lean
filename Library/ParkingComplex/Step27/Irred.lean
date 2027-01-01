/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step27.Glue

@[expose] public section

/-!
# The reflection representation of a connected parabolic subgroup is irreducible

HAND PROOF. Let `W` be finite, let `J` be a set of nodes that is connected in the Coxeter graph, and
let `U` be a subspace of the span of the `α_j`, `j ∈ J`, that each `s_j`, `j ∈ J`, maps into itself.
Then `U = 0` or `U` is the full span.

For `u ∈ U` the vector `u - s_j u = 2 B(α_j, u) α_j` is in `U`. So `α_j ∈ U` or `B(α_j, u) = 0` for
all `u ∈ U`. If some `α_j` is in `U` and `k ∈ J` is joined to `j`, then `B(α_k, α_j) ≤ -1/2` is not
`0`, so `α_k ∈ U`. As `J` is connected, all `α_k`, `k ∈ J`, are in `U`. If no `α_j` is in `U`, each
`u ∈ U` is orthogonal to the span of the `α_j`, which contains `u`. So `B(u, u) = 0` and `u = 0`, as
`B` is positive definite.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F27

namespace Irred

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem irred [Finite W] (cs : CoxeterSystem M W) (J : Set B) (hJ : ((coxeterGraph M).induce J).Connected)
    (U : Submodule ℝ (B →₀ ℝ)) (hUJ : U ≤ Submodule.span ℝ (simpleRoot '' J))
    (hU : ∀ j ∈ J, ∀ u ∈ U, CoxeterSystem.geometricRepresentation cs (cs.simple j) u ∈ U) :
    U = ⊥ ∨ U = Submodule.span ℝ (simpleRoot '' J) := by
  have hkey : ∀ j ∈ J, ∀ u ∈ U,
      (2 * CoxeterMatrix.geometricForm M (simpleRoot j) u) • simpleRoot j ∈ U := by
    intro j hj u hu
    have h1 := U.sub_mem hu (hU j hj u hu)
    rw [Glue.geometricRepresentation_simple_apply, sub_sub_cancel] at h1
    exact h1
  have hroot : ∀ j ∈ J, ∀ u ∈ U, CoxeterMatrix.geometricForm M (simpleRoot j) u ≠ 0 →
      simpleRoot j ∈ U := by
    intro j hj u hu hne
    have h2 : (2 * CoxeterMatrix.geometricForm M (simpleRoot j) u) ≠ 0 := mul_ne_zero two_ne_zero hne
    have h3 := U.smul_mem (2 * CoxeterMatrix.geometricForm M (simpleRoot j) u)⁻¹ (hkey j hj u hu)
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
  by_cases hA : ∃ j ∈ J, simpleRoot j ∈ U
  ·
    obtain ⟨j0, hj0, hj0U⟩ := hA
    have hstep : ∀ a b : J, ((coxeterGraph M).induce J).Adj a b →
        simpleRoot (a : B) ∈ U → simpleRoot (b : B) ∈ U := by
      intro a b hab ha
      have hba : (coxeterGraph M).Adj (b : B) (a : B) := (SimpleGraph.induce_adj.mp hab).symm
      obtain ⟨hne, h2⟩ := (Glue.coxeterGraph_adj_iff M (b : B) (a : B)).mp hba
      have hle := Glue.geometricForm_simpleRoot_le_neg_half (M := M) hne h2
      exact hroot b b.2 (simpleRoot (a : B)) ha (by intro h; linarith)
    have hwalk : ∀ (a b : J) (p : ((coxeterGraph M).induce J).Walk a b),
        simpleRoot (a : B) ∈ U → simpleRoot (b : B) ∈ U := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha => ih (hstep _ _ hadj ha)
    have hall : ∀ j ∈ J, simpleRoot j ∈ U := by
      intro j hj
      obtain ⟨p⟩ := hJ.preconnected ⟨j0, hj0⟩ ⟨j, hj⟩
      exact hwalk _ _ p hj0U
    right
    apply le_antisymm hUJ
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hall j hj
  ·
    left
    rw [Submodule.eq_bot_iff]
    intro u hu
    have horth : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) u = 0 := by
      intro j hj
      by_contra hne
      exact hA ⟨j, hj, hroot j hj u hu hne⟩
    have hspan : ∀ x ∈ Submodule.span ℝ (simpleRoot '' J), CoxeterMatrix.geometricForm M x u = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        exact horth j hj
      | zero => simp
      | add x y _ _ hx hy => rw [LinearMap.map_add₂, hx, hy, add_zero]
      | smul a x _ hx => rw [LinearMap.map_smul₂, hx, smul_zero]
    have huu := hspan u (hUJ hu)
    by_contra hne
    have hpos := Glue.geometricForm_pos cs u hne
    linarith

end Exports

end Irred

end F27
