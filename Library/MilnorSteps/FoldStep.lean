/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GoodFormRestrictS
public import Library.MilnorTools.ReflMulSelf

@[expose] public section

/-!
# The angles between simple roots in a root system

HAND PROOF. Let `γ` be a simple system of the root system `Ψ`, with linearly independent `γ_j` that span `V`. Then `γ` is a basis of `V`. The group that the reflections in the `γ_j` generate is finite, its orbit of the `γ_j` lies in `Ψ` (`simple_le`, `group_stable`), and each root is a combination of the `γ_j` with coefficients of one sign.
So `γ` is a Coxeter basis in the sense of `HeadA3.Cox`, and `HeadA3.Cox.inner_eq` gives the claim: for `j ≠ l` the order of the product of the two reflections is at least 2, and `⟪γ_j, γ_l⟫ = -2 cos(π / order)`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1M

open REDS THMRED FOLDU

open scoped RealInnerProductSpace

open Module

theorem bond {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype J]
    {Ψ : Set V} {γ : J → V} (h : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ γ) (hsp : ⊤ ≤ Submodule.span ℝ (Set.range γ))
    {j l : J} (hjl : j ≠ l) : 2 ≤ orderOf (FOLDU.refl (γ j) * FOLDU.refl (γ l)) ∧
      ⟪γ j, γ l⟫ = -2 * Real.cos (Real.pi / orderOf (FOLDU.refl (γ j) * FOLDU.refl (γ l))) := by
  classical
  let B : Basis J ℝ V := Basis.mk hs.indep hsp
  have hB : ∀ i, B i = γ i := fun i => by simp [B]
  have hB' : (B : J → V) = γ := funext hB
  have hW : HeadA3.Wgrp (B : J → V) = simpleGroup γ := by rw [hB']; rfl
  have hR : ∀ b ∈ HeadA3.Roots (B : J → V), b ∈ Ψ := by
    rintro b ⟨w, hw, i, rfl⟩
    rw [hW] at hw
    rw [hB]
    have hw' := simple_le hs hw
    exact group_stable h hw' _ (hs.mem i)
  let C : HeadA3.Cox J V :=
    { al := B
      norm_two := fun i => by rw [hB]; exact h.norm _ (hs.mem i)
      fin := by rw [hW]; exact finite_simpleGroup h hs
      simple := fun b hb => by
        obtain ⟨n, hn, h1⟩ := hs.sign b (hR b hb)
        have h2 : ∀ i, B.repr b i = n i := by
          intro i
          have : b = ∑ k, n k • B k := by rw [hn]; simp only [hB]
          rw [this, Basis.repr_sum_self]
        simp only [h2]; exact h1 }
  have := C.inner_eq hjl
  rw [show C.al j = γ j from hB j, show C.al l = γ l from hB l] at this
  exact this

end PLZ1M
