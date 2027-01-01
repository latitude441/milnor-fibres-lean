/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.FormBBridge
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A point of the open chamber determines the group element

HAND PROOF. Let `ω_i` be the fundamental weights. (1) `B(α_j, ∑ c_i ω_i) = c_j`, and the same for the weights moved by `g`, after `g⁻¹` is applied.
(2) `eq_of_sum_weights`: if `g(∑ ω_i) = ∑ c_i g' ω_i` with all `c_i ≥ 0`, then `g' = g`. The points `y = ∑ ω_i` and `∑ c_i ω_i` are both in the closed
chamber, and `g'⁻¹ g` sends the first to the second. The closed chamber meets each orbit in one point, so they are equal; and `y` is in the open
chamber, so only the identity fixes it. So `g'⁻¹ g = 1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.Chamber

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Helpers

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

/-- `B(α_j, ∑ c_i ω_i) = c_j` (`IsFundamentalWeights`: `B(α_j, ω_i) = δ_ij`). -/
private theorem form_sum_weights [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (c : B → ℝ) (j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, c i • ω i) = c j := by
  have hω' : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  rw [map_sum]
  simp only [map_smul, hω', smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end Helpers

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- THE WEIGHT COORDINATES of the chamber `g`: `B(α_j, σ(g)⁻¹ ·)` reads off the coefficient of `σ(g) ω_j`
(`IsFundamentalWeights`: `B(α_j, ω_i) = δ_ij`; `σ(g⁻¹) σ(g) = id`). -/
theorem pair_weights [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (g : W) (c : B → ℝ) (j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs g⁻¹
          (∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i))) = c j := by
  rw [map_sum]
  simp only [map_smul, F16.Glue.geometricRepresentation_inv_apply_apply]
  exact form_sum_weights hω c j

theorem eq_of_sum_weights [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {g g' : W} (c : B → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∑ i, CoxeterSystem.geometricRepresentation cs g (ω i) =
      ∑ i, c i • CoxeterSystem.geometricRepresentation cs g' (ω i)) :
    g' = g := by
  have hsum1 : (∑ i, ω i) = ∑ i, (1 : ℝ) • ω i := by simp only [one_smul]
  have hy1 : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, ω i) = 1 := by
    intro j
    rw [hsum1, form_sum_weights hω]
  have hmap : CoxeterSystem.geometricRepresentation cs (g'⁻¹ * g) (∑ i, ω i) = ∑ i, c i • ω i := by
    rw [F16.Glue.geometricRepresentation_mul_apply, map_sum (CoxeterSystem.geometricRepresentation cs g), h,
      map_sum]
    simp only [map_smul, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hx : (∑ i, ω i) ∈ F9.closedChamber M := fun j => by
    show 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, ω i)
    rw [hy1]
    exact zero_le_one
  have hwx : F9.CoxeterSystem.geometricRepresentation cs (g'⁻¹ * g) (∑ i, ω i) ∈ F9.closedChamber M :=
    fun j => by
      show 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs (g'⁻¹ * g) (∑ i, ω i))
      rw [hmap, form_sum_weights hω]
      exact hc j
  have hfix := F9.Glue.eq_of_mem_closedChamber cs (w := g'⁻¹ * g) hx hwx
  have hop : (∑ i, ω i) ∈ F9.openChamber M := fun j => by
    show 0 < CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, ω i)
    rw [hy1]
    exact zero_lt_one
  have h1 : g'⁻¹ * g = 1 := F9.Glue.eq_one_of_mem_openChamber cs hop (by rw [hfix]; exact hop)
  exact inv_mul_eq_one.mp h1

end Statements

end F76.Chamber
