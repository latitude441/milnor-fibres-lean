/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DetOneSubSmul
public import Library.MilnorTools.BasisUnique
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.DetNeZero
public import Library.ParkingComplex.Step9.Carter
public import Library.ParkingComplex.Step9.CarterRoot
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# The roots of the lifts of a cluster in one window are linearly independent

HAND PROOF. Take a cluster and, for each of its `n` labels, the lift in a window of `h + 2` successive times. Let `a_i` be its root and `v ↦ ψ(v)` the map to `ℝⁿ` whose coordinates are the scalar products of `v` with the vectors that belong to the lifts. If `ψ(v) = 0`, then `v` is orthogonal to the vectors of all lifts in one period, because each
of them is, up to sign, the vector of the lift in the window (`FANTRANS.lift_unique`). These vectors span the space, so `v = 0`. The dimensions are equal, so `ψ` is also onto. Now let `∑ g_i a_i = 0`. Choose `v` with `ψ(v) = g`. The relation, paired with `v`, says `∑ g_i² = 0`, so `g = 0` (`win_lin`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FTCUT

open F1 F16 F74 Module FANCHAR

open HXT41 (levIdx)

set_option linter.unusedSectionVars false

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- the roots of the lifts in a window of length `h + 2` are linearly independent -/
theorem win_lin {a : B → B →₀ ℝ} (ha : Lists χ a) (t0 : ℤ) (m : B → ℤ)
    (hm : ∀ i, t0 ≤ time χ (a i) (m i) ∧ time χ (a i) (m i) < t0 + (χ.order + 2)) : LinearIndependent ℝ fun i => lft χ (m i) (a i) := by
  classical
  have hB := SGINST.base_of_cluster cs χ hM ha.2
  have hC := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hB
  let Gg := SGINST.gal cs χ hM
  let ψ : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => Gg.B (Gg.X (lft χ (m i) (a i)))
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun v hv => hC.span t0 v fun s h1 h2 x hx => ?_
    obtain ⟨x0, hx0, k, h3, rfl⟩ := (SGAL.mem_CL hB.rng0 hB.rng1).1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx0
    have hk : k = m i := by
      obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a i)) t0 (by positivity)
      have h2' : s < t0 + ((χ.order : ℤ) + 2) := h2
      have h3' : s = (levIdx χ (a i) : ℤ) + k * ((χ.order : ℤ) + 2) := h3
      have := hm i
      unfold time at this
      exact (hu k ⟨by linarith, by linarith⟩).trans (hu (m i) ⟨this.1, by linarith [this.2]⟩).symm
    subst hk
    exact congrFun hv i
  have hdim : finrank ℝ (B →₀ ℝ) = finrank ℝ (B → ℝ) := by simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨v, hv⟩ := hsurj g
  have h0 : ∑ i, g i * g i = 0 := by
    have h1 : Gg.B (Gg.X (∑ i, g i • lft χ (m i) (a i))) v = 0 := by rw [hg]; simp
    rw [map_sum, map_sum, LinearMap.sum_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    exact (congrFun hv i).symm
  intro i
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (g i)).1 h0 i (Finset.mem_univ i))

end Main

end FTCUT
