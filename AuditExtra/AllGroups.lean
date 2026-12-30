/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AuditExtra.Solution

/-!
# The data of the separately written statements exist for every group of the paper

Written on 29 December 2026 by an AI system. `Challenge.Setting` has the action of `W` and a two-colouring as fields.
A structure can hide a hypothesis: if some finite irreducible group had no `Setting`, then the two theorems would say nothing about it. Here is the
proof that each finite Coxeter system with a connected diagram has a `Setting`, with the geometric representation as the action.
-/

set_option autoImplicit false

noncomputable section
namespace AuditExtra.AllGroups
open MilnorFibres MilnorFibres.AuditSolution
open F16 (simpleRoot)
local notation "gr" => F16.CoxeterSystem.geometricRepresentation

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W)

def mat (w : W) : Matrix ι ι ℝ := Matrix.of fun i j => gr cs w (simpleRoot j) i

theorem mat_mulVec (w : W) (y : ι →₀ ℝ) : (mat cs w).mulVec ⇑y = ⇑(gr cs w y) := by
  have hy : y = ∑ i, y i • simpleRoot i := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    exact Finset.sum_congr rfl fun i _ => by simp [F16.simpleRoot]
  funext i
  conv_rhs => rw [hy]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp only [mat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem mat_ext {A B : Matrix ι ι ℝ} (h : ∀ y : ι →₀ ℝ, A.mulVec ⇑y = B.mulVec ⇑y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by
    have := h (Finsupp.equivFunOnFinite.symm x)
    simpa using this)

/-- Each finite irreducible real reflection group has the data that Theorems 1.1 and 1.2 quantify over. -/
theorem setting_exists [Finite W] (hc : (Challenge.diagram M).Connected) : Nonempty (Challenge.Setting cs) := by
  obtain ⟨c, hp⟩ := theorem_1_1_colouring ι W M cs hc
  refine ⟨{ ρ := { toFun := mat cs, map_one' := ?_, map_mul' := fun w w' => ?_ }, reflection := fun i x => ?_, connected := hc, colour := c, proper := hp }⟩
  · exact mat_ext fun y => by rw [mat_mulVec, gr_one, Matrix.one_mulVec]
  · exact mat_ext fun y => by rw [mat_mulVec, gr_mul, ← Matrix.mulVec_mulVec, mat_mulVec, mat_mulVec]
  · obtain ⟨y, rfl⟩ : ∃ y : ι →₀ ℝ, ⇑y = x := ⟨Finsupp.equivFunOnFinite.symm x, by simp⟩
    change (mat cs (cs.simple i)).mulVec ⇑y = _
    rw [mat_mulVec, F16.Glue.geometricRepresentation_simple_apply, sr_coe, ip_eq]; rfl

end AuditExtra.AllGroups
#print axioms AuditExtra.AllGroups.setting_exists
