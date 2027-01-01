/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.WindowMatrixEqShear
public import Library.MilnorTools.AbsSinAddPi
public import Library.MilnorTools.EqOfPairings
public import Library.MilnorTools.SegSwapE

@[expose] public section

/-!
# The group of type `B_(m+1)` is finite

HAND PROOF of `finite_B`. The group of type `A_(2m+1)` is finite. The folding map `pr` sends its root space onto the root space of type `B_(m+1)`: the simple roots with the numbers `k` and `2m - k` go to the simple root `k`.
1. Each simple reflection of type B is induced by an element `u` of the group of type A, that is `pr (u v) = s_k (pr v)` for all `v`. For `k = m` take `u` the simple reflection of the middle node. For `k < m` take the product of the two simple reflections with the numbers `k` and `2m - k`; their roots are orthogonal. Both cases are a computation with the reflection formula.
2. By induction on the length of a word, each element `w` of the group of type B is induced by an element `f(w)` of the group of type A.
3. `f` is injective: if `f(w) = f(w')`, then `w` and `w'` act in the same way on the image of `pr`, which is the whole space, and the geometric representation is faithful. So the group of type B is finite.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HXP5T415Aux

open F16 Classical

open TYPED (coxD form_nb nb adj formD)

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1000000

variable {m : ℕ}

variable {V W : Type} [Group V] [Finite V] [Group W] [Finite W] {cB : CoxeterSystem (CoxeterMatrix.B (m + 1)) V}
  {cs : CoxeterSystem (coxD (m + 2)) W}

variable {χ : Bicolouring cs} {χB : Bicolouring cB}

/-- the group of type `B_(m+1)` is finite: it acts on the image of the root space of type A -/
theorem finite_B {X : Type} [Group X] (cB : CoxeterSystem (CoxeterMatrix.B (m + 1)) X) : Finite X := by
  let cA := (CoxeterMatrix.A (2 * m + 1)).toCoxeterSystem
  haveI hA : Finite (CoxeterMatrix.A (2 * m + 1)).Group := FOLDB.finite_A cA
  have hs : ∀ k : Fin (m + 1), ∃ u, ∀ v, FOLDB.pr m (F16.CoxeterSystem.geometricRepresentation cA u v) =
      F16.CoxeterSystem.geometricRepresentation cB (cB.simple k) (FOLDB.pr m v) := by
    intro k
    by_cases hk : k.val = m
    · refine ⟨cA.simple (FOLDB.lo m k), fun v => ?_⟩
      rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, FOLDB.form_pr, FOLDB.sum_fib,
        ite_eq_left hk, map_sub, map_smul, FOLDB.pr_simple, FOLDB.fn_lo, smul_smul]
      congr 2; ring
    · refine ⟨cA.simple (FOLDB.lo m k) * cA.simple (FOLDB.hi m k), fun v => ?_⟩
      have hlt := k.isLt
      have h0 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2 * m + 1)) (simpleRoot (FOLDB.lo m k)) (simpleRoot (FOLDB.hi m k)) = 0 := by
        rw [FOLDB.formA]
        have q1 : (FOLDB.lo m k).val = k.val := rfl
        have q2 : (FOLDB.hi m k).val = 2 * m - k.val := rfl
        rw [q1, q2, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply,
        F16.Glue.geometricRepresentation_simple_apply, FOLDB.form_pr, FOLDB.sum_fib, ite_eq_right hk]
      simp only [map_sub, map_smul, smul_eq_mul, h0, mul_zero, sub_zero, FOLDB.pr_simple, FOLDB.fn_lo, FOLDB.fn_hi]
      module
  have hlift : ∀ w : X, ∃ u, ∀ v, FOLDB.pr m (F16.CoxeterSystem.geometricRepresentation cA u v) =
      F16.CoxeterSystem.geometricRepresentation cB w (FOLDB.pr m v) := by
    intro w
    induction w using cB.simple_induction_left with
    | one => exact ⟨1, fun v => by simp [F16.Glue.geometricRepresentation_one_apply]⟩
    | mul_simple_left w i ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨u', hu'⟩ := hs i
      exact ⟨u' * u, fun v => by rw [F16.Glue.geometricRepresentation_mul_apply, hu', hu, F16.Glue.geometricRepresentation_mul_apply]⟩
  choose f hf using hlift
  refine Finite.of_injective f fun w w' h => ?_
  apply F16.Glue.geometricRepresentation_injective cB
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := FOLDB.pr_surj x
  rw [← hf w v, ← hf w' v, h]

end HXP5T415Aux
