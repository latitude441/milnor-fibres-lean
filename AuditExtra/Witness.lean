/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Sanity

@[expose] public section

/-!
# The hypotheses of Theorems 1.1 and 1.2 can hold

Written on 29 December 2026 by an AI system. Each theorem is the existential closure of the hypotheses of one
main theorem. The model is the group of order two on a line, with `m = 2`, so `D = 6`.
-/

noncomputable section
namespace AuditExtra.Witness
open MilnorFibres MilnorFibres.Sanity

/-- The two-colouring of the diagram with one node. -/
def chi1 : F16.Bicolouring cs1 where
  colour _ := false
  comm i j _ := by cases i; cases j; exact Commute.refl _

theorem irr1 : F16.IsIrreducible M1 := ⟨⟨()⟩, { preconnected := fun _ _ => .rfl, nonempty := ⟨()⟩ }⟩

/-- The hypotheses of `MainTheorem.main`. -/
theorem main : ∃ (B W : Type) (_ : Fintype B) (_ : DecidableEq B) (M : CoxeterMatrix B) (_ : Group W), Finite W ∧
    ∃ cs : CoxeterSystem M W, F16.IsIrreducible M ∧ ∃ (_ : F16.Bicolouring cs) (m : ℕ), 2 ≤ m :=
  ⟨Unit, M1.Group, inferInstance, inferInstance, M1, inferInstance, inferInstance, cs1, irr1, chi1, 2, le_rfl⟩

/-- The hypotheses of `EvenLevels.even_levels`. -/
theorem even_levels : ∃ (B W : Type) (_ : Fintype B) (_ : DecidableEq B) (M : CoxeterMatrix B) (_ : Group W), Finite W ∧
    ∃ cs : CoxeterSystem M W, F16.IsIrreducible M ∧ ∃ (_ : F16.Bicolouring cs) (m : ℕ), Even m ∧ 2 ≤ m :=
  ⟨Unit, M1.Group, inferInstance, inferInstance, M1, inferInstance, inferInstance, cs1, irr1, chi1, 2, even_two, le_rfl⟩

/-- The hypotheses of the separately written Theorem 1.2. -/
theorem theorem_1_2 : ∃ (ι W : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Group W), Finite W ∧
    ∃ (M : CoxeterMatrix ι) (cs : CoxeterSystem M W) (_ : Challenge.Setting cs) (m : ℕ), 2 ≤ m ∧ Even m :=
  ⟨Unit, M1.Group, inferInstance, inferInstance, inferInstance, inferInstance, M1, cs1, S1, 2, le_rfl, even_two⟩

/-- The hypotheses of the separately written Theorem 1.1, which is the last part of `printed_1_1`. -/
theorem theorem_1_1 : ∃ (ι W : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Group W), Finite W ∧
    ∃ (M : CoxeterMatrix ι) (cs : CoxeterSystem M W) (_ : Challenge.Setting cs) (m : ℕ), 2 ≤ m :=
  ⟨Unit, M1.Group, inferInstance, inferInstance, inferInstance, inferInstance, M1, cs1, S1, 2, le_rfl⟩

end AuditExtra.Witness
