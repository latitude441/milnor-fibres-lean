/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ChooseEta
public import Library.MilnorTools.MassNarrow
public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# The metric estimate for stability conditions with the same heart

HAND PROOF. Let `X` be a simple-minded collection and let `σ` be a stability condition whose objects with phases in `[a, a+1)` are the extensions of the `X i`. The claim: for each `ε > 0` there is `δ > 0` such that each `σ'` with the same class for the same window, and with
`|Z_σ'(X i) - Z_σ(X i)| < δ` for all `i`, is at a distance less than `ε` from `σ`. The theorem `unitProof_METRIC` deduces this from the triangle inequality of the mass (for a distinguished triangle `A → E → D`, the mass of `E` is at most the sum of the masses of `A` and `D`). The first part of
`MASSINEQ.unitProof_MASS` proves this inequality in each triangulated category with the octahedral axiom. `s4b` puts the two together, and `skel_s4b` is the same statement under its other name; the two definitions unfold to the same text.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace METR

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u w

/-- **node S4 (b), no hypothesis**: for each `ℂ`-linear triangulated category with the octahedral axiom and each set of labels `B` (finite, in the text of `S4b`) -/
theorem s4b (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear ℂ C] (B : Type w) : S4b C B :=
  unitProof_METRIC C B (MASSINEQ.unitProof_MASS C).1

/-- the same theorem for the common statement `SKEL.S4b` -/
theorem skel_s4b (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear ℂ C] (B : Type w) : SKEL.S4b C B :=
  s4b C B

end METR
