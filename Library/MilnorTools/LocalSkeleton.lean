/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ImrOneAdd
public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# Local coordinates from the charges of a simple-minded collection

HAND PROOF. `C` is a `ℂ`-linear triangulated category. (S1) says that for each simple-minded collection `X` and all charges `z_i` with `0 ≤ arg z_i < π` there is exactly one stability condition that has these charges and the heart of `X`. (S4b) says that charges of `X` near those of `σ`, with the same heart, give a stability condition near `σ`. The conclusion (S5) is that the charges `Z(X_i)` are local coordinates near `σ`. Here the heart of `X` is the class of the objects with phases in `[-α, 1-α)` for some `0 < α < 1`. The proof applies the general theorem `S5LOC.unitProof_S5`, which is proved in an imported file. This file has no further argument.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u w

/-- node S5 for a general category -/
theorem S5LOC.skel_S5 {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C]
    {B : Type w} (h1 : SKEL.S1 C B) (h4 : SKEL.S4b C B) : SKEL.S5 C B := S5LOC.unitProof_S5 h1 h4
