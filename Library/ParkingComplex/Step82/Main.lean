/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step82.Basic
public import Library.ParkingComplex.Step82.Glue

@[expose] public section

/-!
# Levels, labels and the sign at a flip: collected statements

HAND PROOF. This file collects three results of the files of this folder; each proof is one reference. `projAll_holds`: facts on levels, clusters and
labels. `gramLabelAll_of_middle`: the equality of the products of labels follows from the middle range. `flipSignAll_rel`: the determinants of two
clusters that differ in one element have opposite signs, if the listed hypotheses hold.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F82

open F1 F16 F82

open scoped Polynomial

theorem projAll_holds : ProjAll := by
  exact F82.Proj.projAll_holds

theorem gramLabelAll_of_middle (hMID : F78.G2MiddleAll) : GramLabelAll := by
  exact F82.Gram.gramLabelAll_of_middle hMID

theorem flipSignAll_rel (hT198 : HX198) (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT197 : HX197) :
    F79.FlipSignAll := by
  exact F82.Glue.flipSignAll_rel hT198 hFRWF hT192 hT193 hT197

end F82
