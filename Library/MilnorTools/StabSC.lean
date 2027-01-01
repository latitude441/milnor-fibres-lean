/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DqShiftLin
public import Library.MilnorTools.FchChn
public import Library.MilnorTools.SkelChn
public import Library.MilnorTools.LamPolarNonneg
public import Library.MilnorTools.MetricSkeleton
public import Library.MilnorTools.LocalSkeleton
public import Library.MilnorTools.NoCircleDyn
public import Library.MilnorTools.ScOfSection

@[expose] public section

/-!
# Three standard facts on stability conditions for the category `DQ B`

HAND PROOF. Each theorem is a special case of a proved lemma. `s1`: a heart and a list of charges in the half-plane give exactly one stability condition (`CONDONE.s1`). `s4b`: if two stability conditions have the same heart and almost equal charges, their distance is small (`METR.skel_s4b`). `s5`: the charges of the simple objects are a local coordinate system near each stability condition of this heart; this follows from the first two (`S5LOC.skel_S5`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace SCDISCH

open CategoryTheory SMCD

open VIII10C.DG (DQ IsSimpleAt Stab)

variable (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

set_option linter.unusedSectionVars false

theorem s1 : SKEL.S1 (DQ B) B := CONDONE.s1

theorem s4b : SKEL.S4b (DQ B) B := METR.skel_s4b (DQ B) B

theorem s5 : SKEL.S5 (DQ B) B := S5LOC.skel_S5 (s1 B) (s4b B)

variable {B}

end SCDISCH
