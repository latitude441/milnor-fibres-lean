/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step78.ClusterGlue
public import Library.ParkingComplex.Step78.FanPlug
public import Library.ParkingComplex.Step78.PointedGlue
public import Library.ParkingComplex.Step78.StarGlue
public import Library.ParkingComplex.Step78.SymGlue
public import Library.ParkingComplex.Step78.GramGlue
public import Library.ParkingComplex.Step78.OneSheetGlue
public import Library.ParkingComplex.Step78.ClosedGlue
public import Library.ParkingComplex.Step78.XiRel
public import Library.ParkingComplex.Step74.Main

@[expose] public section

/-!
# The doubled complex: collected statements

HAND PROOF. This file collects results of the files of this folder; each proof is one reference. A decoration of the almost positive roots exists. Two
clusters are connected by flips. The map `T_w` is a symmetry of the doubled complex. For each two clusters some group element makes all mixed pairs
adjacent (`u1e_glue`). `xi_rel`: the doubled complex is a complete fan. The last two statements have hypotheses (statements on labels, on real rays
and on the separation at the walls) which are proved in other files.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem decorationExists_glue : DecorationExists := by
  exact F78.PointedGlue.decorationExists_glue

theorem flipConnected_glue (cs : CoxeterSystem M W) (χ : Bicolouring cs) : FlipConnected (cs := cs) χ := by
  exact F78.ClusterGlue.flipConnected_glue cs χ

theorem xiSym_glue : XiSym := by
  exact F78.SymGlue.xiSym_glue

end Glue

theorem u1e_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) : U1E := by
  exact F78.OneSheetGlue.u1e_glue hT91 hT92 hT93 hT94 hMID

theorem xi_rel (hU3 : XiUnfoldedAll) (hMID : G2MiddleAll) (hT96 : HX96) (hT97 : HX97)
    (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94) (hT95 : HX95) :
    XI := by
  exact F78.XiRel.xi_rel hU3 hMID hT96 hT97 hT91 hT92 hT93 hT94 hT95

end F78
