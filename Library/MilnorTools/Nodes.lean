/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.VMSimples
public import Library.MilnorTools.SubShiftLinear
public import Library.MilnorTools.StabSC
public import Library.MilnorTools.DqShiftLin
public import Library.MilnorTools.ChhZeroRight
public import Library.MilnorTools.NoCircleDyn
public import Library.MilnorTools.HzOfNe
public import Library.MilnorTools.SkelChn
public import Library.MilnorTools.PosAgreeDyn
public import Library.MilnorTools.InvOfBase
public import Library.MilnorTools.OmegaUnique
public import Library.MilnorTools.NearOfBall
public import Library.MilnorTools.NodeSkeletons

@[expose] public section

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

section

namespace SKEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open VIII10C.DG (DQ IsSimpleAt Stab StabBr)

open SMCD

/-- the nodes K2, K3 (b), (c), (d), K4, K9, S1, S4 (b), S5, G1 to G9 and G11 of the plan for the quiver `B`; that `Stab(D)` is simply connected; and the end node `BR94Q` -/
structure Nodes (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop where
  k2 : K2 B
  k3b : K3b B
  k3c : K3c B
  k3d : K3d B
  k4 : K4 B
  k9 : K9 B
  s1 : S1 (DQ B) B
  s4b : S4b (DQ B) B
  s5 : S5 (DQ B) B
  g1 : G1 B
  g2a : G2a B
  g2b : G2b B
  g3a : G3a B
  g3b : G3b B
  g3c : G3c B
  g4a : G4a B
  g4b : G4b B
  g5a : G5a B
  g5b : G5b B
  g5c : G5c B
  g6 : G6 B
  g7 : G7 B
  g8 : G8 B
  g9a : G9a B
  g9b : G9b B
  g11 : G11 B
  sc : SimplyConnectedSpace (Stab B)
  br94q : STABFIN.BR94Q B

end SKEL

end
