/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step84.Plugs
public import Library.ParkingComplex.Step78.Main
public import Library.ParkingComplex.Step79.Main
public import Library.ParkingComplex.Step77.Basic
public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step74.Basic
public import Library.ParkingComplex.Step75.Basic
public import Library.ParkingComplex.Step71.Main
public import Library.ParkingComplex.Step74.Main
public import Library.ParkingComplex.Tool6.Main
public import Library.ParkingComplex.Tool8.Main
public import Library.ParkingComplex.Tool11.Main
public import Library.ParkingComplex.Tool12.Main
public import Library.ParkingComplex.Tool13.Main
public import Library.ParkingComplex.Tool14.Main
public import Library.ParkingComplex.Tool15.Main
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step37.Glue
public import Library.ParkingComplex.Tool22.Main
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step18.RkPiece
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step59.Orb
public import Library.ParkingComplex.Step59.BaseApi
public import Library.ParkingComplex.Step25.Main
public import Mathlib.LinearAlgebra.Trace
public import Library.ParkingComplex.Step59.OppAux
public import Library.ParkingComplex.Tool34.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step7.Main
public import Library.ParkingComplex.Step2.Basic
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Library.ParkingComplex.Step77.Main
public import Library.ParkingComplex.Step80.Opt77
public import Library.ParkingComplex.Step80.Opt9x
public import Library.ParkingComplex.Step80.Opt79

@[expose] public section

/-!
# The change of sign at a flip

HAND PROOF. The theorem `flipSignAll_holds` says that for each irreducible system the determinants of two clusters that differ in one element, with
the new root in the place of the old one, have a negative product. It is the theorem `flipSignAll_rel` of an earlier file, with all its hypotheses
supplied by the references in this folder.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F84.Glue

open F1 F16

theorem goBundles :
    F82.FRWFAll ∧ F82.HX192 ∧ F82.HX193 ∧ F82.HX194 ∧ F82.HX195 ∧ F82.HX196 ∧ F82.HX115 ∧ F82.HX197 :=
  F84.Plugs.go_plugs

theorem flipSignAll_holds : F79.FlipSignAll := by
  obtain ⟨hFRWF, h192, h193, -, -, -, -, h197⟩ := goBundles
  exact F82.flipSignAll_rel F84.Plugs.ec_plug hFRWF h192 h193 h197

end F84.Glue
