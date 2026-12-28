/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.ParkingComplex.Step84.Plugs
import Library.ParkingComplex.Step78.Main
import Library.ParkingComplex.Step79.Main
import Library.ParkingComplex.Step77.Basic
import Library.ParkingComplex.Step78.Basic
import Library.ParkingComplex.Step79.Basic
import Library.ParkingComplex.Step74.Basic
import Library.ParkingComplex.Step75.Basic
import Library.ParkingComplex.Step71.Main
import Library.ParkingComplex.Step74.Main
import Library.ParkingComplex.Tool6.Main
import Library.ParkingComplex.Tool8.Main
import Library.ParkingComplex.Tool11.Main
import Library.ParkingComplex.Tool12.Main
import Library.ParkingComplex.Tool13.Main
import Library.ParkingComplex.Tool14.Main
import Library.ParkingComplex.Tool15.Main
import Library.ParkingComplex.Step2.Main
import Library.ParkingComplex.Step16.Main
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step37.Glue
import Library.ParkingComplex.Tool22.Main
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib
import Library.ParkingComplex.Step9.Main
import Library.ParkingComplex.Step18.RkPiece
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step56.Base
import Library.ParkingComplex.Step18.Main
import Library.ParkingComplex.Step39.Main
import Library.ParkingComplex.Step56.Rot
import Library.ParkingComplex.Step59.Basic
import Library.ParkingComplex.Step13.Main
import Library.ParkingComplex.Step13.Glue
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step44.MainOpt
import Library.ParkingComplex.Step47.Main
import Library.ParkingComplex.Step47.MainOpt
import Library.ParkingComplex.Step59.Orb
import Library.ParkingComplex.Step59.BaseApi
import Library.ParkingComplex.Step25.Main
import Mathlib.LinearAlgebra.Trace
import Library.ParkingComplex.Step59.OppAux
import Library.ParkingComplex.Tool34.Main
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step72.Main
import Library.ParkingComplex.Step1.Sphere
import Library.ParkingComplex.Step43.Main
import Library.ParkingComplex.Step7.Main
import Library.ParkingComplex.Step2.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Library.ParkingComplex.Step77.Main
import Library.ParkingComplex.Step80.Opt77
import Library.ParkingComplex.Step80.Opt9x
import Library.ParkingComplex.Step80.Opt79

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
