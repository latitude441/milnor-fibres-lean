/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.ParkingComplex.Step75.Basic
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
import Library.ParkingComplex.Step1.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubMemMov
import Library.MilnorTools.FacePointsNotOpposite
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.WeightImageEqIffCosetEq

namespace P5C511S

open F1 F2 F16 F18 F75 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The geometric realization of a finite complex: the points of `A → ℝ` with non-negative coordinates, supported in a face, adding up to 1 over it. -/
def Realization {A : Type} (Δ : Finset (Finset A)) : Set (A → ℝ) :=
  {t | (∀ a, 0 ≤ t a) ∧ ∃ s ∈ Δ, (∀ a, a ∉ s → t a = 0) ∧ ∑ a ∈ s, t a = 1}

end P5C511S
