/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.ForkAltProdZero
import Library.MilnorTools.SignFan
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.FiniteOfFan
import Library.ParkingComplex.Tool5.Main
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
import Library.MilnorTools.WeightImageEqIffCosetEq
import Library.ParkingComplex.Tool38.Main

namespace FANEQV

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-- The sign of a map `f` of ordered vertices on a finite set `s`: one factor `-1` for each pair `x < y` of `s` with `f y < f x`. -/
def isg {V V' : Type} [LinearOrder V] [LinearOrder V'] (f : V → V') (s : Finset V) : ℤ := ∏ x ∈ s, ∏ y ∈ s, if x < y ∧ f y < f x then -1 else 1

/-- The chain map of a map `f` of the vertices in dimension `n`: `[s] ↦ isg f s · [f s]`. -/
def push {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℤ) (f : V → V) : Chains K n →ₗ[ℤ] Chains K n :=
  Matrix.mulVecLin fun t s => if (s : Finset V).image f = (t : Finset V) then isg f (s : Finset V) else 0

end FANEQV
