/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ForkAltProdZero
public import Library.MilnorTools.SignFan
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.FiniteOfFan
public import Library.ParkingComplex.Tool5.Main
public import Mathlib
public import Library.ParkingComplex.Step75.Basic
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
public import Library.ParkingComplex.Step1.Main
public import Library.MilnorTools.WeightImageEqIffCosetEq
public import Library.ParkingComplex.Tool38.Main

@[expose] public section

namespace FANEQV

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-- The sign of a map `f` of ordered vertices on a finite set `s`: one factor `-1` for each pair `x < y` of `s` with `f y < f x`. -/
def isg {V V' : Type} [LinearOrder V] [LinearOrder V'] (f : V → V') (s : Finset V) : ℤ := ∏ x ∈ s, ∏ y ∈ s, if x < y ∧ f y < f x then -1 else 1

/-- The chain map of a map `f` of the vertices in dimension `n`: `[s] ↦ isg f s · [f s]`. -/
def push {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℤ) (f : V → V) : Chains K n →ₗ[ℤ] Chains K n :=
  Matrix.mulVecLin fun t s => if (s : Finset V).image f = (t : Finset V) then isg f (s : Finset V) else 0

end FANEQV
