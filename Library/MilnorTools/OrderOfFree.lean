/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LateNonpos
public import Library.MilnorTools.DetOneSubSmul
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step74.Main
public import Library.MilnorTools.NumberEqAbs
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step60.Rot
public import Library.ParkingComplex.Step61.RankApi
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Tactic
public import Mathlib
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step9.Bic
public import Library.ParkingComplex.Step81.MainOpt
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Tool90.Main
public import Library.MilnorTools.DualExtCobOnFace
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.ExtendPartnerOfFolds
public import Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.ActVertexInjective
public import Library.MilnorTools.IncidenceInOrder
public import Library.ParkingComplex.Step49.ProdApi
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Library.ParkingComplex.Step4.TopUct
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step44.JvS
public import Library.ParkingComplex.Step44.JvSR
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.OptApi
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.MemFacFalse
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.SVEqSpan
public import Library.MilnorTools.ZpwImageZero
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step74.Act
public import Library.MilnorTools.ForkAltProdZero
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.CardLeOfShelling
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.ShellingOrder
public import Library.ParkingComplex.Step56.Base
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step56.Rot
public import Library.MilnorTools.BasisUnique
public import Library.ParkingComplex.Tool198.Main
public import Library.ParkingComplex.Step28.Glue
public import Library.MilnorTools.ReflApply
public import Library.MilnorTools.SignFan
public import Library.MilnorTools.FiniteOfFan
public import Library.ParkingComplex.Tool5.Main
public import Library.ParkingComplex.Step75.Basic
public import Library.ParkingComplex.Tool6.Main
public import Library.ParkingComplex.Tool8.Main
public import Library.ParkingComplex.Tool11.Main
public import Library.ParkingComplex.Tool12.Main
public import Library.ParkingComplex.Tool13.Main
public import Library.ParkingComplex.Tool14.Main
public import Library.ParkingComplex.Tool15.Main
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step37.Glue
public import Library.ParkingComplex.Tool22.Main
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Library.ParkingComplex.Step18.RkPiece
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
public import Library.MilnorTools.WeightImageEqIffCosetEq
public import Library.ParkingComplex.Tool38.Main
public import Library.MilnorTools.LColFalse
public import Library.MilnorTools.ColOmOther
public import Library.ParkingComplex.Step22.Basic
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.TProd
public import Library.ParkingComplex.Step28.GlueOpt
public import Library.ParkingComplex.Step44.SLift
public import Library.MilnorTools.WindowMatrixEqShear
public import Library.MilnorTools.ExistsPolyChoose
public import Library.MilnorTools.RankMapField
public import Library.MilnorTools.ScaleSec
public import Library.MilnorTools.BiUnionMapAtomEmb
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step53.Shared
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.MemGammaM
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Tool41.Main
public import Library.MilnorTools.ZtZtNe
public import Library.MilnorTools.AbsSinAddPi
public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.ExpNonneg
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.ShellOfKey
public import Library.MilnorTools.SameFaceCoefficients
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Homotopy.Contractible
public import Library.MilnorTools.ProdOtherColourFundW
public import Library.MilnorTools.CJCoordOther
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step48.EdgeAux

@[expose] public section

namespace REM8

section P16

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

def IsConn (X : Type) [TopologicalSpace X] (k : ℤ) : Prop :=
  (-1 ≤ k → Nonempty X) ∧ ∀ j : ℕ, (j : ℤ) ≤ k → ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), X), f.Nullhomotopic

/-- The complex `K` is HOMOTOPY COHEN-MACAULAY (Quillen): for each face `s`, the empty face included, the geometric realization of the link of `s` is `(dim lk s - 1)`-connected. -/
def IsHCM {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  IsComplex K ∧ ∀ s ∈ K, IsConn ↥(P5C511S.Realization (link K s)) (dim (link K s) - 1)

end P16

end REM8
