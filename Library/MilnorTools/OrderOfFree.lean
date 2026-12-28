/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.LateNonpos
import Library.MilnorTools.DetOneSubSmul
import Library.MilnorTools.MapMemFacesPush
import Library.ParkingComplex.Step74.Main
import Library.MilnorTools.NumberEqAbs
import Library.ParkingComplex.Step44.Bridge
import Library.ParkingComplex.Step60.Rot
import Library.ParkingComplex.Step61.RankApi
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.Tactic
import Mathlib
import Library.ParkingComplex.Step16.Opt
import Library.ParkingComplex.Step9.Bic
import Library.ParkingComplex.Step81.MainOpt
import Library.ParkingComplex.Step60.Gamma
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step39.Shared
import Library.ParkingComplex.Step39.SxSign
import Library.ParkingComplex.Step16.Main
import Library.ParkingComplex.Tool90.Main
import Library.MilnorTools.DualExtCobOnFace
import Library.MilnorTools.LptLinearIndependentOfFace
import Library.MilnorTools.BasisFromLinkCycles
import Library.MilnorTools.TauImageLabels
import Library.MilnorTools.ExtendPartnerOfFolds
import Library.MilnorTools.ZeroPairingForCompat
import Library.MilnorTools.UniqueClusterOfCardEq
import Library.MilnorTools.ActVertexInjective
import Library.MilnorTools.IncidenceInOrder
import Library.ParkingComplex.Step49.ProdApi
import Library.ParkingComplex.Step1.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Sum.Order
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Library.ParkingComplex.Step2.Basic
import Library.ParkingComplex.Step6.Basic
import Library.ParkingComplex.Step10.Basic
import Library.ParkingComplex.Step11.Basic
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step1.Main
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Library.ParkingComplex.Step4.TopUct
import Library.ParkingComplex.Step11.Main
import Library.ParkingComplex.Step4.RelChain
import Library.ParkingComplex.Step44.JvS
import Library.ParkingComplex.Step44.JvSR
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.ParkingComplex.Step44.Vert
import Library.ParkingComplex.Step44.RLift
import Library.ParkingComplex.Step44.OptApi
import Library.MilnorTools.RankOfShelling
import Library.MilnorTools.TransUnique
import Library.MilnorTools.MulAp
import Library.MilnorTools.DetNeZero
import Library.MilnorTools.MemFacFalse
import Library.MilnorTools.ImageEraseOfInjOn
import Library.MilnorTools.SVEqSpan
import Library.MilnorTools.ZpwImageZero
import Library.ParkingComplex.Step60.Main
import Library.ParkingComplex.Step74.Act
import Library.MilnorTools.ForkAltProdZero
import Library.MilnorTools.FormSimpleEmbPos
import Library.MilnorTools.CardLeOfShelling
import Library.ParkingComplex.Step49.Main
import Library.MilnorTools.EGamGam
import Library.MilnorTools.ShellingOrder
import Library.ParkingComplex.Step56.Base
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step18.Main
import Library.ParkingComplex.Step39.Main
import Library.ParkingComplex.Step56.Rot
import Library.MilnorTools.BasisUnique
import Library.ParkingComplex.Tool198.Main
import Library.ParkingComplex.Step28.Glue
import Library.MilnorTools.ReflApply
import Library.MilnorTools.SignFan
import Library.MilnorTools.FiniteOfFan
import Library.ParkingComplex.Tool5.Main
import Library.ParkingComplex.Step75.Basic
import Library.ParkingComplex.Tool6.Main
import Library.ParkingComplex.Tool8.Main
import Library.ParkingComplex.Tool11.Main
import Library.ParkingComplex.Tool12.Main
import Library.ParkingComplex.Tool13.Main
import Library.ParkingComplex.Tool14.Main
import Library.ParkingComplex.Tool15.Main
import Library.ParkingComplex.Step2.Main
import Library.ParkingComplex.Step37.Glue
import Library.ParkingComplex.Tool22.Main
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Library.ParkingComplex.Step18.RkPiece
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
import Library.MilnorTools.WeightImageEqIffCosetEq
import Library.ParkingComplex.Tool38.Main
import Library.MilnorTools.LColFalse
import Library.MilnorTools.ColOmOther
import Library.ParkingComplex.Step22.Basic
import Library.ParkingComplex.Step16.MainOpt
import Library.ParkingComplex.Step16.CpfApi
import Library.ParkingComplex.Step16.OrbitApi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
import Library.MilnorBase.RootSystem.Main
import Library.ParkingComplex.Step19.Main
import Library.ParkingComplex.Step19.Glue
import Library.ParkingComplex.Step19.TProd
import Library.ParkingComplex.Step28.GlueOpt
import Library.ParkingComplex.Step44.SLift
import Library.MilnorTools.WindowMatrixEqShear
import Library.MilnorTools.ExistsPolyChoose
import Library.MilnorTools.RankMapField
import Library.MilnorTools.ScaleSec
import Library.MilnorTools.BiUnionMapAtomEmb
import Library.ParkingComplex.Step18.Basic
import Library.ParkingComplex.Step53.Shared
import Library.MilnorTools.ProvedCorollaries
import Library.MilnorTools.MemGammaM
import Library.ParkingComplex.Tool84.Main
import Library.ParkingComplex.Tool41.Main
import Library.MilnorTools.ZtZtNe
import Library.MilnorTools.AbsSinAddPi
import Library.MilnorTools.NonnegIff
import Library.MilnorTools.ExpNonneg
import Library.MilnorTools.PureMinusOne
import Library.MilnorTools.ShellOfKey
import Library.MilnorTools.SameFaceCoefficients
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Contractible
import Library.MilnorTools.ProdOtherColourFundW
import Library.MilnorTools.CJCoordOther
import Library.ParkingComplex.Step24.Glue
import Library.ParkingComplex.Step48.EdgeAux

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
