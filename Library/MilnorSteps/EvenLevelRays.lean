/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EvenRetraction
public import Library.MilnorTools.RayC
public import Library.MilnorTools.HopfGeTwo
public import Library.MilnorTools.FacesOne
public import Mathlib
public import Library.MilnorTools.ExistsSplitTop
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step62.Main
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step26.Basic
public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step25.Main
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring
public import Library.MilnorTools.BrOfLe
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step60.Rot
public import Library.ParkingComplex.Step61.RankApi
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Tactic
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step9.Bic
public import Library.ParkingComplex.Step81.MainOpt
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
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
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.OptApi
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.RankFromShelling
public import Library.MilnorTools.IsgnImageInvolution
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.RootFixedOfCommute
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Library.MilnorTools.ClusterSpanOfWallZero
public import Library.MilnorTools.LayerCounts
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step49.StabApi
public import Library.ParkingComplex.Step59.BaseApi
public import Library.MilnorTools.ExistsPolyChoose
public import Library.ParkingComplex.Step62.Shared
public import Library.MilnorTools.ListOfFace
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step47.BlkApi
public import Library.MilnorTools.ZpwImageZero
public import Library.MilnorTools.ForkAltProdZero
public import Library.MilnorTools.RfReflOfNotMem
public import Library.MilnorTools.MemFacFalse
public import Library.MilnorTools.ImageCones
public import Library.ParkingComplex.Step79.Kit
public import Library.ParkingComplex.Step84.Plugs
public import Library.ParkingComplex.Tool77.Main
public import Library.ParkingComplex.Tool80.Main
public import Library.ParkingComplex.Tool191.Main
public import Library.MilnorTools.SheetMemFacets
public import Library.ParkingComplex.Step79.MainOpt
public import Library.ParkingComplex.Step84.Main
public import Library.ParkingComplex.Step84.Opt
public import Library.MilnorTools.WindowMatrixEqShear
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step8.BR
public import Library.MilnorTools.SignFan
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Linarith
public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.BasisUnique
public import Library.ParkingComplex.Tool198.Main
public import Library.ParkingComplex.Step28.Glue
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
public import Library.ThirdParty.AlgebraicTopology.Singular.Excision
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Glue
public import Library.ThirdParty.AlgebraicTopology.Singular.LocalHomology.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.PartialHomeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Library.ThirdParty.Algebra.Group.ZMultiples
public import Library.ThirdParty.AlgebraicTopology.Singular.DirectedUnion
public import Mathlib.Order.Filter.Basic
public import Library.ThirdParty.Algebra.Homology.ShortComplex.ShortExact
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import Library.ThirdParty.CategoryTheory.Limits.Shapes.Biproduct
public import Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Relative
public import Library.ThirdParty.Topology.Category.TopPair
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Library.ThirdParty.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Library.ThirdParty.Algebra.Module.Equiv.SpanSingleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Homotopy.Affine
public import Library.MilnorTools.ZtZtNe
public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.InvOfBase
public import Library.MilnorTools.ImrOneAdd
public import Library.MilnorTools.SumNonposZero
public import Library.MilnorTools.LdChartSymm
public import Library.MilnorTools.MemClTube
public import Library.MilnorTools.OmegaUnique
public import Library.MilnorTools.OrientBelongs
public import Library.MilnorTools.AddIso
public import Library.MilnorTools.ExpSmulSmul
public import Library.MilnorTools.AllOfHol
public import Library.MilnorTools.VMSimples

@[expose] public section

/-!
# The values of the even level map at the conjugate point

HAND PROOF. The polynomials `q_i` have real coefficients, by the hypothesis `IsQ`. So `q_i(z̄)` is the conjugate of `q_i(z)` (`cj_eval`). The quadratic form `sqQ` in the `q_i` has real coefficients, so its value at `z̄` is the conjugate of its value at `z` (`cj_sq`).

FIDELITY. This is a support file; it states no printed result.
-/

set_option maxHeartbeats 4000000

noncomputable section

namespace PLZ1M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT MILROT

open MvPolynomial (eval)

open Topology Function

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

theorem cj_eval {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (z : B → ℂ) (i : B) : eval (cjv z) (q i) = (starRingEnd ℂ) (eval z (q i)) := congrFun (hQ.real z) i

theorem cj_sq {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (z : B → ℂ) : eval (cjv z) (EVMIL.sqQ M q) = (starRingEnd ℂ) (eval z (EVMIL.sqQ M q)) := by
  simp only [EVMIL.sqQ, map_sum, map_mul, MvPolynomial.eval_C, cj_eval χ hQ, Complex.conj_ofReal]

end Core

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

end PLZ1M

end
