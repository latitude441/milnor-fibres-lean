/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.EvenRetraction
import Library.MilnorTools.RayC
import Library.MilnorTools.HopfGeTwo
import Library.MilnorTools.FacesOne
import Mathlib
import Library.MilnorTools.ExistsSplitTop
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.ParkingComplex.Step56.Rot
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step56.Base
import Library.ParkingComplex.Step16.Main
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step18.Main
import Library.ParkingComplex.Step39.Main
import Library.ParkingComplex.Step62.Main
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.CosNonnegOfNeOne
import Library.ParkingComplex.Step13.Para
import Library.ParkingComplex.Step26.Basic
import Library.ParkingComplex.Step26.Glue
import Library.ParkingComplex.Step25.Main
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Library.MilnorTools.BrOfLe
import Library.ParkingComplex.Step44.Bridge
import Library.ParkingComplex.Step60.Rot
import Library.ParkingComplex.Step61.RankApi
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.Tactic
import Library.ParkingComplex.Step16.Opt
import Library.ParkingComplex.Step9.Bic
import Library.ParkingComplex.Step81.MainOpt
import Library.ParkingComplex.Step60.Gamma
import Library.ParkingComplex.Step39.Shared
import Library.ParkingComplex.Step39.SxSign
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
import Library.ParkingComplex.Step44.Vert
import Library.ParkingComplex.Step44.RLift
import Library.ParkingComplex.Step44.OptApi
import Library.MilnorTools.RankOfShelling
import Library.MilnorTools.RankFromShelling
import Library.MilnorTools.IsgnImageInvolution
import Library.MilnorTools.EGamGam
import Library.MilnorTools.LayerPositivity
import Library.MilnorTools.RootFixedOfCommute
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Library.MilnorTools.ClusterSpanOfWallZero
import Library.MilnorTools.LayerCounts
import Library.MilnorBase.RootSystem.Main
import Library.ParkingComplex.Step49.StabApi
import Library.ParkingComplex.Step59.BaseApi
import Library.MilnorTools.ExistsPolyChoose
import Library.ParkingComplex.Step62.Shared
import Library.MilnorTools.ListOfFace
import Library.ParkingComplex.Step48.Main
import Library.ParkingComplex.Step47.Shared
import Library.ParkingComplex.Step49.Main
import Library.ParkingComplex.Step47.BlkApi
import Library.MilnorTools.ZpwImageZero
import Library.MilnorTools.ForkAltProdZero
import Library.MilnorTools.RfReflOfNotMem
import Library.MilnorTools.MemFacFalse
import Library.MilnorTools.ImageCones
import Library.ParkingComplex.Step79.Kit
import Library.ParkingComplex.Step84.Plugs
import Library.ParkingComplex.Tool77.Main
import Library.ParkingComplex.Tool80.Main
import Library.ParkingComplex.Tool191.Main
import Library.MilnorTools.SheetMemFacets
import Library.ParkingComplex.Step79.MainOpt
import Library.ParkingComplex.Step84.Main
import Library.ParkingComplex.Step84.Opt
import Library.MilnorTools.WindowMatrixEqShear
import Library.ParkingComplex.Step24.Glue
import Library.ParkingComplex.Step8.BR
import Library.MilnorTools.SignFan
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Library.MilnorTools.NonnegIff
import Library.MilnorTools.MulAp
import Library.MilnorTools.BasisUnique
import Library.ParkingComplex.Tool198.Main
import Library.ParkingComplex.Step28.Glue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
import Library.ThirdParty.AlgebraicTopology.Singular.Excision
import Mathlib.Geometry.Manifold.ChartedSpace
import Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Glue
import Library.ThirdParty.AlgebraicTopology.Singular.LocalHomology.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.PartialHomeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Library.ThirdParty.Algebra.Group.ZMultiples
import Library.ThirdParty.AlgebraicTopology.Singular.DirectedUnion
import Mathlib.Order.Filter.Basic
import Library.ThirdParty.Algebra.Homology.ShortComplex.ShortExact
import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import Library.ThirdParty.CategoryTheory.Limits.Shapes.Biproduct
import Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Basic
import Library.ThirdParty.AlgebraicTopology.Singular.Relative
import Library.ThirdParty.Topology.Category.TopPair
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Library.ThirdParty.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Library.ThirdParty.Algebra.Module.Equiv.SpanSingleton
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Homotopy.Affine
import Library.MilnorTools.ZtZtNe
import Library.MilnorTools.ColOmOther
import Library.MilnorTools.InvOfBase
import Library.MilnorTools.ImrOneAdd
import Library.MilnorTools.SumNonposZero
import Library.MilnorTools.LdChartSymm
import Library.MilnorTools.MemClTube
import Library.MilnorTools.OmegaUnique
import Library.MilnorTools.OrientBelongs
import Library.MilnorTools.AddIso
import Library.MilnorTools.ExpSmulSmul
import Library.MilnorTools.AllOfHol
import Library.MilnorTools.VMSimples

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
