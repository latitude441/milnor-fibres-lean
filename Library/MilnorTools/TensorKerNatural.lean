/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.ParkingComplex.Step1.Basic
import Library.ParkingComplex.Step1.Bridge
import Library.ParkingComplex.Step1.Chain
import Library.ParkingComplex.Step49.BaseApi
import Library.ParkingComplex.Step60.Sconn
import Library.ParkingComplex.Step8.BR
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Mathlib
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step11.Main
import Library.ParkingComplex.Step10.Glueing
import Library.ParkingComplex.Step10.PureConn
import Library.MilnorTools.CmOfVertexLinks
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Multiset.Filter
import Library.MilnorTools.CapIncSize
import Library.ParkingComplex.Step10.Main
import Library.MilnorTools.DiameterData
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Card
import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Sum.Order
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
import Library.ParkingComplex.Step1.Sphere
import Library.ParkingComplex.Step5.CC
import Library.ParkingComplex.Step10.Stellar
import Library.ParkingComplex.Step10.Links
import Library.MilnorTools.PolyCompat
import Library.MilnorTools.TransCond
import Library.MilnorTools.RestrictMem
import Library.MilnorBase.RootSystem.FormB
import Library.ParkingComplex.Step16.OrbitApi
import Library.ParkingComplex.Step16.CpfApi
import Library.MilnorTools.LinearOrder
import Library.MilnorTools.RelOfAct
import Library.MilnorTools.TEEqNegSimpleRoot
import Library.MilnorTools.ReachZero
import Library.MilnorBase.RootSystem.FormBBridge
import Library.MilnorTools.TradeReflEqFpp
import Library.MilnorTools.PureMinusOne
import Library.ParkingComplex.Step11.Iso
import Library.ParkingComplex.Step2.Main
import Library.ParkingComplex.Step18.Basic
import Library.ParkingComplex.Step16.Main
import Library.ParkingComplex.Step16.MainOpt
import Library.ParkingComplex.Step16.RkVertex
import Library.ParkingComplex.Step39.SxSign
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step39.Shared
import Library.ParkingComplex.Step16.Opt
import Library.ParkingComplex.Step49.C1Api
import Library.ParkingComplex.Step43.Main
import Library.ParkingComplex.Step18.Main
import Library.ParkingComplex.Step18.MainOpt
import Library.ParkingComplex.Step49.Main
import Library.ParkingComplex.Step49.MainOpt
import Library.ParkingComplex.Step58.Main
import Library.ParkingComplex.Step53.Shared
import Library.ParkingComplex.Step53.EmbApi
import Library.ParkingComplex.Step53.PresApi
import Library.MilnorBase.RootSystem.Main
import Library.ParkingComplex.Step61.RankApi
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step44.MainOpt
import Library.ParkingComplex.Step43.Shared
import Library.ParkingComplex.Step43.Atom
import Library.ParkingComplex.Step43.LinkOrbit
import Library.ParkingComplex.Step18.JoinApi
import Library.ParkingComplex.Step43.Transport
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step47.Main
import Library.MilnorTools.GammaPEqGammaMSwap
import Library.MilnorTools.NegSimpleApply
import Library.MilnorTools.FormNonnegOfNonneg
import Library.MilnorTools.FormSimpleEmbPos
import Library.MilnorTools.MapMemFacesPush
import Library.MilnorTools.PaperListExists
import Library.MilnorTools.PfSubIff
import Library.MilnorTools.RootImage
import Library.MilnorTools.ProvedCorollaries
import Library.MilnorTools.ProvedLemmaCounts
import Library.MilnorTools.ProvedLemmaPairs
import Library.ParkingComplex.Step49.Basic
import Library.MilnorTools.EGamGam
import Library.MilnorTools.LinearApplyEqSum
import Library.MilnorTools.LptLinearIndependentOfFace
import Library.MilnorTools.SingletonComplement
import Library.MilnorTools.EndpointOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Library.MilnorTools.FinrankRangeEqZeroOf
import Library.MilnorTools.ThetaSurjective

/-!
# The level-one complex in two notations

HAND PROOF. A vertex `(a, x)` is sent to `(a, 1, x)`. This map is one to one (`addColour`). At level one the map to the next sheet is the translation by the product of the reflections of one colour (`sheet_one`, `labels_one`).
So the facet of the cluster `f` at `w` goes to a facet of the level-one complex: the pair `(f, w)` goes to `(f, w c_-⁻¹)`, with `c_-` the product of one colour class. The inverse formula gives each facet of the level-one complex in this way. As the facets correspond, the image of the first complex is the second one (`cpf_lift`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false

set_option relaxedAutoImplicit false

set_option pp.unicode.fun true

section

attribute [-instance] Nat.fact_prime_two

end

section

open F1 F16 F18 LTJ Finset Module FUSS

open P1OF (cpfL pf gammaP)

noncomputable section

namespace B7Parking

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

def addColour (B : Type) : CPFVtx B ↪ FussVtx B where
  toFun v := ⟨v.root,1,v.pt⟩
  inj' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have ha : a = b := congrArg FussVtx.root he
    have hx : x = y := congrArg FussVtx.pt he
    cases ha
    cases hx
    rfl

open Classical in
theorem labels_one (Q : CoxFactor) :
    gammaP Q.chi 1 = (gammaC Q.chi).image (fun f ↦ f.image fun a ↦ (a,1)) := by
  have hs : gammaC (P1F1.swapC Q.chi) = gammaC Q.chi := HXP1CAux.gamma_swap Q.cs Q.chi
  rw [P1F1.gammaP_eq_gammaM_swap, HXII2Aux.gamma_one, hs]

open Classical in
theorem sheet_one (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (w : Q.G) :
    pf Q.chi (f.image fun a ↦ (a,1)) w =
      (f.image (fun a ↦ (⟨a,CoxeterSystem.geometricRepresentation Q.cs
        (w * Q.chi.prod false) (xv Q.chi a)⟩ : CPFVtx Q.B))).map (addColour Q.B) := by
  simp only [pf, map_eq_image, image_image]
  apply image_congr
  intro a _
  exact congrArg (fun x ↦ (⟨a,1,x⟩ : FussVtx Q.B)) (HXII2Aux.lam_pt Q.cs Q.chi w a)

theorem cpf_lift (Q : CoxFactor) :
    (cpf Q.cs Q.chi).image (Finset.map (addColour Q.B)) = cpfL Q.cs Q.chi 1 := by
  classical
  ext S
  unfold cpfL cpf
  rw [labels_one]
  simp only [mem_image,mem_product,mem_univ,and_true,Prod.exists]
  constructor
  · rintro ⟨_,⟨f,w,hf,rfl⟩,rfl⟩
    refine ⟨_, w * (Q.chi.prod false)⁻¹, ⟨f,hf,rfl⟩, ?_⟩
    rw [sheet_one, inv_mul_cancel_right]
  · rintro ⟨_,w,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨_,⟨f,w * Q.chi.prod false,hf,rfl⟩,(sheet_one Q f w).symm⟩

end B7Parking

end

end

section

attribute [-instance] Nat.fact_prime_two

end

section

attribute [-instance] MvPolynomial.instModuleSelf MvPolynomial.instModule

end
