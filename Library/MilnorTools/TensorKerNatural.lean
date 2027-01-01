/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Library.ParkingComplex.Step1.Bridge
public import Library.ParkingComplex.Step1.Chain
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step60.Sconn
public import Library.ParkingComplex.Step8.BR
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Mathlib
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step10.PureConn
public import Library.MilnorTools.CmOfVertexLinks
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Multiset.Filter
public import Library.MilnorTools.CapIncSize
public import Library.ParkingComplex.Step10.Main
public import Library.MilnorTools.DiameterData
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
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
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step10.Links
public import Library.MilnorTools.PolyCompat
public import Library.MilnorTools.TransCond
public import Library.MilnorTools.RestrictMem
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step16.CpfApi
public import Library.MilnorTools.LinearOrder
public import Library.MilnorTools.RelOfAct
public import Library.MilnorTools.TEEqNegSimpleRoot
public import Library.MilnorTools.ReachZero
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorTools.TradeReflEqFpp
public import Library.MilnorTools.PureMinusOne
public import Library.ParkingComplex.Step11.Iso
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step16.RkVertex
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step53.PresApi
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step61.RankApi
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step47.Main
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.NegSimpleApply
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.PaperListExists
public import Library.MilnorTools.PfSubIff
public import Library.MilnorTools.RootImage
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.ProvedLemmaCounts
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LinearApplyEqSum
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.SingletonComplement
public import Library.MilnorTools.EndpointOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Library.MilnorTools.FinrankRangeEqZeroOf
public import Library.MilnorTools.ThetaSurjective

@[expose] public section

/-!
# The level-one complex in two notations

HAND PROOF. A vertex `(a, x)` is sent to `(a, 1, x)`. This map is one to one (`addColour`). At level one the map to the next sheet is the translation by the product of the reflections of one colour (`sheet_one`, `labels_one`).
So the facet of the cluster `f` at `w` goes to a facet of the level-one complex: the pair `(f, w)` goes to `(f, w c_-⁻¹)`, with `c_-` the product of one colour class. The inverse formula gives each facet of the level-one complex in this way. As the facets correspond, the image of the first complex is the second one (`cpf_lift`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false

set_option relaxedAutoImplicit false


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
