/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SmulAddVc
public import Library.MilnorTools.GrpCancelInv
public import Library.MilnorTools.SignFan
public import Library.MilnorTools.ForkAltProdZero
public import Library.ParkingComplex.Step74.Main
public import Library.ParkingComplex.Step74.Act
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step1.Glue
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step11.Iso
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step78.Main
public import Library.ParkingComplex.Step1.Basic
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
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.PureMinusOne
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step53.PresApi
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step32.Main
public import Library.ParkingComplex.Step78.PointedGlue
public import Mathlib
public import Library.MilnorTools.RootDescend
public import Library.MilnorTools.RotPItD
public import Library.MilnorTools.ShellingOnFlats
public import Library.MilnorTools.LColFalse
public import Library.MilnorTools.TakeSuccReverseProd
public import Library.MilnorTools.FinrankAddLeOfInfEqBot
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.OneSubSurjective
public import Library.MilnorTools.AlternatingWordTwoMulSucc
public import Library.MilnorTools.GeometricRepresentationInvApplyApply
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.ParkingComplex.Step13.Para
public import Library.MilnorTools.RotPEqRotMSwap
public import Library.ParkingComplex.Step2.CsContract
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RootPositiveOrNegative
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.ReflApply
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.PaperListExists
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.RootCoordinateDetSq
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.MilnorTools.FormComplex
public import Library.MilnorTools.Tplus
public import Library.MilnorTools.LexAsymmNat
public import Library.MilnorTools.SimpleSelf
public import Library.MilnorTools.FaceXSubInv
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.PfSubIff
public import Library.MilnorTools.RootImage
public import Library.MilnorTools.ProvedLemmaCounts
public import Library.MilnorTools.MemKIff
public import Library.MilnorTools.ClSubLabels
public import Library.MilnorTools.ConjZp

@[expose] public section

/-!
# The image of a composition

HAND PROOF. `img_comp`: if `f v = g (h v)` for each `v` of the finite set `s`, then `f(s) = g(h(s))`. The image of the image of `s` is the image under the composition, and two maps that agree on `s` have the same image. The file has no other theorem.

FIDELITY. A support file. It states no printed result.
-/

namespace FUSSFOLDROT

open F1 F16 F18 P1OF FUSS ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "β" => F16.CoxeterMatrix.geometricForm

local notation "dl" => Finsupp.mapDomain (M := ℝ)

section Grp

variable {K : CoxFactor} {χ : Bicolouring K.cs} {m : ℕ}

theorem img_comp {U : Type} [DecidableEq U] {f g h : U → U} {s : Finset U} (e : ∀ v ∈ s, f v = g (h v)) : s.image f = (s.image h).image g := by
  rw [Finset.image_image]; exact Finset.image_congr fun v hv => e v hv

variable (hχ : K.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

local notation "XX" => cpfL K.cs χ m

local notation "LL" => (m * χ.order + 2)

variable {H : Set (ℕ × K.G × Equiv.Perm K.B)} (hH : ∀ q ∈ H, TWLEV.Keeps χ q.2.2)

end Grp

end FUSSFOLDROT
