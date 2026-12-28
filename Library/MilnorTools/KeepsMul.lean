/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.SmulAddVc
import Library.MilnorTools.GrpCancelInv
import Library.MilnorTools.SignFan
import Library.MilnorTools.ForkAltProdZero
import Library.ParkingComplex.Step74.Main
import Library.ParkingComplex.Step74.Act
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step1.Glue
import Library.ParkingComplex.Step10.Stellar
import Library.ParkingComplex.Step11.Main
import Library.ParkingComplex.Step11.Iso
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step44.OptApi
import Library.ParkingComplex.Step78.Main
import Library.ParkingComplex.Step1.Basic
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
import Library.ParkingComplex.Step1.Sphere
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step5.CC
import Library.ParkingComplex.Step10.PureConn
import Library.ParkingComplex.Step10.Main
import Library.MilnorBase.RootSystem.FormABridge
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.PureMinusOne
import Library.ParkingComplex.Step18.Basic
import Library.ParkingComplex.Step18.Main
import Library.ParkingComplex.Step18.OptApi
import Library.ParkingComplex.Step16.Main
import Library.ParkingComplex.Step16.Opt
import Library.ParkingComplex.Step50.Faith
import Library.ParkingComplex.Step50.Schur
import Library.ParkingComplex.Step50.LemmaD
import Library.ParkingComplex.Step16.MainOpt
import Library.ParkingComplex.Step18.MainOpt
import Library.ParkingComplex.Step43.Main
import Library.ParkingComplex.Step53.Shared
import Library.ParkingComplex.Step61.RankApi
import Library.MilnorBase.RootSystem.Main
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step53.PresApi
import Library.ParkingComplex.Step43.Shared
import Library.ParkingComplex.Step43.Atom
import Library.ParkingComplex.Step43.LinkOrbit
import Library.ParkingComplex.Step18.JoinApi
import Library.ParkingComplex.Step43.Transport
import Library.ParkingComplex.Step44.MainOpt
import Library.ParkingComplex.Step49.Main
import Library.ParkingComplex.Step49.MainOpt
import Library.ParkingComplex.Step58.Main
import Library.ParkingComplex.Step53.EmbApi
import Library.ParkingComplex.Step60.Main
import Library.ParkingComplex.Step47.Main
import Library.ParkingComplex.Step24.Glue
import Library.ParkingComplex.Step72.Main
import Library.ParkingComplex.Step2.Main
import Library.ParkingComplex.Step20.Main
import Library.ParkingComplex.Step32.Main
import Library.ParkingComplex.Step78.PointedGlue
import Mathlib
import Library.MilnorTools.RootDescend
import Library.MilnorTools.RotPItD
import Library.MilnorTools.ShellingOnFlats
import Library.MilnorTools.LColFalse
import Library.MilnorTools.TakeSuccReverseProd
import Library.MilnorTools.FinrankAddLeOfInfEqBot
import Library.MilnorTools.IntervalRepresentative
import Library.MilnorTools.OneSubSurjective
import Library.MilnorTools.AlternatingWordTwoMulSucc
import Library.MilnorTools.GeometricRepresentationInvApplyApply
import Library.MilnorBase.RootSystem.FormB
import Library.ParkingComplex.Step49.Basic
import Library.MilnorTools.FormNonnegOfNonneg
import Library.MilnorTools.NotIsNonnegNegSimpleRoot
import Library.ParkingComplex.Step13.Para
import Library.MilnorTools.RotPEqRotMSwap
import Library.ParkingComplex.Step2.CsContract
import Library.MilnorTools.SubMemMov
import Library.MilnorTools.TriangularOfRegions
import Library.MilnorTools.RootFixedOfCommute
import Library.MilnorTools.CardWXNeZero
import Library.MilnorTools.EGamGam
import Library.MilnorTools.LayerPositivity
import Library.MilnorTools.EqOfAbsOrdOfEqLength
import Library.MilnorTools.RestrictedFlatSetEq
import Library.MilnorTools.RootPositiveOrNegative
import Library.ParkingComplex.Step48.Ncc
import Library.ParkingComplex.Step48.RlApi
import Library.ParkingComplex.Step48.RootApi
import Library.MilnorTools.FacesInOppositeFrame
import Library.MilnorTools.ReflApply
import Library.MilnorTools.MapMemFacesPush
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.PaperListExists
import Library.MilnorTools.GammaPEqGammaMSwap
import Library.MilnorTools.ProvedLemmaPairs
import Library.MilnorTools.ProvedCorollaries
import Library.MilnorTools.RootCoordinateDetSq
import Library.ParkingComplex.Tool84.Main
import Library.ParkingComplex.Step47.Shared
import Library.MilnorTools.FormComplex
import Library.MilnorTools.Tplus
import Library.MilnorTools.LexAsymmNat
import Library.MilnorTools.SimpleSelf
import Library.MilnorTools.FaceXSubInv
import Library.MilnorTools.FormSimpleEmbPos
import Library.MilnorTools.PfSubIff
import Library.MilnorTools.RootImage
import Library.MilnorTools.ProvedLemmaCounts
import Library.MilnorTools.MemKIff
import Library.MilnorTools.ClSubLabels
import Library.MilnorTools.ConjZp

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
