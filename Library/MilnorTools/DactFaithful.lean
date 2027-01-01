/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.KeepsMul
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
public import Library.MilnorTools.SrNeNeg

@[expose] public section

/-!
# The words in the two reflections keep the faces

HAND PROOF. `dact` sends the rotation `r i` of the dihedral group to the `i`-th power of the rotation `R` of the vertices, and the reflection `sr i` to `S`
after that power. `dact_face`: `R` maps faces to faces, so each power of `R` does, by induction on the exponent; `S` maps faces to faces also. The two cases of
a dihedral element give the claim.

FIDELITY. Support file. It states no printed result of the paper.
-/

namespace FUSSFOLDDIH

open F1 F16 F18 P1OF FUSS ROTCM

open VIII10A (Lbl)

open FUSSFOLDROT (img_comp)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)

/-- the word of a dihedral element in the rotation and the reflection: `r i ↦ R^i`, `sr i ↦ S R^i` (first `R^i`) -/
noncomputable def dact {n : ℕ} : DihedralGroup n → FussVtx B → FussVtx B
  | .r i => (R3EVEN.fuR χ m)^[i.val]
  | .sr i => fun v => R3EVEN.fuS χ m ((R3EVEN.fuR χ m)^[i.val] v)

end Defs

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "β" => F16.CoxeterMatrix.geometricForm

local notation "dl" => Finsupp.mapDomain (M := ℝ)

section One

variable {K : CoxFactor} {χ : Bicolouring K.cs} {m : ℕ}

variable (hχ : K.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

local notation "XX" => cpfL K.cs χ m

local notation "LL" => (m * χ.order + 2)

include hχ hm in
theorem dact_face (d : DihedralGroup LL) {s : Finset (FussVtx K.B)} (hs : s ∈ XX) : s.image (dact χ m d) ∈ XX := by
  classical
  have h3 : ∀ k : ℕ, ∀ t ∈ XX, t.image ((R3EVEN.fuR χ m)^[k]) ∈ XX := fun k => by
    induction k with
    | zero => intro t ht; rw [Function.iterate_zero, Finset.image_id]; exact ht
    | succ k ih => intro t ht; rw [Function.iterate_succ, ← Finset.image_image]; exact ih _ (FCHSIXW.R_face K hχ hm ht)
  cases d with
  | r i => exact h3 _ s hs
  | sr i =>
    have h4 : s.image (dact χ m (DihedralGroup.sr i : DihedralGroup LL)) = (s.image ((R3EVEN.fuR χ m)^[i.val])).image (R3EVEN.fuS χ m) := img_comp fun _ _ => rfl
    rw [h4]
    exact HXFUSSREFLCOSAux.face_F χ K.irr hm false (h3 _ s hs)

end One

end FUSSFOLDDIH
