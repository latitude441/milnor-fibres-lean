/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.CommuteOfOrth
public import Mathlib
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.Bridge
public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.BasisUnique
public import Library.ParkingComplex.Step1.Basic
public import Library.ParkingComplex.Step47.OptApi
public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.MemFacFalse
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.ZpwImageZero
public import Library.MilnorTools.ForkAltProdZero
public import Library.MilnorTools.ShellingOrder
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step11.Main
public import Library.MilnorTools.LabelExists
public import Library.MilnorTools.NumberEqAbs
public import Library.MilnorTools.SameFaceCoefficients
public import Library.MilnorTools.OsignInsertDelete
public import Library.ParkingComplex.Step74.Disch
public import Library.ParkingComplex.Step74.Main
public import Library.MilnorTools.SignFan
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.FiniteOfFan
public import Library.ParkingComplex.Tool5.Main
public import Library.ParkingComplex.Step27.Glue
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Tool38.Main
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step6.Main
public import Library.ParkingComplex.Step10.Main
public import Library.ParkingComplex.Step11.Iso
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
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step1.Main
public import Library.MilnorTools.WeightImageEqIffCosetEq
public import Library.ParkingComplex.Step28.SwapXOpt
public import Library.ParkingComplex.Step49.OptColind
public import Library.ParkingComplex.Step41.Bridge
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.CardLeOfShelling
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.EGamGam
public import Library.ParkingComplex.Step74.Act
public import Library.ParkingComplex.Step1.Glue
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step78.Main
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
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step10.PureConn
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.IsolNotRel
public import Library.MilnorTools.OrderOfFree
public import Library.MilnorTools.ImageCones
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic
public import Library.MilnorTools.LateNonpos
public import Library.MilnorTools.SVEqSpan
public import Library.MilnorTools.EqOfClusterPairings
public import Library.MilnorTools.NotTCol
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.TauImageLabels
public import Library.ParkingComplex.Tool198.Main
public import Library.ParkingComplex.Tool90.Main
public import Library.ParkingComplex.Step28.Glue
public import Library.MilnorTools.FanPerron
public import Library.MilnorTools.PathConnOfNull
public import Library.MilnorTools.RowTToNMul
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step53.PresApi
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step61.RankApi
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Transport
public import Library.MilnorTools.CompatProps
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.Finset.Sym
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Library.MilnorBase.CoxeterGroups.ParabolicCosets
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership
public import Library.ParkingComplex.Step2.CoxGeom
public import Mathlib.GroupTheory.Sylow
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step48.RlApi
public import Library.MilnorTools.SimpleSelf
public import Library.MilnorTools.NegSimpleApply
public import Library.MilnorTools.AlternatingWordTwoMulSucc
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorTools.TakeSuccReverseProd
public import Library.MilnorTools.FinrankAddLeOfInfEqBot
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.OneSubSurjective
public import Library.MilnorTools.GeometricRepresentationInvApplyApply
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.ParkingComplex.Step13.Para
public import Library.MilnorTools.RotPEqRotMSwap
public import Library.ParkingComplex.Step2.CsContract
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RootPositiveOrNegative
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.RootApi
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.ReflApply
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.PaperListExists
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.RootCoordinateDetSq
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.MilnorTools.IsgnImageInvolution
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.MilnorTools.DualExtCobOnFace
public import Library.MilnorTools.ExtendPartnerOfFolds
public import Library.MilnorTools.ActVertexInjective
public import Library.MilnorTools.IncidenceInOrder
public import Library.MilnorTools.LexAsymmNat
public import Library.MilnorTools.FaceXSubInv
public import Library.MilnorTools.RootImage
public import Library.MilnorTools.MemKIff
public import Library.MilnorTools.ClSubLabels
public import Library.ParkingComplex.Step9.CarterRoot
public import Library.MilnorTools.FormComplex
public import Library.MilnorTools.Tplus
public import Library.MilnorTools.PfSubIff
public import Library.MilnorTools.ProvedLemmaCounts
public import Library.ParkingComplex.Step4.Main
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step60.Gamma
public import Library.MilnorTools.RootExpansion
public import Library.ParkingComplex.Step62.Shared
public import Library.MilnorTools.FactorOfSplitQuotient
public import Library.MilnorTools.ValLeftSub
public import Library.ParkingComplex.Step25.TVGraph
public import Library.MilnorTools.FinrankRangeSubEqFinrankMovSp
public import Library.MilnorTools.ShellOfKey
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Library.MilnorTools.LevNegWhite
public import Library.MilnorTools.BrOfLe
public import Library.MilnorTools.OfExtensionAndWalls
public import Library.ParkingComplex.Step26.MainOpt
public import Library.ParkingComplex.Step4.RelChain
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Data.ZMod.Basic
public import Library.MilnorTools.RankFromShelling
public import Library.MilnorTools.LayerCounts
public import Batteries.Tactic.OpenPrivate
public import Library.MilnorTools.BTopEqBot
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.MilnorTools.ClusterSpanOfWallZero
public import Library.MilnorTools.FacePointsNotOpposite
public import Library.MilnorTools.TradeReflEqFpp
public import Library.MilnorTools.IsMobiusC
public import Library.ParkingComplex.Step26.Basic
public import Library.ParkingComplex.Step26.Glue
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Library.MilnorTools.FlatIffMemMeets
public import Library.ParkingComplex.Step60.Rot
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Library.ParkingComplex.Step9.Bic
public import Library.ParkingComplex.Step81.MainOpt
public import Library.ParkingComplex.Step49.ProdApi
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Library.ParkingComplex.Step4.TopUct
public import Library.ParkingComplex.Step44.JvS
public import Library.ParkingComplex.Step44.JvSR
public import Library.MilnorTools.PositiveVectors
public import Library.MilnorTools.ReflMemGroup
public import Library.MilnorTools.FixIffOnFace
public import Library.MilnorTools.PCEqInterHOfIsComp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The parking blocks of a root system: definitions

HAND PROOF. The file has mostly definitions, for a finite reduced root system in `ℝ^n` with simple roots and a two-colouring of the nodes: the group `W`, the Coxeter element `γ`, the labels, their places in the word, the faces, the clusters, the restriction face, the parking faces, the blocks `blk`, and the geometric realization of a finite complex.
`span_top`: the `n` simple roots are independent in a space of dimension `n`, so they span it.
`rs` reads the data in the second notation for root systems, which needs that the roots span the space and that each root is a nonnegative or a nonpositive combination of the simple roots.
`W_eq`: the two groups are equal, because they have the same generators. `pos_iff`: the two notions of a positive root agree, because the coefficients in the basis of the simple roots are unique. So the labels correspond (`le`).
The sets of the labels and of the blocks over one cluster are finite, because the roots and the group are finite.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

open scoped RealInnerProductSpace

noncomputable section

namespace P7R3

open Classical

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Iso (n : ℕ) := Vec n ≃ₗᵢ[ℝ] Vec n

/-- `t_a`: the orthogonal reflection that sends `a` to `-a`. -/
def tt {n : ℕ} (a : Vec n) : Iso n := Submodule.reflection (ℝ ∙ a)ᗮ

/-- A finite irreducible Coxeter group on `V = ℝⁿ`: a reduced root system with roots of any lengths,
its simple roots and a bipartition `I = J ⊔ Jᶜ` of the Coxeter graph. -/
structure Dat (n : ℕ) where
  Φ : Set (Vec n)
  fin : Φ.Finite
  nz : (0 : Vec n) ∉ Φ
  refl : ∀ a ∈ Φ, ∀ b ∈ Φ, tt a b ∈ Φ
  red : ∀ a ∈ Φ, ∀ c : ℝ, c • a ∈ Φ → c = 1 ∨ c = -1
  α : Fin n → Vec n
  li : LinearIndependent ℝ α
  αmem : ∀ i, α i ∈ Φ
  sgn : ∀ b ∈ Φ, (∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • α i) ∨
    (∃ c : Fin n → ℝ, (∀ i, c i ≤ 0) ∧ b = ∑ i, c i • α i)
  J : Set (Fin n)
  bip : ∀ i j, i ≠ j → (i ∈ J ↔ j ∈ J) → ⟪α i, α j⟫ = 0
  npos : 0 < n
  irr : ∀ K : Set (Fin n), K.Nonempty → Kᶜ.Nonempty → ∃ i ∈ K, ∃ j ∈ Kᶜ, ⟪α i, α j⟫ ≠ 0

namespace Dat

variable {n : ℕ} (D : Dat n)

/-- the group `W` -/
def W : Subgroup (Iso n) := Subgroup.closure {g | ∃ a ∈ D.Φ, g = tt a}

/-- product of the simple reflections of a class (they commute) -/
def cls (K : Set (Fin n)) : Iso n :=
  (((List.finRange n).filter (fun i => decide (i ∈ K))).map (fun i => tt (D.α i))).prod

/-- the bipartite Coxeter element `γ = c_{J'} c_J` -/
def γ : Iso n := D.cls D.Jᶜ * D.cls D.J

/-- the Coxeter number -/
def h : ℕ := orderOf D.γ

def IsPos (b : Vec n) : Prop := b ∈ D.Φ ∧ ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • D.α i

/-- The labels of the word: `inl i` is `-α_i`; `inr (b, k)` is the copy of the positive root `b` of colour `k+1`. -/
abbrev Lab (m : ℕ) := Fin n ⊕ ({b : Vec n // D.IsPos b} × Fin m)

def root {m : ℕ} : D.Lab m → Vec n
  | .inl i => - D.α i
  | .inr p => p.1.1

/-- the alternating product `c_J c_{J'} c_J ⋯` with `r` factors -/
def alt : ℕ → Iso n
  | 0 => 1
  | r + 1 => alt r * (if Even r then D.cls D.J else D.cls D.Jᶜ)

/-- `b` is in slice `s`: `b = c_J c_{J'} ⋯ α_i` with `s-1` factors, `i ∈ J` for odd `s`, `i ∈ J'` for even `s` -/
def InSlice (s : ℕ) (b : Vec n) : Prop := 1 ≤ s ∧ ∃ i, (i ∈ D.J ↔ Odd s) ∧ b = D.alt (s - 1) (D.α i)

def slice (b : Vec n) : ℕ := sInf {s | D.InSlice s b}

/-- positions in the word `Q_m` -/
def pos {m : ℕ} : D.Lab m → ℕ
  | .inl i => if i ∈ D.J then m * D.h + 1 else 0
  | .inr p => D.slice p.1.1 + p.2.1 * D.h

/-- the point `x(a) = B* a = (1 - γ⁻¹)⁻¹ a` -/
def pt (a : Vec n) : Vec n := Ring.inverse (1 - (D.γ⁻¹).toLinearEquiv.toLinearMap) a

/-- the Wall form `E(x,y) = ((1-γ)⁻¹ x, y)` -/
def E (x y : Vec n) : ℝ := ⟪Ring.inverse (1 - D.γ.toLinearEquiv.toLinearMap) x, y⟫

def IsFace {m : ℕ} (f : Finset (D.Lab m)) : Prop :=
  ∀ a ∈ f, ∀ b ∈ f, a ≠ b → D.pos a ≤ D.pos b → D.E (D.root a) (D.root b) = 0

/-- `p = false`: the full family; `p = true`: positive labels only -/
def Fam {m : ℕ} (p : Bool) (f : Finset (D.Lab m)) : Prop :=
  D.IsFace f ∧ (p = true → ∀ a ∈ f, a.isRight = true)

/-- (positive) clusters: facets of the generalized cluster complex, for `p = true` with positive labels -/
def Clus {m : ℕ} (p : Bool) (C : Finset (D.Lab m)) : Prop :=
  D.Fam p C ∧ ∀ f, D.IsFace f → C ⊆ f → f = C

/-- the restriction face `D_Σ(C)`: the labels with an earlier completion inside the family -/
def Dr {m : ℕ} (p : Bool) (C : Finset (D.Lab m)) : Finset (D.Lab m) :=
  C.filter (fun a => ∃ a', a' ∉ C.erase a ∧ D.pos a' < D.pos a ∧ D.Clus p (insert a' (C.erase a)))

/-- `X_f` -/
def Xf {m : ℕ} (f : Finset (D.Lab m)) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ ((fun a => D.pt (D.root a)) '' (f : Set (D.Lab m)))

/-- the pointwise stabiliser `W_X` -/
def stab (X : Submodule ℝ (Vec n)) : Subgroup (Iso n) where
  carrier := {g | g ∈ D.W ∧ ∀ v ∈ X, g v = v}
  one_mem' := ⟨D.W.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun ha hb => ⟨D.W.mul_mem ha.1 hb.1, fun v hv => by
    show _ = _
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hb.2 v hv, ha.2 v hv]⟩
  inv_mem' := fun {g} hg => ⟨D.W.inv_mem hg.1, fun v hv => by
    show g.symm v = v
    rw [LinearIsometryEquiv.symm_apply_eq]; exact (hg.2 v hv).symm⟩

/-- vertices of the parking complex are pairs (label, vector) -/
abbrev Vt (m : ℕ) := D.Lab m × Vec n

/-- the face `[f,z] = {(a, z x(a)) : a ∈ f}` -/
def pf {m : ℕ} (f : Finset (D.Lab m)) (z : Iso n) : Finset (D.Vt m) :=
  f.image (fun a => (a, z (D.pt (D.root a))))

/-- the action of an isometry on vertices -/
def av {m : ℕ} (g : Iso n) (v : D.Vt m) : D.Vt m := (v.1, g v.2)

/-- the block `𝓑(C, zG)`, `G = W_{X_D}` -/
def blk {m : ℕ} (p : Bool) (C : Finset (D.Lab m)) (z : Iso n) : Set (Finset (D.Vt m)) :=
  {σ | ∃ f v, D.Dr p C ⊆ f ∧ f ⊆ C ∧ v ∈ D.stab (D.Xf (D.Dr p C)) ∧ σ = D.pf f (z * v)}

end Dat

end P7R3

end

end

section

open scoped InnerProductSpace

open Module

namespace P7ODDRD

noncomputable section

open Classical

namespace RS

variable {n : ℕ} (R : RS n)

/-- the labels of `𝒬_m`: `inl i` is `-α_i`, `inr (b,k)` is the copy `b_{k+1}` of the positive root `b` -/
abbrev Label (m : ℕ) := Fin n ⊕ ({b : V n // R.IsPos b} × Fin m)

variable {m : ℕ}

end RS

end

end P7ODDRD

end

section


set_option linter.deprecated false

open scoped RealInnerProductSpace

open Module

noncomputable section

namespace P7R3

open Classical

open P7ODDRD (RS)

namespace Dat

variable {n : ℕ} (D : Dat n) {m : ℕ}

theorem span_top : Submodule.span ℝ (Set.range D.α) = ⊤ := by
  haveI : Nonempty (Fin n) := ⟨⟨0, D.npos⟩⟩
  exact D.li.span_eq_top_of_card_eq_finrank (by simp)

def rs : RS n where
  Φ := D.Φ
  fin := D.fin
  ne0 := D.nz
  span := by
    rw [eq_top_iff, ← D.span_top]; exact Submodule.span_mono (Set.range_subset_iff.2 D.αmem)
  stable := D.refl
  reduced := D.red
  α := D.α
  αmem := D.αmem
  αind := D.li
  αpos := by
    intro b hb
    rcases D.sgn b hb with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · exact ⟨c, Or.inl h2, h1⟩
    · refine ⟨-c, Or.inr ?_, fun i => by simpa using h1 i⟩
      rw [h2]; simp
  npos := D.npos
  irr := by
    intro K hK
    by_contra h; push_neg at h
    have h1 : ((K : Set (Fin n))).Nonempty := Finset.coe_nonempty.2 h.1
    have h2 : ((K : Set (Fin n))ᶜ).Nonempty := by
      rw [Set.nonempty_compl]; intro e; exact h.2 (Finset.coe_eq_univ.1 e)
    obtain ⟨i, hi, j, hj, hij⟩ := D.irr _ h1 h2
    exact hij (hK i hi j hj)
  J := D.J.toFinset
  Jorth := fun i hi j hj hij => D.bip i j hij (by rw [Set.mem_toFinset] at hi hj; simp [hi, hj])
  J'orth := fun i hi j hj hij => D.bip i j hij (by rw [Set.mem_toFinset] at hi hj; simp [hi, hj])

theorem W_eq : D.rs.W = D.W := by
  unfold RS.W W; congr 1; ext g; constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

theorem pos_iff (b : Vec n) : D.IsPos b ↔ D.rs.IsPos b := by
  refine and_congr_right fun hb => ?_
  haveI : Nonempty (Fin n) := ⟨⟨0, D.npos⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank D.li (by simp)
  have hB : ∀ i, B i = D.α i := fun i => by simp [B]
  have hc : ∀ (c : Fin n → ℝ) i, D.rs.coeff i (∑ j, c j • D.α j) = c i := fun c i => by
    change B.repr (∑ j, c j • D.α j) i = c i
    simp only [← hB]; rw [B.repr_sum_self]
  constructor
  · rintro ⟨c, h1, rfl⟩ i; rw [hc]; exact h1 i
  · intro h
    refine ⟨fun i => D.rs.coeff i b, h, ?_⟩
    have := B.sum_repr b
    simp only [hB] at this; exact this.symm

/-- labels -/
def le (m : ℕ) : D.Lab m ≃ D.rs.Label m :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.subtypeEquivRight D.pos_iff) (Equiv.refl _))

end Dat

end P7R3

end

end

section


set_option linter.deprecated false

open scoped InnerProductSpace

open Module RSV2

namespace P7ODDRD

namespace RS

variable {n : ℕ} (R : RS n)

noncomputable instance : Fintype R.W := Fintype.ofFinite _

noncomputable instance : DecidableEq R.W := Classical.decEq _

end RS

end P7ODDRD

end

section


set_option linter.deprecated false

open scoped InnerProductSpace

open Module

namespace P7ODDRD

namespace RS

variable {n : ℕ} (R : RS n) {m : ℕ}

instance : Finite {b : V n // R.IsPos b} := (Set.Finite.subset (t := {b | R.IsPos b}) R.fin (fun b (h : R.IsPos b) => h.1)).to_subtype

instance : Finite (R.Label m) := inferInstance

end RS

end P7ODDRD

end

section

noncomputable section

namespace P7R3

open Classical

namespace Dat

variable {n : ℕ} (D : Dat n)

/-- a fixed order of the labels that refines the positions -/
def Key {m : ℕ} (key : D.Lab m → ℕ) : Prop :=
  Function.Injective key ∧ ∀ a b, D.pos a < D.pos b → key a < key b

/-- the blocks over one cluster -/
def BlkC {m : ℕ} (p : Bool) (C : Finset (D.Lab m)) : Set (Set (Finset (D.Vt m))) := {B | ∃ z ∈ D.W, B = D.blk p C z}

end Dat

end P7R3

end

end

section


set_option linter.deprecated false

open scoped RealInnerProductSpace

open Module

noncomputable section

namespace P7R3

open Classical

open P7ODDRD (RS lin)

open private HXP1BLC2Aux.finrankPF from Library.MilnorTools.TriangularOfRegions

attribute [local instance] FUSS.FussVtx.linearOrder

namespace Dat

variable {n : ℕ} (D : Dat n) {m : ℕ}

instance neV : Nonempty (D.Vt m) := ⟨(.inl ⟨0, D.npos⟩, 0)⟩

end Dat

end P7R3

end

end

section


set_option linter.deprecated false

open scoped RealInnerProductSpace

open Module

noncomputable section

namespace P7R3

open Classical

namespace Dat

variable {n : ℕ} (D : Dat n) {m : ℕ}

instance : Finite (D.Lab m) := Finite.of_equiv _ (D.le m).symm

end Dat

end P7R3

end

end

section

noncomputable section

namespace P7R3

open Classical

/-- geometric realization of a finite complex, as a subspace of `ν → ℝ` -/
def Real' {ν : Type} (K : Set (Finset ν)) : Type :=
  {p : ν → ℝ // (∀ v, 0 ≤ p v) ∧ ∃ σ ∈ K, (∀ v, p v ≠ 0 → v ∈ σ) ∧ ∑ v ∈ σ, p v = 1}

instance {ν : Type} (K : Set (Finset ν)) : TopologicalSpace (Real' K) := instTopologicalSpaceSubtype

abbrev Sph (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

end P7R3

end

end

section


set_option linter.deprecated false

open scoped RealInnerProductSpace

open Module

noncomputable section

namespace P7R3

open Classical

open P7ODDRD (RS lin)

namespace Dat

variable {n : ℕ} (D : Dat n) {m : ℕ}

instance : MulAction D.rs.W (D.Vt m) where
  smul w v := D.av (w : Iso n) v
  one_smul v := rfl
  mul_smul a b v := rfl

end Dat

end P7R3

end

end

section


set_option linter.deprecated false

open scoped RealInnerProductSpace

open Module

noncomputable section

namespace P7R3

open Classical

open P7ODDRD (RS lin)

open private HXP1BLC2Aux.finrankPF from Library.MilnorTools.TriangularOfRegions

namespace Dat

variable {n : ℕ} (D : Dat n) {m : ℕ}

section filt

variable (hm : 1 ≤ m) {p : Bool} {key : D.Lab m → ℕ} (hk : D.Key key) {C : Finset (D.Lab m)} (hC : D.Clus p C)

instance BlkC_fin (p : Bool) (C : Finset (D.Lab m)) : Finite (D.BlkC p C) := by
  have h : (D.BlkC p C).Finite := by
    refine (Set.finite_range fun w : D.rs.W => D.blk p C (w : Iso n)).subset ?_
    rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, D.W_eq ▸ hz⟩, rfl⟩
  exact h.to_subtype

include hm hk hC

end filt

end Dat

end P7R3

end

end
