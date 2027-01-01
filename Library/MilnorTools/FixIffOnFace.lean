/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.PositiveVectors
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorTools.PaperListExists
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.RotPEqRotMSwap
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.RootCoordinateDetSq
public import Library.MilnorTools.GeometricRepresentationInvApplyApply
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.CsContract
public import Library.MilnorTools.ReflApply
public import Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Library.MilnorTools.AlternatingWordTwoMulSucc
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.MilnorTools.FinrankAddLeOfInfEqBot
public import Library.MilnorTools.TakeSuccReverseProd
public import Library.MilnorTools.FinrankRangeSubEqFinrankMovSp
public import Library.MilnorTools.OneSubSurjective
public import Library.MilnorTools.Tplus
public import Library.MilnorTools.IsgnImageInvolution
public import Library.ParkingComplex.Step26.Basic
public import Library.ParkingComplex.Step26.Glue
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.ParkingComplex.Step25.Main
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.RootPositiveOrNegative
public import Library.ParkingComplex.Step49.OptStab
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.Fix
public import Library.ParkingComplex.Step1.Basic
public import Library.MilnorTools.LexAsymmNat
public import Library.MilnorTools.SimpleSelf
public import Library.MilnorTools.FaceXSubInv
public import Library.MilnorTools.RootImage
public import Library.MilnorTools.MemKIff
public import Library.MilnorTools.ClSubLabels
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorTools.MemCpfPosIffWhole
public import Library.ParkingComplex.Step56.Rot
public import Library.MilnorTools.IsMobiusC
public import Library.MilnorTools.NotBranchOfPath
public import Library.MilnorTools.EqZeroOfNegEq
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step69.TV
public import Library.MilnorTools.SheetMemFacets
public import Library.ParkingComplex.Step79.MainOpt
public import Library.ParkingComplex.Step84.Main
public import Library.ParkingComplex.Step84.Opt
public import Library.MilnorTools.WindowMatrixEqShear
public import Library.MilnorTools.RfReflOfNotMem
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step8.BR
public import Library.MilnorTools.ActVertexInjective
public import Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.ClusterSpanOfWallZero
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.PfSubIff
public import Library.MilnorTools.ProvedLemmaCounts
public import Library.MilnorTools.FormComplex
public import Library.MilnorTools.RankFromShelling
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Library.MilnorTools.LevNegWhite
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step39.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step39.Main
public import Library.MilnorTools.TradeReflEqFpp

@[expose] public section

/-!
# The sum over the positive roots is a scalar map

HAND PROOF. `CX.coxsum` proves the statement `COXSUM`. For a reflection `t` with the positive root
`a`, `(2 (a, v) / (a, a)) a = v - t v`. The positive roots correspond one to one to the reflections,
so the sum over the positive roots whose reflections are in a set `C` is `∑_(t ∈ C) (v - t v)`
(`CX.move`). For an irreducible component `C` of the reflections that fix a flat `Y`, and `v`
orthogonal to the common fixed space of `C`, this sum is `h_C v`, with `h_C` the Coxeter number of
the component; this is `component_laplacian` of the library. If `W` is irreducible, take `Y = 0`:
the component has all reflections, its common fixed space is `0`, and the number is the order `h` of
the Coxeter element; this is the first part. For the second part, a vector in the span of the roots
of `C` is orthogonal to the common fixed space, because each root is orthogonal to the vectors that
its reflection fixes.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. `NEGROOT` is only a definition here: the file states it and does not prove it.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

namespace REM7

section

open Finset F1 F16 FUSS P1OF

/-- Section 1, the sentence after Theorem 1.2: the case `b = -a`. -/
def NEGROOT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (γ : W),
    CAP12CW.IsCoxElt cs γ → ∀ a ∈ roots cs,
      rootRefl cs a * rootRefl cs (-a) = 1 ∧ PRINTBR.absOrd cs 1 γ ∧
      CAP11CX.Eform cs γ a (-a) = -(F16.CoxeterMatrix.geometricForm M a a) / 2 ∧ CAP11CX.Eform cs γ a (-a) ≠ 0

end

section

open Finset F1 F16

/-- Introduction and Section 4: `∑ 2 a aᵀ / (a, a)` over the positive roots is `h` for `W` irreducible, and over the positive roots of an irreducible component
`C` of the pointwise stabiliser of a flat `Y` it is the Coxeter number `h_C` on the span of the roots of `C`. -/
def COXSUM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (F26.IsIrreducible M → ∀ (χ : Bicolouring cs) (v : B →₀ ℝ),
      ∑ᶠ a ∈ positiveRoots cs, (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a = (χ.order : ℝ) • v) ∧
    ∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C →
      ∀ v ∈ Submodule.span ℝ {a | a ∈ roots cs ∧ rootRefl cs a ∈ C},
        ∑ᶠ a ∈ {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ C},
          (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a = (P2L1F.coxNumC cs C : ℝ) • v

end

end REM7

namespace REM7

section

open Finset F1 F16

namespace CX

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

omit [Fintype B] [Finite W] in
theorem pos_root {a : B →₀ ℝ} (ha : a ∈ positiveRoots cs) : a ∈ roots cs := by
  obtain ⟨t, ⟨w, i, hw, -⟩, -⟩ := (F16.Glue.rootReflection_bijective cs).1 a ha
  exact ⟨w, i, hw⟩

theorem move (C : Set W) (hC : ∀ t ∈ C, cs.IsReflection t) (v : B →₀ ℝ) :
    ∑ᶠ a ∈ {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ C},
      (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a =
      ∑ t ∈ (Set.toFinite C).toFinset, (v - CoxeterSystem.geometricRepresentation cs t v) := by
  rw [← finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite C)]
  refine finsum_mem_eq_of_bijOn (rootRefl cs) ⟨fun a ha => ha.2, fun a ha b hb h => ?_, fun t ht => ?_⟩ fun a ha => ?_
  · have h1 := F73.RootApi.rootRefl_spec cs (pos_root cs ha.1)
    have h2 := F73.RootApi.rootRefl_spec cs (pos_root cs hb.1)
    rw [← h] at h2
    exact ((F16.Glue.rootReflection_bijective cs).2 _ (hC _ ha.2)).unique ⟨ha.1, h1⟩ ⟨hb.1, h2⟩
  · obtain ⟨a, ⟨ha, hr⟩, -⟩ := (F16.Glue.rootReflection_bijective cs).2 t (hC t ht)
    have e := F73.RootApi.rootRefl_eq_of_isRootReflection cs hr
    exact ⟨a, ⟨ha, e ▸ ht⟩, e.symm⟩
  · have hr := pos_root cs ha.1
    rw [F73.RootApi.rootRefl_apply cs hr, F73.RootApi.form_root_self cs hr, div_one, sub_sub_cancel]

theorem coxsum : COXSUM := by
  intro B W _ _ M _ _ cs
  letI : Fintype W := Fintype.ofFinite W
  have gen : ∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2L1F.IsComp cs Y C →
      ∀ v ∈ (F16.CoxeterMatrix.geometricForm M).orthogonal (P2L1F.interH cs C),
        ∑ᶠ a ∈ {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ C},
          (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a = (P2L1F.coxNumC cs C : ℝ) • v := by
    intro Y C hC v hv
    rw [move cs C (fun t ht => (HXP2L1FAux.comp_subset cs hC ht).1) v]
    exact HXP2L1FAux.component_laplacian cs hC v hv
  refine ⟨fun hir χ v => ?_, fun Y C _ hC v hv => gen Y C hC v ?_⟩
  · have h := gen ⊥ _ ((HXP2L1FAux.isComp_bot_iff cs hir _).2 rfl) v (by
      rw [HXP2L1FAux.interH_all_reflections cs χ]
      intro x hx
      rw [(Submodule.mem_bot ℝ).1 hx]
      exact LinearMap.map_zero₂ _ _)
    rw [HXP2L1FAux.coxNumC_all_reflections cs hir χ] at h
    have e : {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ P2L1F.reflsOf cs ⊥} = positiveRoots cs := by
      ext a
      refine ⟨fun h => h.1, fun ha => ⟨ha, ?_, bot_le⟩⟩
      obtain ⟨w, i, -, ht⟩ := F73.RootApi.rootRefl_spec cs (pos_root cs ha)
      exact ⟨w, i, ht⟩
    rw [e] at h
    rw [h, Rat.cast_natCast]
    rfl
  · refine Submodule.span_le.2 ?_ hv
    rintro a ⟨ha, hC'⟩ x hx
    have hx' := (iInf₂_le (rootRefl cs a) hC' : P2L1F.interH cs C ≤ PRINTBR.fixSp cs (rootRefl cs a)) hx
    have h1 := (F73.RootApi.rootRefl_fix_iff cs ha x).1 (HXPRINTBR.mem_fix.mp hx')
    first
      | exact h1
      | (rw [F16.Glue.geometricForm_comm]; exact h1)

end CX

end

end REM7
