/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.MilnorTools.PositiveVectors
import Library.MilnorTools.TriangularOfRegions
import Library.MilnorTools.RestrictedFlatSetEq
import Library.MilnorTools.NotIsNonnegNegSimpleRoot
import Library.MilnorTools.FacesInOppositeFrame
import Library.MilnorTools.IntervalRepresentative
import Library.MilnorTools.MapMemFacesPush
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.ParkingComplex.Step2.Basic
import Library.MilnorTools.PaperListExists
import Library.MilnorBase.RootSystem.FormB
import Library.ParkingComplex.Step49.Basic
import Library.MilnorTools.PureMinusOne
import Library.MilnorTools.FormNonnegOfNonneg
import Library.MilnorTools.EGamGam
import Library.MilnorTools.GammaPEqGammaMSwap
import Library.MilnorTools.ProvedLemmaPairs
import Library.MilnorTools.RotPEqRotMSwap
import Library.MilnorTools.ProvedCorollaries
import Library.MilnorTools.RootCoordinateDetSq
import Library.MilnorTools.GeometricRepresentationInvApplyApply
import Library.ParkingComplex.Step13.Para
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step2.CsContract
import Library.MilnorTools.ReflApply
import Library.MilnorTools.EqOfAbsOrdOfEqLength
import Library.MilnorTools.AlternatingWordTwoMulSucc
import Library.ParkingComplex.Step48.Ncc
import Library.ParkingComplex.Step48.RlApi
import Library.ParkingComplex.Step48.RootApi
import Library.ParkingComplex.Tool84.Main
import Library.ParkingComplex.Step47.Shared
import Library.MilnorTools.FinrankAddLeOfInfEqBot
import Library.MilnorTools.TakeSuccReverseProd
import Library.MilnorTools.FinrankRangeSubEqFinrankMovSp
import Library.MilnorTools.OneSubSurjective
import Library.MilnorTools.Tplus
import Library.MilnorTools.IsgnImageInvolution
import Library.ParkingComplex.Step26.Basic
import Library.ParkingComplex.Step26.Glue
import Library.MilnorTools.CosNonnegOfNeOne
import Library.ParkingComplex.Step25.Main
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Submonoid.Membership
import Library.MilnorTools.CardWXNeZero
import Library.MilnorTools.LayerPositivity
import Library.MilnorTools.RootPositiveOrNegative
import Library.ParkingComplex.Step49.OptStab
import Library.ParkingComplex.Step73.Main
import Library.ParkingComplex.Step73.Fix
import Library.ParkingComplex.Step1.Basic
import Library.MilnorTools.LexAsymmNat
import Library.MilnorTools.SimpleSelf
import Library.MilnorTools.FaceXSubInv
import Library.MilnorTools.RootImage
import Library.MilnorTools.MemKIff
import Library.MilnorTools.ClSubLabels
import Library.ParkingComplex.Step61.RankApi
import Library.MilnorTools.MemCpfPosIffWhole
import Library.ParkingComplex.Step56.Rot
import Library.MilnorTools.IsMobiusC
import Library.MilnorTools.NotBranchOfPath
import Library.MilnorTools.EqZeroOfNegEq
import Library.ParkingComplex.Step18.Basic
import Library.ParkingComplex.Step44.MainOpt
import Library.ParkingComplex.Step47.Main
import Library.ParkingComplex.Step47.MainOpt
import Library.ParkingComplex.Step20.Main
import Library.ParkingComplex.Step20.Glue
import Library.ParkingComplex.Step16.Main
import Library.ParkingComplex.Step18.Main
import Library.MilnorBase.RootSystem.FormABridge
import Library.MilnorBase.RootSystem.Main
import Library.ParkingComplex.Step69.TV
import Library.MilnorTools.SheetMemFacets
import Library.ParkingComplex.Step79.MainOpt
import Library.ParkingComplex.Step84.Main
import Library.ParkingComplex.Step84.Opt
import Library.MilnorTools.WindowMatrixEqShear
import Library.MilnorTools.RfReflOfNotMem
import Library.ParkingComplex.Step24.Glue
import Library.ParkingComplex.Step8.BR
import Library.MilnorTools.ActVertexInjective
import Library.MilnorTools.RootFixedOfCommute
import Library.MilnorTools.ClusterSpanOfWallZero
import Library.MilnorTools.FormSimpleEmbPos
import Library.MilnorTools.PfSubIff
import Library.MilnorTools.ProvedLemmaCounts
import Library.MilnorTools.FormComplex
import Library.MilnorTools.RankFromShelling
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Library.MilnorTools.LevNegWhite
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step56.Base
import Library.ParkingComplex.Step44.Bridge
import Library.ParkingComplex.Step39.Basic
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step39.Main
import Library.MilnorTools.TradeReflEqFpp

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
