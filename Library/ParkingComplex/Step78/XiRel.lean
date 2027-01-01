/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step78.FanPlug
public import Library.ParkingComplex.Step78.PointedGlue
public import Library.ParkingComplex.Step78.StarGlue
public import Library.ParkingComplex.Step78.OneSheetGlue
public import Library.ParkingComplex.Step78.ClosedGlue
public import Library.ParkingComplex.Step76.Main
public import Library.ParkingComplex.Tool42.Main
public import Library.ParkingComplex.Tool43.Main

@[expose] public section

/-!
# The doubled complex is a complete fan, from the remaining parts

HAND PROOF. (1) `xiChecks_of_parts`: the list of checks is the conjunction of six statements: walls lie in two facets, independence and separation at
the walls, the condition on real points, the star of a real chamber, its rays, and the condition on pairs of real rays. (2) `xiChecks_rel`: the first,
third and fourth are supplied by the files of this folder; the others are hypotheses, with the inputs on levels and decorations supplied here. (3)
`xi_rel`: by `xi_of_checksAll` the checks give a complete fan; the three statements on certificates are supplied by `fanCert_plug`, and the lemma on
flags is a hypothesis.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.XiRel

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- (`xiChecks_of_parts`): `XiChecks` from its six components, each in uniform form. -/
theorem xiChecks_of_parts (hU3 : XiUnfoldedAll)
    (hSR : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiStarRays cs χ ω k)
    (hRP : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiRealPairs cs χ ω k)
    (hC0 : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiClosed cs χ ω k)
    (hC3 : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiPointed cs χ ω k)
    (hST : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiStar cs χ ω k) : XiChecks := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  exact ⟨hC0 B W M cs hM χ ω hω k hk, hU3 B W M cs hM χ ω hω k hk, hC3 B W M cs hM χ ω hω k hk,
    hST B W M cs hM χ ω hω k hk, hSR B W M cs hM χ ω hω k hk, hRP B W M cs hM χ ω hω k hk⟩

theorem xiChecks_rel (hU3 : XiUnfoldedAll) (hMID : G2MiddleAll) (hT96 : HX96) (hT97 : HX97)
    (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94) :
    XiChecks := by
  refine xiChecks_of_parts hU3 ?_ ?_ ?_ ?_ ?_
  · intro B W _ _ M _ _ cs hM χ ω hω k hk
    exact hT96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ)
      (HXT41.levIdx_eq cs hM χ)
  · intro B W _ _ M _ _ cs hM χ ω hω k hk
    exact hT97 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ)
      (HXT41.levIdx_eq cs hM χ)
      (fun ha hb g g' => HXT43.mixedAdj_iff cs χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk)
        (HXT41.levIdx_spec cs hM χ) (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω) ha hb g g')
  · intro B W _ _ M _ _ cs hM χ ω hω k hk
    exact F78.ClosedGlue.xiClosed_glue cs hM χ ω hω k hk
      (F78.OneSheetGlue.oneSheet_glue hT91 hT92 hT93 hT94 hMID cs hM χ ω hω k hk)
  · intro B W _ _ M _ _ cs hM χ ω hω k hk
    exact F78.PointedGlue.xiPointed_glue cs hM χ ω hω k hk
  · intro B W _ _ M _ _ cs hM χ ω hω k hk
    exact F78.StarGlue.xiStar_glue cs hM χ ω hω k hk

theorem xi_rel (hU3 : XiUnfoldedAll) (hMID : G2MiddleAll) (hT96 : HX96) (hT97 : HX97)
    (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94) (hT95 : HX95) :
    XI := by
  exact F76.xi_of_checksAll F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1
    F78.FanPlug.fanCert_plug.2.2 hT95 (xiChecks_rel hU3 hMID hT96 hT97 hT91 hT92 hT93 hT94)

end F78.XiRel
