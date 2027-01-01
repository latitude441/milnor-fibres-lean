/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step78.ClusterGlue
public import Library.ParkingComplex.Step78.GramGlue
public import Library.ParkingComplex.Tool42.Main
public import Library.ParkingComplex.Tool43.Main
public import Library.ParkingComplex.Tool60.Main
public import Library.ParkingComplex.Tool62.Main

@[expose] public section

/-!
# Exactly one sheet for each two clusters

HAND PROOF. The theorem `oneSheet_glue` says that for two clusters `C`, `C'` there is exactly one group element `r` such that `(a, x_a)` is adjacent
to `(b, r x_b)` for all `a ∈ C`, `b ∈ C'`. Existence: by the statement on the products of labels (`gramLabel_glue`) the labels of the roots of `C'`
over `C` have the same products as the vectors `x_b`. The clusters are connected by flips, and along the chain of flips one finds one group element
that sends each `x_b` to its label (`oneSheet_of_gram`); the labels are adjacent to the vertices over `C`. Uniqueness: the vectors `x_b`, `b ∈ C'`,
span the space (`oneSheet_of_exists`). The file supplies the inputs of these earlier theorems; the parts of the statement on products are hypotheses.
The last theorems keep only the existence.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.OneSheetGlue

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem oneSheet_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    XiOneSheet cs χ ω k := by
  have hDEC := HXT41.eq_kDec_of_isDecoration cs hM χ hk
  have hCP : ClusterPairwise cs χ := HXT62.cluster_pairwise cs hM χ
  have hCS : ClusterSpans χ :=
    HXT64.clusterSpans_of_pure cs hM χ hCP (F78.ClusterGlue.clusterPure_core cs χ)
  have hLA : LabelsAdjacent cs χ ω k :=
    HXT63.labelsAdjacent_of_base cs hM χ ω k hCP
      (HXT80.baseAdjacent_of_mix cs χ ω k (HXT41.levIdx_eq cs hM χ)
        (fun ha hb g g' => HXT43.mixedAdj_iff cs χ hω k hDEC (HXT41.levIdx_spec cs hM χ)
          (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω) ha hb g g'))
  have hG : GramLabel cs χ := F78.GramGlue.gramLabel_glue hT91 hT92 hT93 hT94 hMID cs hM χ
  intro C C' hC hC'
  exact HXT60.oneSheet_of_exists cs χ ω hω k hCS C C' hC hC'
    (HXT61.oneSheet_of_gram cs hM χ ω k hLA (HXT62.labelsOfCluster cs hM χ) (HXT62.ridgeReflection cs hM χ)
      (F78.ClusterGlue.flipConnected_core cs χ) hCS hG C C' hC hC')

end Glue

theorem u1e_of_oneSheet
    (h : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiOneSheet cs χ ω k) : U1E := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk C C' hC hC'
  exact (h B W M cs hM χ ω hω k hk C C' hC hC').exists

theorem u1e_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) : U1E := by
  refine u1e_of_oneSheet ?_
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  exact oneSheet_glue hT91 hT92 hT93 hT94 hMID cs hM χ ω hω k hk

end F78.OneSheetGlue
