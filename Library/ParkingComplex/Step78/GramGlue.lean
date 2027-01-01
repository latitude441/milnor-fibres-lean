/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step78.ClusterGlue
public import Library.ParkingComplex.Tool62.Main

@[expose] public section

/-!
# The products of the labels of two compatible roots

HAND PROOF. Let `C` be a cluster and `y_C(b)` the label of an almost positive root `b` over `C`: the image of `x_b` under a product of reflections of
`C`. The theorem says that `B(y_C(e), y_C(f)) = B(x_e, x_f)` for compatible `e`, `f`. It joins the parts that are given as hypotheses: the case of a
small difference of the levels, the cases where `e` or `c f` is in `C`, the case of the difference `4`, the rotation of the statement, and the middle
range of differences. This file supplies the facts that these parts use: pairs in a cluster are orthogonal in the sense of `B(x_a, b) = 0`, the same
for compatible roots, the vanishing on equal or neighbour levels, and that a cluster has `n` elements.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.GramGlue

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem gramLabel_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    GramLabel cs χ := by
  obtain ⟨h3, hL, hR, h4⟩ := hT91
  obtain ⟨hRot, hGRot⟩ := hT92
  have hCP : ClusterPairwise cs χ := HXT62.cluster_pairwise cs hM χ
  have hEC : FormXvCompat cs χ := fun _ _ he hf hef _ _ hp hqp hep hfq =>
    HXT90.form_xv_eq_zero_of_compat cs χ hCP he hf hef hp hqp hep hfq
  have hBV : BeltVanish cs χ := fun _ _ _ _ hp hqp hpq ha hb hab =>
    HXT90.form_xv_eq_zero_of_lev_adj cs hM χ hCP hp hqp hpq ha hb hab
  have hROT : ClusterRot cs χ := fun C C' hCa hRC => hRot cs hM χ C C' hCa hRC
  refine hT94 cs hM χ ?_ ?_ ?_ ?_ ?_ hROT ?_ (hMID B W M cs hM χ)
  · exact fun C hC _ _ he hf hef _ _ hp h1 h2 hep hfq =>
      h3 cs hM χ hCP hEC hBV C hC he hf hef hp h1 h2 hep hfq
  · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq heC =>
      hL cs hM χ hCP hEC hBV C hC he hf hef hp h1 hep hfq heC
  · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq hFC =>
      hR cs hM χ hCP hEC hBV C hC he hf hef hp h1 hep hfq hFC
  · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq heC hFC hcore =>
      h4 cs hM χ hCP hEC hBV C hC he hf hef hp h1 hep hfq heC hFC hcore
  · exact fun C hC _ _ _ he hf hef _ hqh hep hfq haC haq hne =>
      hT93 cs hM χ hROT C hC he hf hef hqh hep hfq haC haq hne
  · exact fun C C' hC hRC _ _ he hf hef _ _ hp hq hep hfq =>
      hGRot cs hM χ (F78.ClusterGlue.clusterPure_core cs χ) hEC hBV C C' hC hRC he hf hef hp hq hep hfq

end Glue

end F78.GramGlue
