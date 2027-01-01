/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step82.Basic
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Tool62.Main
public import Library.ParkingComplex.Tool90.Main
public import Library.ParkingComplex.Tool91.Main
public import Library.ParkingComplex.Tool92.Main
public import Library.ParkingComplex.Tool93.Main
public import Library.ParkingComplex.Tool94.Main

@[expose] public section

/-!
# The products of labels, from the middle range

HAND PROOF. The theorem says: if the equality `B(y_C(e), y_C(f)) = B(x_e, x_f)` holds for compatible roots in the middle range of differences of the
levels, it holds for all compatible roots. It applies the earlier theorem that joins the cases. This file supplies its inputs in the notation of each
earlier file: pairs in a cluster and compatible pairs satisfy `B(x_a, b) = 0`; the same for equal or neighbour levels; a cluster has `n` elements; the
rotation sends clusters to clusters and keeps the equality; the cases with a small difference of the levels; the cases with `e` or `c f` in the
cluster; and the difference `4`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F82.Gram

open F1 F16 F82

open scoped Polynomial

theorem gramLabelAll_of_middle (hMID : F78.G2MiddleAll) : GramLabelAll := by
  intro B W _ _ M _ _ cs hM χ
  have hCP : HXT90.ClusterPairwise cs χ := fun C hC a b ha hb hab p q hp hqp hap hbq =>
    HXT62.cluster_pairwise cs hM χ C hC a b ha hb hab p q hp hqp hap hbq
  have hCP91 : HXT91.ClusterPairwise cs χ := fun C hC a b ha hb hab p q hp hqp hap hbq =>
    hCP C hC a b ha hb hab p q hp hqp hap hbq
  have hEC : HXT91.FormXvCompat cs χ := fun _ _ he hf hef _ _ hp hqp hep hfq =>
    HXT90.form_xv_eq_zero_of_compat cs χ hCP he hf hef hp hqp hep hfq
  have hBV : HXT91.BeltVanish cs χ := fun _ _ _ _ hp hqp hpq ha hb hab =>
    HXT90.form_xv_eq_zero_of_lev_adj cs hM χ hCP hp hqp hpq ha hb hab
  have hEC92 : HXT92.FormXvCompat cs χ := fun e f he hf hef p q hp hqp hep hfq =>
    hEC e f he hf hef p q hp hqp hep hfq
  have hBV92 : HXT92.BeltVanish cs χ := fun a b p q hp hqp hpq ha hb hab =>
    hBV a b p q hp hqp hpq ha hb hab
  have hPURE : HXT92.ClusterPure χ := by
    intro C hC
    obtain ⟨-, g, hg, hCg, hgc⟩ := F60.gamma_pure cs χ C hC.1
    rw [hC.2 g hg hCg]
    exact hgc
  have hROT : HXT94.ClusterRot cs χ := fun C C' hCa hRC => HXT92.isCluster_rot_iff cs hM χ C C' hCa hRC
  have hROT93 : HXT93.ClusterRot cs χ := fun C C' hCa hRC => HXT92.isCluster_rot_iff cs hM χ C C' hCa hRC
  have hMID94 : HXT94.G2Middle cs χ := fun C hC e he f hf hef p q hp h1 h2 hep hfq =>
    hMID B W M cs hM χ C hC e he f hf hef p q hp h1 h2 hep hfq
  have hG : HXT94.GramLabel cs χ := by
    refine HXT94.gramLabel_of_middle cs hM χ ?_ ?_ ?_ ?_ ?_ hROT ?_ hMID94
    · exact fun C hC _ _ he hf hef _ _ hp h1 h2 hep hfq =>
        HXT91.gram_of_gap_le_three cs hM χ hCP91 hEC hBV C hC he hf hef hp h1 h2 hep hfq
    · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq heC =>
        HXT91.gram_of_mem_left cs hM χ hCP91 hEC hBV C hC he hf hef hp h1 hep hfq heC
    · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq hFC =>
        HXT91.gram_of_mem_right cs hM χ hCP91 hEC hBV C hC he hf hef hp h1 hep hfq hFC
    · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq heC hFC hcore =>
        HXT91.gram_gap_four_core cs hM χ hCP91 hEC hBV C hC he hf hef hp h1 hep hfq heC hFC hcore
    · exact fun C hC _ _ _ he hf hef _ hqh hep hfq haC haq hne =>
        HXT93.leaf_link cs hM χ hROT93 C hC he hf hef hqh hep hfq haC haq hne
    · exact fun C C' hC hRC _ _ he hf hef _ _ hp hq hep hfq =>
        HXT92.gram_rot_iff cs hM χ hPURE hEC92 hBV92 C C' hC hRC he hf hef hp hq hep hfq
  exact hG

end F82.Gram
