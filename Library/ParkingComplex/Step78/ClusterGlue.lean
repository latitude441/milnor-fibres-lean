/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step60.Main

@[expose] public section

/-!
# The size of clusters and connection by flips

HAND PROOF. (1) `clusterPure_core`: each cluster has `n` elements. Each face of the cluster complex lies in a face with `n` elements, and a cluster is
maximal, so it is equal to it. (2) `flipConnected_core`: any two clusters are connected by a chain of clusters in which neighbours differ in one
element. This is the strong connectedness of the cluster complex, an earlier theorem, in the form for clusters; the proof goes along the chain by
induction, and each face of `n` elements is a cluster.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.ClusterGlue

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

open Classical in
theorem clusterPure_core {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) : ClusterPure (cs := cs) χ := by
  intro C hC
  obtain ⟨g, hg, hCg, hcard⟩ := ((F60.gamma_pure cs χ) C hC.1).2
  rw [hC.2 g hg hCg]
  exact hcard

open Classical in
theorem flipConnected_core {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) : FlipConnected (cs := cs) χ := by
  have hpure := clusterPure_core cs χ
  have hcl : ∀ g ∈ gammaC χ, g.card = Fintype.card B → HXT61.IsCluster χ g := by
    intro g hg hgc
    refine ⟨hg, fun D hD hgD => ?_⟩
    have hD' := ((F60.gamma_pure cs χ) D hD).1
    exact Finset.eq_of_subset_of_card_le hgD (by omega)
  have step : ∀ g g' : Finset (B →₀ ℝ), (g ∈ gammaC χ ∧ g' ∈ gammaC χ ∧ g.card = Fintype.card B ∧
      g'.card = Fintype.card B ∧ (g ∩ g').card + 1 = Fintype.card B) → IsFlip χ g g' := by
    rintro g g' ⟨hg, hg', hgc, hg'c, hint⟩
    refine ⟨hcl g hg hgc, hcl g' hg' hg'c, ?_, ?_⟩
    · have h1 := Finset.card_sdiff_add_card_inter g g'
      omega
    · have h1 := Finset.card_sdiff_add_card_inter g' g
      rw [Finset.inter_comm] at h1
      omega
  intro C C' hC hC'
  have key := F60.gamma_strongConn cs χ C hC.1 C' hC'.1 (hpure C hC) (hpure C' hC')
  clear hC'
  induction key with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (step _ _ hbc)

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem flipConnected_glue (cs : CoxeterSystem M W) (χ : Bicolouring cs) : FlipConnected (cs := cs) χ := by
  exact flipConnected_core cs χ

end Glue

end F78.ClusterGlue
