/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step78.SymPair
public import Library.ParkingComplex.Step78.SymTransport

@[expose] public section

/-!
# The symmetry of the doubled complex

HAND PROOF. The theorem says that the map `T_w` sends the family of faces of the doubled complex onto itself, for each irreducible system, each
decoration and each `w`. By the lemma on pairs (`pair_lemma`) the maps `S` on the first copy and `S R` on the second keep adjacency of pairs. Two
earlier theorems then give the symmetry for facets and for all `w`. They are stated for copies of the doubled complex with other vertex types;
`xiSymAt_hxt73_iff` and `xiSymAt_hxt74_iff` translate the statement.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.SymGlue

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiSym_glue : XiSym := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk w
  have hC73 : HXT73.XiConj := by
    refine HXT73.xiConj ?_
    intro B W _ _ M _ _ cs hM χ ω hω k hk v w hv hw hadj
    exact F78.SymPair.pair_lemma cs hM χ ω hω k hk hv hw hadj
  have hC74 : HXT74.XiConj := by
    intro B W _ _ M _ _ cs hM χ ω hω k hk
    exact (F78.SymTransport.xiSymAt_hxt74_iff cs χ ω k 1).2
      ((F78.SymTransport.xiSymAt_hxt73_iff cs χ ω k 1).1 (hC73 B W M cs hM χ ω hω k hk))
  exact (F78.SymTransport.xiSymAt_hxt74_iff cs χ ω k w).1
    (HXT74.xiSym_of_xiConj hC74 B W M cs hM χ ω hω k hk w)

end Glue

end F78.SymGlue
