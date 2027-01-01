/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step76.MainOpt

@[expose] public section

/-!
# Walls of the doubled complex, from the sheet

HAND PROOF. This file states one theorem of an earlier file again; its proof is one reference. If for each two clusters there is exactly one group
element that makes all mixed pairs adjacent, then each facet of the doubled complex has, for each of its vertices, exactly one other facet that
contains the remaining vertices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.ClosedGlue

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiClosed_glue (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (hU1 : XiOneSheet cs χ ω k) : XiClosed cs χ ω k := by
  exact F76.xiClosed_of_oneSheet cs hM χ ω hω k hk hU1

end Glue

end F78.ClosedGlue
