/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Main
public import Library.ParkingComplex.Step76.CertSound
public import Library.ParkingComplex.Step76.Basic
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.FormBBridge
public import Mathlib
public import Library.ParkingComplex.Step76.OneSheet

@[expose] public section

/-!
# Each wall lies in two facets: the statement

HAND PROOF. This file states one theorem of this folder again; its proof is one reference. If for each two clusters there is exactly one group element
that makes all mixed pairs adjacent, then each facet of the doubled complex has, for each of its vertices, exactly one other facet that contains the
remaining vertices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem xiClosed_of_oneSheet {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (hU1 : XiOneSheet cs χ ω k) : XiClosed cs χ ω k := by
  exact F76.OneSheet.xiClosed_of_oneSheet cs hM χ ω hω k hk hU1

end F76
