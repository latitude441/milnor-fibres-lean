/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Topology.Homotopy.GenLoop.Homotopic
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.Map
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/HomotopyGroup/Homotopy.lean). -/

public section

open scoped unitInterval Topology Topology.Homotopy

open Topology.Homotopy

namespace GenLoop

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y}

/-- Homotopy of one-dimensional generalized loops relative to the cube boundary is homotopy of
the paths they correspond to under Mathlib's bijection `genLoopEquivOfUnique`. Both sides say
that the two classes agree in a quotient, and `homotopyGroupEquivFundamentalGroupOfUnique`
identifies `HomotopyGroup N X x` with `FundamentalGroup X x` by exactly this bijection. -/
theorem homotopic_genLoopEquivOfUnique_iff [Unique N] {p q : Ω^ N X x} :
    (genLoopEquivOfUnique N p).Homotopic (genLoopEquivOfUnique N q) ↔
      _root_.GenLoop.Homotopic p q :=
  ⟨fun h => Quotient.exact
      (((homotopyGroupEquivFundamentalGroupOfUnique (X := X) (x := x) N).trans
        CategoryTheory.End.homEquiv).injective (Quotient.sound h)),
   fun h => Quotient.exact
      (congrArg ((homotopyGroupEquivFundamentalGroupOfUnique (X := X) (x := x) N).trans
        CategoryTheory.End.homEquiv) (Quotient.sound h))⟩

end GenLoop
