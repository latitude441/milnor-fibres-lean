/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.Deck.Connected.Basic
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.Deck.Quotient.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/UniversalCover/Deck/Quotient/Covering.lean). -/

public section

namespace TauCeti

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

namespace Deck

/-- A regular covering map with preconnected total space is a quotient covering map for its
deck transformation group: it presents the base as the quotient `E / deck p`. -/
theorem IsRegular.isQuotientCoveringMap [PreconnectedSpace E] (hreg : IsRegular p)
    (hp : IsCoveringMap p) : IsQuotientCoveringMap p (deck p) := by
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  exact ⟨hp, hreg.1, inferInstance, isCancelSMul hp,
    fun {e₁ e₂} => Deck.IsRegular.apply_eq_iff_mem_orbit hreg⟩

end Deck

end TauCeti
