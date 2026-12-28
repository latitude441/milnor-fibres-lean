/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Library.ThirdParty.Topology.Homotopy.Homotopic.With

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/GenLoop/Homotopic.lean). -/

public section

open scoped unitInterval Topology Topology.Homotopy

open Topology.Homotopy

namespace GenLoop

variable {M N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y}

/-- **Two generalized loops are homotopic relative to the cube boundary exactly when they are
joined by a path in the space of generalized loops.** The compact-open topology on `Ω^ N X x`
therefore records the homotopy relation of `HomotopyGroup N X x` as its path components. -/
theorem homotopic_iff_joined {p q : Ω^ N X x} :
    _root_.GenLoop.Homotopic p q ↔ Joined p q := by
  have hP : (fun h : C(I^N, X) => ∀ z ∈ Cube.boundary N, h z = (p : C(I^N, X)) z) =
      (· ∈ Ω^ N X x) :=
    funext fun h => propext <| forall₂_congr fun z hz => by
      rw [_root_.GenLoop.coe_coe, _root_.GenLoop.boundary p z hz]
  change (p : C(I^N, X)).HomotopicWith q _ ↔ _
  rw [hP]
  exact ContinuousMap.homotopicWith_iff_joined p.property q.property

/-- A homeomorphism between spaces of generalized loops preserves and reflects homotopy
relative to the cube boundary: both are path connectedness, which a homeomorphism transports
in both directions. -/
@[simp]
theorem _root_.Homeomorph.genLoopHomotopic_iff (φ : Ω^ M X x ≃ₜ Ω^ N Y y) {p q : Ω^ M X x} :
    _root_.GenLoop.Homotopic (φ p) (φ q) ↔ _root_.GenLoop.Homotopic p q := by
  rw [homotopic_iff_joined, homotopic_iff_joined]
  refine ⟨fun h => ?_, fun h => h.map φ.continuous⟩
  simpa using h.map φ.symm.continuous

end GenLoop
