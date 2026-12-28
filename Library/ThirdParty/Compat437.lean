/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Homotopy.Path

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Compat437.lean). -/

@[expose] public section

open scoped unitInterval

theorem continuous_subtypeVal {X : Type*} [TopologicalSpace X] {p : X → Prop} : Continuous (Subtype.val : Subtype p → X) :=
  continuous_subtype_val

/-- A homeomorphism as a continuous map. -/
def Homeomorph.toContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

@[simp] theorem Homeomorph.coe_toContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ⇑e.toContinuousMap = e := rfl

@[simp] theorem Homeomorph.toContinuousMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e.toContinuousMap x = e x := rfl
