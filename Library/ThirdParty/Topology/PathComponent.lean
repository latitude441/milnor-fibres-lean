/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Library.MilnorBase.ThirdParty.PathHomotopy

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/PathComponent.lean). -/

public section

open scoped unitInterval

open Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- The path component of a point, as a subspace, is path connected. -/
instance instPathConnectedSpaceSubtypePathComponent :
    PathConnectedSpace (pathComponent x₀) :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

/-- In a locally path connected space the path components are open, hence locally path connected
as subspaces. -/
instance instLocallyPathConnectedSpaceSubtypePathComponent [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace (pathComponent x₀) :=
  (IsOpen.pathComponent x₀).locallyPathConnectedSpace

/-- In a totally disconnected space, points joined by a path are equal. -/
theorem _root_.Joined.eq_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  simpa using (isPreconnected_range γ.continuous).subsingleton
    (Set.mem_range_self 0) (Set.mem_range_self 1)

/-- In a totally disconnected space, distinct points lie in distinct path components. -/
theorem _root_.ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] : Function.Injective (ZerothHomotopy.mk (X := X)) :=
  fun _ _ h ↦ Joined.eq_of_totallyDisconnectedSpace (Quotient.exact h)

section Homeomorph

variable {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)

/-- Two points are joined by a path exactly when their images under a homeomorphism are. -/
@[simp]
theorem _root_.Homeomorph.joined_iff {a b : X} : Joined (e a) (e b) ↔ Joined a b :=
  ⟨fun h ↦ by simpa using h.map e.symm.continuous, fun h ↦ h.map e.continuous⟩

/-- A homeomorphism induces a bijection of the sets of path components. -/
def _root_.Homeomorph.zerothHomotopyCongr : ZerothHomotopy X ≃ ZerothHomotopy Y :=
  Quotient.congr e.toEquiv fun _ _ ↦ e.joined_iff.symm

@[simp]
theorem _root_.Homeomorph.zerothHomotopyCongr_mk (a : X) :
    e.zerothHomotopyCongr (.mk a) = .mk (e a) := by
  rw [Homeomorph.zerothHomotopyCongr.eq_1]
  rfl

@[simp]
theorem _root_.Homeomorph.zerothHomotopyCongr_symm_mk (b : Y) :
    e.zerothHomotopyCongr.symm (.mk b) = .mk (e.symm b) := by
  rw [Equiv.symm_apply_eq, Homeomorph.zerothHomotopyCongr_mk, Homeomorph.apply_symm_apply]

end Homeomorph

/-- A choice of a basepoint in each path component of a space: a section of the projection
`ZerothHomotopy.mk` to the set of path components. -/
@[ext]
structure PathComponentBasepoints (X : Type*) [TopologicalSpace X] where
  /-- The chosen basepoint of a path component. -/
  point : ZerothHomotopy X → X
  /-- The chosen basepoint of a path component lies in that component. -/
  mk_point : ∀ c, ZerothHomotopy.mk (point c) = c

attribute [simp] PathComponentBasepoints.mk_point

/-- Some choice of a basepoint in each path component, through a right inverse of the surjection
`ZerothHomotopy.mk`. -/
noncomputable def PathComponentBasepoints.choose (X : Type*) [TopologicalSpace X] :
    PathComponentBasepoints X :=
  ⟨Function.surjInv ZerothHomotopy.mk_surjective, Function.surjInv_eq _⟩

instance (X : Type*) [TopologicalSpace X] : Nonempty (PathComponentBasepoints X) :=
  ⟨PathComponentBasepoints.choose X⟩

end TauCeti
