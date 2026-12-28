/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Topology.Homotopy.Extension.Ball
public import Library.ThirdParty.Topology.Homotopy.Cube.Basic
public import Library.ThirdParty.Topology.Homotopy.Cube.Radius

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/Extension/Cube.lean). -/

public section

open Metric Set Topology unitInterval

namespace TauCeti

variable {N : Type*} [Finite N]

/-- The boundary of the cube `I^N` has the homotopy extension property in the cube. -/
theorem hasHomotopyExtensionProperty_cubeBoundary :
    HasHomotopyExtensionProperty (Cube.boundary N) := by
  have := Fintype.ofFinite N
  convert (hasHomotopyExtensionProperty_sphere_closedBall (E := N → ℝ)).image
    (cubeHomeomorphClosedBall N).symm using 1
  ext y
  simp [Homeomorph.image_symm, norm_cubeHomeomorphClosedBall_eq_one_iff]

/-- The boundary of the cube `I × I^N` has the homotopy extension property in the cube. -/
theorem hasHomotopyExtensionProperty_prodBoundary :
    HasHomotopyExtensionProperty (Cube.prodBoundary N) := by
  convert (hasHomotopyExtensionProperty_cubeBoundary (N := Option N)).image
    (piOptionEquivProdHomeomorph fun _ ↦ I) using 1
  ext y
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage,
    ← piOptionEquivProdHomeomorph_mem_prodBoundary_iff, Homeomorph.apply_symm_apply]

/-- The boundary of the cube `I × (I × I^N)` has the homotopy extension property in the cube. -/
theorem hasHomotopyExtensionProperty_boundary_prod :
    HasHomotopyExtensionProperty
      {x : I × (I × I^N) | (x.1 = 0 ∨ x.1 = 1) ∨ x.2 ∈ Cube.prodBoundary N} := by
  convert (hasHomotopyExtensionProperty_prodBoundary (N := Option N)).image
    ((Homeomorph.refl I).prodCongr (piOptionEquivProdHomeomorph fun _ ↦ I)) using 1
  ext ⟨t, w⟩
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage]
  simp [← piOptionEquivProdHomeomorph_mem_prodBoundary_iff]

end TauCeti
