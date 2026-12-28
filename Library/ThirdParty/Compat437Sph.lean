/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.AlgebraicTopology.Sphere.CubeQuotient
public import Library.ThirdParty.AlgebraicTopology.Disk
public import Library.ThirdParty.Compat437
public import Library.ThirdParty.AlgebraicTopology.Sphere.Puncture

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Compat437Sph.lean). -/

@[expose] public section

noncomputable section

open Metric Set Topology CategoryTheory

open scoped unitInterval Topology.Homotopy

universe u

namespace TauCeti

variable {n : ℕ}

/-- The north pole of the universe-lifted sphere `TopCat.diskBoundary.{u} (n + 1)`. -/
def diskBoundaryNorthPole (n : ℕ) : TopCat.diskBoundary.{u} (n + 1) :=
  ULift.up (sphereNorthPole n)

/-- Projecting `TauCeti.diskBoundaryNorthPole` down to `Type 0` gives `TauCeti.sphereNorthPole`. -/
@[simp]
theorem diskBoundaryNorthPole_down (n : ℕ) :
    (diskBoundaryNorthPole.{u} n).down = sphereNorthPole n :=
  (rfl)

/-- **The tautological generalized loop of the universe-lifted sphere**
`TopCat.diskBoundary.{u} (n + 1)`, obtained by lifting `TauCeti.sphereGenLoop n`. -/
def diskBoundaryGenLoop (n : ℕ) :
    Ω^ (Fin n) (TopCat.diskBoundary.{u} (n + 1)) (diskBoundaryNorthPole.{u} n) :=
  GenLoop.map ⟨ULift.up, continuous_uliftUp⟩ rfl (sphereGenLoop n)

/-- Evaluating `TauCeti.diskBoundaryGenLoop` and projecting down recovers `sphereGenLoop`. -/
@[simp]
theorem diskBoundaryGenLoop_apply_down (n : ℕ) (y : Fin n → I) :
    (diskBoundaryGenLoop.{u} n y).down = sphereGenLoop n y := by
  rw [diskBoundaryGenLoop]
  exact congrArg ULift.down (DFunLike.congr_fun (GenLoop.coe_map _ _ _) y)

/-- **A punctured boundary sphere is contractible**: removing a single point from
`TopCat.diskBoundary n` leaves a contractible subspace, in every universe and every dimension. -/
theorem contractibleSpace_diskBoundary_compl_singleton {n : ℕ}
    (s : TopCat.diskBoundary.{u} n) :
    ContractibleSpace ({s}ᶜ : Set (TopCat.diskBoundary.{u} n)) :=
  let e : (TopCat.diskBoundary.{u} n : Type u) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := Homeomorph.ulift
  (e.subtype (q := (· ∈ ({e s}ᶜ : Set _))) fun _ ↦
    e.injective.ne_iff.symm).contractibleSpace_iff.mpr
    (contractibleSpace_sphere_compl_singleton (e s))

end TauCeti

namespace GenLoop

open TauCeti

variable {n : ℕ} [NeZero n] {X : TopCat.{u}} {x : X}

/-- The attaching map `GenLoop.diskBoundaryMap p` sends the north pole of `∂𝔻 (n + 1)` to the base
point `x`. -/
theorem diskBoundaryMap_diskBoundaryNorthPole (p : Ω^ (Fin n) X x) :
    diskBoundaryMap p (diskBoundaryNorthPole.{u} n) = x := by
  rw [diskBoundaryMap_apply, diskBoundaryNorthPole_down, toSphere_sphereNorthPole]

/-- Every generalized loop factors through `TauCeti.diskBoundaryGenLoop` via
`GenLoop.diskBoundaryMap`. -/
@[simp]
theorem map_diskBoundaryMap_diskBoundaryGenLoop (p : Ω^ (Fin n) X x) :
    GenLoop.map (diskBoundaryMap p).hom
        (diskBoundaryMap_diskBoundaryNorthPole p) (diskBoundaryGenLoop.{u} n) = p := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y ↦ ?_
  rw [DFunLike.congr_fun (GenLoop.coe_map _ _ _) y, ContinuousMap.comp_apply, GenLoop.coe_coe]
  exact (diskBoundaryMap_apply p (diskBoundaryGenLoop.{u} n y)).trans
    ((congrArg (toSphere p)
      ((diskBoundaryGenLoop_apply_down.{u} n y).trans (sphereGenLoop_apply y))).trans
      (toSphere_cubeToSphere p y))

end GenLoop
