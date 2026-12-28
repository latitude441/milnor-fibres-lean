/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Library.ThirdParty.Topology.Homotopy.Cube.Basic
public import Library.ThirdParty.Topology.Homotopy.GenLoop.Homotopic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/HomotopyGroup/Basic.lean). -/

public section

open scoped Topology Topology.Homotopy

open HomotopyGroup Topology.Homotopy

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- A pointed space is path connected if and only if its homotopy set indexed by an empty type,
such as the zeroth homotopy set `π_ 0 X x`, is a subsingleton. -/
theorem pathConnectedSpace_iff_subsingleton_homotopyGroup_zero {N : Type*} [IsEmpty N]
    (x : X) : PathConnectedSpace X ↔ Subsingleton (HomotopyGroup N X x) := by
  rw [pathConnectedSpace_iff_zerothHomotopy,
    (homotopyGroupEquivZerothHomotopyOfIsEmpty N x).subsingleton_congr]
  exact and_iff_right ⟨ZerothHomotopy.mk x⟩

/-- **A simply connected space has trivial homotopy groups below degree two**, at every base
point. -/
theorem subsingleton_homotopyGroup_of_lt_two [SimplyConnectedSpace X] (x : X) {k : ℕ}
    (hk : k < 2) : Subsingleton (π_ k X x) := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
  · exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton

end TauCeti

open scoped unitInterval in
/-- **There is at most one generalized loop indexed by an infinite set** in a `T1` space. -/
instance GenLoop.subsingleton_of_infinite {N X : Type*} [Infinite N] [TopologicalSpace X]
    [T1Space X] {x : X} : Subsingleton (Ω^ N X x) :=
  have hconst (f : Ω^ N X x) (y : I^N) : f y = x :=
    closure_minimal (s := Cube.boundary N) (t := ⇑f ⁻¹' {x})
      (fun y hy ↦ GenLoop.boundary f y hy) (isClosed_singleton.preimage (map_continuous f))
      ((Cube.dense_boundary N) y)
  ⟨fun f g ↦ GenLoop.ext f g fun y ↦ (hconst f y).trans (hconst g y).symm⟩

open scoped unitInterval in
/-- **Generalized loops indexed by an infinite set are null-homotopic** in every space: each is
homotopic relative to the cube boundary to `GenLoop.const`. -/
theorem GenLoop.homotopic_const_of_infinite {N X : Type*} [Infinite N] [TopologicalSpace X]
    {x : X} (f : Ω^ N X x) : GenLoop.Homotopic f GenLoop.const := by
  have hx (y : I^N) : x ⤳ f y := specializes_iff_mem_closure.2 <|
    map_mem_closure (map_continuous f) (Cube.dense_boundary N y) fun z hz ↦ GenLoop.boundary f z hz
  have h : (GenLoop.const : Ω^ N X x) ⤳ f :=
    (subtype_specializes_iff _ _).2 (ContinuousMap.specializes_coe.1 (specializes_pi.2 hx))
  exact GenLoop.homotopic_iff_joined.2
    (h.joinedIn (Set.mem_univ _) (Set.mem_univ _)).joined.symm

/-- **Homotopy sets indexed by an infinite set are trivial** in every space, since every
generalized loop is homotopic to the constant loop (`GenLoop.homotopic_const_of_infinite`). -/
instance HomotopyGroup.subsingleton_of_infinite {N X : Type*} [Infinite N] [TopologicalSpace X]
    {x : X} : Subsingleton (HomotopyGroup N X x) :=
  ⟨Quotient.ind₂ fun f g ↦ Quotient.sound <|
    (GenLoop.homotopic_const_of_infinite f).trans (GenLoop.homotopic_const_of_infinite g).symm⟩

/-- The inverse of `pi1MulEquivFundamentalGroup` sends the class of a loop `γ` to the class of the
corresponding cube loop `(genLoopEquivOfUnique (Fin 1)).symm γ`. -/
theorem HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk {X : Type*}
    [TopologicalSpace X] {x : X} (γ : Path x x) :
    pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath (.mk γ)) =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm γ⟧ :=
  rfl
