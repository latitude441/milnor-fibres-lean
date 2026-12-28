/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Category.Grp.Basic
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/FundamentalGroup/Homeomorph.lean). -/

public section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- A homeomorphism `e : X ≃ₜ Y` carrying `x` to `y` induces an isomorphism of fundamental groups
`π₁(X, x) ≃* π₁(Y, y)`. The forward map is `FundamentalGroup.mapOfEq` of `e`; the inverse is
`FundamentalGroup.mapOfEq` of `e.symm`. -/
noncomputable def homeomorphMulEquivOfEq (e : X ≃ₜ Y) (h : e x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y where
  __ := mapOfEq (e : C(X, Y)) h
  invFun := mapOfEq (e.symm : C(Y, X)) (e.symm_apply_eq.mpr h.symm)
  left_inv := mapOfEq_mapOfEq_of_comp_eq_id _ _ h _ e.symm_comp_toContinuousMap
  right_inv := mapOfEq_mapOfEq_of_comp_eq_id _ _ _ h e.toContinuousMap_comp_symm

@[simp]
theorem homeomorphMulEquivOfEq_apply (e : X ≃ₜ Y) (h : e x = y) (p : FundamentalGroup X x) :
    homeomorphMulEquivOfEq e h p = mapOfEq (e : C(X, Y)) h p :=
  (rfl)

@[simp]
theorem homeomorphMulEquivOfEq_symm_apply (e : X ≃ₜ Y) (h : e x = y)
    (q : FundamentalGroup Y y) : (homeomorphMulEquivOfEq e h).symm q =
      mapOfEq (e.symm : C(Y, X)) (e.symm_apply_eq.mpr h.symm) q :=
  (rfl)

/-- A homeomorphism `e : X ≃ₜ Y` induces an isomorphism of fundamental groups
`π₁(X, x) ≃* π₁(Y, e x)`. -/
noncomputable def homeomorphMulEquiv (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  homeomorphMulEquivOfEq e rfl

@[simp]
theorem homeomorphMulEquiv_apply (e : X ≃ₜ Y) (x : X) (p : FundamentalGroup X x) :
    homeomorphMulEquiv e x p = mapOfEq (e : C(X, Y)) rfl p :=
  (rfl)

@[simp]
theorem homeomorphMulEquiv_symm_apply (e : X ≃ₜ Y) (x : X) (q : FundamentalGroup Y (e x)) :
    (homeomorphMulEquiv e x).symm q =
      mapOfEq (e.symm : C(Y, X)) (e.symm_apply_apply x) q :=
  (rfl)

end FundamentalGroup
