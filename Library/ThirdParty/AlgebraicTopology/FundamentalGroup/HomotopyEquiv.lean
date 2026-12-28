/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Library.ThirdParty.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/FundamentalGroup/HomotopyEquiv.lean). -/

public section

noncomputable section

namespace ContinuousMap.HomotopyEquiv

open scoped ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A homotopy equivalence induces an isomorphism of fundamental groups.** -/
def fundamentalGroupMulEquiv (e : X ≃ₕ Y) (x : X) :
    _root_.FundamentalGroup X x ≃* _root_.FundamentalGroup Y (e.toFun x) :=
  _root_.HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
    ((_root_.HomotopyGroup.mulEquivOfHomotopyEquiv (N := Fin 1) e x).trans
      _root_.HomotopyGroup.pi1MulEquivFundamentalGroup)

/-- Read through `π_ 1`, the isomorphism induced by a homotopy equivalence `e` is the map that
`e.toFun` induces on homotopy groups. -/
@[simp]
theorem fundamentalGroupMulEquiv_apply (e : X ≃ₕ Y) (x : X)
    (a : _root_.FundamentalGroup X x) :
    e.fundamentalGroupMulEquiv x a =
      _root_.HomotopyGroup.pi1MulEquivFundamentalGroup
        (_root_.HomotopyGroup.map e.toFun rfl
          (_root_.HomotopyGroup.pi1MulEquivFundamentalGroup.symm a)) := by
  rw [ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv, MulEquiv.trans_apply,
    MulEquiv.trans_apply, _root_.HomotopyGroup.mulEquivOfHomotopyEquiv_apply]

/-- Read through `π_ 1`, the inverse of the isomorphism induced by a homotopy equivalence `e` is
the map that `e.invFun` induces on homotopy groups, followed by base-point change along the trace
of the round trip `e.invFun ∘ e.toFun ≃ id`. -/
@[simp]
theorem fundamentalGroupMulEquiv_symm_apply (e : X ≃ₕ Y)
    (x : X) (b : _root_.FundamentalGroup Y (e.toFun x)) :
    (e.fundamentalGroupMulEquiv x).symm b =
      _root_.HomotopyGroup.pi1MulEquivFundamentalGroup
        (TauCeti.homotopyGroupTransport
          ((e.left_inv.some.evalAt x).cast (ContinuousMap.comp_apply e.invFun e.toFun x).symm
            (ContinuousMap.id_apply x).symm)
          (_root_.HomotopyGroup.map e.invFun rfl
            (_root_.HomotopyGroup.pi1MulEquivFundamentalGroup.symm b))) := by
  rw [ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    _root_.HomotopyGroup.mulEquivOfHomotopyEquiv_symm_apply]

/-- The identity homotopy equivalence induces the identity isomorphism of fundamental groups. -/
@[simp]
theorem fundamentalGroupMulEquiv_refl (x : X) :
    (ContinuousMap.HomotopyEquiv.refl X).fundamentalGroupMulEquiv x = MulEquiv.refl _ :=
  MulEquiv.ext fun a => by
    rw [ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv, MulEquiv.trans_apply,
      MulEquiv.trans_apply, _root_.HomotopyGroup.mulEquivOfHomotopyEquiv_refl]
    exact MulEquiv.apply_symm_apply _ a

/-- The isomorphism of fundamental groups induced by a composite of homotopy equivalences is the
composite of the induced isomorphisms. -/
@[simp]
theorem fundamentalGroupMulEquiv_trans {Z : Type*}
    [TopologicalSpace Z] (e : X ≃ₕ Y) (e' : Y ≃ₕ Z) (x : X) :
    (e.trans e').fundamentalGroupMulEquiv x =
      (e.fundamentalGroupMulEquiv x).trans (e'.fundamentalGroupMulEquiv (e.toFun x)) :=
  MulEquiv.ext fun a => by
    have h := congrArg _root_.HomotopyGroup.pi1MulEquivFundamentalGroup
      ((_root_.HomotopyGroup.map_comp_apply (N := Fin 1) e'.toFun rfl e.toFun rfl
        (_root_.HomotopyGroup.pi1MulEquivFundamentalGroup.symm a)).symm.trans
        (congrArg (_root_.HomotopyGroup.map e'.toFun rfl)
          (MulEquiv.symm_apply_apply _root_.HomotopyGroup.pi1MulEquivFundamentalGroup _).symm))
    exact ((e.trans e').fundamentalGroupMulEquiv_apply x a).trans (h.trans
      ((congrArg (fun b : _root_.FundamentalGroup Y (e.toFun x) =>
          _root_.HomotopyGroup.pi1MulEquivFundamentalGroup (_root_.HomotopyGroup.map e'.toFun rfl
            (_root_.HomotopyGroup.pi1MulEquivFundamentalGroup.symm b)))
        (e.fundamentalGroupMulEquiv_apply x a).symm).trans
        (e'.fundamentalGroupMulEquiv_apply (e.toFun x) _).symm))

/-- **The forward map of a homotopy equivalence is bijective on fundamental groups.** Unlike
`ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv`, this is stated for Mathlib's
`FundamentalGroup.map` of `e.toFun`, so it computes on loop classes by mapping representatives.
It is the full faithfulness of Mathlib's equivalence of fundamental groupoids
`FundamentalGroupoidFunctor.equivOfHomotopyEquiv`, read on endomorphisms of `x`. -/
theorem fundamentalGroup_map_bijective (e : X ≃ₕ Y) (x : X) :
    Function.Bijective (_root_.FundamentalGroup.map e.toFun x) :=
  (CategoryTheory.End.homEquiv.symm.bijective.comp
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective
      (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x))).comp
    CategoryTheory.End.homEquiv.bijective

end ContinuousMap.HomotopyEquiv
