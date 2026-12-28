/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Group.MulOpposite
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
public import Mathlib.Topology.Homotopy.Lifting

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/UniversalCover/Deck/FundamentalGroup/Basic.lean). -/

public section

namespace TauCeti

namespace Deck

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {x : X}

/-- For a regular covering map `p : E → X` with simply connected total space, the fundamental
group of the base is anti-isomorphic to the deck transformation group:
`FundamentalGroup X x ≃* (deck p)ᵐᵒᵖ`. The `ᵐᵒᵖ` reflects that the deck group acts on the
left while the monodromy of `π₁` acts on the right; see the module docstring. -/
noncomputable def IsRegular.fundamentalGroupEquiv [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) :
    FundamentalGroup X x ≃* (deck p)ᵐᵒᵖ :=
  (hreg.isQuotientCoveringMap hp).fundamentalGroupEquiv e

/-- The deck transformation attached to a loop class `γ` moves the chosen basepoint lift `e`
along the monodromy of `γ`. -/
@[simp]
lemma IsRegular.fundamentalGroupEquiv_unop_apply [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    (hreg.fundamentalGroupEquiv hp e γ).unop.1 (e : E) = (hp.monodromy γ.toPath e : E) :=
  (hreg.isQuotientCoveringMap hp).unop_fundamentalGroupToMulOpposite_smul

/-- The fundamental group element `γ` corresponds to a deck transformation `g` exactly when
`g.unop` moves the chosen lift `e` to the monodromy translate of `e` along `γ`. -/
lemma IsRegular.fundamentalGroupEquiv_apply_eq_iff [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) (g : (deck p)ᵐᵒᵖ) :
    hreg.fundamentalGroupEquiv hp e γ = g ↔
      g.unop • (e : E) = hp.monodromy γ.toPath e :=
  (hreg.isQuotientCoveringMap hp).fundamentalGroupToMulOpposite_apply_eq_iff

/-- When the deck group of a regular covering map with simply connected total space is
**commutative**, the fundamental group of the base is the deck group itself: the opposite in
`IsRegular.fundamentalGroupEquiv` disappears because multiplication in the deck group
commutes. This is the form in which the comparison computes fundamental groups from deck
groups, e.g. `π₁(S¹) ≅ ℤ` (`AddCircle.fundamentalGroupMulEquiv`) and
`π₁(RPⁿ) ≅ ℤˣ` (`TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv`). -/
noncomputable def IsRegular.fundamentalGroupDeckEquiv [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (hcomm : ∀ a b : deck p, a * b = b * a) :
    FundamentalGroup X x ≃* deck p :=
  (hreg.fundamentalGroupEquiv hp e).trans (MulOpposite.unopMulEquivOfComm hcomm)

/-- The deck transformation assigned to a loop class `γ`, in the commutative-deck-group form
of the comparison: it is the unopposite of `IsRegular.fundamentalGroupEquiv γ`. -/
@[simp]
lemma IsRegular.fundamentalGroupDeckEquiv_apply [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (hcomm : ∀ a b : deck p, a * b = b * a) (γ : FundamentalGroup X x) :
    hreg.fundamentalGroupDeckEquiv hp e hcomm γ =
      (hreg.fundamentalGroupEquiv hp e γ).unop := by
  simp [fundamentalGroupDeckEquiv]

/-- A loop class corresponds to the deck transformation `d`, in the commutative-deck-group
form of the comparison, exactly when `d` moves the chosen lift `e` to the monodromy translate
of `e` along `γ`. -/
lemma IsRegular.fundamentalGroupDeckEquiv_apply_eq_iff [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (hcomm : ∀ a b : deck p, a * b = b * a)
    (γ : FundamentalGroup X x) (d : deck p) :
    hreg.fundamentalGroupDeckEquiv hp e hcomm γ = d ↔ d • (e : E) = hp.monodromy γ.toPath e := by
  constructor
  · intro h
    subst h
    have key := (hreg.fundamentalGroupEquiv_apply_eq_iff hp e γ
      (hreg.fundamentalGroupEquiv hp e γ)).1 rfl
    rw [fundamentalGroupDeckEquiv_apply]
    exact key
  · intro h
    rw [fundamentalGroupDeckEquiv_apply]
    exact congrArg MulOpposite.unop
      ((hreg.fundamentalGroupEquiv_apply_eq_iff hp e γ (MulOpposite.op d)).2 h)

end Deck

end TauCeti
