/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/Quotient.lean). -/

public section

noncomputable section

open ContinuousMap unitInterval

namespace Topology.IsQuotientMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {q : X → Y}

/-- A homotopy `F` between maps `f₀ f₁ : X → Z` which is constant on the fibres of a quotient map
`q : X → Y` at every time descends to a homotopy between maps `g₀ g₁ : Y → Z` with
`g₀ ∘ q = f₀` and `g₁ ∘ q = f₁`. Its value at `(t, q x)` is `F (t, x)`
(`Topology.IsQuotientMap.liftHomotopy_apply`). -/
def liftHomotopy (hq : IsQuotientMap q) {f₀ f₁ : C(X, Z)} (F : f₀.Homotopy f₁)
    (hF : ∀ (t : I) (x y : X), q x = q y → F (t, x) = F (t, y)) {g₀ g₁ : C(Y, Z)}
    (h₀ : ∀ x, g₀ (q x) = f₀ x) (h₁ : ∀ x, g₁ (q x) = f₁ x) : g₀.Homotopy g₁ where
  toFun p := F (p.1, Function.surjInv hq.surjective p.2)
  continuous_toFun := hq.continuous_lift_prod_right <| by
    refine F.continuous.congr fun p => hF _ _ _ ?_
    exact (Function.surjInv_eq hq.surjective (q p.2)).symm
  map_zero_left y := by
    simp only [Homotopy.apply_zero, ← h₀, Function.surjInv_eq hq.surjective y]
  map_one_left y := by
    simp only [Homotopy.apply_one, ← h₁, Function.surjInv_eq hq.surjective y]

@[simp]
theorem liftHomotopy_apply (hq : IsQuotientMap q) {f₀ f₁ : C(X, Z)} (F : f₀.Homotopy f₁)
    (hF : ∀ (t : I) (x y : X), q x = q y → F (t, x) = F (t, y)) {g₀ g₁ : C(Y, Z)}
    (h₀ : ∀ x, g₀ (q x) = f₀ x) (h₁ : ∀ x, g₁ (q x) = f₁ x) (t : I) (x : X) :
    hq.liftHomotopy F hF h₀ h₁ (t, q x) = F (t, x) :=
  hF t _ _ (Function.surjInv_eq hq.surjective (q x))

end Topology.IsQuotientMap
