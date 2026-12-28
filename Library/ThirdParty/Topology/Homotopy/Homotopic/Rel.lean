/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/Homotopic/Rel.lean). -/

public section

open unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} {S T : Set X}

/-- A homotopy relative to `S` is a homotopy relative to every subset of `S`. -/
def HomotopyRel.mono (F : HomotopyRel f₀ f₁ S) (hTS : T ⊆ S) : HomotopyRel f₀ f₁ T where
  toFun := F
  continuous_toFun := F.continuous
  map_zero_left := F.apply_zero
  map_one_left := F.apply_one
  prop' t _ hx := F.prop t _ (hTS hx)

/-- Shrinking the fixed set does not change the homotopy. -/
@[simp]
lemma HomotopyRel.mono_apply (F : HomotopyRel f₀ f₁ S) (hTS : T ⊆ S) (x : I × X) :
    F.mono hTS x = F x :=
  (rfl)

/-- Maps homotopic relative to `S` are homotopic relative to every subset of `S`. -/
theorem HomotopicRel.mono (h : HomotopicRel f₀ f₁ S) (hTS : T ⊆ S) : HomotopicRel f₀ f₁ T :=
  h.map (·.mono hTS)

variable {W : Type*} [TopologicalSpace W]

/-- Precomposing a homotopy relative to `S` with `e : C(W, X)` gives a homotopy relative to the
preimage `e ⁻¹' S`. -/
def HomotopyRel.precomp (F : HomotopyRel f₀ f₁ S) (e : C(W, X)) :
    HomotopyRel (f₀.comp e) (f₁.comp e) (e ⁻¹' S) where
  toHomotopy := F.toHomotopy.compContinuousMap e
  prop' t _ hx := F.prop t _ hx

/-- The precomposed homotopy is the original homotopy evaluated at the image point. -/
@[simp]
lemma HomotopyRel.precomp_apply (F : HomotopyRel f₀ f₁ S) (e : C(W, X)) (x : I × W) :
    F.precomp e x = F (x.1, e x.2) :=
  (rfl)

end ContinuousMap

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointed homotopy, homotopy relative to the base point, as an equivalence relation on the
pointed maps `(Y, y₀) → (X, x)`.  Its classes are the pointed homotopy classes of maps. -/
def pointedHomotopySetoid (y₀ : Y) (x : X) : Setoid {f : C(Y, X) // f y₀ = x} where
  r f g := f.1.HomotopicRel g.1 {y₀}
  iseqv := ⟨fun f ↦ .refl f.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma pointedHomotopySetoid_iff {y₀ : Y} {x : X} {f g : {f : C(Y, X) // f y₀ = x}} :
    pointedHomotopySetoid y₀ x f g ↔ f.1.HomotopicRel g.1 {y₀} :=
  Iff.rfl

end TauCeti
