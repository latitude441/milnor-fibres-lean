/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Compat437
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Connected.PathConnected

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/Homotopic/With.lean). -/

public section

open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : C(X, Y) → Prop}

namespace Path

variable [LocallyCompactPair X Y] {f₀ f₁ : C(X, Y)}

/-- **A path of maps is a homotopy.** A path `p` in `C(X, Y)` from `f₀` to `f₁`, for a locally
compact pair `X`, `Y`, through maps with a property `P`, is the homotopy `(τ, x) ↦ p τ x` from `f₀`
to `f₁` through maps with property `P`. -/
def toHomotopyWith (p : Path f₀ f₁) (hp : ∀ τ, P (p τ)) : ContinuousMap.HomotopyWith f₀ f₁ P where
  toFun x := p x.1 x.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' τ := hp τ

@[simp]
theorem toHomotopyWith_apply (p : Path f₀ f₁) (hp : ∀ τ, P (p τ)) (x : I × X) :
    p.toHomotopyWith hp x = p x.1 x.2 :=
  (rfl)

end Path

namespace ContinuousMap

/-- **Homotopy through maps satisfying `P` is path connectedness in `{h : C(X, Y) // P h}`**,
under `LocallyCompactPair X Y` (for instance, for a locally compact domain). -/
theorem homotopicWith_iff_joined [LocallyCompactPair X Y] {f g : C(X, Y)} (hf : P f)
    (hg : P g) : f.HomotopicWith g P ↔ Joined (⟨f, hf⟩ : {h // P h}) ⟨g, hg⟩ := by
  refine ⟨fun ⟨F⟩ => ⟨?_⟩, fun ⟨γ⟩ => ⟨?_⟩⟩
  · exact
      { toFun t := ⟨F.toHomotopy.curry t, F.prop t⟩
        continuous_toFun := (map_continuous F.toHomotopy.curry).subtype_mk _
        source' := Subtype.ext F.toHomotopy.curry_zero
        target' := Subtype.ext F.toHomotopy.curry_one }
  · exact (γ.map continuous_subtypeVal).toHomotopyWith fun t => (γ t).property

end ContinuousMap
