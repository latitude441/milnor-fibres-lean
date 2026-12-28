/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Transitive
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.Deck.Connected.Basic
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.Deck.Conjugation
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.Deck.Fiber.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/UniversalCover/Deck/Regular/Basic.lean). -/

public section

namespace TauCeti

namespace Deck

variable {E F B : Type*} [TopologicalSpace E] [TopologicalSpace F] {p : E → B} {q : F → B}

/-- The deck action of a map is regular when the map is surjective and the deck group acts
transitively on every fibre.
For covering maps between connected, locally path-connected spaces this is the usual
deck-action formulation of a regular covering. The definition is kept independent of
`IsCoveringMap` so it can also be transported along isomorphisms of maps without carrying
unused topological hypotheses. -/
@[expose] def IsRegular (p : E → B) : Prop :=
  Function.Surjective p ∧ ∀ b : B, MulAction.IsPretransitive (deck p) (p ⁻¹' {b})

/-- Characteristic pointwise restatement of regularity of the deck action. -/
lemma isRegular_iff_exists_apply_eq :
    IsRegular p ↔
      Function.Surjective p ∧
        ∀ {e e' : E}, p e = p e' → ∃ φ : deck p, φ.1 e = e' := by
  constructor
  · intro hreg
    refine ⟨hreg.1, ?_⟩
    intro e e' heq
    let b := p e
    let x : p ⁻¹' {b} := ⟨e, by simp [b]⟩
    let y : p ⁻¹' {b} := ⟨e', by simp [b, heq.symm]⟩
    let := hreg.2 b
    rcases MulAction.exists_smul_eq (deck p) x y with ⟨φ, hφ⟩
    exact ⟨φ, by
      simpa [deck.fiber_smul_eq_fiberHomeomorph] using congrArg Subtype.val hφ⟩
  · rintro ⟨hsurj, hpoint⟩
    refine ⟨hsurj, fun b => ?_⟩
    refine MulAction.IsPretransitive.mk ?_
    intro x y
    have hxy : p x.1 = p y.1 := by
      have hx : p x.1 = b := Set.mem_singleton_iff.mp x.2
      have hy : p y.1 = b := Set.mem_singleton_iff.mp y.2
      rw [hx, hy]
    rcases hpoint hxy with ⟨φ, hφ⟩
    exact ⟨φ, by ext; simpa [deck.fiber_smul_eq_fiberHomeomorph] using hφ⟩

namespace IsRegular

/-- The deck action on each fibre of a regular map is transitive. -/
lemma fiber_isPretransitive (hreg : IsRegular p) (b : B) :
    MulAction.IsPretransitive (deck p) (p ⁻¹' {b}) :=
  hreg.2 b

end IsRegular

section Connected

variable [TopologicalSpace B] {b : B}

/-- For a preconnected covering with regular deck action, evaluation at a chosen fibre point
identifies the deck group with that fibre. -/
@[expose] noncomputable def deckEquivFiber [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hreg : IsRegular p) (e : p ⁻¹' {b}) : deck p ≃ p ⁻¹' {b} := by
  letI := hreg.fiber_isPretransitive b
  exact deckEquivFiberOfSurjective hp e (MulAction.surjective_smul (deck p) e)

/-- The equivalence from deck transformations to a fibre evaluates a deck transformation at
the chosen fibre point. -/
@[simp]
lemma deckEquivFiber_apply [PreconnectedSpace E] (hp : IsCoveringMap p) (hreg : IsRegular p)
    (e : p ⁻¹' {b}) (φ : deck p) :
    deckEquivFiber hp hreg e φ = φ • e :=
  rfl

end Connected

end Deck

end TauCeti
