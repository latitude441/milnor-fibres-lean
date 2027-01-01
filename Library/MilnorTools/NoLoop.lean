/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AcyclicOfFinrank
public import Library.MilnorTools.IsIsoOfNe

@[expose] public section

/-!
# Twist functors for all simple objects from twists for one of them

HAND PROOF. (1) `step10`: if the quiver has no loop at `i`, the simple object at `i` is unique up to isomorphism. A twist in `So Q i` is then also a twist in each other simple object `S` at `i`, because the property of being a twist in an object is invariant under isomorphisms of the object. (2) `no_loop`: a loop at `i` is an oriented
circle of length 1, so a quiver without oriented circles has no loop. (3) `unit_of_So`: if there is a twist in `So Q i` for each finite quiver without oriented circles, then by (1) and (2) there is a twist in each simple object. An orientation of the diagram of a finite Coxeter group has no oriented circle, which gives the second clause.

FIDELITY. This is a support file. It states no printed result of the paper.  The existence of the twist in `So Q i` is a hypothesis of `unit_of_So`; it is proved in another file.
-/

set_option linter.unusedSectionVars false

section

namespace TWIST10

open CategoryTheory VIII10C.DG VIII10C.CatStab SIMPLES

/-- step 10 -/
def STEP10 : Prop :=
  ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (i : Q), IsEmpty (i ⟶ i) → ∀ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ → ∀ S : DQ Q, IsSimpleAt i S → IsTwist S Φ

theorem step10 : STEP10 := fun Q _ _ _ i hl Φ h S hS => by
  obtain ⟨e⟩ := simple_unique hl (isSimpleAt_So i) hS
  exact KTWIST.isTwist_iso e h

/-- a quiver without oriented circle has no loop -/
theorem no_loop {Q : Type} [Quiver.{0} Q] (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (i : Q) : IsEmpty (i ⟶ i) :=
  ⟨fun a => absurd (hQ i a.toPath) (by simp)⟩

/-- the first clause of `UNIT_TWIST` -/
def TWISTS : Prop :=
  ∀ (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], (∀ (i : B) (p : Quiver.Path i i), p.length = 0) →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ

/-- the second clause of `UNIT_TWIST` -/
def TWISTS_OR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ

/-- the hypothesis: a twist in `S_i` at each node of each finite quiver without oriented circle -/
def TWIST_So : Prop :=
  ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)], (∀ (i : Q) (p : Quiver.Path i i), p.length = 0) → ∀ i : Q, ∃ Φ : DQ Q ⥤ DQ Q, IsTwist (So Q i) Φ

theorem unit_of_So (h : TWIST_So) : TWISTS ∧ TWISTS_OR := by
  have h1 : TWISTS := fun B _ _ _ hQ i S hS => by
    obtain ⟨Φ, hΦ⟩ := h B hQ i
    exact ⟨Φ, step10 B i (no_loop hQ i) Φ hΦ S hS⟩
  exact ⟨h1, fun B W _ _ M _ _ cs _ _ hO i S hS => h1 B (orient_no_circle cs hO) i S hS⟩

end TWIST10

end
