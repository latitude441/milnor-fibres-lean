/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step16.OrbitApi

@[expose] public section

noncomputable section

open Classical

open scoped BigOperators

namespace PaperIV

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

abbrev UnitSphere (d : ℕ) := {x : Fin (d + 1) → ℝ // (∑ i, (x i) ^ 2) = 1}

def northPole (d : ℕ) : UnitSphere d := by
  let x : Fin (d + 1) → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨x, ?_⟩
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp [x]
  · intro i _ hi
    simp [x, hi]
  · simp

def isWedgePoint {d m : ℕ} : (Fin m × UnitSphere d) ⊕ Unit → Prop
  | .inl p => p.2 = northPole d
  | .inr _ => True

def wedgeRelation (d m : ℕ) : Setoid ((Fin m × UnitSphere d) ⊕ Unit) where
  r x y := x = y ∨ (isWedgePoint x ∧ isWedgePoint y)
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro x y (rfl | ⟨hx, hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩, by
    rintro x y z (rfl | ⟨hx, hy⟩) hyz
    · exact hyz
    · rcases hyz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩⟩

/-- The quotient wedge of `m` copies of the `d`-sphere. The extra basepoint
gives a one-point space when `m = 0`. -/
abbrev SphereWedge (d m : ℕ) := Quotient (wedgeRelation d m)

def HomotopyEquivalent (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (f : C(X, Y)) (g : C(Y, X)),
    (g.comp f).Homotopic (ContinuousMap.id X) ∧ (f.comp g).Homotopic (ContinuousMap.id Y)

end PaperIV
