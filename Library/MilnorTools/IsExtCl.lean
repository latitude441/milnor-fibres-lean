/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OrientBelongs
public import Mathlib.CategoryTheory.Triangulated.Triangulated

@[expose] public section

namespace SMCD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u w

section Defs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w}

/-- the smallest class that has P and the zero objects and is closed under extensions (so also under isomorphism) -/
inductive ExtCl (P : C → Prop) : C → Prop
  | zero {E} : IsZero E → ExtCl P E
  | base {E} : P E → ExtCl P E
  | step {A E D} (f : A ⟶ E) (g : E ⟶ D) (h : D ⟶ A⟦(1:ℤ)⟧) : Triangle.mk f g h ∈ distTriang C → ExtCl P A → ExtCl P D → ExtCl P E

/-- the class U_X[m]: extensions of the shifts X_i[n], n ≥ m.  U_X = Up X 0 -/
def Up (X : B → C) (m : ℤ) : C → Prop := ExtCl fun E => ∃ i, ∃ n ≥ m, Nonempty (E ≅ (X i)⟦n⟧)

/-- the heart H_X: extensions of the X_i -/
def Hrt (X : B → C) : C → Prop := ExtCl fun E => ∃ i, Nonempty (E ≅ X i)

/-- "Extension class": a class of objects with `ExtCl U = U` -/
def IsExtCl (U : C → Prop) : Prop := ∀ E, ExtCl U E ↔ U E

/-- "The interval of X": the collections `Y` with `Up X 1 ⊆ Up Y 0 ⊆ Up X 0` -/
def Itv (X Y : B → C) : Prop := (∀ E, Up X 1 E → Up Y 0 E) ∧ ∀ E, Up Y 0 E → Up X 0 E

/-- the class `U_σ` of a stability condition: the objects with all HN phases `≥ 0` -/
def Uc (σ : VIII10C.CatStab.Cond C) (E : C) : Prop := ∃ l, VIII10C.CatStab.HN σ.P E l ∧ ∀ p ∈ l, 0 ≤ p.1

variable [Linear ℂ C]

/-- simple-minded collection -/
structure SMC (X : B → C) : Prop where
  neg  : ∀ i j, ∀ m < (0:ℤ), ∀ f : X i ⟶ (X j)⟦m⟧, f = 0
  orth : ∀ i j, i ≠ j → ∀ f : X i ⟶ X j, f = 0
  one  : ∀ i, Module.finrank ℂ (X i ⟶ X i) = 1
  gen  : ∀ E, ∃ m, Up X m E

/-- forward tilt at k (the simple X_k goes to X_k[1]; U gets smaller) -/
def Fwd (X : B → C) (k : B) (Y : B → C) : Prop := Nonempty (Y k ≅ (X k)⟦(1:ℤ)⟧) ∧ ∀ j ≠ k,
  ((∀ f : X j ⟶ (X k)⟦(1:ℤ)⟧, f = 0) ∧ Nonempty (Y j ≅ X j)) ∨ (Module.finrank ℂ (X j ⟶ (X k)⟦(1:ℤ)⟧) = 1 ∧
   ∃ (a : X k ⟶ Y j) (b : Y j ⟶ X j) (c : X j ⟶ (X k)⟦(1:ℤ)⟧), c ≠ 0 ∧ Triangle.mk a b c ∈ distTriang C)

/-- backward tilt at k (X_k goes to X_k[-1]; U gets larger) -/
def Bwd (X : B → C) (k : B) (Y : B → C) : Prop := Nonempty (Y k ≅ (X k)⟦(-1:ℤ)⟧) ∧ ∀ j ≠ k,
  ((∀ f : X k ⟶ (X j)⟦(1:ℤ)⟧, f = 0) ∧ Nonempty (Y j ≅ X j)) ∨ (Module.finrank ℂ (X k ⟶ (X j)⟦(1:ℤ)⟧) = 1 ∧
   ∃ (a : X j ⟶ Y j) (b : Y j ⟶ X k) (c : X k ⟶ (X j)⟦(1:ℤ)⟧), c ≠ 0 ∧ Triangle.mk a b c ∈ distTriang C)

/-- "no loop, no 2-cycle, at most one arrow", and each X_i is 3-spherical -/
def Good (X : B → C) : Prop := SMC X ∧ (∀ i, ∀ m : ℤ, Module.finrank ℂ (X i ⟶ (X i)⟦m⟧) = if m = 0 ∨ m = 3 then 1 else 0) ∧
  ∀ i j, i ≠ j → Module.finrank ℂ (X i ⟶ (X j)⟦(1:ℤ)⟧) + Module.finrank ℂ (X j ⟶ (X i)⟦(1:ℤ)⟧) ≤ 1

/-- reachable from S by simple tilts -/
inductive Rch (S : B → C) : (B → C) → Prop
  | base {X} : (∀ i, Nonempty (X i ≅ S i)) → Rch S X
  | fwd {X Y k} : Rch S X → Fwd X k Y → Rch S Y
  | bwd {X Y k} : Rch S X → Bwd X k Y → Rch S Y

/-- the matrix v_X(i,j) = χ(X_i, X_j) of a Good collection -/
noncomputable def vM (X : B → C) (i j : B) : ℤ := Module.finrank ℂ (X j ⟶ (X i)⟦(1:ℤ)⟧) - Module.finrank ℂ (X i ⟶ (X j)⟦(1:ℤ)⟧)

end Defs

end SMCD
