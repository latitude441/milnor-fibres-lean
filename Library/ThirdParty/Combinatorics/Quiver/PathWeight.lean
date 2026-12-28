/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Weight

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Combinatorics/Quiver/PathWeight.lean). -/

public section

namespace TauCeti

universe u v

variable {V : Type u} [Quiver.{v} V] {M : Type*} [AddMonoid M]

/-- **A constant weight counts arrows**: with every arrow of weight `c`, a path has weight
`p.length • c`. -/
@[simp]
theorem _root_.Quiver.Path.addWeight_const (c : M) {a b : V} (p : Quiver.Path a b) :
    p.addWeight (fun _ => c) = p.length • c := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih, succ_nsmul]

variable {W : Type*} [Quiver W]

/-- **Pushing a path pulls back its arrow weight**: the weight of the image path is the sum of the
image-arrow weights along the original path. -/
@[simp]
theorem _root_.Prefunctor.addWeight_mapPath (φ : V ⥤q W)
    (wt : ∀ {a b : W}, (a ⟶ b) → M) {a b : V} (p : Quiver.Path a b) :
    (φ.mapPath p).addWeight wt = p.addWeight fun e => wt (φ.map e) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

end TauCeti
