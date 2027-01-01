/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace EarLimit

open scoped BigOperators

abbrev Edge := ℕ × ℕ

/-- Crossing of two chords of the same polygon, whose endpoints are sorted. -/
def Cross (e f : Edge) : Prop :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
  (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

end EarLimit
