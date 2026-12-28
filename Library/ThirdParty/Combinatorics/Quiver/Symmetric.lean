/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Symmetric

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Combinatorics/Quiver/Symmetric.lean). -/

public section

namespace Quiver.Path

universe u v

variable {V : Type u} [Quiver.{v} V] [HasReverse V]

/-- Reversing a path preserves its length. -/
@[simp]
theorem length_reverse {a b : V} (p : Path a b) : p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Path.reverse, Path.length_comp, ih, Nat.add_comm]

end Quiver.Path
