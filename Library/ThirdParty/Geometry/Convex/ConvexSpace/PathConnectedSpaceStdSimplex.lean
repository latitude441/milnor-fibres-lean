/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Geometry/Convex/ConvexSpace/PathConnectedSpaceStdSimplex.lean). -/

public section

namespace Convexity.StdSimplex

/-- The `0`-th face of the standard `1`-simplex is its last vertex, of parameter `1`. -/
lemma homeomorphI_map_succAbove_zero (w : StdSimplex ℝ (Fin 1)) :
    homeomorphI (map (Fin.succAbove (0 : Fin 2)) w) = 1 := by
  simp [Subsingleton.elim w (single 0)]

/-- The `1`-st face of the standard `1`-simplex is its first vertex, of parameter `0`. -/
@[simp]
lemma homeomorphI_map_succAbove_one (w : StdSimplex ℝ (Fin 1)) :
    homeomorphI (map (Fin.succAbove (1 : Fin 2)) w) = 0 := by
  simp [Subsingleton.elim w (single 0)]

end Convexity.StdSimplex
