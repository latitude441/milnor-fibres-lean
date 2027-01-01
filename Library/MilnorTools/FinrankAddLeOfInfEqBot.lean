/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace RSV2

open scoped InnerProductSpace

/-- The fixed space `Fix(w) = ker(w - 1)`. -/
def fixSp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V :=
  LinearMap.ker (w.toLinearEquiv.toLinearMap - 1)

end RSV2
