/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace FCHSIX

open MvPolynomial

section Graded

variable {V : Type} [Fintype V] {k : Type} [Field k]

instance (d : ℕ) : FiniteDimensional k (homogeneousSubmodule V k d) := by
  have : homogeneousSubmodule V k d ≤ restrictTotalDegree V k d := by
    intro f hf
    rw [mem_restrictTotalDegree]
    exact hf.totalDegree_le
  exact Submodule.finiteDimensional_of_le this

end Graded

end FCHSIX
