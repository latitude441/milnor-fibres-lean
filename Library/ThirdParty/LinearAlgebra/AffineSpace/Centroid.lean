/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/LinearAlgebra/AffineSpace/Centroid.lean). -/

public section

namespace Finset

variable (k : Type*) {V P ι : Type*} [DivisionRing k] [CharZero k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] {s : Finset ι} {p : ι → P}

/-- The vector from any point to the centroid of a nonempty family is the average of the vectors
from that point to the members of the family. -/
theorem centroid_vsub_eq_smul_sum_vsub (hs : s.Nonempty) (q : P) :
    s.centroid k p -ᵥ q = (#s : k)⁻¹ • ∑ i ∈ s, (p i -ᵥ q) := by
  rw [s.centroid_vsub_const k hs, centroid_def,
    affineCombination_eq_linear_combination (hw := s.sum_centroidWeights_eq_one_of_nonempty k hs)]
  simp [smul_sum]

end Finset
