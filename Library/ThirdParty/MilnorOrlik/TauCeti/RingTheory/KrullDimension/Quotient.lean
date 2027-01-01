/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/KrullDimension/Quotient.lean.
module

public import Mathlib

@[expose] public section

section

namespace Ideal

open PrimeSpectrum

variable {R : Type*} [CommRing R]

end Ideal

namespace TauCeti

variable {R : Type*} [CommRing R]

variable (R)

variable {R}

/-- If `p ⊊ q` with `p` prime, then `ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p)`. -/
theorem ringKrullDim_quotient_add_one_le_of_lt {p q : Ideal R} [p.IsPrime] (h : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  obtain ⟨x, hxq, hxp⟩ := IsConcreteLE.exists_of_lt h
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h.le)
    (Ideal.Quotient.factor_surjective h.le) (r := Ideal.Quotient.mk p x)
    (mem_nonZeroDivisors_of_ne_zero ?_) ?_
  · rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

end TauCeti

namespace Ideal

variable {R : Type*} [CommRing R]

end Ideal

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

end PrimeSpectrum

namespace Ideal

variable {R : Type*} [CommRing R]

end Ideal
