/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/PowerSeries/Trunc.lean.
module

public import Mathlib

@[expose] public section

section

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- A power series whose coefficients vanish from degree `m` on is its `m`-truncation. -/
theorem coe_trunc_eq_self_of_coeff_eq_zero {m : ℕ} {φ : R⟦X⟧} (h : ∀ n, m ≤ n → coeff n φ = 0) :
    (trunc m φ : R⟦X⟧) = φ := by
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hn
  exacts [rfl, (h n (not_lt.mp hn)).symm]

end Semiring

section Ring

variable {R : Type*} [Ring R]

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

end CommRing

section Field

variable {k : Type*} [Field k]

end Field

section Expansion

variable {k A S K : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring S] [CommSemiring K]
  [Algebra k A] [Algebra A S] [Algebra k K]

end Expansion

end PowerSeries

