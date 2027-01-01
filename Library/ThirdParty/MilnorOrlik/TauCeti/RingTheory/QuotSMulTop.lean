/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/QuotSMulTop.lean.
module

public import Mathlib

@[expose] public section

section

open Function Pointwise

namespace Ideal

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

end Ideal

namespace QuotSMulTop

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Modulo a unit, every module is trivial: `x • ⊤ = ⊤` for a unit `x`. -/
theorem subsingleton_of_isUnit {x : R} (hx : IsUnit x) : Subsingleton (QuotSMulTop x M) :=
  Submodule.Quotient.subsingleton_iff.2 (Submodule.smul_eq_self_of_isUnit hx)

end QuotSMulTop

namespace Ideal

variable {R : Type*} [CommRing R] {K N M : Type*} [AddCommGroup K] [Module R K]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]

end Ideal

namespace LinearMap

variable {R : Type*} [CommSemiring R]
variable {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P} {r : R} {k : ℕ}

end LinearMap

namespace QuotSMulTop

variable {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]

end QuotSMulTop

namespace QuotSMulTop

variable {R : Type*} [CommRing R]

variable {A N : Type*} [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N] [Module R N]
  [IsScalarTower R A N]

end QuotSMulTop

