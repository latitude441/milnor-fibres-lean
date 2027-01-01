/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/CohenMacaulay/Basic.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.Depth.Basic
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.Module

@[expose] public section

section

universe u v w

open IsLocalRing RingTheory.Sequence Pointwise

namespace Module

variable (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R]
  (M : Type v) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` over a local ring `R` is *Cohen–Macaulay* if it is zero or its depth equals
the dimension of its support. This is meant for finite modules over a Noetherian local ring, where
the depth never exceeds the dimension of the support. Stacks, Definition 10.103.1 (00N3). -/
@[stacks 00N3]
def IsCohenMacaulay : Prop :=
  Subsingleton M ∨ (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M

/-- Unfolds `Module.IsCohenMacaulay`. -/
theorem isCohenMacaulay_iff : IsCohenMacaulay R M ↔
    Subsingleton M ∨ (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M :=
  Iff.rfl

variable {R M}

/-- The zero module is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_subsingleton [Subsingleton M] : IsCohenMacaulay R M :=
  Or.inl ‹_›

/-- A nonzero module is Cohen–Macaulay if and only if its depth equals the dimension of its
support. -/
theorem isCohenMacaulay_iff_depth_eq [Nontrivial M] :
    IsCohenMacaulay R M ↔ (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M := by
  rw [isCohenMacaulay_iff, or_iff_right (not_subsingleton M)]

/-- The depth of a nonzero Cohen–Macaulay module equals the dimension of its support. -/
theorem IsCohenMacaulay.depth_eq [Nontrivial M] (h : IsCohenMacaulay R M) :
    (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M :=
  isCohenMacaulay_iff_depth_eq.1 h

end Module

namespace LinearEquiv

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R] [Small.{w} R]
  {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]

end LinearEquiv

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

end RingEquiv

namespace Module

variable {R : Type u} {T : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing T] [IsLocalRing T] [Algebra R T]

end Module

namespace IsLocalization.AtPrime

variable {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime]
  (B : Type v) [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalization.AtPrime B p]

end IsLocalization.AtPrime

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- For an `M`-regular element `x` of the maximal ideal, `M ⧸ x M` is Cohen–Macaulay if and only if
`M` is. Stacks, Lemma 10.103.5 (0C6G). -/
@[stacks 0C6G]
theorem isCohenMacaulay_quotSMulTop_iff {x : R} (reg : IsSMulRegular M x)
    (hx : x ∈ maximalIdeal R) : IsCohenMacaulay R (QuotSMulTop x M) ↔ IsCohenMacaulay R M := by
  cases subsingleton_or_nontrivial M
  · exact iff_of_true isCohenMacaulay_of_subsingleton isCohenMacaulay_of_subsingleton
  have := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  rw [isCohenMacaulay_iff_depth_eq, isCohenMacaulay_iff_depth_eq,
    ← depth_quotSMulTop_succ_eq_depth reg hx, ← supportDim_quotSMulTop_succ_eq_supportDim reg hx,
    WithBot.coe_add, WithBot.coe_one, ENat.WithBot.add_one_cancel]

/-- Over a Noetherian local ring, the quotient by an associated prime of a Cohen–Macaulay module
has the dimension of the support of the module. Stacks, Lemma 10.103.7 (0BUS); H. Matsumura,
*Commutative Ring Theory*, Theorem 17.3 (i). -/
@[stacks 0BUS]
theorem IsCohenMacaulay.ringKrullDim_quotient_eq_supportDim (h : IsCohenMacaulay R M)
    {p : Ideal R} (hp : IsAssociatedPrime p M) : ringKrullDim (R ⧸ p) = supportDim R M := by
  have : Nontrivial M :=
    not_subsingleton_iff_nontrivial.1 fun _ ↦ not_isAssociatedPrime_of_subsingleton hp
  exact le_antisymm hp.ringKrullDim_quotient_le_supportDim
    (h.depth_eq ▸ depth_le_ringKrullDim_quotient_of_isAssociatedPrime hp)

end Module

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]

end Module
