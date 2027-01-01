/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/RegularLocalRing/Basic.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.Ideal.Quotient.IsPrincipal
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.Regular
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.LocalRing.MaximalIdeal.Square

@[expose] public section

section

namespace TauCeti

universe u

open _root_.IsLocalRing Ideal Pointwise _root_.IsRegularLocalRing

variable {R : Type u} [CommRing R]

open TauCeti.IsLocalRing

namespace IsRegularLocalRing

variable [IsRegularLocalRing R]

/-- The induction step: for `x ∈ 𝔪 \ 𝔪²` outside every minimal prime, `R ⧸ (x)` is regular. -/
private lemma quotient_aux {x : R} (hxm : x ∈ maximalIdeal R) (hx : x ∉ maximalIdeal R ^ 2)
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    IsRegularLocalRing (R ⧸ span {x}) := by
  have : Nontrivial (R ⧸ span {x}) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ (span_singleton_le_iff_mem _).mpr hxm))
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (span {x})) Ideal.Quotient.mk_surjective
  apply of_spanFinrank_maximalIdeal_le
  have h₁ := spanFinrank_map_maximalIdeal_quotient_add_one_le
    (maximalIdeal R).fg_of_isNoetherianRing hxm hx
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h₁
  have h₂ :=
   ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
      hmin (by rwa [ringJacobson_eq_maximalIdeal R])
  rw [← spanFinrank_maximalIdeal (R := R)] at h₂
  obtain ⟨k, hk⟩ : ∃ k, (maximalIdeal R).spanFinrank = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk] at h₁ h₂
  rw [Nat.cast_succ, ENat.WithBot.add_one_cancel] at h₂
  rw [h₂]
  exact_mod_cast (by omega : (maximalIdeal (R ⧸ span {x})).spanFinrank ≤ k)

/-- A regular local ring of dimension `n` is a domain. -/
private theorem isDomain_of_ringKrullDim_eq (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R], ringKrullDim R = n → IsDomain R := by
  -- Induction on `n`: for `n > 0` pick `x ∈ 𝔪 \ 𝔪²` outside every minimal prime; then `R ⧸ (x)`
  -- is regular of dimension `n - 1`, hence a domain, so `(x)` is prime, and a minimal prime
  -- `P ⊆ (x)` satisfies `P = x P`, so `P = 0` by Nakayama's lemma.
  induction n with
  | zero =>
    intro R _ _ h
    have hm : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp
        (by exact_mod_cast (spanFinrank_maximalIdeal (R := R)).trans h)
    exact (isField_iff_maximalIdeal_eq.mpr hm).isDomain
  | succ n ih =>
    intro R _ _ h
    obtain ⟨x, hxm, hx, hmin⟩ :=
      exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := R)
        (by rw [h]; exact_mod_cast n.succ_pos)
    have := quotient_aux hxm hx hmin
    have hdim : ringKrullDim (R ⧸ span {x}) = n := by
      have := (
ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
        hmin (by rwa [ringJacobson_eq_maximalIdeal R]))
      rw [h, Nat.cast_succ, ENat.WithBot.add_one_cancel] at this
      exact this
    have hprime : (span {x}).IsPrime := (Quotient.isDomain_iff_prime (span {x})).mp (ih _ hdim)
    -- a minimal prime `P ⊆ (x)` satisfies `P = x P`, hence vanishes by Nakayama's lemma
    obtain ⟨P, hP, hPx⟩ := exists_minimalPrimes_le (bot_le : ⊥ ≤ span {x})
    have hPprime : P.IsPrime := IsMinimalPrime.isPrime hP
    have hP0 := hPprime.eq_bot_of_le_span_singleton P.fg_of_isNoetherianRing
      (by rwa [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) (hmin P hP) hPx
    have : (⊥ : Ideal R).IsPrime := hP0 ▸ hPprime
    exact IsDomain.of_bot_isPrime R

/-- **A regular local ring is an integral domain.** -/
@[stacks 00NP]
instance (priority := 100) isDomain : IsDomain R :=
  isDomain_of_ringKrullDim_eq _ R (spanFinrank_maximalIdeal (R := R)).symm

/-- If `R` is a regular local ring and `x ∈ 𝔪 \ 𝔪²`, then `R ⧸ (x)` is a regular local ring. -/
@[stacks 00NQ "second assertion, for one generator: the quotient is regular local"]
theorem quotient_span_singleton {x : R} (hxm : x ∈ maximalIdeal R)
    (hx : x ∉ maximalIdeal R ^ 2) : IsRegularLocalRing (R ⧸ span {x}) := by
  -- the only minimal prime of the domain `R` is `0`, and `x ≠ 0` as `x ∉ 𝔪²`
  refine quotient_aux hxm hx fun p hp hxp ↦ hx ?_
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp
  have hx0 : x = 0 := by simpa [hp] using hxp
  rw [hx0]
  exact zero_mem _

/-- If `R` is a regular local ring and `x ∈ 𝔪` is nonzero with `R ⧸ (x)` regular, then the
maximal ideal of `R ⧸ (x)` needs exactly one generator fewer than `𝔪`. -/
theorem spanFinrank_maximalIdeal_quotient_span_singleton_add_one {x : R}
    (hx0 : x ≠ 0) [IsRegularLocalRing (R ⧸ span {x})] :
    (maximalIdeal (R ⧸ span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  have hxm : x ∈ maximalIdeal R :=
    le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance) (mem_span_singleton_self x)
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx0) hxm
  rw [← spanFinrank_maximalIdeal (R := R ⧸ span {x}), ← spanFinrank_maximalIdeal (R := R)] at hdim
  exact_mod_cast hdim

end IsRegularLocalRing

namespace IsRegularRing

variable [IsRegularRing R] (M : Submonoid R)

end IsRegularRing

end TauCeti
