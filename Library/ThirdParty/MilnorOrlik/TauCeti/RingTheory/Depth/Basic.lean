/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/Depth/Basic.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.Quotient
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.Regular

@[expose] public section

section

universe u v w t

open IsLocalRing RingTheory.Sequence Pointwise

/-- Over a local ring, every element of an `M`-regular sequence lies in the maximal ideal. -/
theorem RingTheory.Sequence.IsRegular.mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {rs : List R} (reg : IsRegular M rs) {r : R}
    (hr : r ∈ rs) : r ∈ maximalIdeal R := by
  by_contra h
  refine reg.top_ne_smul ?_
  rw [Ideal.eq_top_of_isUnit_mem (Ideal.ofList rs) (Ideal.subset_span hr)
    (notMem_maximalIdeal.1 h), Submodule.top_smul]

namespace ModuleCat

open CategoryTheory Abelian

variable {R : Type u} [CommRing R] [Small.{v} R]

end ModuleCat

namespace Ideal

section Exact

variable {R : Type u} [CommRing R] (I : Ideal R)
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

end Exact

end Ideal

namespace IsLocalRing

section Exact

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

end Exact

section Free

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]

end Free

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- The depth of a finite nonzero module `M` over a Noetherian local ring is at most the dimension
of its support. Stacks, Lemma 10.72.3 (00LK). -/
@[stacks 00LK]
theorem depth_le_supportDim [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M] :
    (depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ Module.supportDim R M := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 (Module.supportDim_ne_bot_of_nontrivial R M)
  rw [← hd, WithBot.coe_le_coe, depth_eq_sSup_length_isRegular]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, -, rfl⟩
  exact WithBot.coe_le_coe.1 (hd ▸ reg.length_le_supportDim)

/-- Dividing a module `M` by an `M`-regular element `x` lowers the depth by at most one. No
finiteness or Noetherian hypothesis is needed. -/
theorem depth_le_depth_quotSMulTop_succ {x : R} (reg : IsSMulRegular M x) :
    depth (ModuleCat.of R M) ≤ depth (ModuleCat.of R (QuotSMulTop x M)) + 1 := by
  have h := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) _
    (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) reg)
  -- The long exact `Ext` sequence of `0 → M → M → M ⧸ x M → 0`; unfolding `smulShortComplex`
  -- exposes its three objects.
  simp only [ModuleCat.smulShortComplex] at h
  rw [min_eq_right tsub_le_self] at h
  exact tsub_le_iff_right.1 h

/-- Dividing a finite module `M` over a Noetherian local ring by an `M`-regular element `x` of the
maximal ideal lowers the depth by exactly one. -/
theorem depth_quotSMulTop_succ_eq_depth [IsNoetherianRing R] [Module.Finite R M]
    {x : R} (reg : IsSMulRegular M x) (hx : x ∈ maximalIdeal R) :
    depth (ModuleCat.of R (QuotSMulTop x M)) + 1 = depth (ModuleCat.of R M) := by
  refine le_antisymm ?_ (depth_le_depth_quotSMulTop_succ reg)
  cases subsingleton_or_nontrivial M
  · rw [depth_eq_top_of_subsingleton (ModuleCat.of R M)]
    exact le_top
  have := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  -- Prepending `x` to an `(M ⧸ x M)`-regular sequence gives an `M`-regular sequence.
  rw [depth_eq_sSup_length_isRegular, depth_eq_sSup_length_isRegular]
  refine (ENat.sSup_add ?_).trans_le (iSup₂_le ?_)
  · exact ⟨_, [], IsRegular.nil R _, by simp, rfl⟩
  · rintro _ ⟨rs, reg', mem, rfl⟩
    exact le_sSup ⟨x :: rs, reg'.cons reg, List.forall_mem_cons.2 ⟨hx, mem⟩, by simp⟩

omit [Small.{v} R] in
/-- The length of an `M`-regular sequence is at most `dim (R ⧸ p)` for every associated prime `p`
of `M`. -/
private theorem length_le_ringKrullDim_quotient_of_isRegular [IsNoetherianRing R]
    [Module.Finite R M] {rs : List R} (reg : IsRegular M rs) {p : Ideal R}
    (hp : IsAssociatedPrime p M) : (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs generalizing M p with
  | nil =>
    have := hp.isPrime
    simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)
  | cons x rs ih =>
    obtain ⟨hx, hrs⟩ := (isRegular_cons_iff M x rs).1 reg
    -- `p` lies in an associated prime `q` of `M ⧸ x M`. As `x` kills `M ⧸ x M` but is
    -- `M`-regular, `x ∈ q ∖ p`, so `dim (R ⧸ q) + 1 ≤ dim (R ⧸ p)`.
    obtain ⟨q, hq, hpq⟩ := hp.exists_le_isAssociatedPrime_quotSMulTop hx
      (maximalIdeal_le_jacobson _ (reg.mem_maximalIdeal List.mem_cons_self))
    have hxq : x ∈ q := hq.annihilator_le <| by
      rw [Submodule.annihilator_top]
      exact QuotSMulTop.mem_annihilator M x
    have hxp : x ∉ p := fun hxp ↦ by
      have hmem : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := Set.mem_biUnion hp hxp
      rw [biUnion_associatedPrimes_eq_compl_regular R M] at hmem
      exact hmem hx
    have := hp.isPrime
    calc ((x :: rs).length : WithBot ℕ∞) = rs.length + 1 := by simp
      _ ≤ ringKrullDim (R ⧸ q) + 1 := by gcongr; exact ih hrs hq
      _ ≤ ringKrullDim (R ⧸ p) := TauCeti.ringKrullDim_quotient_add_one_le_of_lt <|
        lt_of_le_of_ne hpq fun h ↦ hxp (h ▸ hxq)

/-- The depth of a finite module `M` over a Noetherian local ring is at most `dim (R ⧸ p)` for
every associated prime `p` of `M`. H. Matsumura, *Commutative Ring Theory*, Theorem 17.2. -/
theorem depth_le_ringKrullDim_quotient_of_isAssociatedPrime [IsNoetherianRing R]
    [Module.Finite R M] {p : Ideal R} (hp : IsAssociatedPrime p M) :
    (depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have : Nontrivial M :=
    not_subsingleton_iff_nontrivial.1 fun _ ↦ not_isAssociatedPrime_of_subsingleton hp
  have := hp.isPrime
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 <|
    ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p))
  rw [← hd, WithBot.coe_le_coe, depth_eq_sSup_length_isRegular]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, -, rfl⟩
  exact WithBot.coe_le_coe.1 (hd ▸ length_le_ringKrullDim_quotient_of_isRegular reg hp)

end IsLocalRing

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

end RingEquiv

namespace TauCeti

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]

open Module

end TauCeti
