/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/CohenMacaulay/RegularSequence.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.TauCeti.Data.ENat.Monoid
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.CohenMacaulay.Basic
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.Module
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.KrullDimension.Regular
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.QuotSMulTop

@[expose] public section

section

universe u v

open IsLocalRing RingTheory.Sequence Ideal Pointwise

namespace Module.IsCohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- In a finite Cohen–Macaulay module over a Noetherian local ring, an element `x` with
`dim M ⧸ x M < dim M` is `M`-regular. Stacks, Lemma 10.103.3 (00N5), part (a), where the drop is
assumed to be exactly one. -/
@[stacks 00N5 "(a)"]
theorem isSMulRegular_of_supportDim_quotSMulTop_lt (h : IsCohenMacaulay R M) {x : R}
    (hx : supportDim R (QuotSMulTop x M) < supportDim R M) : IsSMulRegular M x := by
  by_contra hreg
  -- A zero divisor lies in an associated prime `p`.
  have hmem : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular R M]
    exact hreg
  obtain ⟨p, hp, hxp⟩ : ∃ p ∈ associatedPrimes R M, x ∈ p := by simpa using hmem
  have hp : IsAssociatedPrime p M := AssociatedPrimes.mem_iff.1 hp
  -- So `p` lies in the support of `M ⧸ x M`, which therefore has dimension `≥ dim R ⧸ p`.
  have hsupp : (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ support R (QuotSMulTop x M) := by
    rw [support_quotSMulTop]
    refine ⟨mem_support_iff_of_finite.2 ?_, by simpa using hxp⟩
    exact Submodule.annihilator_top (R := R) (M := M) ▸ hp.annihilator_le
  have hle : ringKrullDim (R ⧸ p) ≤ supportDim R (QuotSMulTop x M) := by
    rw [supportDim_eq_ringKrullDim_quotient_annihilator]
    exact ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective (mem_support_iff_of_finite.1 hsupp))
  -- By unmixedness `dim R ⧸ p = dim M`, so the dimension does not drop.
  exact (h.ringKrullDim_quotient_eq_supportDim hp ▸ hle).not_gt hx

/-- If `x` satisfies `dim M ⧸ x M < dim M` for a finite Cohen–Macaulay module `M` over a
Noetherian local ring, then `M ⧸ x M` is Cohen–Macaulay. Stacks, Lemma 10.103.3 (00N5),
part (b). -/
@[stacks 00N5 "(b)"]
theorem quotSMulTop (h : IsCohenMacaulay R M) {x : R}
    (hdim : supportDim R (QuotSMulTop x M) < supportDim R M) :
    IsCohenMacaulay R (QuotSMulTop x M) := by
  by_cases hx : x ∈ maximalIdeal R
  · exact (isCohenMacaulay_quotSMulTop_iff (h.isSMulRegular_of_supportDim_quotSMulTop_lt hdim)
      hx).2 h
  · have := QuotSMulTop.subsingleton_of_isUnit (M := M) (notMem_maximalIdeal.mp hx)
    exact isCohenMacaulay_of_subsingleton

/-- **Regular sequences in a Cohen–Macaulay module.** For a nonzero finite Cohen–Macaulay module
`M` over a Noetherian local ring, a sequence `r₁, …, rₙ` of elements of the maximal ideal is
`M`-regular if and only if `dim M ⧸ (r₁, …, rₙ) M + n = dim M`. Stacks, Proposition 10.103.4
(00N6). -/
@[stacks 00N6]
theorem isRegular_iff_supportDim_add_length_eq_supportDim [Nontrivial M]
    (h : IsCohenMacaulay R M) (rs : List R) (hrs : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    IsRegular M rs ↔
      supportDim R (M ⧸ ofList rs • (⊤ : Submodule R M)) + rs.length = supportDim R M := by
  refine ⟨supportDim_add_length_eq_supportDim_of_isRegular rs, fun hdim ↦ ?_⟩
  induction rs generalizing M with
  | nil => exact IsRegular.nil R M
  | cons x rs ih =>
    have hx : x ∈ maximalIdeal R := hrs x List.mem_cons_self
    have hrs' : ∀ r ∈ rs, r ∈ maximalIdeal R := fun r hr ↦ hrs r (List.mem_cons_of_mem x hr)
    -- Write `N = M ⧸ x M` and `a = dim N ⧸ (r₂, …, rₙ) N`, so that `a + (n - 1) + 1 = dim M`.
    rw [supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs),
      List.length_cons, Nat.cast_add_one, ← add_assoc] at hdim
    obtain ⟨k, hk⟩ := exists_supportDim_eq_natCast (R := R) (M := M)
    -- Each of `r₂, …, rₙ` drops the dimension by at most one, so `dim N ≤ a + (n - 1) < dim M`.
    have hlt : supportDim R (QuotSMulTop x M) < supportDim R M :=
      (supportDim_le_supportDim_quotient_add_length rs hrs').trans_lt
        (hk ▸ ENat.WithBot.lt_natCast_of_add_one_eq (hdim.trans hk))
    have reg := h.isSMulRegular_of_supportDim_quotSMulTop_lt hlt
    have := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
    -- Now `dim N + 1 = dim M`, and the induction hypothesis applies to `N`.
    rw [← supportDim_quotSMulTop_succ_eq_supportDim reg hx, ENat.WithBot.add_one_cancel] at hdim
    exact (isRegular_cons_iff M x rs).2 ⟨reg, ih (h.quotSMulTop hlt) hrs' hdim⟩

/-- **Systems of parameters are regular sequences.** Let `M` be a finite Cohen–Macaulay
module over a Noetherian local ring `(R, 𝔪)`; it is nonzero since its dimension is a length. A
sequence `r₁, …, rₙ` of `dim M` elements of `𝔪` such that `(r₁, …, rₙ) + Ann M` has radical `𝔪`
is `M`-regular. This is the case of
`isRegular_iff_supportDim_add_length_eq_supportDim` (Stacks, Proposition 10.103.4 (00N6)) in
which `M ⧸ (r₁, …, rₙ) M` is supported at the closed point, hence has dimension zero. -/
theorem isRegular_of_le_radical (h : IsCohenMacaulay R M) {rs : List R}
    (hrs : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (hrad : maximalIdeal R ≤ (ofList rs ⊔ annihilator R M).radical)
    (hlen : (rs.length : WithBot ℕ∞) = supportDim R M) : IsRegular M rs := by
  have : Nontrivial M := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hM
    rw [supportDim_eq_bot_of_subsingleton] at hlen
    exact WithBot.coe_ne_bot (by exact_mod_cast hlen)
  refine (h.isRegular_iff_supportDim_add_length_eq_supportDim rs hrs).2 ?_
  set N := M ⧸ ofList rs • (⊤ : Submodule R M)
  have hle : ofList rs ≤ maximalIdeal R := span_le.2 hrs
  have : Nontrivial N := Submodule.Quotient.nontrivial_iff.2
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (hle.trans (maximalIdeal_le_jacobson _))).symm
  have : Nontrivial (R ⧸ annihilator R N) :=
    Quotient.nontrivial_iff.2 (annihilator_eq_top_iff.not.2 (not_subsingleton N))
  -- Every prime containing the annihilator of `N` contains `rs` and `Ann M`, hence is `𝔪`.
  have hann : ofList rs ⊔ annihilator R M ≤ annihilator R N := sup_le
    (fun r hr ↦ mem_annihilator.2 fun n ↦ by
      induction n using Submodule.Quotient.induction_on with | H m => ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top)
    ((Submodule.mkQ _).annihilator_le_of_surjective (Submodule.mkQ_surjective _))
  have : Ring.KrullDimLE 0 (R ⧸ annihilator R N) :=
    krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun J hJ ↦ by
      have hJ' : maximalIdeal R ≤ J :=
        hrad.trans ((radical_mono (hann.trans hJ.1.2)).trans_eq hJ.1.1.radical)
      exact (maximalIdeal.isMaximal R).eq_of_le hJ.1.1.ne_top hJ' ▸ maximalIdeal.isMaximal R
  rw [supportDim_eq_ringKrullDim_quotient_annihilator,
    (ringKrullDimZero_iff_ringKrullDim_eq_zero).1 this, zero_add, hlen]

end Module.IsCohenMacaulay

namespace Module.IsCohenMacaulay

variable {R : Type*} {S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]

end Module.IsCohenMacaulay

namespace Module.IsCohenMacaulay

variable {R : Type*} {S : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S]
  [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]

end Module.IsCohenMacaulay

namespace Module.IsCohenMacaulay

variable {A B : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
  [IsIntegrallyClosed A] [CommRing B] [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]

end Module.IsCohenMacaulay

namespace TauCeti

variable {A B : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
  [IsIntegrallyClosed A] [CommRing B] [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]

end TauCeti
