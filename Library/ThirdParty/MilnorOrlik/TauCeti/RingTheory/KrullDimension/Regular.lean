/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/KrullDimension/Regular.lean.
module

public import Mathlib

@[expose] public section

section

namespace TauCeti

open Ideal Pointwise _root_.IsLocalRing

/-- In a Noetherian ring, for `x` in the Jacobson radical outside every minimal prime,
`dim R ⧸ (x) + 1 = dim R`. -/
@[stacks 0B52 "the equality case"]
theorem
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
    {R : Type*} [CommRing R] [IsNoetherianRing R] {x : R}
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) (hx : x ∈ Ring.jacobson R) :
    ringKrullDim (R ⧸ span {x}) + 1 = ringKrullDim R := by
  have h : span {x} = x • (⊤ : Ideal R) := by simp [← Submodule.ideal_span_singleton_smul]
  have hann : Module.annihilator R R = ⊥ :=
    Module.annihilator_eq_bot.mpr ((faithfulSMul_iff_algebraMap_injective R R).mpr fun _ _ h ↦ h)
  rw [ringKrullDim_eq_of_ringEquiv (quotientEquivAlgOfEq R h).toRingEquiv,
    ← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
  exact Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_jacobson
    (by rwa [hann]) ((Module.annihilator R R).ringJacobson_le_jacobson hx)

end TauCeti

namespace Module

open Ideal Pointwise _root_.IsLocalRing

/-- Over a Noetherian ring, dividing a finite module `M` by elements `r₁, …, rₙ` of the Jacobson
radical of its annihilator lowers the dimension of its support by at most `n`:
`dim M ≤ dim M ⧸ (r₁, …, rₙ) M + n`. -/
@[stacks 0B52 "the second inequality, iterated"]
theorem supportDim_le_supportDim_quotient_add_length_of_mem_jacobson {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hrs : ∀ r ∈ rs, r ∈ (annihilator R M).jacobson) :
    supportDim R M ≤ supportDim R (M ⧸ ofList rs • (⊤ : Submodule R M)) + rs.length := by
  induction rs generalizing M with
  | nil =>
    rw [ofList_nil, Submodule.bot_smul]
    simpa using (supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)).ge
  | cons x rs ih =>
    rw [supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs),
      List.length_cons, Nat.cast_add_one, ← add_assoc]
    refine (supportDim_le_supportDim_quotSMulTop_succ_of_mem_jacobson
      (hrs x List.mem_cons_self)).trans ?_
    gcongr
    -- The annihilator only grows on passing to the quotient `M ⧸ x M`.
    have hann : annihilator R M ≤ annihilator R (QuotSMulTop x M) :=
      LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)
    exact ih fun r hr ↦ jacobson_mono hann (hrs r (List.mem_cons_of_mem x hr))

/-- Over a Noetherian local ring, dividing a finite module by `r₁, …, rₙ ∈ 𝔪` lowers the dimension
of its support by at most `n`: `dim M ≤ dim M ⧸ (r₁, …, rₙ) M + n`. -/
@[stacks 0B52 "the second inequality, iterated"]
theorem supportDim_le_supportDim_quotient_add_length {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hrs : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    supportDim R M ≤ supportDim R (M ⧸ ofList rs • (⊤ : Submodule R M)) + rs.length :=
  supportDim_le_supportDim_quotient_add_length_of_mem_jacobson rs
    fun r hr ↦ maximalIdeal_le_jacobson _ (hrs r hr)

end Module

namespace RingTheory.Sequence

/-- Over any commutative ring, the length of an `M`-regular sequence on a finite module `M` is at
most the dimension of the support of `M`. -/
theorem IsRegular.length_le_supportDim {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {rs : List R} (reg : IsRegular M rs) :
    (rs.length : WithBot ℕ∞) ≤ Module.supportDim R M := by
  induction rs generalizing M with
  | nil =>
    have := reg.nontrivial
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 (Module.supportDim_ne_bot_of_nontrivial R M)
    rw [← he]
    simp
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isRegular_cons_iff M r rs).1 reg
    have h2 := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes (M := M)
      (fun _ ↦ hr.notMem_of_mem_minimalPrimes)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (by gcongr; exact ih hrs : (rs.length : WithBot ℕ∞) + 1 ≤ _ + 1).trans h2

end RingTheory.Sequence
