/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/Algebra/DirectSum/FiniteSupport.lean.
module

public import Mathlib

@[expose] public section

section

open scoped DirectSum

namespace TauCeti

universe u v w

variable {ι : Type v} [DecidableEq ι]

section Restriction

variable {R : Type u} [Semiring R] (M : ι → Type w)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- **Restricting a direct sum to the indices satisfying a predicate.**  If every summand at an
index outside `p` is trivial, then `⨁ i, M i` is the direct sum of the summands indexed by the
subtype `{i // p i}`. -/
def DirectSum.restrictSubtypeLinearEquiv (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i, ¬ p i → Subsingleton (M i)) :
    (⨁ i, M i) ≃ₗ[R] ⨁ i : {i // p i}, M i :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule R ι _ fun i ↦
      if h : p i then DirectSum.lof R {i // p i} (fun j ↦ M j) ⟨i, h⟩ else 0)
    (DirectSum.toModule R {i // p i} _ fun i ↦ DirectSum.lof R ι M i)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
      simp [i.2])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
      by_cases h : p i
      · simp [h]
      · have := hp i h
        simp [Subsingleton.elim x 0])

/-- **Restricting a direct sum to a finite set of indices.**  If every summand outside a finite
set `s` is trivial, then `⨁ i, M i` is the direct sum of the summands indexed by `s`.  This is
`TauCeti.DirectSum.restrictSubtypeLinearEquiv` for membership in `s`. -/
def DirectSum.restrictLinearEquiv (s : Finset ι) (hs : ∀ i ∉ s, Subsingleton (M i)) :
    (⨁ i, M i) ≃ₗ[R] ⨁ i : s, M i :=
  DirectSum.restrictSubtypeLinearEquiv M (· ∈ s) hs

omit [DecidableEq ι] in
/-- **The dimension of a direct sum with finitely many nonzero summands.**  Unlike
`Module.finrank_directSum`, the index type here may be infinite; what is asked instead is a finite
set of finite free summands outside which the summands are trivial. -/
theorem finrank_directSum_eq_sum [StrongRankCondition R] (s : Finset ι)
    [∀ i : s, Module.Free R (M i)] [∀ i : s, Module.Finite R (M i)]
    (hs : ∀ i ∉ s, Subsingleton (M i)) :
    Module.finrank R (⨁ i, M i) = ∑ i ∈ s, Module.finrank R (M i) := by
  classical
  rw [(DirectSum.restrictLinearEquiv M s hs).finrank_eq, Module.finrank_directSum,
    Finset.sum_coe_sort s fun i ↦ Module.finrank R (M i)]

end Restriction

end TauCeti
