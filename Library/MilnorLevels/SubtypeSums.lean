/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootFixedOfCommute

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A finite sum over the elements with a property

HAND PROOF. The sum of `f` over the `Z` with `p(Z)` and `q(Z)` is the sum, over the finite subtype of `p`, of `f(Z)` where `q(Z)` holds and of `0` elsewhere. Compare the terms in the four cases of `p(Z)` and `q(Z)`.

FIDELITY. This is a support file; it states no printed result.
-/

namespace HXP2L1FAux

open P2L1F F1

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

variable [Fintype B]

variable {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ}
  {ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ}

section FiniteIncidence

variable {A : Type*} [PartialOrder A] (p : A → Prop)

local notation "Points" => {x : A // p x}

open Classical in
omit [PartialOrder A] in
private theorem sum_subtype_filter [Fintype Points] {R : Type*} [AddCommMonoid R]
    (q : A → Prop) [DecidablePred q] (f : A → R) :
    (∑ᶠ (Z) (_ : p Z ∧ q Z), f Z) = ∑ Z : Points, if q Z.1 then f Z.1 else 0 := by
  classical
  let g := fun Z : A => if q Z then f Z else 0
  change _ = ∑ Z : Points, g Z.1
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond (f := g)]
  apply finsum_congr
  intro Z
  by_cases hz : p Z <;> by_cases h : q Z <;> simp [g, hz, h]

end FiniteIncidence

end HXP2L1FAux
