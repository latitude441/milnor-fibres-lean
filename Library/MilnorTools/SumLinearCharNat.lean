/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Weighted monomial groups and the algebra of the commuting maps

HAND PROOF. The file has definitions and short checks. `WeightedDiag` is the group of the `a ∈ (ℤ/r)^d` with `∑ b_i a_i = 0` mod `p`; it is closed under sums and negatives, because the condition is linear. `WeightStab` is the group of the permutations `s` with `b_(s i) = b_i`. Such an `s` acts by `(s a)_i = a_(s⁻¹ i)`; the condition is kept, because the sum is only put in another order and `b` does not change (`coordFun`). So `coordAct` is an action by automorphisms, and `WMon` is the semidirect product; it is finite, because both factors are finite. `commutant` is the algebra of the linear maps that commute with all `ρ(g)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset Equiv

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset Equiv

namespace N3CANC

/-- Weighted diagonal subgroup `D_b` of `(Z/r)^d`: `∑ b_i a_i = 0 (mod p)`. -/
def WeightedDiag (r p d : ℕ) (hp : p ∣ r) (b : Fin d → ℤ) : AddSubgroup (Fin d → ZMod r) where
  carrier := {a | ∑ i, (b i : ZMod p) * ZMod.castHom hp (ZMod p) (a i) = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp only [Pi.neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib, hx, neg_zero]

/-- Young stabilizer `S_b` of the integer weight tuple `b`. -/
def WeightStab (d : ℕ) (b : Fin d → ℤ) : Subgroup (Perm (Fin d)) where
  carrier := {s | ∀ i, b (s i) = b i}
  mul_mem' {s t} hs ht i := by rw [Perm.mul_apply, hs, ht]
  one_mem' _ := rfl
  inv_mem' {s} hs i := by have := hs (s⁻¹ i); simpa using this.symm

theorem mem_WeightedDiag {r p d : ℕ} {hp : p ∣ r} {b : Fin d → ℤ} {a : Fin d → ZMod r} :
    a ∈ WeightedDiag r p d hp b ↔ ∑ i, (b i : ZMod p) * ZMod.castHom hp (ZMod p) (a i) = 0 :=
  Iff.rfl

/-- `(s • a)_i = a_(s⁻¹ i)` on `D_b` -/
def coordFun (r p d : ℕ) (hp : p ∣ r) (b : Fin d → ℤ) (s : WeightStab d b)
    (a : WeightedDiag r p d hp b) : WeightedDiag r p d hp b :=
  ⟨fun i => a.1 (s.1.symm i), by
    rw [mem_WeightedDiag, ← Equiv.sum_comp s.1]
    simp only [Equiv.symm_apply_apply]
    rw [← mem_WeightedDiag.1 a.2]
    exact Finset.sum_congr rfl fun i _ => by rw [s.2 i]⟩

/-- Coordinate permutation action `(s • a)_i = a_(s⁻¹ i)` of `S_b` on `D_b`. -/
def coordAct (r p d : ℕ) (hp : p ∣ r) (b : Fin d → ℤ) :
    WeightStab d b →* MulAut (Multiplicative (WeightedDiag r p d hp b)) where
  toFun s := AddEquiv.toMultiplicative
    { toFun := coordFun r p d hp b s
      invFun := coordFun r p d hp b s⁻¹
      left_inv := fun a => by
        apply Subtype.ext; funext i
        refine congrArg a.1 ?_
        change s.1.symm (s.1.symm.symm i) = i
        simp
      right_inv := fun a => by
        apply Subtype.ext; funext i
        refine congrArg a.1 ?_
        change s.1.symm.symm (s.1.symm i) = i
        simp
      map_add' := fun a a' => rfl }
  map_one' := rfl
  map_mul' s t := rfl

/-- The weighted monomial group `N = D_b ⋊ S_b`. -/
abbrev WMon (r p d : ℕ) (hp : p ∣ r) (b : Fin d → ℤ) : Type :=
  Multiplicative (WeightedDiag r p d hp b) ⋊[coordAct r p d hp b] WeightStab d b

instance (r p d : ℕ) [NeZero r] (hp : p ∣ r) (b : Fin d → ℤ) : Finite (WMon r p d hp b) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

end N3CANC

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset

open scoped Matrix

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset

open scoped Matrix Quaternion

namespace N3CANC

/-- The endomorphism algebra `End_{ℝ[G]}(M)` of a real representation, as the algebra of the
linear maps that commute with the group. -/
abbrev commutant {k : Type*} [CommSemiring k] {G : Type*} [Monoid G] {M : Type*} [AddCommMonoid M] [Module k M]
    (ρ : Representation k G M) : Subalgebra k (Module.End k M) :=
  Subalgebra.centralizer k (Set.range ρ)

end N3CANC
