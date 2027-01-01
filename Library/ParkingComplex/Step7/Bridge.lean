/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step7.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorBase.CoxeterGroups.ParabolicCosets

@[expose] public section

/-!
# Minimal representatives, the longest element and alternating words

HAND PROOF. The file connects definitions of this folder with those of an earlier one. Parabolic subgroups and minimal coset representatives are the
same in both, by definition. An element `u` is of least length in `W_J u` exactly when `u⁻¹` is of least length in `u⁻¹ W_J`, because an element and
its inverse have the same length. The longest element and the opposition are defined by a choice, so they have their defining property as soon as some
element has it. The alternating word `x y x ...` with `2k` letters is `(x y)^k`, and with `2k + 1` letters it is `x (y x)^k`, by induction on `k`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F7.Bridge

open F1

open DoubleCoset

attribute [local instance high] Finset.decidableDforallFinset

section Coxeter

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem parabolic_eq_port (cs : CoxeterSystem M W) (J : Set B) :
    parabolic cs J = F2.CoxParabolic.parabolic cs J := rfl

theorem isMinRep_iff_port (cs : CoxeterSystem M W) (J : Set B) (u : W) :
    IsMinRep cs J u ↔ F2.CoxParabolic.IsMinimalCosetRep cs J u := Iff.rfl

/-- Minimal in `W_J u` iff `u⁻¹` is minimal in `u⁻¹ W_J` (FaithfulKernel K2, copied). -/
theorem isMinRepLeft_iff_inv (cs : CoxeterSystem M W) (J : Set B) (u : W) :
    IsMinRepLeft cs J u ↔ IsMinRep cs J u⁻¹ := by
  constructor
  · intro h v hv
    rw [cs.length_inv, ← cs.length_inv (u⁻¹ * v), mul_inv_rev, inv_inv]
    exact h v⁻¹ (inv_mem hv)
  · intro h v hv
    have h' := h v⁻¹ (inv_mem hv)
    rw [cs.length_inv, ← cs.length_inv (u⁻¹ * v⁻¹), mul_inv_rev] at h'
    simpa only [inv_inv] using h'

/-- `longest cs K` meets its defining predicate whenever some element does (always, for finite `W_K`). -/
theorem longest_spec_of_exists (cs : CoxeterSystem M W) (K : Set B)
    (h : ∃ u : W, u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u) :
    longest cs K ∈ parabolic cs K ∧
      ∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K) :=
  Classical.epsilon_spec h

/-- `opp` meets its defining equation whenever `w₀(K) s_i w₀(K)` is simple (FaithfulKernel K5, copied). -/
theorem opp_spec_of_exists (cs : CoxeterSystem M W) (K : Set B) (i : B)
    (h : ∃ j, longest cs K * cs.simple i * longest cs K = cs.simple j) :
    longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i) := by
  unfold opp
  exact Classical.epsilon_spec h

end Coxeter

/-- `altProd x y (2 k) = (x y)^k` (FaithfulKernel K4, copied). -/
theorem altProd_two_mul {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (2 * k) = (x * y) ^ k := by
  induction k with
  | zero => simp [altProd]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [altProd, ih, pow_succ', mul_assoc]

/-- `altProd x y (2 k + 1) = x (y x)^k`. -/
theorem altProd_two_mul_add_one {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (2 * k + 1) = x * (y * x) ^ k := by
  show x * altProd y x (2 * k) = _
  rw [altProd_two_mul]

end F7.Bridge
