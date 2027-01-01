/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step19.Basic
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step13.Basic

@[expose] public section

/-!
# Roots of a Coxeter system: the statements that this folder uses

HAND PROOF. Most statements are taken from the files on the geometric representation: the form `B`
is symmetric, invariant and, for a finite group, positive definite; `s_i v = v - 2 B(α_i, v) α_i`; a
root has all coordinates `≥ 0` or all coordinates `≤ 0`; and `s_i` permutes the positive roots other
than `α_i`.

The new statements are short. A root with one positive coordinate is positive, and a root with one
negative coordinate is the negative of a positive root, by the dichotomy of the signs. The
coordinate `i` of `s_i v` is `v_i - 2 B(α_i, v)`. Two different simple roots that are not joined in
the Coxeter graph are orthogonal, since `m_ij = 2` and `cos(π/2) = 0`; on an edge `B(α_i, α_j) ≤
-1/2`. If two different simple reflections of the same colour always commute, then the ends of an
edge have different colours.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F19.Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Membership in `Φ⁺`, unfolded. -/
theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

/-- (I) `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F8.Bridge.geometricRepresentation_inv_apply_apply cs w v

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F8.Bridge.simpleRoot_apply_self i

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := F8.Inv.simpleRoot_apply_of_ne h

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F8.Bridge.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F8.Bridge.geometricRepresentation_mem_roots cs w hβ

/-- `-σ(w) α_i` is a root (it is `σ(w s_i) α_i`). -/
theorem neg_mem_roots_of (cs : CoxeterSystem M W) (w : W) (i : B) :
    -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs :=
  F8.Roots.neg_mem_roots_of cs w i

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F8.Bridge.finite_index cs

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F8.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F8.neg_mem_roots_iff cs β

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F8.geometricForm_pos cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F8.coxeterMatrix_ne_zero cs i j

theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x) :=
  F8.exists_mem_closedChamber cs x

theorem titsFacts (cs : CoxeterSystem M W) : F8.TitsFacts cs :=
  ⟨F8.nonneg_of_length_lt cs, F8.nonpos_of_length_gt cs, F8.root_nonneg_or_nonpos cs⟩

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i :=
  F8.Inv.eq_simpleRoot_of_support cs hβ hnn i hsupp

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F8.Inv.simple_apply_apply_of_ne cs i v h

theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F8.Inv.simple_apply_mem_positiveRoots cs (titsFacts cs) i hβ hne

theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := F8.Inv.isNonneg_simpleRoot i

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F8.Inv.simpleRoot_mem_positiveRoots cs i

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) :=
  F8.Inv.not_isNonneg_neg_simpleRoot i

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F8.CH.form_eq_sum (M := M) v x

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F8.PD.coxeterGraph_adj_iff

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F8.PD.gram_le_neg_half hkl h2

end F8Lemmas

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The `i`-th coordinate of `σ(s_i) v` is `v_i - 2 B(α_i, v)`. -/
theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  rw [geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot_apply_self,
    smul_eq_mul, mul_one]

theorem mem_positiveRoots_of_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : 0 < β i) : β ∈ positiveRoots cs := by
  refine ⟨hβ, ?_⟩
  rcases (root_nonneg_or_nonpos cs β hβ).1 with h | h
  · exact h
  · exact absurd (h i) (not_le.mpr hi)

theorem neg_mem_positiveRoots_of_neg (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : β i < 0) : -β ∈ positiveRoots cs := by
  refine mem_positiveRoots_of_pos cs ((neg_mem_roots_iff cs β).mpr hβ) (i := i) ?_
  rw [Finsupp.neg_apply]
  linarith

/-- `M i j = 2` gives `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_of_eq_two {i j : B} (h : M i j = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  simp [Real.cos_pi_div_two]

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2`. -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_le_neg_half hij h2

/-- Two distinct non-adjacent nodes have the label `2`. -/
theorem eq_two_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) : M i j = 2 := by
  by_contra h2
  exact h (coxeterGraph_adj_iff.mpr ⟨hij, h2⟩)

/-- Distinct non-adjacent nodes have orthogonal simple roots. -/
theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (eq_two_of_not_adj hij h)

/-- For a colouring with independent classes, adjacent nodes have different colours. -/
theorem colour_ne_of_adj {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {i j : B}
    (h : (coxeterGraph M).Adj i j) : c i ≠ c j := fun he =>
  (coxeterGraph_adj_iff.mp h).2 (hc i j (coxeterGraph_adj_iff.mp h).1 he)

/-- For a colouring with independent classes, distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_of_colour_eq {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    {i j : B} (hij : i ≠ j) (h : c i = c j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (hc i j hij h)

end New

end F19.Glue
