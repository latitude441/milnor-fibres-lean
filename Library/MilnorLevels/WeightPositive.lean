/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorLevels.WeightDual
public import Library.MilnorLevels.WeightGlue

@[expose] public section

/-!
# The fundamental weights are positive combinations of the simple roots

HAND PROOF. Let `W` be finite and irreducible, and let `y = ω_i`, so that `B(u, y) = u_i` for each `u`. (1) `nonneg_of_forall_geometricForm`: let `z` have the coordinates `|y_k|`. The Gram matrix is not positive off the diagonal, so `B(z, z) ≤ B(y, y)`.
With `B(z, y) = z_i = |y_i|` and `B(y, y) = y_i` this gives `B(z - y, z - y) ≤ 0`. The form is positive definite, so `z = y`, that is `y ≥ 0`. (2) `pos_of_forall_geometricForm`: let `y_a = 0`. Then `∑_b G_ab y_b` has no positive
term, and it is `1` if `a = i` and `0` if not. So `a ≠ i`, and each term is `0`, so `y_b = 0` at each neighbour `b` of `a`. The graph is connected, so the zero would go from `a` to `i`, a contradiction. So all coordinates of `ω_i` are positive, and
`B(ω_i, ω_j)` is one of them (`geometricForm_fundamentalWeights_pos`).

FIDELITY. This is a support file; it states no printed result.
-/

namespace F24

namespace PosW

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The entries of the Gram matrix: `G i j = B(α_i, α_j)`. -/
theorem gram_apply (M : CoxeterMatrix B) (i j : B) :
    gram M i j = CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := rfl

/-- Off the diagonal the Gram matrix of a finite Coxeter system is `≤ 0` (`= 0` for non-adjacent nodes,
`< 0` for adjacent ones). -/
theorem gram_nonpos_of_ne [Finite W] (cs : CoxeterSystem M W) {k m : B} (hkm : k ≠ m) :
    gram M k m ≤ 0 := by
  rw [gram_apply]
  by_cases h : (coxeterGraph M).Adj k m
  · exact (Glue.geometricForm_simpleRoot_neg_of_adj cs h).le
  · exact (Glue.geometricForm_simpleRoot_eq_zero_of_not_adj hkm h).le

/-- `B(u, ω_i) = u_i`: pairing with a fundamental weight reads off a simple-root coefficient. -/
theorem geometricForm_fundamentalWeight_right [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (u : B →₀ ℝ) (i : B) :
    CoxeterMatrix.geometricForm M u (ω i) = u i := by
  rw [Dual.geometricForm_apply M u (ω i)]
  have h : ∀ k, ∑ m, u k * gram M k m * ω i m = u k * (if k = i then 1 else 0) := by
    intro k
    rw [← Dual.gram_mul_fundamentalWeight M hω i k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  calc ∑ k, ∑ m, u k * gram M k m * ω i m = ∑ k, u k * (if k = i then 1 else 0) :=
        Finset.sum_congr rfl fun k _ => h k
    _ = u i * (if i = i then 1 else 0) :=
        Fintype.sum_eq_single i fun k hk => by rw [ite_eq_right hk, mul_zero]
    _ = u i := by rw [ite_eq_left rfl, mul_one]

theorem nonneg_of_forall_geometricForm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B)
    (y : B →₀ ℝ) (hy : ∀ u : B →₀ ℝ, CoxeterMatrix.geometricForm M u y = u i) (k : B) :
    0 ≤ y k := by
  obtain ⟨z, hz⟩ : ∃ z : B →₀ ℝ, ∀ k, z k = |y k| :=
    ⟨Finsupp.mapRange abs abs_zero y, fun _ => Finsupp.mapRange_apply⟩
  have hzz : CoxeterMatrix.geometricForm M z z ≤ CoxeterMatrix.geometricForm M y y := by
    rw [Dual.geometricForm_apply M z z, Dual.geometricForm_apply M y y]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [hz a, hz b]
    by_cases hab : a = b
    · rw [hab]
      calc |y b| * gram M b b * |y b| = gram M b b * (|y b| * |y b|) := by ring
        _ = gram M b b * (y b * y b) := by rw [abs_mul_abs_self]
        _ ≤ y b * gram M b b * y b := le_of_eq (by ring)
    · have h1 : y a * y b ≤ |y a| * |y b| := by
        rw [← abs_mul]
        exact le_abs_self _
      calc |y a| * gram M a b * |y b| = gram M a b * (|y a| * |y b|) := by ring
        _ ≤ gram M a b * (y a * y b) := mul_le_mul_of_nonpos_left h1 (gram_nonpos_of_ne cs hab)
        _ = y a * gram M a b * y b := by ring
  have hzy : CoxeterMatrix.geometricForm M y z = CoxeterMatrix.geometricForm M z y :=
    Glue.geometricForm_comm (M := M) y z
  have hexp : CoxeterMatrix.geometricForm M (z - y) (z - y) =
      CoxeterMatrix.geometricForm M z z - CoxeterMatrix.geometricForm M z y -
        CoxeterMatrix.geometricForm M y z + CoxeterMatrix.geometricForm M y y := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  have hzi : y i ≤ z i := by
    rw [hz i]
    exact le_abs_self _
  have hle : CoxeterMatrix.geometricForm M (z - y) (z - y) ≤ 0 := by
    have h1 := hy z
    have h2 := hy y
    linarith
  have hd : z - y = 0 := by
    by_contra hne
    have := Glue.geometricForm_pos cs (z - y) hne
    linarith
  have hzk := hz k
  rw [sub_eq_zero.mp hd] at hzk
  exact abs_eq_self.mp hzk.symm

theorem pos_of_forall_geometricForm [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (i : B) (y : B →₀ ℝ)
    (hy : ∀ u : B →₀ ℝ, CoxeterMatrix.geometricForm M u y = u i) (k : B) : 0 < y k := by
  have hnn : ∀ m, 0 ≤ y m := nonneg_of_forall_geometricForm cs i y hy
  have key : ∀ a, y a = 0 → a ≠ i ∧ ∀ b, (coxeterGraph M).Adj a b → y b = 0 := by
    intro a ha
    have hterm : ∀ b ∈ (Finset.univ : Finset B), gram M a b * y b ≤ 0 := by
      intro b _
      by_cases hba : b = a
      · exact le_of_eq (by rw [hba, ha, mul_zero])
      · have h := mul_le_mul_of_nonneg_right (gram_nonpos_of_ne cs (Ne.symm hba)) (hnn b)
        rwa [zero_mul] at h
    have hval : ∑ b, gram M a b * y b = if a = i then 1 else 0 := by
      rw [← Dual.geometricForm_simpleRoot_apply M a y, hy, Glue.simpleRoot_def,
        Finsupp.single_apply]
    have hle : ∑ b, gram M a b * y b ≤ 0 := Finset.sum_nonpos hterm
    have hai : a ≠ i := by
      intro h
      rw [hval, ite_eq_left h] at hle
      linarith
    refine ⟨hai, fun b hab => ?_⟩
    rw [ite_eq_right hai] at hval
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hval b (Finset.mem_univ b)
    have hneg : gram M a b < 0 := by
      rw [gram_apply]
      exact Glue.geometricForm_simpleRoot_neg_of_adj cs hab
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hneg.ne
    · exact h
  have hprop : ∀ {a b : B} (p : (coxeterGraph M).Walk a b), y a = 0 → y b = 0 := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih ((key _ ha).2 _ h)
  obtain ⟨_, hconn⟩ := (Glue.isIrreducible_iff M).1 hirr
  refine lt_of_le_of_ne (hnn k) fun h0 => ?_
  obtain ⟨p⟩ := hconn.preconnected k i
  exact (key i (hprop p h0.symm)).1 rfl

/-- `ω_i(j) > 0` (with a `Fintype B` instance in the context). -/
theorem fundamentalWeight_coeff_pos' [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) : 0 < ω i j :=
  pos_of_forall_geometricForm cs hirr i (ω i)
    (fun u => geometricForm_fundamentalWeight_right M hω u i) j

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_fundamentalWeights_pos [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    ∀ i j, 0 < CoxeterMatrix.geometricForm M (ω i) (ω j) := by
  have : Finite B := Glue.finite_index cs
  let : Fintype B := Fintype.ofFinite B
  intro i j
  rw [Dual.geometricForm_fundamentalWeights M hω i j]
  exact fundamentalWeight_coeff_pos' cs hirr hω i j

end Exports

end PosW

end F24
