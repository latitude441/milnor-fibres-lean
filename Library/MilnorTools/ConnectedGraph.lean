/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# The Coxeter number from a positive eigenvector, and the type E₈

HAND PROOF. (1) Two positive eigenvectors w, v of a symmetric matrix N have the same eigenvalue: compute the product of w with N v in two ways (`eigen_unique`).
(2) The cosine matrix of an irreducible system has a positive eigenvector with the eigenvalue cos(π/h), where h is the order of the Coxeter element. The cosine is injective on [0, π]. So a positive eigenvector with the eigenvalue cos(π/n) gives h = n (`order_eq`).
(3) A diagram in which each node but one has a neighbour of smaller depth is connected (`irr_of`).
(4) Let c = 2 cos(π/30) and t = π/30. The relations 2cos 10t + 2cos 2t = 2cos 6t · 2cos 4t and 2cos 10t = 1 give a polynomial relation for c. Division by c² − 3, which is not 0, gives c⁸ − 7c⁶ + 14c⁴ − 8c² + 1 = 0 (`rel30`).
(5) For E₈ a vector is given whose entries are products of sines of multiples of π/30. It is positive. The eight equations of an eigenvector are checked one by one, with the multiple-angle formulas and (4). So the Coxeter number is 30 (`e8`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace RowBase

open F1 F16 Relation

/-- the Coxeter number of the matrix `M` is `n`: for every finite system with this matrix and each colouring -/
def OrderIs {n : ℕ} (M : CoxeterMatrix (Fin n)) (h : ℕ) : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), χ.order = h

end RowBase

namespace RowBase

open F1 F16 Relation

section Perron

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

omit [DecidableEq B] in
/-- two eigenvectors of a symmetric matrix with all entries positive have the same eigenvalue -/
theorem eigen_unique [Nonempty B] {N : Matrix B B ℝ} (hN : N.IsSymm) {v w : B → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) {a b : ℝ}
    (ha : N.mulVec v = a • v) (hb : N.mulVec w = b • w) : a = b := by
  have h1 : w ⬝ᵥ N.mulVec v = N.mulVec w ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hN.eq]
  rw [ha, hb, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  exact mul_right_cancel₀ (Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty).ne' h1

theorem order_eq (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (n : ℕ) (v : B → ℝ) (hv : ∀ i, 0 < v i)
    (he : (F9.cosMatrix M).mulVec v = Real.cos (Real.pi / n) • v) : χ.order = n := by
  obtain ⟨w, hw, hw', -⟩ := F9.lemmaAW_perron cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ)
  have : Nonempty B := hM.1
  have h := eigen_unique (F9.Plane.cosMatrix_isSymm (M := M)) hv hw he hw'
  rw [← F16.Glue.order_eq_F9] at h
  have hr : ∀ m : ℕ, Real.pi / m ∈ Set.Icc 0 Real.pi := fun m => by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Real.pi_pos.le]
    · exact div_le_self Real.pi_pos.le (by exact_mod_cast hm)
  have h2 := Real.injOn_cos (hr n) (hr χ.order) h
  rw [div_eq_mul_inv, div_eq_mul_inv] at h2
  have h3 := inv_injective (mul_left_cancel₀ Real.pi_ne_zero h2)
  exact_mod_cast h3.symm

/-- a diagram in which each node but one has a neighbour of smaller depth is connected -/
theorem irr_of {n : ℕ} {M : CoxeterMatrix (Fin n)} (o : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i) : IsIrreducible M := by
  have reach : ∀ d, ∀ i, dep i = d → (coxeterGraph M).Reachable i o := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      by_cases hio : i = o
      · rw [hio]
      · obtain ⟨h1, h2, h3⟩ := hpar i hio
        exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h3, .inl h2⟩)).trans (ih _ (hi ▸ h1) (par i) rfl)
  exact ⟨⟨o⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨o, fun i => (reach _ i rfl).symm⟩⟩

end Perron

section Values

/-- the entries on an arm -/
theorem s2 (t : ℝ) : Real.sin (2 * t) = 2 * Real.cos t * Real.sin t := by rw [Real.sin_two_mul]; ring

theorem s3 (t : ℝ) : Real.sin (3 * t) = ((2 * Real.cos t) ^ 2 - 1) * Real.sin t := by
  rw [show 3 * t = 2 * t + t by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring

theorem s4 (t : ℝ) : Real.sin (4 * t) = ((2 * Real.cos t) ^ 3 - 2 * (2 * Real.cos t)) * Real.sin t := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]; ring

theorem s5 (t : ℝ) : Real.sin (5 * t) = ((2 * Real.cos t) ^ 4 - 3 * (2 * Real.cos t) ^ 2 + 1) * Real.sin t := by
  have h : Real.sin (5 * t) + Real.sin (3 * t) = 2 * Real.cos t * Real.sin (4 * t) := by
    rw [show 5 * t = 4 * t + t by ring, show 3 * t = 4 * t - t by ring, Real.sin_add, Real.sin_sub]; ring
  rw [s3, s4] at h; linear_combination h

theorem c4 (t : ℝ) : 2 * Real.cos (4 * t) = (2 * Real.cos t) ^ 4 - 4 * (2 * Real.cos t) ^ 2 + 2 := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring

theorem c6 (t : ℝ) : 2 * Real.cos (6 * t) = (2 * Real.cos t) ^ 6 - 6 * (2 * Real.cos t) ^ 4 + 9 * (2 * Real.cos t) ^ 2 - 2 := by
  rw [show 6 * t = 2 * (3 * t) by ring, Real.cos_two_mul, Real.cos_three_mul]; ring

/-- `c = 2 cos (π/30)`: `2 cos 10t = 1`, `2 cos 10t + 2 cos 2t = 2 cos 6t * 2 cos 4t`, and `c² ≠ 3` -/
theorem rel30 : (2 * Real.cos (Real.pi / 30)) ^ 8 - 7 * (2 * Real.cos (Real.pi / 30)) ^ 6 + 14 * (2 * Real.cos (Real.pi / 30)) ^ 4 - 8 * (2 * Real.cos (Real.pi / 30)) ^ 2 + 1 = 0 := by
  set t := Real.pi / 30 with ht
  have h : 2 * Real.cos (10 * t) + 2 * Real.cos (2 * t) = (2 * Real.cos (6 * t)) * (2 * Real.cos (4 * t)) := by
    rw [show 10 * t = 6 * t + 4 * t by ring, show 2 * t = 6 * t - 4 * t by ring, Real.cos_add, Real.cos_sub]; ring
  rw [show 10 * t = Real.pi / 3 by rw [ht]; ring, Real.cos_pi_div_three, Real.cos_two_mul, c4, c6] at h
  have h1 : Real.cos (Real.pi / 6) < Real.cos t :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by rw [ht]; positivity) (by linarith [Real.pi_pos]) (by rw [ht]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at h1
  have h3 : (2 * Real.cos t) ^ 2 - 3 ≠ 0 := by
    have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
    have : 0 < (2 * Real.cos t) ^ 2 - 3 := by nlinarith
    exact this.ne'
  refine (mul_eq_zero.1 ?_).resolve_left h3
  linear_combination -h

theorem sin_pos {t : ℝ} (ht : 0 < t) {k : ℝ} (hk : 0 < k) (h : k * t < Real.pi) : 0 < Real.sin (k * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) h

/-- **type `E_8`** -/
theorem e8 : OrderIs CoxeterMatrix.E₈ 30 := by
  intro W _ _ cs χ
  have hM : IsIrreducible CoxeterMatrix.E₈ := irr_of 3 ![2, 3, 3, 3, 3, 4, 5, 6] ![2, 1, 1, 0, 1, 2, 3, 4] (by decide)
  set t := Real.pi / 30 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have p1 : 0 < Real.sin t := by have := sin_pos ht0 one_pos (by rw [ht]; linarith [Real.pi_pos]); rwa [one_mul] at this
  have p2 : 0 < Real.sin (2 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p3 : 0 < Real.sin (3 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p4 : 0 < Real.sin (4 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p5 : 0 < Real.sin (5 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  refine order_eq cs hM χ 30 ![Real.sin t * Real.sin (2 * t) * Real.sin (5 * t), Real.sin t * Real.sin (3 * t) * Real.sin (5 * t), Real.sin (2 * t) * Real.sin (2 * t) * Real.sin (5 * t),
    Real.sin (2 * t) * Real.sin (3 * t) * Real.sin (5 * t), Real.sin (4 * t) * Real.sin (2 * t) * Real.sin (3 * t), Real.sin (3 * t) * Real.sin (2 * t) * Real.sin (3 * t),
    Real.sin (2 * t) * Real.sin (2 * t) * Real.sin (3 * t), Real.sin t * Real.sin (2 * t) * Real.sin (3 * t)] ?_ ?_
  · intro i; fin_cases i <;> simp <;> positivity
  · have h := rel30
    rw [← ht] at h
    rw [show Real.pi / ((30 : ℕ) : ℝ) = t by rw [ht]; norm_num]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, F9.cosMatrix, CoxeterMatrix.E₈]
    all_goals simp only [s2, s3, s4, s5]
    all_goals first
      | ring1
      | linear_combination (-(1 / 2) * Real.sin t ^ 3) * h

end Values

end RowBase
