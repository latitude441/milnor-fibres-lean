/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step79.Main
public import Library.ParkingComplex.Step80.Opt77
public import Library.MilnorTools.EarDiagonalAvoids
public import Library.MilnorTools.WindowMatrixEqShear

@[expose] public section

/-!
# The folding of `A_(2m+1)` onto `B_(m+1)`, and the order of the Coxeter element of `B_(m+1)`

HAND PROOF. The folding map `pr` sends the simple root `i` of `A_(2m+1)` to `sc_i` times the simple root `min(i, 2m-i)` of `B_(m+1)`, with `sc_i = 1` at the middle node and `√2/2` at the others. (1) `form_pr`: the product of a simple root `k` of `B` with `pr v` is the sum of `sc_i (α_i, v)` over the nodes `i` above `k`. By linearity it is enough to take `v = α_j`, and there it is a comparison of the entries of the two forms, by cases. (2) A colouring of `B` lifts to `A` (`up`), and two nodes above one node are orthogonal. So by (1) `pr` commutes with the product of the reflections of one colour (`pr_prod`), and so with the powers of the bipartite Coxeter element (`pr_cox_pow`). In the same way each simple reflection of `B` lifts to one simple reflection of `A` or to a product of two (`lift_simple`). (3) `order_B`: the Coxeter element of `A_(2m+1)` has the order `2m+2`. The map `pr` is onto, so by (2) the power `2m+2` of the Coxeter element of `B` is 1. For the converse let the `k`-th power be 1. Apply (2) to the sum `u` of all simple roots of `A`. In the usual coordinates `0, …, 2m+1` the vector `u` is 1 at the place 0, `-1` at the place `2m+1` and 0 elsewhere. The difference of the coordinates at the two end places depends only on `pr v` (`ends_of_pr`), and it is 2 for `u`. The Coxeter element of `A` permutes the places by a turn, so after `k` steps the difference can be 2 only if the turn brings the place 0 back to 0. The turn is a cycle of length `2m+2`, so `2m+2` divides `k`. (4) `irrB`: the diagram is a path, so it is connected. (5) `finite_A`: each element of a group of type `A_n` permutes the `n+1` coordinates, by induction on a word, and this permutation determines the element because the geometric representation is faithful. So the group is finite.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace EarLimit

open scoped BigOperators

/-- z m is half the angle of the m-th of the 4K points (P_x at m = 2x, Q_x at m = 2x+1); a step of 2K is a half turn -/
def SymSeq (K : ℕ) (z : ℕ → ℝ) : Prop := (∀ m, z m < z (m+1)) ∧ ∀ m, z (m + 2*K) = z m + Real.pi / 2

end EarLimit

namespace FOLDB

open F16

open scoped BigOperators

variable {m : ℕ}

/-- the node of B_(m+1) under the node i of A_(2m+1) -/
def fn (m : ℕ) (i : Fin (2*m+1)) : Fin (m+1) := ⟨min i.val (2*m - i.val), by omega⟩

def lo (m : ℕ) (k : Fin (m+1)) : Fin (2*m+1) := ⟨k.val, by omega⟩

def hi (m : ℕ) (k : Fin (m+1)) : Fin (2*m+1) := ⟨2*m - k.val, by omega⟩

noncomputable def sc (m : ℕ) (i : Fin (2*m+1)) : ℝ := if i.val = m then 1 else Real.sqrt 2 / 2

theorem sc_pos (i : Fin (2*m+1)) : 0 < sc m i := by unfold sc; split_ifs <;> positivity

noncomputable def pr (m : ℕ) : (Fin (2*m+1) →₀ ℝ) →ₗ[ℝ] (Fin (m+1) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i => sc m i • simpleRoot (fn m i)

theorem pr_simple (i : Fin (2*m+1)) : pr m (simpleRoot i) = sc m i • simpleRoot (fn m i) := by
  simp [pr, simpleRoot]

theorem fn_lo (k : Fin (m+1)) : fn m (lo m k) = k := by ext; simp only [fn, lo]; omega

theorem fn_hi (k : Fin (m+1)) : fn m (hi m k) = k := by ext; simp only [fn, hi]; omega

theorem fn_eq {i : Fin (2*m+1)} {k : Fin (m+1)} (h : fn m i = k) : i = lo m k ∨ i = hi m k := by
  have := congrArg Fin.val h
  simp only [fn] at this
  by_cases g : i.val ≤ m
  · left; ext; simp only [lo]; omega
  · right; ext; simp only [hi]; omega

theorem sum_fib (g : Fin (2*m+1) → ℝ) (k : Fin (m+1)) :
    ∑ i ∈ Finset.univ.filter (fun i => fn m i = k), g i = if k.val = m then g (lo m k) else g (lo m k) + g (hi m k) := by
  split_ifs with h
  · have : Finset.univ.filter (fun i => fn m i = k) = {lo m k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro g
        rcases fn_eq g with e | e
        · exact e
        · rw [e]; ext; simp only [lo, hi]; omega
      · rintro rfl; exact fn_lo k
    rw [this, Finset.sum_singleton]
  · have hne : lo m k ≠ hi m k := by
      intro e; have := congrArg Fin.val e; simp only [lo, hi] at this; omega
    have : Finset.univ.filter (fun i => fn m i = k) = {lo m k, hi m k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fn_eq
      · rintro (rfl | rfl)
        · exact fn_lo k
        · exact fn_hi k
    rw [this, Finset.sum_pair hne]

theorem pr_apply (v : Fin (2*m+1) →₀ ℝ) (k : Fin (m+1)) :
    pr m v k = ∑ i ∈ Finset.univ.filter (fun i => fn m i = k), sc m i * v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply]; ring
  | single j a =>
    have h : pr m (Finsupp.single j a) = a • (sc m j • simpleRoot (fn m j)) := by simp [pr]
    rw [h, Finset.sum_filter, Finset.sum_eq_single j]
    · simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, ite_true]
      split_ifs <;> ring
    · intro i _ hi
      simp [Finsupp.single_apply, hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem entryA (n : ℕ) (i j : Fin n) : CoxeterMatrix.A n i j =
    if i = j then 1 else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) := rfl

theorem entryB (n : ℕ) (i j : Fin n) : CoxeterMatrix.B n i j =
    if i = j then 1 else (if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2 then 4
      else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2)) := rfl

theorem formA (n : ℕ) (i j : Fin n) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot i) (simpleRoot j) =
      if i.val = j.val then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1/2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases h : i = j
  · subst h; simp [CoxeterMatrix.A]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases g : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have : CoxeterMatrix.A n i j = 3 := by
        rw [entryA, ite_eq_right h, ite_eq_left (by omega)]
      rw [this, ite_eq_right h', ite_eq_left g]
      rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three]
    · have : CoxeterMatrix.A n i j = 2 := by
        rw [entryA, ite_eq_right h, ite_eq_right (by omega)]
      rw [this, ite_eq_right h', ite_eq_right g]
      rw [show ((2:ℕ):ℝ) = 2 by norm_num, Real.cos_pi_div_two, neg_zero]

theorem formB (i j : Fin (m+1)) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) (simpleRoot i) (simpleRoot j) =
      if i.val = j.val then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (if i.val = m ∨ j.val = m then -(Real.sqrt 2 / 2) else -(1/2)) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i = j
  · subst h; simp [CoxeterMatrix.B]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases g : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · by_cases k : i.val = m ∨ j.val = m
      · have : CoxeterMatrix.B (m+1) i j = 4 := by
          rw [entryB, ite_eq_right h, ite_eq_left (by omega)]
        rw [this, ite_eq_right h', ite_eq_left g, ite_eq_left k]
        rw [show ((4:ℕ):ℝ) = 4 by norm_num, Real.cos_pi_div_four]
      · have : CoxeterMatrix.B (m+1) i j = 3 := by
          rw [entryB, ite_eq_right h, ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [this, ite_eq_right h', ite_eq_left g, ite_eq_right k]
        rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three]
    · have : CoxeterMatrix.B (m+1) i j = 2 := by
        rw [entryB, ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this, ite_eq_right h', ite_eq_right g]
      rw [show ((2:ℕ):ℝ) = 2 by norm_num, Real.cos_pi_div_two, neg_zero]

/-- the folding map is adjoint to the form -/
theorem form_pr (k : Fin (m+1)) (v : Fin (2*m+1) →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) (simpleRoot k) (pr m v) =
      ∑ i ∈ Finset.univ.filter (fun i => fn m i = k),
        sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
  | single j a =>
    have e : (Finsupp.single j a : Fin (2*m+1) →₀ ℝ) = a • simpleRoot j := by simp [simpleRoot]
    have key : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) (simpleRoot k) (pr m (simpleRoot j)) =
        ∑ i ∈ Finset.univ.filter (fun i => fn m i = k),
        sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) (simpleRoot j) := by
      rw [pr_simple, map_smul, formB, sum_fib, formA, formA]
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hk := k.isLt
      have hj := j.isLt
      unfold sc
      simp only [smul_eq_mul]
      have q1 : (lo m k).val = k.val := rfl
      have q2 : (hi m k).val = 2*m - k.val := rfl
      obtain ⟨t, ht, ht2⟩ : ∃ t, (fn m j).val = t ∧ ((j.val ≤ m ∧ t = j.val) ∨ (m < j.val ∧ t = 2*m - j.val)) :=
        ⟨_, rfl, by have : (fn m j).val = min j.val (2*m - j.val) := rfl
                    omega⟩
      have cs1 : (t = k.val ∧ k.val < m) ∨ (t = k.val ∧ k.val = m) ∨ (k.val + 1 = t ∧ t < m) ∨ (t + 1 = k.val ∧ k.val < m) ∨
          (k.val + 1 = t ∧ t = m) ∨ (t + 1 = k.val ∧ k.val = m) ∨ (t ≠ k.val ∧ k.val + 1 ≠ t ∧ t + 1 ≠ k.val) := by omega
      rcases ht2 with ht2 | ht2 <;> rcases cs1 with c | c | c | c | c | c | c <;>
        by_cases hjm : j.val = m <;> by_cases hkm : k.val = m <;>
        first
        | omega
        | (simp (disch := omega) only [ite_eq_left, ite_eq_right]; first | done | ring1 | linear_combination (-1/4) * hs | nlinarith)
    rw [e, map_smul, map_smul, key, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

section Systems

variable {W V : Type} [Group W] [Group V] {cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W}
  {cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V}

/-- the colouring of A_(2m+1) above a colouring of B_(m+1) -/
def up (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (χ : Bicolouring cB) : Bicolouring cA where
  colour i := χ.colour (fn m i)
  comm i j h := by
    by_cases hij : i = j
    · rw [hij]
    · have hM : CoxeterMatrix.A (2*m+1) i j = 2 := by
        have h' : i.val ≠ j.val := fun e => hij (Fin.ext e)
        by_contra hc
        have g : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
          by_contra g
          apply hc
          rw [entryA, ite_eq_right hij, ite_eq_right (by omega)]
        have hf : fn m i ≠ fn m j := by
          intro e; have := congrArg Fin.val e; simp only [fn] at this; omega
        have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hf h
        rw [formB] at h0
        have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
        have q1 : (fn m i).val = min i.val (2*m - i.val) := rfl
        have q2 : (fn m j).val = min j.val (2*m - j.val) := rfl
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h0
        split_ifs at h0 <;> linarith
      have h1 := cA.simple_mul_simple_pow i j
      rw [hM, pow_two] at h1
      have h2 : cA.simple i * cA.simple j = (cA.simple i * cA.simple j)⁻¹ := eq_inv_of_mul_eq_one_left h1
      rw [mul_inv_rev, cA.inv_simple, cA.inv_simple] at h2
      exact h2

/-- the folding map commutes with the colour products -/
theorem pr_prod (χ : Bicolouring cB) (b : Bool) (v : Fin (2*m+1) →₀ ℝ) :
    pr m (F16.CoxeterSystem.geometricRepresentation cA ((up cA χ).prod b) v) =
      F16.CoxeterSystem.geometricRepresentation cB (χ.prod b) (pr m v) := by
  rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply, map_sub, map_sum]
  congr 1
  simp only [form_pr, map_smul, pr_simple, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ k : Fin (m+1), (if χ.colour k = b then ∑ i ∈ Finset.univ.filter (fun i => fn m i = k),
      (2 * (sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) v)) • simpleRoot k else 0) =
      ∑ i, if fn m i = k then (if χ.colour k = b then
      (2 * (sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) v)) • simpleRoot k else 0) else 0 := by
    intro k
    rw [← Finset.sum_filter]
    split_ifs
    · rfl
    · simp
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : χ.colour (fn m i) = b
  · have hc' : (up cA χ).colour i = b := hc
    rw [ite_eq_left hc, ite_eq_left hc', smul_smul]; congr 1; ring
  · have hc' : ¬ (up cA χ).colour i = b := hc
    rw [ite_eq_right hc, ite_eq_right hc']

theorem pr_cox (χ : Bicolouring cB) (v : Fin (2*m+1) →₀ ℝ) :
    pr m (F16.CoxeterSystem.geometricRepresentation cA ((up cA χ).prod true * (up cA χ).prod false) v) =
      F16.CoxeterSystem.geometricRepresentation cB (χ.prod true * χ.prod false) (pr m v) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, pr_prod, pr_prod]

theorem pr_cox_pow (χ : Bicolouring cB) (k : ℕ) (v : Fin (2*m+1) →₀ ℝ) :
    pr m (F16.CoxeterSystem.geometricRepresentation cA (((up cA χ).prod true * (up cA χ).prod false)^k) v) =
      F16.CoxeterSystem.geometricRepresentation cB ((χ.prod true * χ.prod false)^k) (pr m v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, map_mul _ (((up cA χ).prod true * (up cA χ).prod false)^k),
      map_mul _ ((χ.prod true * χ.prod false)^k), Module.End.mul_apply, Module.End.mul_apply, ih, pr_cox]

theorem pr_surj : Function.Surjective (pr m) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | single k a =>
    refine ⟨(a / sc m (lo m k)) • simpleRoot (lo m k), ?_⟩
    rw [map_smul, pr_simple, fn_lo, smul_smul, div_mul_cancel₀ _ (sc_pos _).ne']
    simp [simpleRoot]

/-- the ends of the coordinate vector are seen by the folding map -/
theorem ends_of_pr {v w : Fin (2*m+1) →₀ ℝ} (h : pr m v = pr m w) :
    DICTA.edgeCoordinates (2*m+1) v 0 - DICTA.edgeCoordinates (2*m+1) v (2*m+1) =
      DICTA.edgeCoordinates (2*m+1) w 0 - DICTA.edgeCoordinates (2*m+1) w (2*m+1) := by
  have h0 := DFunLike.congr_fun h ⟨0, by omega⟩
  rw [pr_apply, pr_apply, sum_fib, sum_fib] at h0
  simp only [DICTA.coords_apply]
  have h2 : (0:ℝ) < Real.sqrt 2 / 2 := by positivity
  have e1 : ∀ u : Fin (2*m+1) →₀ ℝ, ((if h : 0 < 2*m+1 then u ⟨0, h⟩ else 0) - (if h : 0 < 0 ∧ 0 ≤ 2*m+1 then u ⟨0 - 1, by omega⟩ else 0)) -
      ((if h : 2*m+1 < 2*m+1 then u ⟨2*m+1, h⟩ else 0) - (if h : 0 < 2*m+1 ∧ 2*m+1 ≤ 2*m+1 then u ⟨2*m+1 - 1, by omega⟩ else 0)) =
      u ⟨0, by omega⟩ + u ⟨2*m - 0, by omega⟩ := by
    intro u
    rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  rw [e1, e1]
  have q1 : (lo m ⟨0, by omega⟩).val = 0 := rfl
  have q2 : (hi m ⟨0, by omega⟩).val = 2*m - 0 := rfl
  by_cases hm : m = 0
  · rw [ite_eq_left hm.symm, ite_eq_left hm.symm] at h0
    have s1 : sc m (lo m ⟨0, by omega⟩) = 1 := by unfold sc; rw [ite_eq_left (by omega)]
    rw [s1, one_mul, one_mul] at h0
    have h3 : (⟨2*m - 0, by omega⟩ : Fin (2*m+1)) = ⟨0, by omega⟩ := by ext; simp only; omega
    rw [h3]
    have h4 : v ⟨0, by omega⟩ = w ⟨0, by omega⟩ := h0
    rw [h4]
  · rw [ite_eq_right (fun h => hm h.symm), ite_eq_right (fun h => hm h.symm)] at h0
    have s1 : sc m (lo m ⟨0, by omega⟩) = Real.sqrt 2 / 2 := by unfold sc; rw [ite_eq_right (by omega)]
    have s2 : sc m (hi m ⟨0, by omega⟩) = Real.sqrt 2 / 2 := by unfold sc; rw [ite_eq_right (by omega)]
    rw [s1, s2, ← mul_add, ← mul_add] at h0
    exact mul_left_cancel₀ h2.ne' h0

theorem order_B [Finite W] (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (χ : Bicolouring cB) : χ.order = 2*m+2 := by
  have hA : (up cA χ).order = 2*m+1+1 := DICTA.typeA_order _ (by omega)
  apply Nat.dvd_antisymm
  · unfold Bicolouring.order
    apply orderOf_dvd_of_pow_eq_one
    apply F16.Glue.geometricRepresentation_injective cB
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := pr_surj v
    have hp : ((up cA χ).prod true * (up cA χ).prod false)^(2*m+2) = 1 := by
      have := pow_orderOf_eq_one ((up cA χ).prod true * (up cA χ).prod false)
      unfold Bicolouring.order at hA
      rwa [hA] at this
    rw [← pr_cox_pow (cA := cA), hp, map_one, map_one]; rfl
  ·
    set k := χ.order with hk
    have hp : (χ.prod true * χ.prod false)^k = 1 := pow_orderOf_eq_one _
    let u : Fin (2*m+1) →₀ ℝ := Finsupp.equivFunOnFinite.symm fun _ => 1
    have h := pr_cox_pow (cA := cA) χ k u
    rw [hp, map_one, Module.End.one_apply] at h
    have h1 := ends_of_pr h
    rw [DICTA.coxeter_power_coordinates _ (by omega), DICTA.coxeter_power_coordinates _ (by omega)] at h1
    have hu : ∀ z, z ≤ 2*m+1 → DICTA.edgeCoordinates (2*m+1) u z = (if z = 0 then 1 else 0) - (if z = 2*m+1 then 1 else 0) := by
      intro z hz
      rw [DICTA.coords_apply]
      simp only [u, Finsupp.equivFunOnFinite_symm_apply_apply]
      by_cases z0 : z = 0
      · subst z0; simp
      · by_cases z1 : z = 2*m+1
        · subst z1; simp
        · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; simp [z0, z1]
    have b0 := DICTA.turn_iterate_le (up cA χ) (by omega) k (z := 0) (by omega)
    have b1 := DICTA.turn_iterate_le (up cA χ) (by omega) k (z := 2*m+1) le_rfl
    rw [hu _ b0, hu _ b1, hu 0 (by omega), hu (2*m+1) le_rfl] at h1
    have ht : (DICTA.coordTurn (up cA χ) (by omega))^[k] 0 = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at h1
      norm_num at h1
      split_ifs at h1 <;> norm_num at h1
    have hmod := DICTA.turn_iterate_modEq (up cA χ) (by omega) k (z := 0) (by omega)
    rw [ht] at hmod
    have hd := hmod.dvd
    have hd' : ((2*m+1:ℕ):ℤ) + 1 ∣ k := by
      rcases DICTA.direction_sign (up cA χ) (by omega) with e | e
      · rw [e] at hd
        have := (dvd_neg.mpr hd)
        convert this using 1; ring
      · rw [e] at hd
        convert hd using 1; ring
    exact_mod_cast hd'

end Systems

end FOLDB

namespace FOLDB

open F16

open scoped BigOperators

variable {m : ℕ} {W V : Type} [Group W] [Group V] [Finite W] [Finite V]
  {cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W} {cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V}

theorem irrB (m : ℕ) : F16.IsIrreducible (CoxeterMatrix.B (m+1)) := by
  have adj : ∀ (i j : Fin (m+1)), i.val + 1 = j.val → (F16.coxeterGraph (CoxeterMatrix.B (m+1))).Adj i j := by
    intro i j h
    have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ?_⟩
    rw [entryB, ite_eq_right hne]
    split_ifs <;> omega
  have reach : ∀ (k : ℕ) (hk : k < m+1), (F16.coxeterGraph (CoxeterMatrix.B (m+1))).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih => intro hk; exact (ih (by omega)).trans (adj ⟨k, by omega⟩ ⟨k+1, hk⟩ rfl).reachable
  exact ⟨⟨⟨0, by omega⟩⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨0, by omega⟩, fun i => reach i.val i.isLt⟩⟩

/-- the simple reflections of B_(m+1) lift -/
theorem lift_simple (k : Fin (m+1)) : ∃ u : V, ∀ v, pr m (F16.CoxeterSystem.geometricRepresentation cA u v) =
    F16.CoxeterSystem.geometricRepresentation cB (cB.simple k) (pr m v) := by
  by_cases hk : k.val = m
  · refine ⟨cA.simple (lo m k), fun v => ?_⟩
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, form_pr, sum_fib,
      ite_eq_left hk, map_sub, map_smul, pr_simple, fn_lo, smul_smul]
    congr 2; ring
  · refine ⟨cA.simple (lo m k) * cA.simple (hi m k), fun v => ?_⟩
    rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricRepresentation_simple_apply cA (hi m k), F16.Glue.geometricRepresentation_simple_apply, form_pr,
      sum_fib, ite_eq_right hk]
    have h0 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot (lo m k)) (simpleRoot (hi m k)) = 0 := by
      have q1 : (lo m k).val = k.val := rfl
      have q2 : (hi m k).val = 2*m - k.val := rfl
      have := k.isLt
      rw [formA, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [map_sub, map_smul, h0, smul_eq_mul, mul_zero, sub_zero, pr_simple, fn_lo, fn_hi, smul_smul]
    rw [sub_sub, ← add_smul]
    congr 2; ring

end FOLDB

namespace FOLDB

open F16 F74

open scoped BigOperators

variable {m : ℕ} {W V : Type} [Group W] [Group V] [Finite W] [Finite V]
  {cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W} {cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V}

/-- each Coxeter group of type A_n is finite: an element permutes the n+1 coordinates, and this determines it -/
theorem finite_A {n : ℕ} {U : Type} [Group U] (cs : CoxeterSystem (CoxeterMatrix.A n) U) : Finite U := by
  have key : ∀ w : U, ∃ g : ℕ → ℕ, (∀ z, z ≤ n → g z ≤ n) ∧ ∀ v z, z ≤ n →
      DICTA.edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs w v) z = DICTA.edgeCoordinates n v (g z) := by
    intro w
    induction w using cs.simple_induction_left with
    | one => exact ⟨id, fun z hz => hz, fun v z _ => by simp⟩
    | mul_simple_left w i ih =>
      obtain ⟨g, h1, h2⟩ := ih
      have hs : ∀ z, z ≤ n → Equiv.swap i.val (i.val+1) z ≤ n := by
        intro z hz
        have := i.isLt
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      refine ⟨fun z => g (Equiv.swap i.val (i.val+1) z), fun z hz => h1 _ (hs z hz), fun v z hz => ?_⟩
      rw [map_mul, Module.End.mul_apply, DICTA.coords_reflection, h2 _ _ (hs z hz)]
  choose g h1 h2 using key
  let F : U → Fin (n+1) → Fin (n+1) := fun w z => ⟨g w z.val, Nat.lt_succ_iff.2 (h1 w z.val (Nat.lt_succ_iff.1 z.isLt))⟩
  refine Finite.of_injective F fun w w' h => ?_
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro v
  apply DICTA.edgeCoordinates_injective n
  funext z
  by_cases hz : z ≤ n
  · have h3 := congrArg Fin.val (congrFun h ⟨z, by omega⟩)
    simp only [F] at h3
    rw [h2 w v z hz, h2 w' v z hz, h3]
  · rw [DICTA.coords_apply, DICTA.coords_apply, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

end FOLDB
