/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Roots of diagrams with labels 2 and 3

HAND PROOF. (1) `all3_integral`: if all labels between nodes of `J` are `2` or `3`, a root with coordinates only in `J` has integer coordinates. By a
change of sign take a positive root, and use descent: a simple root is clear; if not, some `i` has `b_i > 0` and `B(α_i, b) > 0`, and `s_i b` is a
smaller positive root with coordinates in `J`. The step changes only the coordinate at `i`, by `2 B(α_i, ·)`, which is an integer combination of
integers, because `2 B(α_i, α_j)` is `2`, `0` or `-1`. (2) `all3_path_interval`: if the nodes `p_0, ..., p_(m-1)` form a path with labels `3` between
neighbours and `2` between the others, a positive root with coordinates only on the path is the sum of the simple roots of an interval of the path.
The same descent is used. `B(α_(p_k), v)` is `v_k` minus half of the two neighbours (`form_path_sum`). If the smaller root is the sum over an
interval, a step that makes the root larger must add a node next to an end of the interval, with coefficient `1` (`step_arith`, by cases).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73.All3

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The integers inside `ℝ`, as a subring. -/
private def intSub : Subring ℝ := (Int.castRingHom ℝ).range

private theorem mem_intSub {x : ℝ} : x ∈ intSub ↔ ∃ n : ℤ, x = n := by
  unfold intSub
  rw [RingHom.mem_range]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩

private theorem two_form_mem_intSub (J : Set B)
    (h3 : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → M i j = 2 ∨ M i j = 3) {i j : B} (hi : i ∈ J) (hj : j ∈ J) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ∈ intSub := by
  by_cases hij : i = j
  · subst hij
    rw [F16.Glue.geometricForm_simpleRoot_self]
    exact mem_intSub.2 ⟨2, by norm_num⟩
  · rcases h3 i hi j hj hij with h | h
    · rw [(RootApi.form_simpleRoot_eq_zero_iff i j hij).2 h]
      exact mem_intSub.2 ⟨0, by norm_num⟩
    · rw [RootApi.form_simpleRoot_of_eq_three i j h]
      exact mem_intSub.2 ⟨-1, by norm_num⟩

private theorem pos_integral [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Set B)
    (h3 : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → M i j = 2 ∨ M i j = 3) :
    ∀ b ∈ positiveRoots cs, (∀ i, i ∉ J → b i = 0) → ∀ k, b k ∈ intSub := by
  classical
  refine RootApi.posRoot_induction cs (fun b => (∀ i, i ∉ J → b i = 0) → ∀ k, b k ∈ intSub) ?_ ?_
  · intro i _ k
    simp only [simpleRoot, Finsupp.single_apply]
    split_ifs
    · exact intSub.one_mem
    · exact intSub.zero_mem
  · intro b _ i hbi _ _ ih hsupp
    have hiJ : i ∈ J := by
      by_contra h
      have := hsupp i h
      linarith
    have hcoord := RootApi.simple_apply_coord cs i b
    have hsupp' : ∀ j, j ∉ J →
        (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) b) j = 0 := by
      intro j hj
      rw [hcoord j, if_neg (by rintro rfl; exact hj hiJ), hsupp j hj]
    have hint' := ih hsupp'
    have hinv : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) b) = b := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, map_one,
        Module.End.one_apply]
    intro k
    rw [← hinv, RootApi.simple_apply_coord cs i _ k]
    split_ifs with hk
    · refine intSub.sub_mem (hint' i) ?_
      rw [RootApi.form_simpleRoot_eq_sum, Finset.mul_sum]
      refine intSub.sum_mem fun j _ => ?_
      by_cases hj : j ∈ J
      · rw [mul_left_comm]
        exact intSub.mul_mem (hint' j) (two_form_mem_intSub J h3 hiJ hj)
      · rw [hsupp' j hj]
        simp
    · exact hint' k

/-- The coefficients of `v` along the path `p`, extended by `0` beyond its end. -/
private noncomputable def pathCoord {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (x : ℕ) : ℝ :=
  if h : x < m then v (p ⟨x, h⟩) else 0

private theorem pathCoord_fin {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (k : Fin m) :
    pathCoord p v k.val = v (p k) := by
  unfold pathCoord
  rw [dif_pos k.isLt]

private theorem pathCoord_ge {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) {x : ℕ} (hx : m ≤ x) :
    pathCoord p v x = 0 := by
  unfold pathCoord
  rw [dif_neg (by omega)]

private theorem sum_eq_sum_path [Fintype B] {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (f : B → ℝ) (hf : ∀ j, j ∉ Set.range p → f j = 0) :
    ∑ j, f j = ∑ k, f (p k) := by
  classical
  rw [← Finset.sum_image (fun x _ y _ h => hp h)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j ?_)).symm
  rintro ⟨k, rfl⟩
  exact hj (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)

private theorem form_path {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2) (k l : Fin m) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) (simpleRoot (p l)) =
      if l.val = k.val then 1 else if l.val = k.val + 1 ∨ l.val + 1 = k.val then -1 / 2 else 0 := by
  split_ifs with h1 h2
  · rw [Fin.ext h1]
    exact F16.Glue.geometricForm_simpleRoot_self _
  · rcases h2 with h | h
    · exact RootApi.form_simpleRoot_of_eq_three _ _ (hadj k l h.symm)
    · exact RootApi.form_simpleRoot_of_eq_three _ _ (by rw [M.symmetric]; exact hadj l k h)
  · have hne : p k ≠ p l := hp.ne (fun h => h1 (by rw [h]))
    rw [RootApi.form_simpleRoot_eq_zero_iff _ _ hne]
    rcases lt_or_gt_of_ne (fun h => h1 h.symm : k.val ≠ l.val) with h | h
    · exact hfar k l (by omega)
    · rw [M.symmetric]
      exact hfar l k (by omega)

private theorem sum_pathCoord_ite {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (a : ℕ) :
    ∑ x ∈ Finset.range m, pathCoord p v x * (if x = a then 1 else 0) = pathCoord p v a := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [pathCoord_ge p v h]

private theorem sum_pathCoord_ite_pred {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (a : ℕ) :
    ∑ x ∈ Finset.range m, pathCoord p v x * (if x + 1 = a then 1 else 0) =
      if 0 < a then pathCoord p v (a - 1) else 0 := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    simp
  · rw [if_pos h, ← sum_pathCoord_ite p v (a - 1)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    split_ifs <;> first | rfl | (exfalso; omega)

private theorem form_path_sum [Fintype B] {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (v : B →₀ ℝ) (hv : ∀ i, i ∉ Set.range p → v i = 0) (k : Fin m) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) v =
      v (p k) - 1 / 2 * pathCoord p v (k.val + 1) -
        1 / 2 * (if 0 < k.val then pathCoord p v (k.val - 1) else 0) := by
  rw [RootApi.form_simpleRoot_eq_sum,
    sum_eq_sum_path p hp _ (fun j hj => by rw [hv j hj, zero_mul])]
  have hterm : ∀ l : Fin m, v (p l) * F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) (simpleRoot (p l)) =
      pathCoord p v l.val * ((if l.val = k.val then 1 else 0) -
        1 / 2 * (if l.val = k.val + 1 then 1 else 0) - 1 / 2 * (if l.val + 1 = k.val then 1 else 0)) := by
    intro l
    rw [pathCoord_fin, form_path p hp hadj hfar k l]
    congr 1
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hsum : ∑ l : Fin m, v (p l) * F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) (simpleRoot (p l)) =
      ∑ x ∈ Finset.range m, pathCoord p v x * ((if x = k.val then 1 else 0) -
        1 / 2 * (if x = k.val + 1 then 1 else 0) - 1 / 2 * (if x + 1 = k.val then 1 else 0)) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun l _ => hterm l)
  rw [hsum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum,
    sum_pathCoord_ite, sum_pathCoord_ite_pred, pathCoord_fin]

private theorem step_arith (s t k : ℕ) (β : ℝ) (hst : s ≤ t)
    (hB : 0 < β - 1 / 2 * (if s ≤ k + 1 ∧ k + 1 ≤ t then 1 else 0) -
      1 / 2 * (if 0 < k then (if s ≤ k - 1 ∧ k - 1 ≤ t then 1 else 0) else 0))
    (he : (if s ≤ k ∧ k ≤ t then (1 : ℝ) else 0) = β - 2 * (β - 1 / 2 * (if s ≤ k + 1 ∧ k + 1 ≤ t then 1 else 0) -
      1 / 2 * (if 0 < k then (if s ≤ k - 1 ∧ k - 1 ≤ t then 1 else 0) else 0))) :
    (k + 1 = s ∨ k = t + 1) ∧ β = 1 := by
  split_ifs at hB he <;> refine ⟨?_, ?_⟩ <;> first | omega | linarith

private theorem path_aux [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) (p : Fin m → B)
    (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2) :
    ∀ b ∈ positiveRoots cs, (∀ i, i ∉ Set.range p → b i = 0) →
      ∃ s t : ℕ, s ≤ t ∧ t < m ∧ ∀ x : ℕ, pathCoord p b x = if s ≤ x ∧ x ≤ t then 1 else 0 := by
  classical
  refine RootApi.posRoot_induction cs (fun b => (∀ i, i ∉ Set.range p → b i = 0) →
      ∃ s t : ℕ, s ≤ t ∧ t < m ∧ ∀ x : ℕ, pathCoord p b x = if s ≤ x ∧ x ≤ t then 1 else 0) ?_ ?_
  · intro i hsupp
    have hi : i ∈ Set.range p := by
      by_contra h
      have := hsupp i h
      rw [F16.Glue.simpleRoot_apply_self] at this
      norm_num at this
    obtain ⟨k0, rfl⟩ := hi
    refine ⟨k0.val, k0.val, le_rfl, k0.isLt, fun x => ?_⟩
    unfold pathCoord
    split_ifs with h1 h2 h2
    · have : (⟨x, h1⟩ : Fin m) = k0 := Fin.ext (show x = k0.val by omega)
      rw [this]
      exact F16.Glue.simpleRoot_apply_self _
    · rw [simpleRoot, Finsupp.single_apply, if_neg]
      intro heq
      have : k0.val = x := congrArg Fin.val (hp heq)
      exact h2 ⟨by omega, by omega⟩
    · exfalso
      omega
    · rfl
  · intro b _ i hbi hBpos _ ih hsupp
    have hi : i ∈ Set.range p := by
      by_contra h
      have := hsupp i h
      linarith
    obtain ⟨k0, rfl⟩ := hi
    have hcoord := RootApi.simple_apply_coord cs (p k0) b
    have hsupp' : ∀ j, j ∉ Set.range p →
        (F16.CoxeterSystem.geometricRepresentation cs (cs.simple (p k0)) b) j = 0 := by
      intro j hj
      rw [hcoord j, if_neg (by rintro rfl; exact hj ⟨k0, rfl⟩), hsupp j hj]
    obtain ⟨s, t, hst, htm, hint⟩ := ih hsupp'
    have hagree : ∀ x : ℕ, x ≠ k0.val → pathCoord p b x =
        pathCoord p (F16.CoxeterSystem.geometricRepresentation cs (cs.simple (p k0)) b) x := by
      intro x hx
      unfold pathCoord
      split_ifs with h
      · rw [hcoord, if_neg]
        intro heq
        exact hx (congrArg Fin.val (hp heq))
      · rfl
    have hform := form_path_sum p hp hadj hfar b hsupp k0
    have hc1 : pathCoord p b (k0.val + 1) = if s ≤ k0.val + 1 ∧ k0.val + 1 ≤ t then 1 else 0 := by
      rw [hagree (k0.val + 1) (by omega), hint]
    have hc2 : (if 0 < k0.val then pathCoord p b (k0.val - 1) else 0) =
        if 0 < k0.val then (if s ≤ k0.val - 1 ∧ k0.val - 1 ≤ t then 1 else 0) else 0 := by
      by_cases h : 0 < k0.val
      · rw [if_pos h, if_pos h, hagree (k0.val - 1) (by omega), hint]
      · rw [if_neg h, if_neg h]
    rw [hc1, hc2] at hform
    have he : pathCoord p (F16.CoxeterSystem.geometricRepresentation cs (cs.simple (p k0)) b) k0.val =
        b (p k0) - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot (p k0)) b := by
      rw [pathCoord_fin, hcoord, if_pos rfl]
    rw [hint, hform] at he
    rw [hform] at hBpos
    obtain ⟨hk, hβ⟩ := step_arith s t k0.val (b (p k0)) hst hBpos he
    have hval : ∀ x : ℕ, x ≠ k0.val → pathCoord p b x = if s ≤ x ∧ x ≤ t then 1 else 0 :=
      fun x hx => by rw [hagree x hx, hint]
    have hk0 : pathCoord p b k0.val = 1 := by rw [pathCoord_fin, hβ]
    rcases hk with hk | hk
    · refine ⟨k0.val, t, by omega, htm, fun x => ?_⟩
      by_cases hx : x = k0.val
      · subst hx
        rw [hk0, if_pos ⟨le_rfl, by omega⟩]
      · rw [hval x hx]
        by_cases hc : s ≤ x ∧ x ≤ t
        · rw [if_pos hc, if_pos (by omega)]
        · rw [if_neg hc, if_neg (by omega)]
    · refine ⟨s, k0.val, by omega, k0.isLt, fun x => ?_⟩
      by_cases hx : x = k0.val
      · subst hx
        rw [hk0, if_pos ⟨by omega, le_rfl⟩]
      · rw [hval x hx]
        by_cases hc : s ≤ x ∧ x ≤ t
        · rw [if_pos hc, if_pos (by omega)]
        · rw [if_neg hc, if_neg (by omega)]

theorem all3_integral [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Set B)
    (h3 : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → M i j = 2 ∨ M i j = 3)
    (b : B →₀ ℝ) (hb : b ∈ roots cs) (hsupp : ∀ i, i ∉ J → b i = 0) (i : B) :
    ∃ n : ℤ, b i = n := by
  rcases RootApi.pos_or_neg_mem_positiveRoots cs hb with hp | hn
  · exact mem_intSub.1 (pos_integral cs J h3 b hp hsupp i)
  · obtain ⟨n, hn'⟩ := mem_intSub.1 (pos_integral cs J h3 (-b) hn
      (fun j hj => by rw [Finsupp.neg_apply, hsupp j hj, neg_zero]) i)
    refine ⟨-n, ?_⟩
    rw [Finsupp.neg_apply] at hn'
    push_cast
    linarith

theorem all3_path_interval [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) (p : Fin m → B)
    (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (b : B →₀ ℝ) (hb : b ∈ positiveRoots cs) (hsupp : ∀ i, i ∉ Set.range p → b i = 0) :
    ∃ s t : ℕ, s ≤ t ∧ t < m ∧ ∀ k : Fin m, b (p k) = if s ≤ k.val ∧ k.val ≤ t then 1 else 0 := by
  obtain ⟨s, t, hst, htm, h⟩ := path_aux cs m p hp hadj hfar b hb hsupp
  exact ⟨s, t, hst, htm, fun k => by rw [← pathCoord_fin p b k, h]⟩

end F73.All3
