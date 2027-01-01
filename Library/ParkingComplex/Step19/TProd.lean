/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.Defs

@[expose] public section

/-!
# The product of the simple reflections of one colour

HAND PROOF. The reflections of one colour commute, and their roots are orthogonal. So `t_e² = 1`
(`wordProd_mul_self_of_colour`), and by induction on the word `t_e v = v - ∑_i 2 B(α_i, v) α_i`,
with the sum over the `i` of colour `e` (`tElt_apply_vec`). So `t_e` changes only the coordinates of
colour `e`, and `t_e α_i = -α_i` for `i` of colour `e`.

`fz_b`: the identity `ε(u, t_e v) = -ε(t_(-e) u, v)` is linear in `u` and `v`, so it is enough to
take multiples of simple roots `α_a, α_b`. For `a = b` and for `a ≠ b` of one colour the values
follow from `B(α_a, α_a) = 1` and `B(α_a, α_b) = 0`; for different colours both sides are the entry
`B(α_a, α_b)` with the same sign. The proof goes through these cases.

`tElt_mem_positiveRoots`: let `β` be a positive root that is not a simple root of colour `e`. If `β`
has a positive coordinate of the other colour, `t_e β` has the same coordinate and is thus positive.
If not, the support of `β` has one colour and no edge, so `β` is a simple root of colour `e`, a
contradiction.

`fz_a`: so `τ_e` maps the almost positive roots to themselves. It fixes `-α_i` for `i` of the other
colour, it exchanges `α_i` and `-α_i` for `i` of colour `e`, and on the other roots it is `t_e`. So
`τ_e² = 1` and `τ_e` is a bijection.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F19

namespace TProd

section Commuting

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Two simple reflections of one colour commute (`M i j = 2` off the diagonal, by `hc`). -/
theorem commute_simple (cs : CoxeterSystem M W) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {i j : B} (h : c i = c j) :
    Commute (cs.simple i) (cs.simple j) := by
  by_cases hij : i = j
  · subst hij
    exact Commute.refl _
  · have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      have := cs.simple_mul_simple_pow i j
      rwa [hc i j hij h] at this
    rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
    exact h2

/-- A word in letters of one colour is an involution (or `1`). -/
theorem wordProd_mul_self_of_colour (cs : CoxeterSystem M W) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) :
    ∀ l : List B, (∀ i ∈ l, c i = e) → cs.wordProd l * cs.wordProd l = 1 := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [CoxeterSystem.wordProd_nil, one_mul]
  | cons a l ih =>
    intro hl
    have ha : c a = e := hl a List.mem_cons_self
    have hl' : ∀ i ∈ l, c i = e := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hcomm : Commute (cs.simple a) (cs.wordProd l) := by
      unfold CoxeterSystem.wordProd
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact commute_simple cs hc (ha.trans (hl' i hi).symm)
    rw [CoxeterSystem.wordProd_cons]
    calc cs.simple a * cs.wordProd l * (cs.simple a * cs.wordProd l)
        = cs.simple a * (cs.wordProd l * cs.simple a) * cs.wordProd l := by
          simp only [mul_assoc]
      _ = cs.simple a * (cs.simple a * cs.wordProd l) * cs.wordProd l := by
          rw [← hcomm.eq]
      _ = cs.simple a * cs.simple a * (cs.wordProd l * cs.wordProd l) := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [cs.simple_mul_simple_self, ih hl', one_mul]

end Commuting

section Formula

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The coordinates of a simple root. -/
theorem simpleRoot_apply [DecidableEq B] (i j : B) :
    simpleRoot i j = if i = j then 1 else 0 := by
  unfold simpleRoot
  rw [Finsupp.single_apply]

/-- `B(α_i, s α_j) = s B(α_i, α_j)` for the vector `Finsupp.single j s`. -/
theorem form_simpleRoot_single (i j : B) (s : ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (Finsupp.single j s) =
      s * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
  rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
  rfl

/-- The formula (C) in vector form, for a repetition-free word `l` in letters of one colour:
`σ(wordProd l) v = v - Σ_{i ∈ l} 2 B(α_i, v) α_i`. -/
theorem wordProd_apply_of_colour [DecidableEq B] (cs : CoxeterSystem M W) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) :
    ∀ l : List B, l.Nodup → (∀ i ∈ l, c i = e) → ∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v =
        v - ∑ i ∈ l.toFinset, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  intro l
  induction l with
  | nil =>
    intro _ _ v
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply, List.toFinset_nil,
      Finset.sum_empty, sub_zero]
  | cons a l ih =>
    intro hnd hl v
    have ha : c a = e := hl a List.mem_cons_self
    have hl' : ∀ i ∈ l, c i = e := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hal : a ∉ l := (List.nodup_cons.mp hnd).1
    have hnd' : l.Nodup := (List.nodup_cons.mp hnd).2
    have hal' : a ∉ l.toFinset := fun h => hal (List.mem_toFinset.mp h)
    have hB : CoxeterMatrix.geometricForm M (simpleRoot a)
        (v - ∑ i ∈ l.toFinset, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) =
        CoxeterMatrix.geometricForm M (simpleRoot a) v := by
      rw [map_sub, map_sum]
      have h0 : ∑ i ∈ l.toFinset, CoxeterMatrix.geometricForm M (simpleRoot a)
          ((2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hil : i ∈ l := List.mem_toFinset.mp hi
        have hai : a ≠ i := by
          rintro rfl
          exact hal hil
        rw [map_smul, Glue.geometricForm_simpleRoot_of_colour_eq hc hai (ha.trans (hl' i hil).symm),
          smul_zero]
      rw [h0, sub_zero]
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply, ih hnd' hl' v,
      Glue.geometricRepresentation_simple_apply, hB, List.toFinset_cons, Finset.sum_insert hal']
    abel

/-- The formula (C) for `σ(t_e)` in vector form. -/
theorem tElt_apply_vec [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => c i = e),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  have hL := wordProd_apply_of_colour cs hc e (Finset.univ.filter (fun i => c i = e)).toList
    (Finset.nodup_toList _) (fun i hi => by simpa using hi) v
  rw [Finset.toList_toFinset] at hL
  exact hL

end Formula

section Coord

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The formula (C) coordinatewise (proves the export `tElt_apply`). -/
theorem tElt_apply_coord [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) (j : B) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
      if c j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  classical
  rw [tElt_apply_vec cs c hc e v, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, simpleRoot_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> ring

/-- `σ(t_e)` leaves the coordinates outside the colour class `e` unchanged. -/
theorem tElt_apply_of_ne [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {e : Bool} (v : B →₀ ℝ) {j : B} (hj : c j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j = v j := by
  rw [tElt_apply_coord cs c hc e v j, ite_eq_right hj]

/-- `σ(t_e) α_i = -α_i` for `c i = e`. -/
theorem tElt_apply_simpleRoot [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {e : Bool} {i : B} (hi : c i = e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [tElt_apply_coord cs c hc e, Finsupp.neg_apply]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left hi, Glue.geometricForm_simpleRoot_self, Glue.simpleRoot_apply_self]
    norm_num
  · rw [Glue.simpleRoot_apply_of_ne hji]
    split_ifs with hj
    · rw [Glue.geometricForm_simpleRoot_of_colour_eq hc hji (hj.trans hi.symm)]
      norm_num
    · norm_num

/-- `t_e² = 1` (proves the export `tElt_mul_self`). -/
theorem tElt_mul_self' [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) : tElt cs c e * tElt cs c e = 1 := by
  unfold tElt
  exact wordProd_mul_self_of_colour cs hc e _ (fun i hi => by simpa using hi)

/-- `σ(t_e)` is an involution of `V`. -/
theorem tElt_apply_apply [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e)
        (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, tElt_mul_self' cs c hc e,
    Glue.geometricRepresentation_one_apply]

end Coord

section EpsForm

variable {B : Type*} [Fintype B]

theorem epsForm_zero_left (c : B → Bool) (v : B →₀ ℝ) : epsForm c 0 v = 0 := by
  simp [epsForm]

theorem epsForm_zero_right (c : B → Bool) (u : B →₀ ℝ) : epsForm c u 0 = 0 := by
  simp [epsForm]

theorem epsForm_add_left (c : B → Bool) (u u' v : B →₀ ℝ) :
    epsForm c (u + u') v = epsForm c u v + epsForm c u' v := by
  simp only [epsForm, ← Finset.sum_add_distrib, Finsupp.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem epsForm_add_right (c : B → Bool) (u v v' : B →₀ ℝ) :
    epsForm c u (v + v') = epsForm c u v + epsForm c u v' := by
  simp only [epsForm, ← Finset.sum_add_distrib, Finsupp.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem epsForm_single_left (c : B → Bool) (a : B) (r : ℝ) (v : B →₀ ℝ) :
    epsForm c (Finsupp.single a r) v = (if c a then 1 else -1) * r * v a := by
  unfold epsForm
  rw [Fintype.sum_eq_single a]
  · rw [Finsupp.single_eq_same]
  · intro x hx
    rw [Finsupp.single_eq_of_ne hx, mul_zero, zero_mul]

theorem epsForm_single_right (c : B → Bool) (u : B →₀ ℝ) (b : B) (s : ℝ) :
    epsForm c u (Finsupp.single b s) = (if c b then 1 else -1) * u b * s := by
  unfold epsForm
  rw [Fintype.sum_eq_single b]
  · rw [Finsupp.single_eq_same]
  · intro x hx
    rw [Finsupp.single_eq_of_ne hx, mul_zero]

end EpsForm

section FZB

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- (FZ-b) on basis vectors `u = r α_a`, `v = s α_b`. -/
theorem fz_b_single [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (a b : B) (r s : ℝ) :
    epsForm c (Finsupp.single a r)
        (CoxeterSystem.geometricRepresentation cs (tElt cs c e) (Finsupp.single b s)) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) (Finsupp.single a r))
        (Finsupp.single b s) := by
  rw [epsForm_single_left, epsForm_single_right, tElt_apply_coord cs c hc e,
    tElt_apply_coord cs c hc (!e), form_simpleRoot_single, form_simpleRoot_single,
    Glue.geometricForm_comm (simpleRoot b) (simpleRoot a)]
  by_cases hab : a = b
  · subst hab
    rw [Glue.geometricForm_simpleRoot_self, Finsupp.single_eq_same, Finsupp.single_eq_same]
    cases e <;> cases hca : c a <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, ↓reduceIte] <;> ring
  · rw [Finsupp.single_eq_of_ne hab, Finsupp.single_eq_of_ne (Ne.symm hab)]
    by_cases hcab : c a = c b
    · rw [Glue.geometricForm_simpleRoot_of_colour_eq hc hab hcab]
      simp
    · cases e <;> cases hca : c a <;> cases hcb : c b <;> simp_all <;> ring

end FZB

section FZA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem tElt_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (hS : Defs.SuppCFacts cs)
    {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hne : ∀ k, c k = e → β ≠ simpleRoot k) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) β ∈ positiveRoots cs := by
  have hroot : CoxeterSystem.geometricRepresentation cs (tElt cs c e) β ∈ roots cs :=
    Glue.geometricRepresentation_mem_roots cs _ hβ.1
  by_cases h : ∃ j, c j ≠ e ∧ 0 < β j
  · obtain ⟨j, hj, hpos⟩ := h
    apply Glue.mem_positiveRoots_of_pos cs hroot (i := j)
    rw [tElt_apply_of_ne cs c hc β hj]
    exact hpos
  · simp only [not_exists, not_and, not_lt] at h
    have hsupp : ∀ j, β j ≠ 0 → c j = e := by
      intro j hj
      by_contra hce
      exact hj (le_antisymm (h j hce) (hβ.2 j))
    obtain ⟨k, hk | hk⟩ := hS β hβ.1 (fun i j hi hj hadj =>
      Glue.colour_ne_of_adj hc hadj ((hsupp i hi).trans (hsupp j hj).symm))
    · exfalso
      have hck : c k = e := hsupp k (by rw [hk, Glue.simpleRoot_apply_self]; norm_num)
      exact hne k hck hk
    · exfalso
      apply Glue.not_isNonneg_neg_simpleRoot k
      rw [← hk]
      exact hβ.2

end FZA

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem tElt_apply [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) (j : B) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
      if c j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  exact tElt_apply_coord cs c hc e v j

theorem tElt_mul_self [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) : tElt cs c e * tElt cs c e = 1 := by
  exact tElt_mul_self' cs c hc e

theorem fz_b [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (u v : B →₀ ℝ) :
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v := by
  induction u using Finsupp.induction_linear with
  | zero => rw [epsForm_zero_left, map_zero, epsForm_zero_left, neg_zero]
  | add u₁ u₂ h₁ h₂ => rw [epsForm_add_left, map_add, epsForm_add_left, h₁, h₂, neg_add]
  | single a r =>
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, epsForm_zero_right, epsForm_zero_right, neg_zero]
    | add v₁ v₂ h₁ h₂ => rw [map_add, epsForm_add_right, epsForm_add_right, h₁, h₂, neg_add]
    | single b s => exact fz_b_single cs c hc e a b r s

theorem fz_a [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (hS : Defs.SuppCFacts cs) :
    Set.BijOn (tau cs c e) (aprRoots cs) (aprRoots cs) ∧
      (∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α) ∧
      ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
        tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α := by
  classical
  have hcond : ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
      ¬ ∃ i, c i ≠ e ∧ α = -simpleRoot i := by
    rintro α (hα | ⟨i, hi, rfl⟩) ⟨i', hi', hα'⟩
    · apply Glue.not_isNonneg_neg_simpleRoot i'
      rw [← hα']
      exact hα.2
    · have hii : i = i' :=
        Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) (neg_injective hα')
      exact hi' (by rw [← hii]; exact hi)
  have h3 : ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
      tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α := by
    intro α hα
    rw [tau, ite_eq_right (hcond α hα)]
  have hinv : ∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α := by
    intro α hα
    by_cases hA : ∃ i, c i ≠ e ∧ α = -simpleRoot i
    · have h1 : tau cs c e α = α := by rw [tau, ite_eq_left hA]
      rw [h1, h1]
    · simp only [aprRoots, Set.mem_union, Set.mem_range] at hα
      have hα' : α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i} := by
        rcases hα with hα | ⟨i, rfl⟩
        · exact Or.inl hα
        · refine Or.inr ⟨i, ?_, rfl⟩
          by_contra hi
          exact hA ⟨i, hi, rfl⟩
      rw [h3 α hα']
      have hB : ¬ ∃ i, c i ≠ e ∧
          CoxeterSystem.geometricRepresentation cs (tElt cs c e) α = -simpleRoot i := by
        rintro ⟨i', hi', hTα⟩
        have hαi : α i' = -1 := by
          have h : CoxeterSystem.geometricRepresentation cs (tElt cs c e)
              (CoxeterSystem.geometricRepresentation cs (tElt cs c e) α) =
              CoxeterSystem.geometricRepresentation cs (tElt cs c e) (-simpleRoot i') := by
            rw [hTα]
          rw [tElt_apply_apply cs c hc e] at h
          rw [h, tElt_apply_of_ne cs c hc _ hi', Finsupp.neg_apply, Glue.simpleRoot_apply_self]
        rcases hα' with hα' | ⟨i, hi, rfl⟩
        · linarith [hα'.2 i']
        · have hii : i' ≠ i := by
            rintro rfl
            exact hi' hi
          rw [Finsupp.neg_apply, Glue.simpleRoot_apply_of_ne hii] at hαi
          norm_num at hαi
      rw [tau, ite_eq_right hB, tElt_apply_apply cs c hc e]
  have hmaps : Set.MapsTo (tau cs c e) (aprRoots cs) (aprRoots cs) := by
    intro α hα
    by_cases hA : ∃ i, c i ≠ e ∧ α = -simpleRoot i
    · rw [tau, ite_eq_left hA]
      exact hα
    · simp only [aprRoots, Set.mem_union, Set.mem_range] at hα
      rcases hα with hα | ⟨i, rfl⟩
      · rw [h3 α (Or.inl hα)]
        by_cases hk : ∃ k, c k = e ∧ α = simpleRoot k
        · obtain ⟨k, hk, rfl⟩ := hk
          rw [tElt_apply_simpleRoot cs c hc hk]
          exact Or.inr (Set.mem_range_self k)
        · exact Or.inl (tElt_mem_positiveRoots cs c hc e hS hα (fun k hk' h => hk ⟨k, hk', h⟩))
      · have hi : c i = e := by
          by_contra hi
          exact hA ⟨i, hi, rfl⟩
        rw [h3 _ (Or.inr ⟨i, hi, rfl⟩), map_neg, tElt_apply_simpleRoot cs c hc hi, neg_neg]
        exact Or.inl (Glue.simpleRoot_mem_positiveRoots cs i)
  exact ⟨Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps, hinv, h3⟩

end Exports

end TProd

end F19
