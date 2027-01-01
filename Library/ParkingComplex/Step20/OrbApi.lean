/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step20.TauApi
public import Library.ParkingComplex.Step20.PathApi

@[expose] public section

/-!
# When two walk positions give the same root, and the orbits of `R`

HAND PROOF. Let `w_k(t)`, `0 ≤ k ≤ h + 1`, be the walk from `-α_t` to `-α_(t')`. For `1 ≤ k ≤ h` the
root `w_k(t)` is `x α_t`, where `x` is the product of a prefix of an alternating word of colour
classes.

(1) If two positions have the same step colour, both roots come from prefixes of the same reduced
word. Roots that belong to different places of a reduced word are different; so equal roots have the
same start and the same position (`walk_same_e`). (2) If the step colours are different, reverse one
walk: the reversal of the walk of `t` is the walk of `t'`, and it changes the step colour, by the
relation between the parity of `h` and the colours of `t` and `t'`. So `w_k(t) = w_k'(t_1)` holds
exactly when `(t_1, k') = (t, k)`, or `t_1 = t'` and `k + k' = h + 1` (`walk_eq_iff`).

(3) `R` moves two places forward or backward on a walk, depending on the step colour (`Rphi_fwd`,
`Rphi_bwd`). So a power of `R` takes a root to an end of its walk, that is, to a negative simple
root (`Rphi_orbit`), and two walks with the same step colour move together (`lockstep`).

(4) The set of the terms of a walk is closed under `τ_+` and `τ_-`, and each term is reached from
`-α_t`; so it is the orbit of `-α_t` (`tauOrbit_eq_walk`). By (2) this gives `path_O`. If
`t' ≠ t`, the `h + 2` terms are different. If `t' = t`, then `h` is even, the terms `w_k` and
`w_(h+1-k)` agree, so the orbit has the first `(h + 2)/2` terms, and the last of them is a positive
root that the next step fixes.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F20

namespace OrbApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The step colour flips from one position to the next. -/
theorem stepCol_succ (b : Bool) (k : ℕ) :
    (if (k + 1) % 2 = 0 then b else !b) = !(if k % 2 = 0 then b else !b) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : ¬ (k + 1) % 2 = 0 := by omega
    rw [ite_eq_right h1, ite_eq_left h]
  · have h1 : (k + 1) % 2 = 0 := by omega
    have h2 : ¬ k % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, Bool.not_not]

/-- Two positions later, the same step colour. -/
theorem stepCol_add_two (b : Bool) (k : ℕ) :
    (if (k + 1 + 1) % 2 = 0 then b else !b) = (if k % 2 = 0 then b else !b) := by
  rw [stepCol_succ, stepCol_succ, Bool.not_not]

/-- The `(k + 1)`-th factor of the alternating word starting with `e_k(t)` has the colour of `t`. -/
theorem stepCol_stepCol (b : Bool) (k : ℕ) :
    (if k % 2 = 0 then (if k % 2 = 0 then b else !b) else !(if k % 2 = 0 then b else !b)) = b := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h, ite_eq_left h]
  · have h2 : ¬ k % 2 = 0 := by omega
    rw [ite_eq_right h2, ite_eq_right h2, Bool.not_not]

theorem bool_eq_not_of_ne {b c : Bool} (h : ¬ b = c) : b = !c := by
  revert h
  cases b <;> cases c <;> decide

theorem mem_classList_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

/-- `awList χ e (k + 1)` is `awList χ e k` followed by the class of the `(k + 1)`-th colour. -/
theorem awList_succ_right [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    ∀ e : Bool, awList χ e (k + 1) = awList χ e k ++ classList χ (if k % 2 = 0 then e else !e) := by
  induction k with
  | zero =>
    intro e
    have h0 : (0 : ℕ) % 2 = 0 := rfl
    show classList χ e ++ [] = [] ++ classList χ (if 0 % 2 = 0 then e else !e)
    rw [ite_eq_left h0, List.append_nil, List.nil_append]
  | succ k ih =>
    intro e
    have hc : (if k % 2 = 0 then !e else !!e) = (if (k + 1) % 2 = 0 then e else !e) := by
      rw [stepCol_succ]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [ite_eq_left h, ite_eq_left h]
      · have h2 : ¬ k % 2 = 0 := by omega
        rw [ite_eq_right h2, ite_eq_right h2]
    show classList χ e ++ awList χ (!e) (k + 1) = (classList χ e ++ awList χ (!e) k) ++ _
    rw [ih (!e), hc, List.append_assoc]

/-- `awList χ e k` is a prefix of `awList χ e n` for `k ≤ n`. -/
theorem awList_prefix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k n : ℕ)
    (hn : k ≤ n) : ∃ D, awList χ e n = awList χ e k ++ D := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      exact ⟨[], (List.append_nil _).symm⟩
    · obtain ⟨D, hD⟩ := ih h
      exact ⟨D ++ classList χ (if n % 2 = 0 then e else !e), by
        rw [awList_succ_right, hD, List.append_assoc]⟩

/-- For `k < n`, `awList χ e n = awList χ e k ++ (class of the (k+1)-th colour) ++ D`. -/
theorem awList_split [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k n : ℕ)
    (hn : k < n) :
    ∃ D, awList χ e n = awList χ e k ++ (classList χ (if k % 2 = 0 then e else !e) ++ D) := by
  obtain ⟨D, hD⟩ := awList_prefix χ e (k + 1) n hn
  exact ⟨D, by rw [hD, awList_succ_right, List.append_assoc]⟩

/-- Every prefix `awList χ e k` (`k ≤ h`) of the reduced word (HRED) is reduced. -/
theorem isReduced_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (e : Bool) (k : ℕ) (hk : k ≤ χ.order) :
    cs.length (cs.wordProd (awList χ e k)) = (awList χ e k).length := by
  obtain ⟨D, hD⟩ := awList_prefix χ e k χ.order hk
  have h := (hRED e).take (awList χ e k).length
  rw [hD, List.take_left' rfl] at h
  exact h

/-- A simple reflection commutes with every word in letters of its own colour. -/
theorem commute_simple_wordProd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (l : List B)
    (hl : ∀ j ∈ l, χ.colour j = χ.colour t) : Commute (cs.simple t) (cs.wordProd l) := by
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil]
    exact Commute.one_right _
  | cons a l ih =>
    rw [CoxeterSystem.wordProd_cons]
    have ha : χ.colour a = χ.colour t := hl a (by simp)
    exact (χ.comm t a ha.symm).mul_right (ih fun j hj => hl j (List.mem_cons_of_mem a hj))

/-- The class product of the colour of `t` is `s_t` times a word of length `|class| - 1`. -/
theorem classList_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    ∃ l : List B, cs.wordProd (classList χ (χ.colour t)) = cs.simple t * cs.wordProd l ∧
      l.length + 1 = (classList χ (χ.colour t)).length := by
  have ht : t ∈ classList χ (χ.colour t) := (mem_classList_iff χ _ t).2 rfl
  obtain ⟨l1, l2, h12⟩ := List.append_of_mem ht
  have hc : Commute (cs.simple t) (cs.wordProd l1) := by
    apply commute_simple_wordProd cs χ t l1
    intro j hj
    have hj' : j ∈ classList χ (χ.colour t) := by
      rw [h12]
      exact List.mem_append_left _ hj
    exact (mem_classList_iff χ _ j).1 hj'
  refine ⟨l1 ++ l2, ?_, ?_⟩
  · rw [h12]
    simp only [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons]
    calc cs.wordProd l1 * (cs.simple t * cs.wordProd l2)
        = cs.wordProd l1 * cs.simple t * cs.wordProd l2 := (mul_assoc _ _ _).symm
      _ = cs.simple t * cs.wordProd l1 * cs.wordProd l2 := by rw [hc.eq]
      _ = cs.simple t * (cs.wordProd l1 * cs.wordProd l2) := mul_assoc _ _ _
  · rw [h12]
    simp only [List.length_append, List.length_cons]
    omega

theorem length_mul_le_of_root_eq (cs : CoxeterSystem M W) (x z : W) (a b : B)
    (h : CoxeterSystem.geometricRepresentation cs x (simpleRoot a) =
      CoxeterSystem.geometricRepresentation cs (x * cs.simple a * z) (simpleRoot b)) :
    cs.length (x * cs.simple a * z * cs.simple b) ≤ cs.length x + cs.length z := by
  have hc := Glue.conj_eq_of_root_eq cs h
  have key : x * cs.simple a * z * cs.simple b = x * z := by
    have h1 : x * cs.simple a * z * cs.simple b =
        x * cs.simple a * z * cs.simple b * (x * cs.simple a * z)⁻¹ * (x * cs.simple a * z) := by
      rw [inv_mul_cancel_right]
    rw [h1, ← hc]
    calc x * cs.simple a * x⁻¹ * (x * cs.simple a * z)
        = x * (cs.simple a * cs.simple a) * z := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = x * z := by rw [cs.simple_mul_simple_self, mul_one]
  rw [key]
  exact cs.length_mul_le x z

theorem length_le_mul_simple_of_mem (cs : CoxeterSystem M W) (y : W) (b : B)
    (h : CoxeterSystem.geometricRepresentation cs y (simpleRoot b) ∈ positiveRoots cs) :
    cs.length y ≤ cs.length (y * cs.simple b) := by
  rcases Nat.lt_or_ge (cs.length (y * cs.simple b)) (cs.length y) with hlt | hle
  · exfalso
    have h1 := Glue.nonpos_of_length_gt cs y b hlt
    apply Glue.root_ne_zero cs h.1
    ext l
    rw [Finsupp.zero_apply]
    exact le_antisymm (h1 l) (h.2 l)
  · exact hle

/-- KEY LEMMA (distinct inversion roots of the reduced alternating word): for `k < k' ≤ h`, `t` of the colour of the
`(k + 1)`-th factor of `awList χ e` and `σ(x_{k'}) α_{t'}` positive, `σ(x_k) α_t ≠ σ(x_{k'}) α_{t'}`. -/
theorem awList_root_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (e : Bool) (t t' : B) (k k' : ℕ)
    (hkk : k < k') (hk' : k' ≤ χ.order) (hf : (if k % 2 = 0 then e else !e) = χ.colour t)
    (hpos : CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k')) (simpleRoot t') ∈
      positiveRoots cs) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k)) (simpleRoot t) ≠
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k')) (simpleRoot t') := by
  intro hroot
  obtain ⟨D, hD⟩ := awList_split χ e k k' hkk
  rw [hf] at hD
  obtain ⟨l, hl, hlen⟩ := classList_split cs χ t
  have hy : cs.wordProd (awList χ e k') =
      cs.wordProd (awList χ e k) * cs.simple t * (cs.wordProd l * cs.wordProd D) := by
    rw [hD, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append, hl]
    simp only [mul_assoc]
  have hr : cs.length (cs.wordProd (awList χ e k')) = (awList χ e k').length :=
    isReduced_awList cs χ hRED e k' hk'
  have hlen' : (awList χ e k').length = (awList χ e k).length + (l.length + 1 + D.length) := by
    rw [hD]
    simp only [List.length_append]
    omega
  rw [hy] at hroot hpos hr
  have hA := length_mul_le_of_root_eq cs _ _ t t' hroot
  have hB := length_le_mul_simple_of_mem cs _ t' hpos
  have hlx := cs.length_wordProd_le (awList χ e k)
  have hlz := cs.length_mul_le (cs.wordProd l) (cs.wordProd D)
  have hl1 := cs.length_wordProd_le l
  have hl2 := cs.length_wordProd_le D
  omega

theorem neg_simpleRoot_inj (i j : B) : -simpleRoot i = -simpleRoot j ↔ i = j := by
  rw [neg_inj]
  exact Finsupp.single_left_inj one_ne_zero

theorem neg_simpleRoot_ne_of_nonneg (i : B) (β : B →₀ ℝ) (hβ : IsNonneg β) : -simpleRoot i ≠ β := by
  intro h
  have h1 := hβ i
  rw [← h, Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h1
  norm_num at h1

theorem tauC_neg_simpleRoot_of_ne [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B)
    (hi : χ.colour i ≠ e) : tauC χ e (-simpleRoot i) = -simpleRoot i := by
  unfold tauC
  rw [ite_eq_left ⟨i, hi, rfl⟩]

/-- `q_2(t), …, q_{h+1}(t)` are positive roots (`PathApi.path_P` (1), 0-based). -/
theorem qWalk_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : k < χ.order) : qWalk χ t (k + 1) ∈ positiveRoots cs := by
  have h := (PathApi.path_P cs hirr χ hRED hSC t).1 (k + 2) (by omega) (by omega)
  have e : k + 2 - 1 = k + 1 := by omega
  rw [e] at h
  exact h

/-- `q_{h+2}(t) = -α_{ι t}` (`PathApi.path_P` (2), 0-based). -/
theorem walk_end [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : qWalk χ t (χ.order + 1) = -simpleRoot (opp cs Set.univ t) := by
  have h := (PathApi.path_P cs hirr χ hRED hSC t).2
  have e : χ.order + 2 - 1 = χ.order + 1 := by omega
  rw [e] at h
  exact h

/-- The step colour at position `h + 1` is not the colour of `ι t` (LEMMA CC parity). -/
theorem colour_opp_ne_stepCol_end [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) :
    χ.colour (opp cs Set.univ t) ≠ (if (χ.order + 1) % 2 = 0 then χ.colour t else !χ.colour t) := by
  obtain ⟨hev, hod, -, -⟩ := Glue.lemmaCC cs hirr χ
  rcases Nat.even_or_odd χ.order with h | h
  · have hc := hev.1 h t
    obtain ⟨r, hr⟩ := h
    have h1 : ¬ (χ.order + 1) % 2 = 0 := by omega
    rw [ite_eq_right h1, hc]
    cases χ.colour t <;> decide
  · have hc := hod.1 h t
    obtain ⟨r, hr⟩ := h
    have h1 : (χ.order + 1) % 2 = 0 := by omega
    rw [ite_eq_left h1]
    exact hc

/-- The walk stays at `-α_{ι t}` one step after its end: `q_{h+3}(t) = -α_{ι t}`. -/
theorem walk_end_succ [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : qWalk χ t (χ.order + 1 + 1) = -simpleRoot (opp cs Set.univ t) := by
  show tauC χ (if (χ.order + 1) % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (χ.order + 1)) = _
  rw [walk_end cs hirr χ hRED hSC t]
  exact tauC_neg_simpleRoot_of_ne χ _ _ (colour_opp_ne_stepCol_end cs hirr χ t)

/-- The three kinds of walk positions `0 ≤ k ≤ h + 1`: the start `-α_t`, the end `-α_{ι t}`, positive roots between. -/
theorem walk_cases [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : k ≤ χ.order + 1) :
    (k = 0 ∧ qWalk χ t k = -simpleRoot t) ∨
      (k = χ.order + 1 ∧ qWalk χ t k = -simpleRoot (opp cs Set.univ t)) ∨
      (∃ m, k = m + 1 ∧ m < χ.order ∧ qWalk χ t k ∈ positiveRoots cs) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    exact Or.inl ⟨rfl, rfl⟩
  · rcases Nat.lt_or_ge k (χ.order + 1) with hlt | hge
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact Or.inr (Or.inr ⟨m, rfl, by omega, qWalk_pos cs hirr χ hRED hSC t m (by omega)⟩)
    · obtain rfl : k = χ.order + 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, walk_end cs hirr χ hRED hSC t⟩)

/-- Same step colour at the two positions: equal positive walk values have the same start and position. -/
theorem walk_same_e [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k < χ.order) (hk' : k' < χ.order)
    (he : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
      (if k' % 2 = 0 then χ.colour t' else !χ.colour t'))
    (hq : qWalk χ t (k + 1) = qWalk χ t' (k' + 1)) : t' = t ∧ k = k' := by
  have hq1 := PathApi.qWalk_succ_eq cs χ hRED t k hk.le
  have hq2 := PathApi.qWalk_succ_eq cs χ hRED t' k' hk'.le
  have hP1 := qWalk_pos cs hirr χ hRED hSC t k hk
  have hP2 := qWalk_pos cs hirr χ hRED hSC t' k' hk'
  rw [hq1] at hP1
  rw [hq2] at hP2
  rw [hq1, hq2] at hq
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · rw [← he] at hP2 hq
    exact absurd hq (awList_root_ne cs χ hRED _ t t' k k' hlt hk'.le (stepCol_stepCol _ k) hP2)
  · rw [← he] at hq
    have h1 := Glue.geometricRepresentation_apply_injective cs _ hq
    exact ⟨((Finsupp.single_left_inj one_ne_zero).1 h1).symm, rfl⟩
  · rw [he] at hP1 hq
    exact absurd hq.symm (awList_root_ne cs χ hRED _ t' t k' k hgt hk.le (stepCol_stepCol _ k') hP1)

/-- Reversal flips the step colour: for `k + k'' + 1 = h`, `e_{k''}(ι t) = !e_k(t)` (LEMMA CC parity). -/
theorem stepCol_opp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) (k k'' : ℕ) (hkk : k + k'' + 1 = χ.order) :
    (if k'' % 2 = 0 then χ.colour (opp cs Set.univ t) else !χ.colour (opp cs Set.univ t)) =
      !(if k % 2 = 0 then χ.colour t else !χ.colour t) := by
  obtain ⟨hev, hod, -, -⟩ := Glue.lemmaCC cs hirr χ
  rcases Nat.even_or_odd χ.order with h | h
  · have hc := hev.1 h t
    obtain ⟨r, hr⟩ := h
    rw [hc]
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
    · have h2 : ¬ k'' % 2 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_left h1]
    · have h2 : k'' % 2 = 0 := by omega
      have h3 : ¬ k % 2 = 0 := by omega
      rw [ite_eq_left h2, ite_eq_right h3, Bool.not_not]
  · have hc : χ.colour (opp cs Set.univ t) = !χ.colour t := by
      have := hod.1 h t
      revert this
      cases χ.colour (opp cs Set.univ t) <;> cases χ.colour t <;> decide
    obtain ⟨r, hr⟩ := h
    rw [hc]
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
    · have h2 : k'' % 2 = 0 := by omega
      rw [ite_eq_left h2, ite_eq_left h1]
    · have h2 : ¬ k'' % 2 = 0 := by omega
      have h3 : ¬ k % 2 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_right h3]

/-- Equal positive walk values: same start and position, or reversed walks. -/
theorem walk_pos_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k < χ.order) (hk' : k' < χ.order)
    (hq : qWalk χ t (k + 1) = qWalk χ t' (k' + 1)) :
    (t' = t ∧ k = k') ∨ (t' = opp cs Set.univ t ∧ k + k' + 1 = χ.order) := by
  by_cases he : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
      (if k' % 2 = 0 then χ.colour t' else !χ.colour t')
  · exact Or.inl (walk_same_e cs hirr χ hRED hSC t t' k k' hk hk' he hq)
  · right
    have hinv := (Glue.opp_univ_involutive cs).1
    obtain ⟨k'', hk''⟩ : ∃ k'', k' + k'' + 1 = χ.order := ⟨χ.order - 1 - k', by omega⟩
    have htw := PathApi.twPath_b cs hirr χ hRED hSC (opp cs Set.univ t') (k' + 2) (by omega) (by omega)
    have e1 : χ.order + 3 - (k' + 2) - 1 = k'' + 1 := by omega
    have e2 : k' + 2 - 1 = k' + 1 := by omega
    rw [e1, e2, hinv t'] at htw
    have hq' : qWalk χ t (k + 1) = qWalk χ (opp cs Set.univ t') (k'' + 1) := hq.trans htw.symm
    have he' : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
        (if k'' % 2 = 0 then χ.colour (opp cs Set.univ t') else !χ.colour (opp cs Set.univ t')) := by
      rw [stepCol_opp cs hirr χ t' k' k'' hk'']
      exact bool_eq_not_of_ne he
    obtain ⟨h3, h4⟩ := walk_same_e cs hirr χ hRED hSC t (opp cs Set.univ t') k k'' hk (by omega) he' hq'
    refine ⟨?_, by omega⟩
    rw [← h3, hinv t']

/-- WALK COORDINATES, 0-based: for `k, k' ≤ h + 1`, `w_k(t) = w_{k'}(t')` iff `(t', k') = (t, k)` or
`t' = ι t` and `k + k' = h + 1`. -/
theorem walk_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k ≤ χ.order + 1) (hk' : k' ≤ χ.order + 1) :
    qWalk χ t k = qWalk χ t' k' ↔
      (t' = t ∧ k = k') ∨ (t' = opp cs Set.univ t ∧ k + k' = χ.order + 1) := by
  have hinv := (Glue.opp_univ_involutive cs).1
  constructor
  · intro hq
    rcases walk_cases cs hirr χ hRED hSC t k hk with ⟨h0, hv⟩ | ⟨h0, hv⟩ | ⟨m, hm, hmh, hv⟩ <;>
      rcases walk_cases cs hirr χ hRED hSC t' k' hk' with ⟨h0', hv'⟩ | ⟨h0', hv'⟩ | ⟨m', hm', hmh', hv'⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inl ⟨hq.symm, by omega⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      refine Or.inr ⟨?_, by omega⟩
      rw [hq, hinv t']
    · rw [hv] at hq
      exact absurd hq (neg_simpleRoot_ne_of_nonneg _ _ hv'.2)
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inr ⟨hq.symm, by omega⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inl ⟨(hinv.injective hq).symm, by omega⟩
    · rw [hv] at hq
      exact absurd hq (neg_simpleRoot_ne_of_nonneg _ _ hv'.2)
    · rw [hv'] at hq
      exact absurd hq.symm (neg_simpleRoot_ne_of_nonneg _ _ hv.2)
    · rw [hv'] at hq
      exact absurd hq.symm (neg_simpleRoot_ne_of_nonneg _ _ hv.2)
    · subst hm hm'
      rcases walk_pos_eq cs hirr χ hRED hSC t t' m m' hmh hmh' hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hsum⟩)
    · rfl
    · have htw := PathApi.twPath_b cs hirr χ hRED hSC t (k' + 1) (by omega) (by omega)
      have e1 : χ.order + 3 - (k' + 1) - 1 = k := by omega
      have e2 : k' + 1 - 1 = k' := by omega
      rw [e1, e2] at htw
      exact htw

theorem Rphi_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = tauC χ true (tauC χ false a) :=
  (TauApi.tau_eq cs χ).2.1 a

/-- (fwd) white step colour at `k`: `R w_k = w_{k+2}` (by definition of the walk). -/
theorem Rphi_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (k : ℕ)
    (hk : (if k % 2 = 0 then χ.colour t else !χ.colour t) = false) :
    Rphi χ (qWalk χ t k) = qWalk χ t (k + 1 + 1) := by
  have h2 : (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) = true := by
    rw [stepCol_succ, hk, Bool.not_false]
  rw [Rphi_eq_tau cs χ]
  show tauC χ true (tauC χ false (qWalk χ t k)) =
    tauC χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t)
      (tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k))
  rw [h2, hk]

/-- (bwd) black step colour at `k + 2`: `R w_{k+2} = w_k` (`TauApi.qWalk_back` twice). -/
theorem Rphi_bwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : (if (k + 1 + 1) % 2 = 0 then χ.colour t else !χ.colour t) = true) :
    Rphi χ (qWalk χ t (k + 1 + 1)) = qWalk χ t k := by
  have h1 : (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) = false := by
    have h := stepCol_succ (χ.colour t) (k + 1)
    rw [hk] at h
    revert h
    cases (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) <;> decide
  have h0 : (if k % 2 = 0 then χ.colour t else !χ.colour t) = true :=
    (stepCol_add_two (χ.colour t) k).symm.trans hk
  rw [Rphi_eq_tau cs χ]
  have e1 := TauApi.qWalk_back cs χ hSC t (k + 1)
  rw [h1] at e1
  rw [e1]
  have e0 := TauApi.qWalk_back cs χ hSC t k
  rw [h0] at e0
  exact e0

/-- (start) a white start `t`: `R w_1 = w_0 = -α_t`. -/
theorem Rphi_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (ht : χ.colour t = false) : Rphi χ (qWalk χ t 1) = -simpleRoot t := by
  have e0 : tauC χ false (qWalk χ t 1) = qWalk χ t 0 := by
    have h := TauApi.qWalk_back cs χ hSC t 0
    have h00 : (0 : ℕ) % 2 = 0 := rfl
    rw [ite_eq_left h00, ht] at h
    exact h
  rw [Rphi_eq_tau cs χ, e0]
  have hne : χ.colour t ≠ true := by rw [ht]; decide
  exact tauC_neg_simpleRoot_of_ne χ true t hne

/-- Forward chains (white step colour at `k`): one power of `R` takes both walks to their far ends. -/
theorem lockstep_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (d : ℕ) :
    ∀ k, k + d = χ.order + 1 → (if k % 2 = 0 then χ.colour t else !χ.colour t) = false →
      ∃ n, (Rphi χ)^[n] (qWalk χ t k) = -simpleRoot (opp cs Set.univ t) ∧
        (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot (opp cs Set.univ t') := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hkd hk
    have hk' : (if k % 2 = 0 then χ.colour t' else !χ.colour t') = false := by rw [htt']; exact hk
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · rcases Nat.lt_or_ge d 1 with hd1 | hd1
      · obtain rfl : k = χ.order + 1 := by omega
        exact ⟨0, walk_end cs hirr χ hRED hSC t, walk_end cs hirr χ hRED hSC t'⟩
      · obtain rfl : k = χ.order := by omega
        refine ⟨1, ?_, ?_⟩
        · show Rphi χ (qWalk χ t χ.order) = _
          rw [Rphi_fwd cs χ t _ hk]
          exact walk_end_succ cs hirr χ hRED hSC t
        · show Rphi χ (qWalk χ t' χ.order) = _
          rw [Rphi_fwd cs χ t' _ hk']
          exact walk_end_succ cs hirr χ hRED hSC t'
    · have hk2 : (if (k + 1 + 1) % 2 = 0 then χ.colour t else !χ.colour t) = false :=
        (stepCol_add_two (χ.colour t) k).trans hk
      obtain ⟨n, h1, h2⟩ := ih (d - 2) (by omega) (k + 1 + 1) (by omega) hk2
      refine ⟨n + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, Rphi_fwd cs χ t k hk]
        exact h1
      · rw [Function.iterate_succ_apply, Rphi_fwd cs χ t' k hk']
        exact h2

/-- Backward chains (black step colour at `k`): one power of `R` takes both walks back to their starts. -/
theorem lockstep_bwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (k : ℕ) :
    (if k % 2 = 0 then χ.colour t else !χ.colour t) = true →
      ∃ n, (Rphi χ)^[n] (qWalk χ t k) = -simpleRoot t ∧ (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot t' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hk' : (if k % 2 = 0 then χ.colour t' else !χ.colour t') = true := by rw [htt']; exact hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk1 | hk1
      · obtain rfl : k = 0 := by omega
        exact ⟨0, rfl, rfl⟩
      · obtain rfl : k = 1 := by omega
        have h10 : ¬ (1 : ℕ) % 2 = 0 := by decide
        have ht : χ.colour t = false := by
          rw [ite_eq_right h10] at hk
          revert hk
          cases χ.colour t <;> decide
        have ht' : χ.colour t' = false := by rw [htt']; exact ht
        exact ⟨1, Rphi_one cs χ hSC t ht, Rphi_one cs χ hSC t' ht'⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by omega⟩
      have hm : (if m % 2 = 0 then χ.colour t else !χ.colour t) = true :=
        (stepCol_add_two (χ.colour t) m).symm.trans hk
      obtain ⟨n, h1, h2⟩ := ih m (by omega) hm
      refine ⟨n + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, Rphi_bwd cs χ hSC t m hk]
        exact h1
      · rw [Function.iterate_succ_apply, Rphi_bwd cs χ hSC t' m hk']
        exact h2

/-- LOCKSTEP (internal form of the export `Rphi_lockstep`). -/
theorem lockstep [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ∃ n, ((Rphi χ)^[n] (qWalk χ t k) = -simpleRoot t ∧ (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot t') ∨
      ((Rphi χ)^[n] (qWalk χ t k) = -simpleRoot (opp cs Set.univ t) ∧
        (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot (opp cs Set.univ t')) := by
  cases hk0 : (if k % 2 = 0 then χ.colour t else !χ.colour t) with
  | false =>
    obtain ⟨n, h1, h2⟩ :=
      lockstep_fwd cs hirr χ hRED hSC t t' htt' (χ.order + 1 - k) k (by omega) hk0
    exact ⟨n, Or.inr ⟨h1, h2⟩⟩
  | true =>
    obtain ⟨n, h1, h2⟩ := lockstep_bwd cs χ hSC t t' htt' k hk0
    exact ⟨n, Or.inl ⟨h1, h2⟩⟩

theorem qWalk_mem_tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    ∃ l : List Bool, l.foldr (tauC χ) (-simpleRoot t) = qWalk χ t k := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(if k % 2 = 0 then χ.colour t else !χ.colour t) :: l, ?_⟩
    show tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (l.foldr (tauC χ) (-simpleRoot t)) =
      tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k)
    rw [hl]

/-- The walk set `{w_k(t) : k ≤ h + 1}` is closed under `τ_b` and `τ_w`. -/
theorem tauC_walk_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (e : Bool) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ∃ k', k' ≤ χ.order + 1 ∧ qWalk χ t k' = tauC χ e (qWalk χ t k) := by
  by_cases he : e = (if k % 2 = 0 then χ.colour t else !χ.colour t)
  · subst he
    rcases Nat.lt_or_ge k (χ.order + 1) with hlt | hge
    · exact ⟨k + 1, by omega, rfl⟩
    · obtain rfl : k = χ.order + 1 := by omega
      refine ⟨χ.order + 1, le_refl _, ?_⟩
      show qWalk χ t (χ.order + 1) = qWalk χ t (χ.order + 1 + 1)
      rw [walk_end_succ cs hirr χ hRED hSC t, walk_end cs hirr χ hRED hSC t]
  · have he' : e = !(if k % 2 = 0 then χ.colour t else !χ.colour t) := bool_eq_not_of_ne he
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      refine ⟨0, Nat.zero_le _, ?_⟩
      have h00 : (0 : ℕ) % 2 = 0 := rfl
      rw [ite_eq_left h00] at he'
      have hne : χ.colour t ≠ e := by
        rw [he']
        cases χ.colour t <;> decide
      exact (tauC_neg_simpleRoot_of_ne χ e t hne).symm
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      refine ⟨m, by omega, ?_⟩
      rw [he', stepCol_succ, Bool.not_not]
      exact (TauApi.qWalk_back cs χ hSC t m).symm

/-- ORBIT = WALK SET: `tauOrbit χ (-α_t) = {w_k(t) : k ≤ h + 1}`. -/
theorem tauOrbit_eq_walk [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : tauOrbit χ (-simpleRoot t) = {b | ∃ k, k ≤ χ.order + 1 ∧ qWalk χ t k = b} := by
  ext b
  simp only [tauOrbit, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact ⟨0, Nat.zero_le _, rfl⟩
    | cons e l ih =>
      obtain ⟨k, hk, hkl⟩ := ih
      rw [List.foldr_cons, ← hkl]
      exact tauC_walk_mem cs hirr χ hRED hSC t e k hk
  · rintro ⟨k, -, rfl⟩
    exact qWalk_mem_tauOrbit χ t k

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  have horb := tauOrbit_eq_walk cs hirr χ hRED hSC t
  constructor
  · intro hne
    constructor
    · intro i hi j hj hij
      have hi' := Set.mem_Icc.mp hi
      have hj' := Set.mem_Icc.mp hj
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', j = k' + 1 := ⟨j - 1, by omega⟩
      have hq : qWalk χ t k = qWalk χ t k' := hij
      rcases (walk_eq_iff cs hirr χ hRED hSC t t k k' (by omega) (by omega)).1 hq with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]
      · exact absurd h.symm hne
    · rw [horb]
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k + 1, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j - 1, by omega, rfl⟩
  · intro hfix
    have heven : Even χ.order := by
      rcases Nat.even_or_odd χ.order with h | h
      · exact h
      · exact absurd hfix ((PathApi.path_COR cs hirr χ).2.2.1 h t)
    have hpos : 0 < χ.order := (isOfFinOrder_of_finite _).orderOf_pos
    obtain ⟨m, hm⟩ := heven
    have hL : (χ.order + 2) / 2 = m + 1 := by omega
    have hfold : ∀ k, k ≤ χ.order + 1 → qWalk χ t (χ.order + 1 - k) = qWalk χ t k := by
      intro k hk
      have h := PathApi.twPath_b cs hirr χ hRED hSC t (k + 1) (by omega) (by omega)
      have e1 : χ.order + 3 - (k + 1) - 1 = χ.order + 1 - k := by omega
      have e2 : k + 1 - 1 = k := by omega
      rw [e1, e2, hfix] at h
      exact h
    refine ⟨⟨m, hm⟩, ?_, ?_, ?_⟩
    · rw [horb, hL]
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_or_ge k (m + 1) with hkm | hkm
        · exact ⟨k + 1, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]⟩
        · refine ⟨χ.order + 1 - k + 1, ⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_sub_cancel]
          exact hfold k hk
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j - 1, by omega, rfl⟩
    · rw [hL]
      exact (PathApi.path_P cs hirr χ hRED hSC t).1 (m + 1) (by omega) (by omega)
    · rw [hL]
      have hcol : (if (m + 1) % 2 = 1 then χ.colour t else !χ.colour t) =
          (if m % 2 = 0 then χ.colour t else !χ.colour t) := by
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · have h1 : (m + 1) % 2 = 1 := by omega
          rw [ite_eq_left h1, ite_eq_left h]
        · have h1 : ¬ (m + 1) % 2 = 1 := by omega
          have h2 : ¬ m % 2 = 0 := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hcol, Nat.add_sub_cancel]
      have h := hfold m (by omega)
      have e : χ.order + 1 - m = m + 1 := by omega
      rw [e] at h
      exact h

theorem Rphi_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  intro a ha
  obtain ⟨t, j, hj1, hj2, rfl⟩ := PathApi.walk_cover cs hirr χ hRED hSC a ha
  obtain ⟨n, h | h⟩ := lockstep cs hirr χ hRED hSC t t rfl (j - 1) (by omega)
  · exact ⟨n, t, h.1⟩
  · exact ⟨n, opp cs Set.univ t, h.1⟩

end Exports

end OrbApi

end F20
