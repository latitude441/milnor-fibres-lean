/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step20.TauApi

@[expose] public section

/-!
# The walk from a negative simple root to a negative simple root

HAND PROOF. Assume that the alternating word of `h` colour classes is reduced. It is a word for the
longest element `w₀`.

(1) Let `k < h` and let `x_k` be the product of the first `k` classes of the alternating word whose
class `k + 1` has the colour of `t`. In the class `k + 1` write the letters before `t`, then `t`.
The word up to and with `t` is a prefix of a reduced word, so its last letter makes the length
larger, and the root of the word before `t` applied to `α_t` is `≥ 0`. The letters before `t` have
the colour of `t` and fix `α_t`. So `x_k α_t` is a positive root (`prefix_nonneg`).

(2) By induction on `k` the term `k + 1` of the walk is `x_k α_t` for `k ≤ h` (`qWalk_succ_eq`). So
these terms are positive roots, and for `k = h` the term is `w₀ α_t = -α_(t')` (`path_P`). The
reversed walk is the walk of `t'`, since each step is an involution (`twPath_b`).

(3) Each almost positive root is in a walk (`walk_cover`): let `a` be a positive root. `w₀⁻¹ a` is
not positive, so there is a first `m + 1` such that `x_(m+1)⁻¹ a` is not positive. Then `x_m⁻¹ a` is
a positive root that the next class sends to a root that is not positive, so it is a simple root
`α_l` of the colour of this class. So `a = x_m α_l` is a term of the walk of `l`. A negative simple
root is the first term of its walk.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F20

namespace PathApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The step colour at `k + 1` is the negation of the step colour at `k` (idiom I6). -/
theorem stepColour_succ (b : Bool) (k : ℕ) :
    (if (k + 1) % 2 = 0 then b else !b) = !(if k % 2 = 0 then b else !b) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Walk reversal of step colours: with `b' = b` for `h` even and `b' = !b` for `h` odd, the step colour of
`b` at `h - i` is the step colour of `b'` at `i` (`i ≤ h`). -/
theorem stepColour_rev (b b' : Bool) (h i : ℕ) (hi : i ≤ h)
    (hb : (h % 2 = 0 → b' = b) ∧ (h % 2 = 1 → b' = !b)) :
    (if (h - i) % 2 = 0 then b else !b) = (if i % 2 = 0 then b' else !b') := by
  rcases Nat.mod_two_eq_zero_or_one h with hh | hh
  · rw [hb.1 hh]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · have h3 : (h - i) % 2 = 0 := by omega
      simp [h3, hi2]
    · have h3 : (h - i) % 2 = 1 := by omega
      simp [h3, hi2]
  · rw [hb.2 hh]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · have h3 : (h - i) % 2 = 1 := by omega
      simp [h3, hi2]
    · have h3 : (h - i) % 2 = 0 := by omega
      simp [h3, hi2]

/-- Two different Booleans: one is the negation of the other. -/
theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  revert h
  cases a <;> cases b <;> decide

/-- (P1) `awList` by snoc: the factor `k + 1` of the alternating word starting with `e` has the colour `e` for `k`
even and `!e` for `k` odd. -/
theorem awList_succ' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    awList χ e (k + 1) = awList χ e k ++ classList χ (if k % 2 = 0 then e else !e) := by
  induction k generalizing e with
  | zero => simp [awList]
  | succ k ih =>
    have hc : (if k % 2 = 0 then !e else !!e) = (if (k + 1) % 2 = 0 then e else !e) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [h, h1]
    calc awList χ e (k + 1 + 1) = classList χ e ++ awList χ (!e) (k + 1) := rfl
      _ = classList χ e ++ (awList χ (!e) k ++ classList χ (if k % 2 = 0 then !e else !!e)) := by
          rw [ih (!e)]
      _ = (classList χ e ++ awList χ (!e) k) ++ classList χ (if (k + 1) % 2 = 0 then e else !e) := by
          rw [hc, List.append_assoc]
      _ = awList χ e (k + 1) ++ classList χ (if (k + 1) % 2 = 0 then e else !e) := rfl

/-- (P1) The alternating word of `k` factors is a prefix of the one of `n ≥ k` factors. -/
theorem awList_prefix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) {k n : ℕ}
    (h : k ≤ n) : awList χ e k <+: awList χ e n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rw [awList_succ']
    exact ih.trans (List.prefix_append _ _)

/-- A prefix of a reduced word is reduced (idiom I10). -/
theorem isReduced_of_prefix {cs : CoxeterSystem M W} {l l' : List B} (h : cs.IsReduced l')
    (hp : l <+: l') : cs.IsReduced l := by
  have h2 := h.take l.length
  rwa [← List.prefix_iff_eq_take.mp hp] at h2

/-- The colour class `e` as a list contains exactly the nodes of colour `e` (idiom I13). -/
theorem mem_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

/-- (P2) A word in letters of the colour of `t`, all different from `t`, fixes `α_t` (distinct simple roots of one
colour are orthogonal). -/
theorem fix_of_same_colour [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    ∀ l : List B, (∀ j ∈ l, χ.colour j = χ.colour t ∧ j ≠ t) →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot t) = simpleRoot t := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | cons j l ih =>
    intro hl
    have hj := hl j (List.mem_cons.2 (Or.inl rfl))
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      ih (fun i hi => hl i (List.mem_cons.2 (Or.inr hi))), Glue.geometricRepresentation_simple_apply,
      Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hj.2 hj.1, mul_zero, zero_smul, sub_zero]

theorem prefix_nonneg_aux [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (t : B) (e : Bool) (k : ℕ) (hk : k < χ.order)
    (hf : (if k % 2 = 0 then e else !e) = χ.colour t) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k)) (simpleRoot t)) := by
  have htmem : t ∈ classList χ (χ.colour t) := (mem_classList χ _ t).2 rfl
  obtain ⟨s, r, hsr⟩ := List.append_of_mem htmem
  have hnd : (classList χ (χ.colour t)).Nodup := Finset.nodup_toList _
  rw [hsr] at hnd
  have hts : ∀ j ∈ s, χ.colour j = χ.colour t ∧ j ≠ t := by
    intro j hj
    refine ⟨?_, ?_⟩
    · have hj' : j ∈ classList χ (χ.colour t) := by
        rw [hsr]
        exact List.mem_append_left _ hj
      exact (mem_classList χ _ j).1 hj'
    · exact (List.nodup_append.mp hnd).2.2 j hj t (List.mem_cons.2 (Or.inl rfl))
  have hP : awList χ e k ++ (s ++ [t]) <+: awList χ e χ.order := by
    refine List.IsPrefix.trans ?_ (awList_prefix χ e (Nat.succ_le_of_lt hk))
    rw [awList_succ', hf, hsr]
    exact ⟨r, by simp⟩
  have hred := isReduced_of_prefix (hRED e) hP
  have hlen : cs.length (cs.wordProd (awList χ e k ++ s)) <
      cs.length (cs.wordProd (awList χ e k ++ s) * cs.simple t) := by
    have h1 : cs.length (cs.wordProd (awList χ e k ++ (s ++ [t]))) =
        (awList χ e k ++ (s ++ [t])).length := hred
    rw [← List.append_assoc, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton] at h1
    have h3 := cs.length_wordProd_le (awList χ e k ++ s)
    simp only [List.length_append, List.length_singleton] at h1 h3
    omega
  have hnn := Glue.nonneg_of_length_lt cs _ t hlen
  rwa [CoxeterSystem.wordProd_append, Glue.geometricRepresentation_mul_apply,
    fix_of_same_colour cs χ t s hts] at hnn

/-- (P3) prefix positivity: for `k < h`, `σ(x_k) α_t ≥ 0` with `x_k` the product of the alternating word of `k`
factors starting with the step colour `e_k(t)` (whose factor `k + 1` has the colour of `t`). -/
theorem prefix_nonneg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (t : B) (k : ℕ) (hk : k < χ.order) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs
      (cs.wordProd (awList χ (if k % 2 = 0 then χ.colour t else !χ.colour t) k)) (simpleRoot t)) := by
  refine prefix_nonneg_aux cs χ hRED t _ k hk ?_
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [h]
  · simp [h]

/-- `altProd x y (2 m) = (x y)^m`. -/
theorem altProd_two_mul {G : Type*} [Monoid G] (x y : G) (m : ℕ) :
    F9.altProd x y (2 * m) = (x * y) ^ m := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, F9.Glue.altProd_succ, F9.Glue.altProd_succ, ih, pow_succ',
      mul_assoc]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem qWalk_succ_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (t : B) (k : ℕ) (hk : k ≤ χ.order) :
    qWalk χ t (k + 1) = CoxeterSystem.geometricRepresentation cs
      (cs.wordProd (awList χ (if k % 2 = 0 then χ.colour t else !χ.colour t) k)) (simpleRoot t) := by
  induction k with
  | zero =>
    show qWalk χ t 1 = _
    rw [TauApi.qWalk_one]
    show simpleRoot t = CoxeterSystem.geometricRepresentation cs (cs.wordProd []) (simpleRoot t)
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    have hlt : k < χ.order := by omega
    have hstep : qWalk χ t (k + 1 + 1) =
        tauC χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (k + 1)) := rfl
    rw [hstep, ih hlt.le, TauApi.tauC_of_nonneg cs χ _ _ (prefix_nonneg cs χ hRED t k hlt)]
    have hw : awList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) (k + 1) =
        classList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) ++
          awList χ (if k % 2 = 0 then χ.colour t else !χ.colour t) k := by
      rw [show awList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) (k + 1) =
          classList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) ++
            awList χ (!(if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t)) k from rfl,
        stepColour_succ, Bool.not_not]
    rw [hw, CoxeterSystem.wordProd_append, Glue.wordProd_classList, Glue.geometricRepresentation_mul_apply]

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  refine ⟨?_, ?_⟩
  · intro j hj1 hj2
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hk : k < χ.order := by omega
    rw [show k + 2 - 1 = k + 1 by omega, qWalk_succ_eq cs χ hRED t k hk.le]
    exact ⟨⟨_, t, rfl⟩, prefix_nonneg cs χ hRED t k hk⟩
  · rw [show χ.order + 2 - 1 = χ.order + 1 by omega, qWalk_succ_eq cs χ hRED t χ.order le_rfl,
      Glue.wordProd_awList_order cs hirr χ, Glue.longest_simpleRoot]

theorem path_COR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order → longest cs Set.univ = (χ.prod true * χ.prod false) ^ (χ.order / 2)) ∧
      (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) := by
  have hCC := Glue.lemmaCC cs hirr χ
  refine ⟨?_, hCC.1, hCC.2.2.1, hCC.2.1.mp⟩
  intro heven
  obtain ⟨m, hm⟩ := heven
  rw [← (Glue.lemmaAW_word cs hirr χ).1, hm, show m + m = 2 * m by ring, altProd_two_mul,
    show 2 * m / 2 = m by omega]

theorem twPath_b [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ t j, 1 ≤ j → j ≤ χ.order + 2 →
      qWalk χ t (χ.order + 3 - j - 1) = qWalk χ (opp cs Set.univ t) (j - 1) := by
  have hCC := Glue.lemmaCC cs hirr χ
  intro t
  have hb : (χ.order % 2 = 0 → χ.colour (opp cs Set.univ t) = χ.colour t) ∧
      (χ.order % 2 = 1 → χ.colour (opp cs Set.univ t) = !χ.colour t) :=
    ⟨fun h => hCC.1.mp (Nat.even_iff.mpr h) t,
      fun h => bool_eq_not_of_ne (hCC.2.1.mp (Nat.odd_iff.mpr h) t)⟩
  have key : ∀ i, i ≤ χ.order + 1 →
      qWalk χ t (χ.order + 1 - i) = qWalk χ (opp cs Set.univ t) i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hend := (path_P cs hirr χ hRED hSC t).2
      rw [show χ.order + 2 - 1 = χ.order + 1 by omega] at hend
      rw [Nat.sub_zero, hend]
      rfl
    | succ i ih =>
      intro hi
      have hih := ih (by omega)
      have hback := TauApi.qWalk_back cs χ hSC t (χ.order - i)
      rw [show χ.order - i + 1 = χ.order + 1 - i by omega, hih] at hback
      rw [show χ.order + 1 - (i + 1) = χ.order - i by omega, ← hback,
        stepColour_rev (χ.colour t) (χ.colour (opp cs Set.univ t)) χ.order i (by omega) hb]
      rfl
  intro j hj1 hj2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show χ.order + 3 - (i + 1) - 1 = χ.order + 1 - i by omega, show i + 1 - 1 = i by omega]
  exact key i (by omega)

theorem walk_cover [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a := by
  intro a ha
  rcases (Glue.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
  · classical
    have hPh : CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ true χ.order))⁻¹ a ∉
        positiveRoots cs := by
      intro hmem
      rw [Glue.wordProd_awList_order cs hirr χ true, Glue.longest_inv] at hmem
      have himg : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) a ∈
          {β | β ∈ roots cs ∧ ∀ i, β i ≤ 0} := by
        rw [← (Glue.longest_roots_univ cs).1]
        exact Set.mem_image_of_mem _ hpos
      exact (Glue.root_nonneg_or_nonpos cs _ himg.1).2 ⟨hmem.2, himg.2⟩
    have hP : ∃ m, CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ true m))⁻¹ a ∉
        positiveRoots cs := ⟨χ.order, hPh⟩
    have hspec := Nat.find_spec hP
    have hle : Nat.find hP ≤ χ.order := Nat.find_min' hP hPh
    have hne0 : Nat.find hP ≠ 0 := by
      intro h0
      rw [h0] at hspec
      apply hspec
      show CoxeterSystem.geometricRepresentation cs (cs.wordProd [])⁻¹ a ∈ positiveRoots cs
      rw [CoxeterSystem.wordProd_nil, inv_one, Glue.geometricRepresentation_one_apply]
      exact hpos
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hP = m + 1 := ⟨Nat.find hP - 1, by omega⟩
    have hmin := Nat.find_min hP (show m < Nat.find hP by omega)
    rw [hm] at hspec
    have hx1 : cs.wordProd (awList χ true (m + 1)) =
        cs.wordProd (awList χ true m) * χ.prod (if m % 2 = 0 then true else !true) := by
      rw [awList_succ', CoxeterSystem.wordProd_append, Glue.wordProd_classList]
    have hinv : (χ.prod (if m % 2 = 0 then true else !true))⁻¹ = χ.prod (if m % 2 = 0 then true else !true) :=
      inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ _)
    rw [hx1, mul_inv_rev, hinv, Glue.geometricRepresentation_mul_apply] at hspec
    have hex : ∃ l, χ.colour l = (if m % 2 = 0 then true else !true) ∧
        CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ true m))⁻¹ a = simpleRoot l := by
      by_contra hcon
      exact hspec (TauApi.prod_mem_positiveRoots cs χ _ _ (not_not.mp hmin)
        (fun l hl heq => hcon ⟨l, hl, heq⟩))
    obtain ⟨l, hl, hγ⟩ := hex
    have hcol : (if m % 2 = 0 then χ.colour l else !χ.colour l) = true := by
      rw [hl]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · simp [h]
      · simp [h]
    refine ⟨l, m + 2, by omega, by omega, ?_⟩
    rw [show m + 2 - 1 = m + 1 by omega, qWalk_succ_eq cs χ hRED l m (by omega), hcol, ← hγ,
      Glue.geometricRepresentation_apply_inv_apply]
  · exact ⟨i, 1, le_rfl, by omega, rfl⟩

end Exports

end PathApi

end F20
