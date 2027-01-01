/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step26.Defs

@[expose] public section

/-!
# The inversion roots of the alternating word

HAND PROOF. Let the word be made of blocks, each with all letters of one colour, in alternating
colours. Consider a position in the block `k + 1`, with the letter `i`. The letters before it in
this block have the same colour as `i` and are different from `i`, so they fix `α_i`
(`classList_take_apply`). So the inversion root at this position is `(c_e c_(-e) ⋯) α_i` with `k`
factors. The proof is an induction on the number of blocks: the position is in the first block, or
it is in the rest, where the first class product is taken out (`invRoot_aux`). By the positivity of
these roots for `k < h`, all inversion roots of the word with `h` blocks are positive
(`awList_inv_pos`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

namespace Word

section SameCol

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- SAMECOL: a word whose letters are all `≠ i` and of `i`'s colour fixes `α_i` (each letter does, by
`Glue.simple_apply_simpleRoot_of_colour_eq`; induction on the word). -/
theorem wordProd_apply_simpleRoot_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ (l : List B) (i : B), (∀ j ∈ l, j ≠ i ∧ χ.colour j = χ.colour i) →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot i) = simpleRoot i := by
  intro l
  induction l with
  | nil =>
    intro i _
    rw [CoxeterSystem.wordProd_nil]
    exact Glue.geometricRepresentation_one_apply cs _
  | cons a l ih =>
    intro i hl
    have ha := hl a List.mem_cons_self
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      ih i (fun j hj => hl j (List.mem_cons_of_mem a hj))]
    exact Glue.simple_apply_simpleRoot_of_colour_eq χ ha.1 ha.2

end SameCol

section Prefix

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- PREFIX inside one block: the letters of the class list before position `j` have the colour of its letter
`j` and are `≠` it (the class list is `Nodup`), so they fix its simple root (SAMECOL). -/
theorem classList_take_apply [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (j : ℕ)
    (hj : j < (classList χ e).length) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd ((classList χ e).take j))
        (simpleRoot (classList χ e)[j]) =
      simpleRoot (classList χ e)[j] := by
  apply wordProd_apply_simpleRoot_of_colour_eq χ
  intro a ha
  obtain ⟨j', hj', rfl⟩ := List.mem_take_iff_getElem.1 ha
  have hj'L : j' < (classList χ e).length := lt_of_lt_of_le hj' (min_le_right _ _)
  have hj'j : j' < j := lt_of_lt_of_le hj' (min_le_left _ _)
  refine ⟨fun h => ?_, ?_⟩
  · have h' : j' = j := (List.Nodup.getElem_inj_iff (Glue.nodup_classList χ e)).1 h
    omega
  · exact ((Glue.mem_classList χ e _).1 (List.getElem_mem hj'L)).trans
      ((Glue.mem_classList χ e _).1 (List.getElem_mem hj)).symm

end Prefix

section WordInd

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- WORD + PREFIX for a list `l = awList χ e K` (a variable, so that `subst` rewrites the dependent `getElem`):
induction on the number `K` of blocks, generalising the starting colour `e`. Position `j` lies either in the
first block `classList χ e` (block `0`, product of the blocks before it `= 1`, PREFIX inside the block) or in
`awList χ (!e) K` at position `j - |classList χ e|` (the induction hypothesis at `!e`, block `k` there is block
`k + 1` here, and `c_e * altProd c_{!e} c_e k = altProd c_e c_{!e} (k + 1)`). -/
theorem invRoot_aux [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : ℕ) :
    ∀ (e : Bool) (l : List B), l = awList χ e K → ∀ (j : ℕ) (hj : j < l.length), ∃ k < K, ∃ i : B,
      χ.colour i = (if Even k then e else !e) ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) =
        CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k) (simpleRoot i) := by
  induction K with
  | zero =>
    intro e l hl j hj
    rw [Glue.awList_zero] at hl
    subst hl
    exact absurd hj (by simp)
  | succ K ih =>
    intro e l hl j hj
    rw [Glue.awList_succ] at hl
    subst hl
    by_cases hjL : j < (classList χ e).length
    ·
      rw [List.take_append_of_le_length hjL.le, List.getElem_append_left hjL]
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      refine ⟨0, Nat.succ_pos K, (classList χ e)[j], ?_, ?_⟩
      · rw [ite_eq_left h0]
        exact (Glue.mem_classList χ e _).1 (List.getElem_mem hjL)
      · rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply]
        exact classList_take_apply χ e j hjL
    ·
      have hle : (classList χ e).length ≤ j := Nat.le_of_not_lt hjL
      have hj' : j - (classList χ e).length < (awList χ (!e) K).length := by
        have h1 : (classList χ e ++ awList χ (!e) K).length =
            (classList χ e).length + (awList χ (!e) K).length := List.length_append
        omega
      obtain ⟨k, hk, i, hcol, heq⟩ := ih (!e) (awList χ (!e) K) rfl (j - (classList χ e).length) hj'
      rw [Bool.not_not] at hcol heq
      rw [List.take_append, List.take_of_length_le hle, List.getElem_append_right hle,
        CoxeterSystem.wordProd_append, Glue.geometricRepresentation_mul_apply,
        ← Glue.prod_eq_wordProd_classList, heq]
      refine ⟨k + 1, Nat.succ_lt_succ hk, i, ?_, ?_⟩
      · rw [F9.PlaneAlg.ite_even_succ]
        exact hcol
      · rw [F9.Glue.altProd_succ, Glue.geometricRepresentation_mul_apply]

end WordInd

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem invRoot_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (e : Bool) (K j : ℕ) (hj : j < (awList χ e K).length), ∃ k < K, ∃ i : B,
      χ.colour i = (if Even k then e else !e) ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ((awList χ e K).take j))
          (simpleRoot (awList χ e K)[j]) =
        CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k) (simpleRoot i) := by
  intro e K j hj
  exact invRoot_aux cs χ K e (awList χ e K) rfl j hj

theorem awList_inv_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hP : Defs.PlanePos cs χ) :
    ∀ e, ∀ j (hj : j < (awList χ e χ.order).length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ((awList χ e χ.order).take j))
        (simpleRoot (awList χ e χ.order)[j]) ∈ positiveRoots cs := by
  intro e j hj
  obtain ⟨k, hk, i, hcol, heq⟩ := invRoot_awList cs χ e χ.order j hj
  rw [heq]
  exact hP e k hk i hcol

end Exports

end Word

end F26
