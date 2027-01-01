/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step26.Main

@[expose] public section

/-!
# The alternating words of the two colour blocks

HAND PROOF. For a bipartite Coxeter system the letters of level `k` are the simple reflections of one colour: white for even `k`, black for odd `k`.
The file proves, for an irreducible finite group, that `m` consecutive blocks, from any level `i`, with `m = χ.order` form a reduced word whose
product is the longest element (`steinbergWord`).
By `blockWord_succ` a run of blocks is its first block followed by the shorter run, so by induction on the length the word is the alternating word of
the two colour classes that starts with the colour of level `i`. For that word the library already has both facts: it is reduced (`F26.hred`) and its
product is the longest element (`F26.Glue.altProd_order_eq_longest`). The two parities of `i` are the two cases.

FIDELITY. This is a support file. It states no printed result of the paper. The statement `SteinbergWord` is the classical fact on the alternating
factorization of the longest element (Steinberg), for `χ.order` blocks and each start level.
-/

namespace HXT103

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (`colour(k)`, the letters of the block `ρ_k`).  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

end Pos

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

end NamedInputs

section Steinberg

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- STEPPING STONE: `ρ_i ρ_(i+1) ⋯ ρ_(i+m)` is `ρ_i` followed by `ρ_(i+1) ⋯ ρ_(i+m)`.  Hand proof: unfold
`blockWord`; `List.range' i (m + 1) = i :: List.range' (i + 1) m` (`List.range'_succ`), then `List.map_cons`,
`List.flatten_cons`. -/
theorem blockWord_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) :
    blockWord χ i (m + 1) = blockLetters χ i ++ blockWord χ (i + 1) m := by
  unfold blockWord
  rw [List.range'_succ, List.map_cons, List.flatten_cons]

theorem steinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) : SteinbergWord cs χ := by
  let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hord : χ'.order = χ.order := by
    rw [F26.Glue.order_eq_F16 χ']
    rfl
  have hletters (k : ℕ) : blockLetters χ k = F26.classList χ' (decide (k % 2 = 1)) := rfl
  have hflip (j : ℕ) : decide ((j + 1) % 2 = 1) = !decide (j % 2 = 1) := by
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with h | h
    · have h1 : (j + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : (j + 1) % 2 = 0 := by omega
      simp [h, h0]
  have hword (m j : ℕ) : blockWord χ j m = F26.awList χ' (decide (j % 2 = 1)) m := by
    induction m generalizing j with
    | zero => simp [blockWord, F26.Glue.awList_zero]
    | succ m ih =>
      rw [blockWord_succ, F26.Glue.awList_succ, hletters j, ih (j + 1), hflip j]
  have hirr' : F26.IsIrreducible M := (F26.Glue.isIrreducible_iff_F16 M).2 hM
  intro i
  by_cases hpar : i % 2 = 1
  · have he : decide (i % 2 = 1) = true := by simp [hpar]
    have hbw : blockWord χ i χ.order = F26.awList χ' true χ'.order := by
      rw [hword χ.order i, he, hord]
    constructor
    · rw [hbw]
      exact F26.hred cs hirr' χ' true
    · rw [hbw, F26.Glue.wordProd_awList, Bool.not_true,
        (F26.Glue.altProd_order_eq_longest cs hirr' χ').1, F26.Glue.longest_eq_F16]
  · have he : decide (i % 2 = 1) = false := by simp [hpar]
    have hbw : blockWord χ i χ.order = F26.awList χ' false χ'.order := by
      rw [hword χ.order i, he, hord]
    constructor
    · rw [hbw]
      exact F26.hred cs hirr' χ' false
    · rw [hbw, F26.Glue.wordProd_awList, Bool.not_false,
        (F26.Glue.altProd_order_eq_longest cs hirr' χ').2, F26.Glue.longest_eq_F16]

end Steinberg

end HXT103
