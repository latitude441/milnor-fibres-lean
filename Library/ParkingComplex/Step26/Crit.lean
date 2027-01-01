/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue

@[expose] public section

/-!
# A word is reduced exactly when all its inversion roots are positive

HAND PROOF. Let `l = (l_1, …, l_n)` be a word and `w_j` the product of its first `j` letters. If `l`
is reduced, then `ℓ(w_j) ≤ j < ℓ(w_j s)` for the next letter `s`, so the root `w_j α_s` has
coordinates `≥ 0` and is a positive root. Conversely let all these roots be positive. By induction
`ℓ(w_j) = j`: the length changes by `1` at each step, and if it became smaller, the root `w_j α_s`
would have all coordinates `≤ 0`, which is not possible for a positive root. For `j = n` the word is
reduced.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F26

namespace Crit

section Steps

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Step 0: `w_{j+1} = w_j s_{l[j]}` (`List.take_concat_get'`, `CoxeterSystem.wordProd_append`). -/
theorem wordProd_take_succ (cs : CoxeterSystem M W) (l : List B) (j : ℕ) (hj : j < l.length) :
    cs.wordProd (l.take (j + 1)) = cs.wordProd (l.take j) * cs.simple l[j] := by
  rw [← List.take_concat_get' l j hj, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_nil, mul_one]

/-- A prefix of length `j ≤ |l|` has `j` letters. -/
theorem length_take_of_le (l : List B) (j : ℕ) (hj : j ≤ l.length) : (l.take j).length = j := by
  rw [List.length_take, min_eq_left hj]

end Steps

section Forward

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (->) For a reduced word, `ℓ(w_j) ≤ j < j + 1 = ℓ(w_j s_{l[j]})`, so the inversion root `σ(w_j) α_{l[j]}` is
nonnegative (Tits, `Glue.nonneg_of_length_lt`), hence a positive root. -/
theorem mem_positiveRoots_of_isReduced (cs : CoxeterSystem M W) (l : List B) (hred : cs.IsReduced l)
    (j : ℕ) (hj : j < l.length) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
      positiveRoots cs := by
  have h1 : cs.length (cs.wordProd (l.take (j + 1))) = (l.take (j + 1)).length := hred.take (j + 1)
  rw [length_take_of_le l (j + 1) (Nat.succ_le_of_lt hj), wordProd_take_succ cs l j hj] at h1
  have h2 : cs.length (cs.wordProd (l.take j)) ≤ (l.take j).length := cs.length_wordProd_le (l.take j)
  rw [length_take_of_le l j (Nat.le_of_lt hj)] at h2
  have hlt : cs.length (cs.wordProd (l.take j)) < cs.length (cs.wordProd (l.take j) * cs.simple l[j]) := by
    omega
  exact (Glue.mem_positiveRoots_iff cs _).2
    ⟨Glue.apply_simpleRoot_mem_roots cs _ _, Glue.nonneg_of_length_lt cs _ _ hlt⟩

end Forward

section Backward

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (<-) If every inversion root is positive, then `ℓ(w_j) = j` for every `j ≤ |l|`: by induction on `j`; at a
step `ℓ(w_j s_{l[j]}) = ℓ(w_j) ± 1` (`CoxeterSystem.length_mul_simple`), and a descent would make `σ(w_j) α_{l[j]}`
nonpositive (Tits, `Glue.nonpos_of_length_gt`) as well as nonnegative, which no root is
(`Glue.root_nonneg_or_nonpos`). -/
theorem length_wordProd_take_of_pos (cs : CoxeterSystem M W) (l : List B)
    (hpos : ∀ j (hj : j < l.length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
        positiveRoots cs) :
    ∀ j, j ≤ l.length → cs.length (cs.wordProd (l.take j)) = j := by
  intro j
  induction j with
  | zero =>
    intro _
    show cs.length (cs.wordProd []) = 0
    rw [CoxeterSystem.wordProd_nil, CoxeterSystem.length_one]
  | succ j ih =>
    intro hj1
    have hj : j < l.length := Nat.lt_of_succ_le hj1
    have ihj : cs.length (cs.wordProd (l.take j)) = j := ih (Nat.le_of_lt hj)
    rw [wordProd_take_succ cs l j hj]
    rcases cs.length_mul_simple (cs.wordProd (l.take j)) l[j] with h | h
    · rw [h, ihj]
    · exfalso
      have hgt : cs.length (cs.wordProd (l.take j) * cs.simple l[j]) <
          cs.length (cs.wordProd (l.take j)) := by
        omega
      have hnp := Glue.nonpos_of_length_gt cs _ _ hgt
      have hnn := ((Glue.mem_positiveRoots_iff cs _).1 (hpos j hj)).2
      exact (Glue.root_nonneg_or_nonpos cs _ (Glue.apply_simpleRoot_mem_roots cs _ _)).2 ⟨hnn, hnp⟩

end Backward

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem reduced_iff (cs : CoxeterSystem M W) (l : List B) :
    cs.IsReduced l ↔ ∀ j (hj : j < l.length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
        positiveRoots cs := by
  constructor
  · intro hred j hj
    exact mem_positiveRoots_of_isReduced cs l hred j hj
  · intro hpos
    have h : cs.length (cs.wordProd (l.take l.length)) = l.length :=
      length_wordProd_take_of_pos cs l hpos l.length (Nat.le_refl _)
    rw [List.take_length] at h
    exact h

end Exports

end Crit

end F26
