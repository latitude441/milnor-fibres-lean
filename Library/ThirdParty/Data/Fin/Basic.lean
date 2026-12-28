/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Data/Fin/Basic.lean). -/

public section

namespace Fin

/-- The first `m` indices of `Fin (m + n)` are distinct from the last `n`. -/
@[simp]
theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) : castAdd n i ≠ natAdd m j := by
  simp only [ne_eq, Fin.ext_iff, val_castAdd, val_natAdd]
  omega

/-- The last `n` indices of `Fin (m + n)` are distinct from the first `m`. -/
@[simp]
theorem natAdd_ne_castAdd {m n : ℕ} (i : Fin m) (j : Fin n) : natAdd m j ≠ castAdd n i :=
  (castAdd_ne_natAdd i j).symm

/-- Conjugating forward rotation of a finite ordinal by reversal gives backward rotation. -/
@[simp]
theorem rev_finRotate_rev {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (rev i + 1) = (finRotate n).symm i := by
  cases n with
  | zero => exact elim0 i
  | succ n =>
    rw [finRotate_symm_apply, ← last_sub, ← last_sub]
    have hlast : last n = (-1 : Fin (n + 1)) := by
      apply Fin.ext
      simp
    simp [sub_eq_add_neg, hlast, add_comm, add_left_comm]

/-- Reversal carries backward rotation of a finite ordinal to forward rotation. -/
@[simp]
theorem rev_finRotate_symm {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (i - 1) = finRotate n (rev i) := by
  apply rev_injective
  simp only [rev_rev]
  simpa only [finRotate_apply, finRotate_symm_apply] using (rev_finRotate_rev i).symm

/-- The value of a power of the cyclic permutation `finRotate n`: it adds `k` modulo `n`. -/
theorem coe_finRotate_pow {n : ℕ} (k : ℕ) (c : Fin n) :
    ((finRotate n ^ k) c : ℕ) = (c + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt c.isLt]
  | succ k ih =>
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp c.pos⟩
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, val_add, ih, val_one',
      ← Nat.add_mod, ← add_assoc]

/-- The `k`-th power of the cyclic permutation `finRotate (n + 1)` sends `0` to `k`. -/
@[simp]
theorem finRotate_pow_apply_zero {n : ℕ} (k : Fin (n + 1)) :
    (finRotate (n + 1) ^ (k : ℕ)) 0 = k := by
  ext
  rw [coe_finRotate_pow, val_zero, zero_add, Nat.mod_eq_of_lt k.isLt]

/-- Collapsing the hole opened immediately after `p` back onto `p` inverts the embedding
`p.succ.succAbove`. -/
@[simp]
theorem predAbove_succ_succAbove {n : ℕ} (p i : Fin n) : p.predAbove (p.succ.succAbove i) = i := by
  rcases le_or_gt i p with h | h
  · rw [succAbove_succ_of_le _ _ h, predAbove_castSucc_of_le _ _ h]
  · rw [succAbove_succ_of_lt _ _ h, predAbove_succ_of_le _ _ h.le]

/-- The value of `p.succAbove i`: the value of `i` below `p`, and one more from `p` on. -/
theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  unfold succAbove
  split_ifs <;> simp_all [lt_def]

/-- Skipping a point of the second block of `Fin (n + (m + 1))` fixes the first block. -/
@[simp]
theorem natAdd_succAbove_castAdd {n m : ℕ} (j : Fin (m + 1)) (k : Fin n) :
    (natAdd n j).succAbove (castAdd m k) = castAdd (m + 1) k := by
  ext
  simp only [val_succAbove, val_castAdd, val_natAdd]
  have := k.isLt
  split_ifs <;> omega

/-- Skipping a point of the second block of `Fin (n + (m + 1))` is skipping it in that block. -/
@[simp]
theorem natAdd_succAbove_natAdd {n m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (natAdd n j).succAbove (natAdd n i) = natAdd n (j.succAbove i) := by
  ext
  simp only [val_succAbove, val_natAdd]
  split_ifs <;> omega

/-- Subtracting one from a successor gives the corresponding `Fin.castSucc`. -/
@[simp]
theorem succ_sub_one_eq_castSucc {n : ℕ} (i : Fin n) : i.succ - 1 = castSucc i :=
  (eq_sub_of_add_eq coeSucc_eq_succ).symm

/-- Two insertions into a tuple commute, up to reindexing: inserting `a` at `i` after inserting
`b` at `j` is inserting `b` at `i.succAbove j` after inserting `a` at `j.predAbove i`.  This is the
dual of `Fin.removeNth_removeNth_eq_swap`. -/
theorem insertNth_insertNth {n : ℕ} {β : Sort*} (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : β)
    (x : Fin n → β) :
    @insertNth _ (fun _ ↦ β) i a (@insertNth _ (fun _ ↦ β) j b x) =
      @insertNth _ (fun _ ↦ β) (i.succAbove j) b
        (@insertNth _ (fun _ ↦ β) (j.predAbove i) a x) := by
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  rcases eq_self_or_eq_succAbove (j.predAbove i) k with rfl | ⟨k, rfl⟩
  · simp only [removeNth, succAbove_succAbove_predAbove, insertNth_apply_same]
  · simp only [removeNth, succAbove_succAbove_succAbove_predAbove, insertNth_apply_succAbove]

/-- Inserting `x` at a slot `i` of the first block of `Fin ((k + 1) + (l + 1))` and restricting to
that block is inserting `x` at `i` into the restriction of `y` to its first `k` entries. -/
theorem insertNth_castAdd_comp_castAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) :
    (fun a : Fin (k + 1) => insertNth (α := fun _ => α)
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y (castAdd (l + 1) a)) =
      insertNth (α := fun _ => α) i x
        (fun b : Fin k => y (Fin.cast (show k + (l + 1) = k + 1 + l by omega)
          (castAdd (l + 1) b))) := by
  rw [eq_insertNth_iff]
  refine ⟨insertNth_apply_same _ _ _, funext fun b => ?_⟩
  have : (castAdd (l + 1) (i.succAbove b) : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (castAdd (l + 1) b)) := by
    ext
    simp only [val_castAdd, val_succAbove, val_cast]
  simp only [removeNth, this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the first block of `Fin ((k + 1) + (l + 1))` leaves the entries of
the second block as the corresponding entries of `y`, shifted down by one. -/
@[simp]
theorem insertNth_castAdd_apply_natAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) (b : Fin (l + 1)) :
    insertNth (α := fun _ => α) (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y
      (natAdd (k + 1) b) =
      y (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
  have : (natAdd (k + 1) b : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove, val_cast]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the second block of `Fin (k + (l + 1))` leaves the entries of the
first block as the corresponding entries of `y`. -/
@[simp]
theorem insertNth_natAdd_apply_castAdd {α : Type*} {k l : ℕ} (i : Fin (l + 1)) (x : α)
    (y : Fin (k + l) → α) (a : Fin k) :
    insertNth (α := fun _ => α) (natAdd k i : Fin (k + l + 1)) x y
      (castAdd (l + 1) a) = y (castAdd l a) := by
  have : (castAdd (l + 1) a : Fin (k + l + 1)) =
      (natAdd k i : Fin (k + l + 1)).succAbove (castAdd l a) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

end Fin
