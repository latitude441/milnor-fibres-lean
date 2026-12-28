/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.NeZero
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Interval.Set.Fin
public import Library.ThirdParty.Data.Fin.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Data/Fin/Tuple/Basic.lean). -/

public section

namespace Fin

variable {m : ℕ} {α : Sort*}

/-- After inserting at `k.castSucc`, the next position `k.succ` holds the `k`-th entry. -/
@[simp]
theorem insertNth_castSucc_apply_succ (k : Fin m) (u : α) (y : Fin m → α) :
    (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ = y k := by
  rw [← succAbove_castSucc_self, insertNth_apply_succAbove]

/-- After inserting at `k.succ`, the previous position `k.castSucc` holds the `k`-th entry. -/
@[simp]
theorem insertNth_succ_apply_castSucc (k : Fin m) (v : α) (y : Fin m → α) :
    (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc = y k := by
  rw [← succAbove_succ_self, insertNth_apply_succAbove]

/-- Two insertions at adjacent positions agree away from those positions. -/
theorem update_insertNth_castSucc (k : Fin m) (y : Fin m → α) (u v : α) :
    Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v =
      Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u := by
  have hk : k.castSucc ≠ k.succ := castSucc_lt_succ.ne
  ext l
  rcases lt_trichotomy l k.castSucc with h | rfl | h
  · rw [Function.update_of_ne (h.trans castSucc_lt_succ).ne, Function.update_of_ne h.ne,
      insertNth_apply_below h, insertNth_apply_below (h.trans castSucc_lt_succ)]
    simp
  · simp [hk]
  rcases eq_or_lt_of_le (castSucc_lt_iff_succ_le.1 h) with h' | h'
  · subst h'; simp [hk.symm]
  · rw [Function.update_of_ne h'.ne', Function.update_of_ne h.ne', insertNth_apply_above h,
      insertNth_apply_above h']
    simp

/-- Swapping the first two entries of a tuple of length at least two leaves `Fin.tail (Fin.tail a)`
unchanged. -/
@[simp]
theorem tail_tail_comp_swap_zero_one {n : ℕ} (a : Fin (n + 2) → α) :
    tail (tail (a ∘ Equiv.swap 0 1)) = tail (tail a) :=
  funext fun r => by
    simp [tail, Equiv.swap_apply_of_ne_of_ne (succ_ne_zero _) (succ_succ_ne_one r)]

/-- Dropping the first entry of `Pi.single 0 x` leaves the zero tuple. -/
@[simp]
theorem tail_single_zero {n : ℕ} {β : Fin (n + 1) → Type*} [∀ i, Zero (β i)] (x : β 0) :
    tail (Pi.single 0 x) = 0 := by
  ext j
  simp [tail_def, succ_ne_zero]

/-- Dropping the first entry of `Pi.single j.succ x` gives `Pi.single j x`. -/
@[simp]
theorem tail_single_succ {n : ℕ} {β : Fin (n + 1) → Type*} [∀ i, Zero (β i)] (j : Fin n)
    (x : β j.succ) : tail (Pi.single j.succ x) = Pi.single j x := by
  ext i
  rcases eq_or_ne i j with rfl | h
  · simp [tail_def]
  · simp [tail_def, h]

/-- Dropping the last entry of `Fin.cons z a` is prepending `z` to `Fin.init a`. -/
@[simp]
theorem init_cons {n : ℕ} (z : α) (a : Fin (n + 1) → α) :
    init (cons z a : Fin (n + 2) → α) = cons z (init a) := by
  funext k
  cases k using cases <;> simp [init]

/-- Updating `Fin.append u v` at a position of `u` is appending the updated `u` to `v`. -/
@[simp]
theorem update_append_castAdd {n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin m) (a : α) :
    Function.update (append u v) (castAdd n i) a = append (Function.update u i a) v :=
  funext fun j ↦ addCases (fun j ↦ by simp [Function.update_apply])
    (fun j ↦ by
      rw [Function.update_of_ne fun h ↦ by simp [Fin.ext_iff] at h; omega]
      simp) j

/-- Updating `Fin.append u v` at a position of `v` is appending `u` to the updated `v`. -/
@[simp]
theorem update_append_natAdd {n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin n) (a : α) :
    Function.update (append u v) (natAdd m i) a = append u (Function.update v i a) :=
  funext fun j ↦ addCases (fun j ↦ by
      rw [Function.update_of_ne fun h ↦ by simp [Fin.ext_iff] at h; omega]
      simp)
    (fun j ↦ by simp [Function.update_apply]) j

/-- Padding `Pi.single i a` on the right with `0` gives `Pi.single (Fin.castAdd n i) a`. -/
@[simp]
theorem append_single_zero {α : Type*} [Zero α] {m n : ℕ} (i : Fin m) (a : α) :
    append (Pi.single i a) (0 : Fin n → α) = Pi.single (castAdd n i) a := by
  funext k
  refine addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp [Pi.single_apply]
  · rw [append_right, Pi.zero_apply, Pi.single_apply, ite_eq_right]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega

/-- Padding `Pi.single i a` on the left with `0` gives `Pi.single (Fin.natAdd m i) a`. -/
@[simp]
theorem append_zero_single {α : Type*} [Zero α] {m n : ℕ} (i : Fin n) (a : α) :
    append (0 : Fin m → α) (Pi.single i a) = Pi.single (natAdd m i) a := by
  funext k
  refine addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · rw [append_left, Pi.zero_apply, Pi.single_apply, ite_eq_right]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · simp [Pi.single_apply]

/-- Two concatenated tuples are equal exactly when their left parts and their right parts are
equal. -/
@[simp]
theorem append_inj {α : Type*} {n : ℕ} {u u' : Fin m → α} {v v' : Fin n → α} :
    append u v = append u' v' ↔ u = u' ∧ v = v' :=
  ((appendEquiv m n).apply_eq_iff_eq (x := (u, v)) (y := (u', v'))).trans Prod.ext_iff

/-- The concatenation of two zero tuples is zero. -/
@[simp]
theorem append_zero_zero {α : Type*} [Zero α] {n : ℕ} :
    append (0 : Fin m → α) (0 : Fin n → α) = 0 :=
  funext fun i ↦ addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- The concatenation of two tuples is zero exactly when both tuples are zero. -/
@[simp]
theorem append_eq_zero_iff {α : Type*} [Zero α] {n : ℕ} {u : Fin m → α} {v : Fin n → α} :
    append u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [← append_zero_zero (m := m) (n := n), append_inj]

section ContractNth

variable {n : ℕ} (op : α → α → α)

/-- Contracting at the last position, which has no successor, drops the last entry. -/
@[simp]
theorem contractNth_last (a : Fin (n + 1) → α) : contractNth (last n) op a = init a := by
  funext k
  rw [contractNth_apply_of_lt _ _ _ _ (by simp), init]

/-- A contraction not involving the last entry keeps the last entry. -/
@[simp]
theorem contractNth_castSucc_castSucc_apply_last (j : Fin n) (a : Fin (n + 2) → α) :
    contractNth j.castSucc.castSucc op a (last n) = a (last (n + 1)) := by
  rw [contractNth_apply_of_gt _ _ _ _ (by simp [j.isLt]), succ_last]

/-- Contracting the last two entries makes their product the last entry. -/
@[simp]
theorem contractNth_castSucc_last_apply_last (a : Fin (n + 2) → α) :
    contractNth (last n).castSucc op a (last n) = op (a (last n).castSucc) (a (last (n + 1))) := by
  rw [contractNth_apply_of_eq _ _ _ _ (by simp), succ_last]

end ContractNth

/-- Inserting at a position other than the first keeps the first entry. -/
@[simp]
theorem insertNth_apply_zero_of_ne_zero {β : Type*} {n : ℕ} {p : Fin (n + 2)} (hp : p ≠ 0)
    (v : β) (x : Fin (n + 1) → β) : insertNth (α := fun _ => β) p v x 0 = x 0 := by
  rw [← succAbove_ne_zero_zero hp, insertNth_apply_succAbove]

/-- Inserting at a position other than the last keeps the last entry. -/
@[simp]
theorem insertNth_apply_last_of_ne_last {β : Type*} {n : ℕ} {p : Fin (n + 2)}
    (hp : p ≠ last (n + 1)) (v : β) (x : Fin (n + 1) → β) :
    insertNth (α := fun _ => β) p v x (last (n + 1)) = x (last n) := by
  rw [← succAbove_ne_last_last hp, insertNth_apply_succAbove]

/-- The image of the first `n + 1` entries of a prepended tuple consists of its first entry
and the image of the first `n` entries of its tail. -/
@[simp]
theorem image_cons_le_eq_insert {α : Type*} {n : ℕ} (x : α) (p : Fin m → α) :
    Fin.cons x p '' {index | (index : ℕ) ≤ n} =
      insert x (p '' {index | (index : ℕ) < n}) := by
  ext element
  simp [Set.mem_image, Fin.exists_fin_succ, eq_comm, Nat.add_one_le_iff]

end Fin

namespace Nat

/-- Insert an entry at a natural position in a sequence, shifting later entries one place. -/
def insertNat {X : Type*} (p : ℕ) (x : X) (f : ℕ → X) (k : ℕ) : X :=
  if k < p then f k else if k = p then x else f (k - 1)

/-- At the insertion position, the sequence takes the inserted value. -/
@[simp]
theorem insertNat_apply_same {X : Type*} (p : ℕ) (x : X) (f : ℕ → X) :
    insertNat p x f p = x := by
  simp [insertNat]

/-- Entries below the insertion position keep their original indices. -/
@[simp]
theorem insertNat_apply_below {X : Type*} {p k : ℕ} (h : k < p) (x : X) (f : ℕ → X) :
    insertNat p x f k = f k := by
  simp [insertNat, h]

/-- Entries above the insertion position come from the preceding original index. -/
@[simp]
theorem insertNat_apply_above {X : Type*} {p k : ℕ} (h : p < k) (x : X) (f : ℕ → X) :
    insertNat p x f k = f (k - 1) := by
  simp [insertNat, h.not_gt, h.ne']

end Nat
