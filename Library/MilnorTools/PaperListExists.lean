/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg

@[expose] public section

/-!
# A finite set in the order of its keys

HAND PROOF of `enumerateByKey`. Let `key` be injective on the finite set `s`, with values in a linear order. Order `s` by the keys. A finite linearly ordered set with `N` elements is isomorphic, as an ordered set, to `{0, ..., N - 1}`. Let `p` be this isomorphism, with an arbitrary value from `N` on. Then `p` lists each member of `s` once, and the keys increase strictly.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HXP1LISTXAux

/-- Enumerate a finite set in the strict order of its distinct keys. -/
theorem enumerateByKey {α β : Type*} [LinearOrder β]
    (s : Finset α) (fallback : α) (key : α → β) (hinj : Set.InjOn key ↑s) :
    ∃ (N : ℕ) (p : ℕ → α), (∀ i < N, p i ∈ s) ∧
      (∀ a ∈ s, ∃ i < N, p i = a) ∧
      (∀ i < N, ∀ j < N, p i = p j → i = j) ∧
      ∀ i j, i < j → j < N → key (p i) < key (p j) := by
  classical
  let : LinearOrder ↥s := LinearOrder.lift' (fun a : s => key a.val)
    (fun a b h => Subtype.ext (hinj a.property b.property h))
  let N := Fintype.card ↥s
  let e : Fin N ≃o ↥s := Fintype.orderIsoFinOfCardEq _ rfl
  let p (i : ℕ) : α := if h : i < N then (e ⟨i, h⟩).val else fallback
  have hp (i : ℕ) (h : i < N) : p i = (e ⟨i, h⟩).val := by simp [p, h]
  refine ⟨N, p, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hp i hi]
    exact (e ⟨i, hi⟩).property
  · intro a ha
    obtain ⟨i, hi⟩ := e.surjective (⟨a, ha⟩ : s)
    exact ⟨i.val, i.isLt, (hp i i.isLt).trans (congrArg Subtype.val hi)⟩
  · intro i hi j hj heq
    rw [hp i hi, hp j hj] at heq
    exact congrArg Fin.val (e.injective (Subtype.ext heq))
  · intro i j hij hj
    rw [hp i (hij.trans hj), hp j hj]
    exact e.strictMono (show (⟨i, hij.trans hj⟩ : Fin N) < ⟨j, hj⟩ from hij)

open F1 F16 FUSS P1OF

end HXP1LISTXAux
