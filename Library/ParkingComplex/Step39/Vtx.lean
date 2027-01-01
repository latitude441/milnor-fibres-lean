/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared

@[expose] public section

/-!
# The three kinds of atoms: the proof

HAND PROOF. Let `α` be an atom of `(Y, T)`. If `α = {v}`, then `T v = v`, since `T(α) = α`. This
gives the statements for the kinds `A` and `B`, which are defined by `α = {v}` and a relation for
`v`. If `α` has more than one vertex, `T` fixes none of them: a fixed vertex `a` gives the smaller
invariant face `{a}`. So for `α = {a, b}` the map `T` exchanges `a` and `b`, and `α` has the kind
`C`. Conversely the kind `C` means `α = {v, T v}` with `T v ≠ v`, which has two vertices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F39

namespace Vtx

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

theorem hasKind_atom (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (E : V → ℝ → Prop)
    (α : Finset V) (hα : α ∈ atoms Y T) :
    (HasKind T E α Kind.C ↔ α.card = 2) ∧
      (HasKind T E α Kind.A ↔ ∃ v, α = {v} ∧ T v = v ∧ E v 1) ∧
      (HasKind T E α Kind.B ↔ ∃ v, α = {v} ∧ T v = v ∧ E v (-1)) := by
  obtain ⟨hαY, -, hαT, hαmin⟩ := F39.Shared.mem_atoms.1 hα
  have hfix1 : ∀ v, α = {v} → T v = v := by
    intro v hv
    rw [hv, Finset.image_singleton] at hαT
    exact Finset.singleton_inj.1 hαT
  have hnofix : 1 < α.card → ∀ a ∈ α, T a ≠ a := by
    intro hcard a ha hTa
    have hsub : ({a} : Finset V) ⊆ α := Finset.singleton_subset_iff.2 ha
    have h1 : ({a} : Finset V) = α :=
      hαmin {a} (hY.2 α hαY {a} hsub) hsub (Finset.singleton_nonempty a)
        (by rw [Finset.image_singleton, hTa])
    rw [← h1, Finset.card_singleton] at hcard
    exact lt_irrefl 1 hcard
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨v, hv, -, rfl⟩
      exact Finset.card_pair (Ne.symm hv)
    · intro hcard
      obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 hcard
      have hc : 1 < ({a, b} : Finset V).card := by
        rw [hcard]
        exact Nat.one_lt_two
      have hmaps : ∀ x ∈ ({a, b} : Finset V), T x ∈ ({a, b} : Finset V) := by
        intro x hx
        rw [← hαT]
        exact Finset.mem_image_of_mem T hx
      have hna : T a ≠ a := hnofix hc a (by simp)
      have hnb : T b ≠ b := hnofix hc b (by simp)
      have hTa : T a = b := by
        rcases Finset.mem_insert.1 (hmaps a (by simp)) with h | h
        · exact absurd h hna
        · exact Finset.mem_singleton.1 h
      have hTb : T b = a := by
        rcases Finset.mem_insert.1 (hmaps b (by simp)) with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.1 h) hnb
      exact ⟨a, hna, by rw [hTa, hTb], by rw [hTa]⟩
  · constructor
    · rintro ⟨v, hv, hE⟩
      exact ⟨v, hv, hfix1 v hv, hE⟩
    · rintro ⟨v, hv, -, hE⟩
      exact ⟨v, hv, hE⟩
  · constructor
    · rintro ⟨v, hv, hE⟩
      exact ⟨v, hv, hfix1 v hv, hE⟩
    · rintro ⟨v, hv, -, hE⟩
      exact ⟨v, hv, hE⟩

end Exports

end Vtx

end F39
