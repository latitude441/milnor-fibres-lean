/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.SLift
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.OptApi
public import Library.MilnorTools.LinearOrder

@[expose] public section

/-!
# The Coxeter graph of type `D_n` is connected

HAND PROOF. The nodes are `0, …, n-1` with `n ≥ 4`. The label is `3` for the pairs `(i, i+1)` with `i + 3 ≤ n`, and for the pair `(n-3, n-1)` (`dM_three`). A label `3` is an edge (`adj_three`). By induction on `k`, the node `0` is joined to each node `k ≤ n - 2`. The node `n - 1` is joined to `n - 3`. So each node is joined to `0`, and the matrix is irreducible (`irr_D`).

FIDELITY. This is a support file. It states no printed result.
-/

namespace DNM9VEC

open DNM9

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem dM_three {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (hc : (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)) : dM n i j = 3 := by
  rw [dM, ite_eq_right hij, ite_eq_left hc]

theorem adj_three {n : ℕ} {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) {i j : Fin n} (hij : i ≠ j)
    (h3 : dM n i j = 3) : (F16.coxeterGraph M).Adj i j := by
  rw [F16.coxeterGraph, SimpleGraph.fromRel_adj]
  refine ⟨hij, Or.inl ?_⟩
  show M.M i j ≠ 2
  rw [hM i j, h3]
  decide

theorem reach_zero {n : ℕ} (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) (j : Fin n) :
    (F16.coxeterGraph M).Reachable ⟨0, by omega⟩ j := by
  have path : ∀ k : ℕ, ∀ hk : k + 2 ≤ n,
      (F16.coxeterGraph M).Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ :=
        fun h => absurd (congrArg Fin.val h) (by show k ≠ k + 1; omega)
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (adj_three hM hne (dM_three _ _ hne (Or.inl ⟨rfl, hk⟩))))
  by_cases hj : j.val + 2 ≤ n
  · exact path j.val hj
  · have hj' : j.val + 1 = n := by omega
    have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ j :=
      fun h => absurd (congrArg Fin.val h) (by show n - 3 ≠ j.val; omega)
    exact (path (n - 3) (by omega)).trans (SimpleGraph.Adj.reachable
      (adj_three hM hne (dM_three _ _ hne (Or.inr (Or.inr (Or.inl ⟨by show n - 3 + 3 = n; omega, hj'⟩))))))

theorem irr_D {n : ℕ} (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) : F16.IsIrreducible M := by
  unfold F16.IsIrreducible
  exact ⟨⟨⟨0, by omega⟩⟩,
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, reach_zero hn hM⟩⟩

end DNM9VEC
