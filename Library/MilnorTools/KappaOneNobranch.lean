/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CosNonnegOfNeOne

@[expose] public section

/-!
# Branch nodes and arms of a Coxeter graph

HAND PROOF. (1) `branch_of_three`: if a node `v` has three different neighbours `a`, `b`, `c`, then the set `{a, b, c}` has three elements and is in the set of the neighbours of `v`, so `v` has at least three neighbours, which is the definition of a branch node.
(2) `arm_nbr`: let the graph be connected, `b` a node and `A` an arm at `b`, that is, a component of the graph without `b`. Take a node `y` of `A`. The graph is connected and `b` is not in `A`, so on a path from `y` to `b` there is an edge from a node `s` in `A` to
a node `t` that is not in `A` (`D1Aux.boundary`). If `t ≠ b`, then `s` and `t` are adjacent in the graph without `b`, and `t` is in `A`, a contradiction. So `t = b`, and `s` is a neighbour of `b` in `A`.

FIDELITY. A support file. It states no printed result.
-/

namespace D8Aux

open F26 SimpleGraph

theorem branch_of_three {B : Type} [Fintype B] (M : CoxeterMatrix B) {v a b c : B}
    (ha : (coxeterGraph M).Adj v a) (hb : (coxeterGraph M).Adj v b) (hc : (coxeterGraph M).Adj v c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : D1.IsBranch M v := by
  unfold D1.IsBranch
  have hsub : ({a, b, c} : Set B) ⊆ (coxeterGraph M).neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have h3 : ({a, b, c} : Set B).ncard = 3 := Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [← h3]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

end D8Aux

namespace D8Aux

open F26 SimpleGraph

theorem arm_nbr {B : Type} [Fintype B] (M : CoxeterMatrix B) (hconn : (coxeterGraph M).Connected)
    (b : B) (A : (D1Aux.Hb M b).ConnectedComponent) :
    ∃ ℓ : B, ∃ h : ℓ ∈ ({b}ᶜ : Set B), (coxeterGraph M).Adj b ℓ ∧
      (D1Aux.Hb M b).connectedComponentMk ⟨ℓ, h⟩ = A := by
  obtain ⟨y0, hy0⟩ := A.nonempty_supp
  have hy0A : D1Aux.InArm A y0.1 := ⟨y0.2, hy0⟩
  have hbA : ¬ D1Aux.InArm A b := fun h => h.ne rfl
  obtain ⟨s, hs, t, ht, hadj⟩ := D1Aux.boundary (coxeterGraph M) (S := {z | D1Aux.InArm A z})
    hy0A hbA (hconn.preconnected y0.1 b)
  have htb : t = b := by
    by_contra htb
    exact ht (D1Aux.inArm_of_adj hs hadj htb)
  subst htb
  obtain ⟨h, hmk⟩ := hs
  exact ⟨s, h, hadj.symm, hmk⟩

end D8Aux
