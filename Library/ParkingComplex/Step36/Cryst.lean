/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step36.Glue
public import Library.ParkingComplex.Step25.Forest

@[expose] public section

/-!
# Lengths on the nodes of a forest from ratios on the edges

HAND PROOF. Let `G` be a forest and `r(u, v)` a number for each edge. In each connected component
choose a root. A node `x` that is not the root has a neighbour that is one step nearer to the root,
its parent (`par_spec`). The length of `x` is the product of the numbers `r` along the chain of the
parents from the root to `x`; so `len x = r(par x, x) · len(par x)` (`len_step`).

`len_edge`: for an edge `u - v` with `v` one step farther from the root, `len v = r(u, v) len u`. In
a forest the neighbour of `v` that is nearer to the root is unique, so `u` is the parent of `v`.

`adj_dist`: if the graph has a proper 2-colouring, the distances of two neighbours from a node
differ by exactly `1`. The distance differs by at most `1`, and its parity is given by the colours,
which are different.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F36

namespace Cryst

section ForestAux

variable {V : Type*} {G : SimpleGraph V}

/-- The chosen root of the connected component of `x` (`Quot.out` of the component). -/
noncomputable def root (G : SimpleGraph V) (x : V) : V :=
  Quot.out (G.connectedComponentMk x)

/-- `x` is reachable from its root. -/
theorem root_reach (x : V) : G.Reachable (root G x) x :=
  SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk x))

/-- Two reachable nodes have the same root. -/
theorem root_eq {x y : V} (h : G.Reachable x y) : root G x = root G y := by
  unfold root
  rw [SimpleGraph.ConnectedComponent.sound h]

theorem exists_pred {b t : V} (h : G.Reachable b t) (hne : b ≠ t) :
    ∃ p, G.Adj p t ∧ G.dist b p + 1 = G.dist b t := by
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist
  have hq0 : q.length ≠ 0 := fun h0 => hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  obtain ⟨p, hp, q', hqq, hq'⟩ := F25.Forest.geodesic_decomp q hq hq0
  refine ⟨p, hp, ?_⟩
  rw [← hq', ← hq, hqq, SimpleGraph.Walk.length_concat]

/-- The parent of `x`: a neighbour of `x` one step closer to the root of `x` (junk at the root). -/
noncomputable def par (G : SimpleGraph V) (x : V) : V :=
  @Classical.epsilon V ⟨x⟩ fun p => G.Adj p x ∧ G.dist (root G x) p + 1 = G.dist (root G x) x

/-- Off the root, the parent is a neighbour one step closer to the root. -/
theorem par_spec {x : V} (h : root G x ≠ x) :
    G.Adj (par G x) x ∧ G.dist (root G x) (par G x) + 1 = G.dist (root G x) x := by
  obtain ⟨p, hp⟩ := exists_pred (root_reach x) h
  exact Classical.epsilon_spec
    (p := fun p => G.Adj p x ∧ G.dist (root G x) p + 1 = G.dist (root G x) x) ⟨p, hp⟩

/-- The lengths by recursion along the parents: `lenAux r 0 x = 1`, `lenAux r (n + 1) x = r (par x) x · lenAux r n (par x)`. -/
noncomputable def lenAux (G : SimpleGraph V) (r : V → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 1
  | n + 1, x => r (par G x) x * lenAux G r n (par G x)

/-- The length of `x`: the product of the edge weights `r` along the parent chain from the root to `x`. -/
noncomputable def len (G : SimpleGraph V) (r : V → V → ℝ) (x : V) : ℝ :=
  lenAux G r (G.dist (root G x) x) x

/-- Off the root: `len x = r (par x) x · len (par x)`. -/
theorem len_step (r : V → V → ℝ) {x : V} (h : root G x ≠ x) :
    len G r x = r (par G x) x * len G r (par G x) := by
  obtain ⟨hadj, hd⟩ := par_spec h
  have hroot : root G (par G x) = root G x := root_eq hadj.reachable
  unfold len
  rw [hroot, ← hd]
  rfl

theorem len_edge (hG : G.IsAcyclic) (r : V → V → ℝ) {u v : V} (huv : G.Adj u v)
    (hd : G.dist (root G v) u + 1 = G.dist (root G v) v) : len G r v = r u v * len G r u := by
  have hne : root G v ≠ v := by
    intro h
    rw [h, SimpleGraph.dist_self] at hd
    omega
  obtain ⟨hadj, hd'⟩ := par_spec hne
  have hpu : par G v = u := F25.Forest.eq_of_pred hG (root_reach v) hadj huv hd' hd
  rw [len_step r hne, hpu]

/-- Three Booleans: `x = z ↔ y = z` forces `x = y`. -/
theorem bool_eq_of_iff {x y z : Bool} (h : x = z ↔ y = z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem adj_dist (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) {b u v : V}
    (hbu : G.Reachable b u) (huv : G.Adj u v) :
    G.dist b v = G.dist b u + 1 ∨ G.dist b u = G.dist b v + 1 := by
  obtain ⟨hbv, h1⟩ := F25.Forest.reach_dist_le_of_adj huv hbu
  obtain ⟨-, h2⟩ := F25.Forest.reach_dist_le_of_adj huv.symm hbv
  have hu := F25.Forest.colour_eq_iff_even_dist c hc hbu
  have hv := F25.Forest.colour_eq_iff_even_dist c hc hbv
  have hne : G.dist b u ≠ G.dist b v := by
    intro heq
    rw [heq] at hu
    exact hc u v huv (bool_eq_of_iff (hu.trans hv.symm))
  omega

end ForestAux

end Cryst

end F36
