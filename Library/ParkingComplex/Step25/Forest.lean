/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step25.Glue
public import Library.ParkingComplex.Step25.Defs

@[expose] public section

/-!
# Distances in a forest with a proper 2-colouring

HAND PROOF. (1) A neighbour `u` of a vertex `t` that can be reached from `b` can be reached from
`b`, and `d(b, u) ≤ d(b, t) + 1`: add the edge to a shortest walk. (2) A proper 2-colouring changes
the colour at each step, so `t` and `b` have the same colour exactly when the length of a walk from
`b` to `t` is even; use a shortest walk. (3) In a forest let `p` and `p'` be two neighbours of `t`
that are one step nearer to `b`. Shortest walks through `p` and `p'` give two paths from `b` to `t`;
a forest has only one, so `p = p'`. (4) The last edge of a shortest walk of positive length can be
removed, and the rest is a shortest walk. Only (3) uses that the graph is a forest.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F25

namespace Forest

section Internal

variable {V : Type*} {G : SimpleGraph V}

/-- Three Booleans: if `x ≠ y` then `z = x` iff `z ≠ y`. -/
theorem bool_eq_iff_not_eq_of_ne {x y z : Bool} (h : x ≠ y) : (z = x ↔ ¬ z = y) := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- (1) of `ForestFacts`: a neighbour `u` of a vertex `t` reachable from `b` is reachable from `b`, and
`d(b, u) ≤ d(b, t) + 1` (every graph). -/
theorem reach_dist_le_of_adj {b t u : V} (htu : G.Adj t u) (hbt : G.Reachable b t) :
    G.Reachable b u ∧ G.dist b u ≤ G.dist b t + 1 := by
  refine ⟨hbt.trans htu.reachable, ?_⟩
  obtain ⟨p, hp⟩ := hbt.exists_walk_length_eq_dist
  have h1 := SimpleGraph.dist_le (p.concat htu)
  rw [SimpleGraph.Walk.length_concat, hp] at h1
  exact h1

/-- Colour parity along a walk: for a proper 2-colouring `c`, along EVERY walk `q` from `b` to `t`,
`c t = c b` iff the length of `q` is even (every graph). -/
theorem colour_eq_iff_even_length (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) :
    ∀ {b t : V} (q : G.Walk b t), (c t = c b ↔ Even q.length) := by
  intro b t q
  induction q with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    exact bool_eq_iff_not_eq_of_ne (hc _ _ h)

/-- (2) of `ForestFacts`: for a proper 2-colouring `c` and `t` reachable from `b`, `c t = c b` iff `d(b, t)` is even
(every graph). -/
theorem colour_eq_iff_even_dist (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) {b t : V}
    (hbt : G.Reachable b t) : (c t = c b ↔ Even (G.dist b t)) := by
  obtain ⟨q, hq⟩ := hbt.exists_walk_length_eq_dist
  rw [← hq]
  exact colour_eq_iff_even_length c hc q

/-- (3) of `ForestFacts`: in a forest, two neighbours `p`, `p'` of `t` that are both one step closer to `b` than
`t` are equal (geodesics are paths, paths in a forest are unique, `Walk.concat_inj`). -/
theorem eq_of_pred (hG : G.IsAcyclic) {b t p p' : V} (hbt : G.Reachable b t) (hp : G.Adj p t)
    (hp' : G.Adj p' t) (hd : G.dist b p + 1 = G.dist b t) (hd' : G.dist b p' + 1 = G.dist b t) :
    p = p' := by
  have hbp : G.Reachable b p := hbt.trans hp.symm.reachable
  have hbp' : G.Reachable b p' := hbt.trans hp'.symm.reachable
  obtain ⟨q, hq⟩ := hbp.exists_walk_length_eq_dist
  obtain ⟨q', hq'⟩ := hbp'.exists_walk_length_eq_dist
  have hl : (q.concat hp).length = G.dist b t := by
    rw [SimpleGraph.Walk.length_concat, hq, hd]
  have hl' : (q'.concat hp').length = G.dist b t := by
    rw [SimpleGraph.Walk.length_concat, hq', hd']
  have hpath := (q.concat hp).isPath_of_length_eq_dist hl
  have hpath' := (q'.concat hp').isPath_of_length_eq_dist hl'
  have hPP : (⟨q.concat hp, hpath⟩ : G.Path b t) = ⟨q'.concat hp', hpath'⟩ :=
    (hG.subsingleton_path b t).elim _ _
  have hconc : q.concat hp = q'.concat hp' := congrArg Subtype.val hPP
  obtain ⟨hv, -⟩ := SimpleGraph.Walk.concat_inj hconc
  exact hv

/-- (4) of `ForestFacts`: a walk `p` from `b` to `t` of length `d(b, t) ≠ 0` is `p'.concat h` for an edge
`h : q ~ t` and a walk `p'` from `b` to `q` of length `d(b, q)` (every graph). -/
theorem geodesic_decomp {b t : V} (p : G.Walk b t) (hp : p.length = G.dist b t) (hp0 : p.length ≠ 0) :
    ∃ (q : V) (h : G.Adj q t) (p' : G.Walk b q), p = p'.concat h ∧ p'.length = G.dist b q := by
  have hnil : ¬ p.Nil := fun hn => hp0 (SimpleGraph.Walk.length_eq_zero_iff.mpr hn)
  have hadj : G.Adj p.penultimate t := p.adj_penultimate hnil
  refine ⟨p.penultimate, hadj, p.dropLast, (SimpleGraph.Walk.concat_dropLast hadj).symm, ?_⟩
  have hlen : p.dropLast.length = p.length - 1 := SimpleGraph.Walk.length_dropLast p
  have hle : G.dist b p.penultimate ≤ p.dropLast.length := SimpleGraph.dist_le p.dropLast
  have hreach : G.Reachable b p.penultimate := ⟨p.dropLast⟩
  have htri := (reach_dist_le_of_adj hadj hreach).2
  omega

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem forestFacts {V : Type*} (G : SimpleGraph V) (hG : G.IsAcyclic) : Defs.ForestFacts G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b t u htu hbt
    exact reach_dist_le_of_adj htu hbt
  · intro c hc b t hbt
    exact colour_eq_iff_even_dist c hc hbt
  · intro b t p p' hbt hp hp' hd hd'
    exact eq_of_pred hG hbt hp hp' hd hd'
  · intro b t p hp hp0
    exact geodesic_decomp p hp hp0

end Exports

end Forest

end F25
