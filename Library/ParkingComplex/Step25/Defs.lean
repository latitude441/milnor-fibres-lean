/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step25.Basic

@[expose] public section

namespace F25.Defs

section PFD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def PFDFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (J : Set B) (x : B →₀ ℝ),
      ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J) ∧
    (∀ (J : Set B) (x : B →₀ ℝ) (w : W), x ∈ closedChamberOn M J → w ∈ parabolic cs J →
      CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J →
        CoxeterSystem.geometricRepresentation cs w x = x) ∧
    ∀ (J : Set B) (x : B →₀ ℝ) (w : W), x ∈ closedChamberOn M J → w ∈ parabolic cs J →
      (CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (J ∩ wallIndices M x))

end PFD

section Forest

variable {V : Type*}

/-- Distance facts in a graph `G` (all four hold in every forest):
(1) a neighbour `u` of a vertex `t` reachable from `b` is reachable from `b`, with `d(b, u) ≤ d(b, t) + 1`;
(2) for a proper 2-colouring `c` and `t` reachable from `b`: `c t = c b` iff `d(b, t)` is even;
(3) (needs acyclicity) two neighbours `p`, `p'` of `t`, both one step closer to `b` than `t`, are equal;
(4) a walk `p` from `b` to `t` of length `d(b, t) ≠ 0` is `p'.concat h` for an edge `h : q ~ t` and a walk `p'` from
`b` to `q` of length `d(b, q)`. -/
def ForestFacts (G : SimpleGraph V) : Prop :=
  (∀ b t u : V, G.Adj t u → G.Reachable b t → G.Reachable b u ∧ G.dist b u ≤ G.dist b t + 1) ∧
    (∀ c : V → Bool, (∀ u v : V, G.Adj u v → c u ≠ c v) →
      ∀ b t : V, G.Reachable b t → (c t = c b ↔ Even (G.dist b t))) ∧
    (∀ b t p p' : V, G.Reachable b t → G.Adj p t → G.Adj p' t → G.dist b p + 1 = G.dist b t →
      G.dist b p' + 1 = G.dist b t → p = p') ∧
    ∀ (b t : V) (p : G.Walk b t), p.length = G.dist b t → p.length ≠ 0 →
      ∃ (q : V) (h : G.Adj q t) (p' : G.Walk b q), p = p'.concat h ∧ p'.length = G.dist b q

end Forest

end F25.Defs
