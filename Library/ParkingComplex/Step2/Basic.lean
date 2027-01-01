/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Logic.Relation
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace F2

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- The face `s ⊔ t` of a join: the disjoint union of `s ⊆ V` and `t ⊆ V'`, as a finite subset of
the lexicographically ordered sum `V ⊕ₗ V'`. -/
def joinFace (s : Finset V) (t : Finset V') : Finset (V ⊕ₗ V') :=
  (s.disjSum t).map toLex.toEmbedding

/-- The join `K * L = {s ⊔ t : s ∈ K, t ∈ L}` (the empty face allowed in each factor, so `K` and `L`
are subcomplexes of `K * L`). -/
def join (K : Finset (Finset V)) (L : Finset (Finset V')) : Finset (Finset (V ⊕ₗ V')) :=
  (K ×ˢ L).image (fun p => joinFace p.1 p.2)

end Join

section Morse

variable {V : Type*} [LinearOrder V]

/-- `t` covers `s` in the face poset of a simplicial complex: `s ⊆ t` with one vertex more. -/
def IsCover (s t : Finset V) : Prop :=
  s ⊆ t ∧ t.card = s.card + 1

/-- `M` is a matching of covering pairs of faces of `Δ`: every pair `(s, t) ∈ M` consists of two faces
of `Δ` with `t` covering `s`, and every face of `Δ` lies in at most one pair of `M`. -/
def IsMatching (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) : Prop :=
  (∀ p ∈ M, p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ IsCover p.1 p.2) ∧
  ∀ x ∈ Δ, (M.filter (fun p => p.1 = x ∨ p.2 = x)).card ≤ 1

/-- The edges `x → y` of the modified Hasse diagram of `M` on the faces of `Δ`: a matched covering pair
points up (from the lower face to the upper one), every other covering pair points down. -/
def HasseEdge (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) (x y : Finset V) : Prop :=
  x ∈ Δ ∧ y ∈ Δ ∧ ((IsCover x y ∧ (x, y) ∈ M) ∨ (IsCover y x ∧ (y, x) ∉ M))

/-- `M` is acyclic: the modified Hasse diagram has no directed cycle (no directed walk of positive
length from a face back to itself). -/
def IsAcyclic (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) : Prop :=
  ∀ x : Finset V, ¬ Relation.TransGen (HasseEdge Δ M) x x

/-- The critical faces of `M`: the faces of `Δ` that lie in no pair of `M`. -/
def critical (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) : Finset (Finset V) :=
  Δ.filter (fun x => ∀ p ∈ M, p.1 ≠ x ∧ p.2 ≠ x)

end Morse

end F2
