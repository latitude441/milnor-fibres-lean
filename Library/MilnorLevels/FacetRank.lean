/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main
public import Library.Restrict.Core

@[expose] public section

/-!
# Facets are the faces of rank `d`

HAND PROOF. For a polytope in `ℝ^d` a face `Z` is a facet if and only if the points `(1, v_i)`, `i ∈ Z`, span a space of dimension `d`. This is the lemma `PT4Fin.isFacet_iff`; the file gives it for a finite set of labels.

FIDELITY. This is a support file; it states no printed result.
-/

open Module MvPolynomial

namespace PT4.Cut

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.GConv

open PT4Fin (Eh hom IsFacet)

section facets

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} {s : V} {n : Fin d → V} {G : Fin d → Set V}

theorem facet_rk (hv : IsPolytope v) (Z : Set V) : IsFacet v Z ↔ IsFace v Z ∧ rk (hom v) Z = d := by
  have := Fintype.ofFinite V
  exact PT4Fin.isFacet_iff v hv Z

end facets

end PT4.Cut
