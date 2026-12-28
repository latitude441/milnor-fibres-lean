/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Geometry/Convex/ConvexSpace/Barycenter.lean). -/

public section

namespace Convexity.StdSimplex

variable {K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A map of vertices that is injective on `S` sends the barycenter of the face spanned by `S`
to the barycenter of the face spanned by the image of `S`. -/
lemma map_subBarycenter_of_injOn [DecidableEq N] {f : M → N} {S : Finset M}
    (hf : Set.InjOn f S) (hS : S.Nonempty) :
    (subBarycenter (K := K) S hS).map f = subBarycenter (S.image f) (hS.image f) := by
  ext n
  simp [weights_subBarycenter, Finsupp.mapDomain_finsetSum, Finset.sum_image hf,
    Finset.card_image_of_injOn hf]

/-- An injective map of vertices sends the barycenter of the face spanned by `S` to the
barycenter of the face spanned by the image of `S`. -/
@[simp]
lemma map_subBarycenter (f : M ↪ N) (S : Finset M) (hS : S.Nonempty) :
    (subBarycenter (K := K) S hS).map f = subBarycenter (S.map f) hS.map := by
  classical
  simp_rw [Finset.map_eq_image]
  exact map_subBarycenter_of_injOn f.injective.injOn hS

end Convexity.StdSimplex
