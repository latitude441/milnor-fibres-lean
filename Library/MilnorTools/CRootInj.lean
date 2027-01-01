/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Extra.AlgebraicTopology.Sphere.BouquetCohomology
public import Library.MilnorTools.SpanTop
public import Mathlib
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RootPositiveOrNegative
public import Library.MilnorTools.TriangularOfRegions
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorTools.PaperListExists
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.RotPEqRotMSwap
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.RootCoordinateDetSq
public import Library.MilnorTools.RankFromShelling
public import Library.MilnorTools.BTopEqBot
public import Library.MilnorTools.IsgnImageInvolution
public import Library.MilnorTools.RootFixedOfCommute
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Library.MilnorTools.ClusterSpanOfWallZero
public import Library.MilnorTools.LayerCounts
public import Library.MilnorTools.LevNegWhite
public import Library.ParkingComplex.Step62.Exch

@[expose] public section

/-!
# Two models of a wedge of spheres are homeomorphic

HAND PROOF. `Wedge N k` is the set of the points of the product of `N` spheres `S^k` with at most one coordinate off the base point. The other model is the quotient of the disjoint union of the `N` spheres by the base points. Theorem `wedgeR`: they are homeomorphic. (1) Send a
point `p` of the quotient to the family of its projections to the `N` spheres. The point `y` on the sphere `i` goes to the family with `y` at `i` and the base point at the other places, so the image is in `Wedge N k`. The map is continuous, because each projection is.
(2) Injective: each point is the base point, or a point `y` off the base point on one sphere `i`. The image shows which case it is, and it shows `i` and `y`. (3) Surjective: a family with a coordinate off the base point at `i` has the base point at the other places, so it is the image
of that coordinate on the sphere `i`. A family of base points is the image of the base point. (4) The quotient is compact, because it is an image of a finite union of compact spheres, and the subspace of the product is Hausdorff. A continuous bijection from a compact space to a
Hausdorff space is a homeomorphism.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

noncomputable section

namespace P7R3

open Classical

/-- a base point of the sphere of dimension `k` -/
def bpt (k : ℕ) : Sph (k + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- the wedge of `N` spheres of dimension `k`, as a subspace of the product -/
def Wedge (N k : ℕ) : Type := {x : Fin N → Sph (k + 1) // ∀ i j, i ≠ j → x i = bpt k ∨ x j = bpt k}

instance (N k : ℕ) : TopologicalSpace (Wedge N k) := instTopologicalSpaceSubtype

end P7R3

end

end

section


set_option linter.deprecated false

open scoped RealInnerProductSpace

open Module

noncomputable section

namespace P7R3

open Classical

open P7ODDRD (RS lin)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem wedgeR (N k : ℕ) : Nonempty (P7C55S.SphereWedge (k : ℤ) N ≃ₜ Wedge N k) := by
  unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
  rw [if_neg (by omega : ¬ ((k : ℤ) < 0)), Int.toNat_natCast]
  let x : ∀ i : ULift.{0} (Fin N), TopCat.sphere.{0} k := fun i => TopCat.sphereBasepoint.{0} k
  change Nonempty (TauCeti.WedgeSum x ≃ₜ Wedge N k)
  let f : TauCeti.WedgeSum x → Fin N → Sph (k + 1) := fun p i => (TauCeti.WedgeSum.proj x ⟨i⟩ p).down
  have fb : ∀ i, f (TauCeti.WedgeSum.base x) i = bpt k := fun i => by change (TauCeti.WedgeSum.proj x ⟨i⟩ _).down = _; rw [TauCeti.WedgeSum.proj_base]; rfl
  have fs : ∀ i y, f (TauCeti.WedgeSum.incl x ⟨i⟩ y) i = y.down := fun i y => by change (TauCeti.WedgeSum.proj x ⟨i⟩ _).down = _; rw [TauCeti.WedgeSum.proj_incl_self]
  have fn : ∀ i j y, j ≠ i → f (TauCeti.WedgeSum.incl x ⟨i⟩ y) j = bpt k := fun i j y h => by
    change (TauCeti.WedgeSum.proj x ⟨j⟩ _).down = _
    rw [TauCeti.WedgeSum.proj_incl_of_ne (x := x) (fun e => h (congrArg ULift.down e).symm)]; rfl
  have hw : ∀ p, ∀ i j, i ≠ j → f p i = bpt k ∨ f p j = bpt k := by
    intro p
    refine TauCeti.WedgeSum.ind (x := x) (p := fun p => ∀ i j, i ≠ j → f p i = bpt k ∨ f p j = bpt k) ?_ ?_ p
    · intro i j _; exact Or.inl (fb i)
    · rintro ⟨l⟩ y i j h
      by_cases hi : i = l
      · right; exact fn l j y (fun e => h (hi.trans e.symm))
      · left; exact fn l i y hi
  let F : TauCeti.WedgeSum x → Wedge N k := fun p => ⟨f p, hw p⟩
  have hFc : Continuous F := Continuous.subtype_mk (continuous_pi fun i => continuous_uliftDown.comp (TauCeti.WedgeSum.proj x ⟨i⟩).continuous) _
  have key : ∀ p, p = TauCeti.WedgeSum.base x ∨ ∃ i y, p = TauCeti.WedgeSum.incl x ⟨i⟩ y ∧ y.down ≠ bpt k := by
    intro p
    refine TauCeti.WedgeSum.ind (x := x) (p := fun p => p = TauCeti.WedgeSum.base x ∨ ∃ i y, p = TauCeti.WedgeSum.incl x ⟨i⟩ y ∧ y.down ≠ bpt k) (Or.inl rfl) ?_ p
    rintro ⟨i⟩ y
    by_cases h : y.down = bpt k
    · left; exact (TauCeti.WedgeSum.incl_eq_base_iff (x := x)).2 (ULift.down_injective h)
    · exact Or.inr ⟨i, y, rfl, h⟩
  have hFb : Function.Bijective F := by
    constructor
    · intro p q e
      have e' : ∀ i, f p i = f q i := fun i => congrFun (congrArg Subtype.val e) i
      rcases key p with rfl | ⟨i, y, rfl, hy⟩ <;> rcases key q with rfl | ⟨j, z, rfl, hz⟩
      · rfl
      · have := e' j; rw [fb, fs] at this; exact absurd this.symm hz
      · have := e' i; rw [fb, fs] at this; exact absurd this hy
      · by_cases hij : i = j
        · subst hij; have := e' i; rw [fs, fs] at this; rw [ULift.down_injective this]
        · have := e' i; rw [fs, fn j i z hij] at this; exact absurd this hy
    · rintro ⟨p, hp⟩
      by_cases h : ∃ i, p i ≠ bpt k
      · obtain ⟨i, hi⟩ := h
        refine ⟨TauCeti.WedgeSum.incl x ⟨i⟩ ⟨p i⟩, Subtype.ext (funext fun j => ?_)⟩
        by_cases hij : j = i
        · subst hij; exact fs j _
        · exact (fn i j _ hij).trans ((hp i j (Ne.symm hij)).resolve_left hi).symm
      · push_neg at h
        exact ⟨TauCeti.WedgeSum.base x, Subtype.ext (funext fun j => (fb j).trans (h j).symm)⟩
  haveI : CompactSpace (TopCat.sphere.{0} k) := inferInstanceAs (CompactSpace (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)))
  haveI : CompactSpace (TauCeti.WedgeSum x) := (TauCeti.WedgeSum.isQuotientMap_sumElim (x := x)).surjective.compactSpace (TauCeti.WedgeSum.isQuotientMap_sumElim (x := x)).continuous
  haveI : T2Space (Wedge N k) := inferInstanceAs (T2Space {p : Fin N → Sph (k + 1) // _})
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) hFc⟩

end P7R3

end

end
