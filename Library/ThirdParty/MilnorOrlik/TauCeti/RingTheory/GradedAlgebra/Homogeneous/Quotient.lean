/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: Tau Ceti (github.com/TauCetiProject/TauCeti) v4.36.0, file TauCeti/RingTheory/GradedAlgebra/Homogeneous/Quotient.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.TauCeti.Algebra.DirectSum.Internal
public import Library.ThirdParty.MilnorOrlik.TauCeti.RingTheory.GradedAlgebra.Quotient

@[expose] public section

section

open scoped DirectSum

namespace TauCeti.GradedAlgebra

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (I : Ideal A) [I.IsTwoSided]

/-- The quotient by a homogeneous ideal is the internal direct sum of its descended pieces. -/
theorem isInternal_quotientPiece (hI : I.IsHomogeneous 𝒜) :
    DirectSum.IsInternal (quotientPiece 𝒜 I) := by
  -- Homogeneity lets each additive projection descend to the quotient.
  let p (i : ι) : A ⧸ I →+ A ⧸ I :=
    QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup (GradedRing.proj 𝒜 i)
      (fun x hx => hI.mem_iff.mp hx i)
  have hp_mk (i : ι) (a : A) :
      p i (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (GradedRing.proj 𝒜 i a) :=
    QuotientAddGroup.map_mk I.toAddSubgroup I.toAddSubgroup (GradedRing.proj 𝒜 i) _ a
  have hp (i j : ι) (x : quotientPiece 𝒜 I j) :
      p i x = if i = j then (x : A ⧸ I) else 0 := by
    obtain ⟨a, ha, hqa⟩ := (mem_quotientPiece_iff 𝒜 I).mp x.property
    rw [← hqa, hp_mk, GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 ha]
    split_ifs with hij
    · subst j
      simp
    · simp [DirectSum.of_eq_of_ne _ _ _ hij]
  -- These descended projections recover every coordinate of the direct sum.
  have hleft (x : ⨁ i, quotientPiece 𝒜 I i) (i : ι) :
      p i (DirectSum.coeAddMonoidHom (quotientPiece 𝒜 I) x) = (x i : A ⧸ I) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j x =>
      rw [DirectSum.coeAddMonoidHom_of, hp]
      split_ifs with hij
      · subst j
        simp
      · simp [DirectSum.of_eq_of_ne _ _ _ hij]
    | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  constructor
  · intro x y hxy
    ext i
    rw [← hleft x i, ← hleft y i, hxy]
  · exact (LinearMap.range_eq_top).mp (DirectSum.range_coeLinearMap.trans
      (iSup_quotientPiece_eq_top 𝒜 I (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top))

/-- The induced grading on the quotient by a homogeneous ideal. This is a definition rather than
an instance so that callers choose when to introduce the grading. -/
@[instance_reducible]
noncomputable def gradedAlgebraQuotientPiece (hI : I.IsHomogeneous 𝒜) :
    GradedAlgebra (quotientPiece 𝒜 I) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_quotientPiece 𝒜 I hI)

end TauCeti.GradedAlgebra

namespace HomogeneousIdeal

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [CommRing A] [Algebra R A]
  {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

end HomogeneousIdeal
