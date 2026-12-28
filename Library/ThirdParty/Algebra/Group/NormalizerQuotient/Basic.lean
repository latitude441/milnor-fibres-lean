/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Group/NormalizerQuotient/Basic.lean). -/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The normalizer quotient `N(H) / H` of a subgroup `H ≤ G`. Here `H` is viewed as a normal
subgroup of its normalizer, using Mathlib's `Subgroup.normal_in_normalizer` instance. -/
abbrev normalizerQuotient (H : Subgroup G) : Type _ :=
  normalizer (H : Set G) ⧸
    H.subgroupOf (normalizer (H : Set G))

/-- The canonical quotient map from the normalizer of `H` to `N(H) / H`. -/
abbrev normalizerQuotientMk (H : Subgroup G) :
    normalizer (H : Set G) →* H.normalizerQuotient :=
  QuotientGroup.mk' (H.subgroupOf (normalizer (H : Set G)))

/-- The canonical quotient map evaluates as the quotient-group constructor. -/
@[simp]
lemma normalizerQuotientMk_apply (H : Subgroup G) (g : normalizer (H : Set G)) :
    H.normalizerQuotientMk g = (g : H.normalizerQuotient) :=
  rfl

/-- Every element of `N(H) / H` is represented by an element of the normalizer. -/
lemma normalizerQuotientMk_surjective (H : Subgroup G) :
    Function.Surjective H.normalizerQuotientMk :=
  QuotientGroup.mk'_surjective
    (H.subgroupOf (normalizer (H : Set G)))

variable {M : Type*} [Monoid M]

/-- The universal property of `N(H) / H`: a homomorphism from the normalizer into a monoid
that sends every ambient element of `H` to `1` descends to the normalizer quotient. -/
abbrev normalizerQuotientLift (H : Subgroup G) (φ : normalizer (H : Set G) →* M)
    (hφ : ∀ g : normalizer (H : Set G), (g : G) ∈ H → φ g = 1) :
    H.normalizerQuotient →* M :=
  QuotientGroup.lift (H.subgroupOf (normalizer (H : Set G))) φ (by
    intro g hg
    exact hφ g hg)

/-- The lift from `N(H) / H` evaluates on representatives as the original homomorphism. -/
@[simp]
lemma normalizerQuotientLift_mk (H : Subgroup G) (φ : normalizer (H : Set G) →* M)
    (hφ : ∀ g : normalizer (H : Set G), (g : G) ∈ H → φ g = 1)
    (g : normalizer (H : Set G)) :
    H.normalizerQuotientLift φ hφ (H.normalizerQuotientMk g) = φ g :=
  rfl

/-- The lift from `N(H) / H`, composed with the quotient map, is the original homomorphism
from the normalizer. -/
@[simp]
lemma normalizerQuotientLift_comp_mk (H : Subgroup G)
    (φ : normalizer (H : Set G) →* M)
    (hφ : ∀ g : normalizer (H : Set G), (g : G) ∈ H → φ g = 1) :
    (H.normalizerQuotientLift φ hφ).comp H.normalizerQuotientMk = φ :=
  rfl

/-- A lift from `N(H) / H` is surjective exactly when the original homomorphism from the
normalizer is surjective. -/
@[simp]
lemma normalizerQuotientLift_surjective_iff (H : Subgroup G)
    (φ : normalizer (H : Set G) →* M)
    (hφ : ∀ g : normalizer (H : Set G), (g : G) ∈ H → φ g = 1) :
    Function.Surjective (H.normalizerQuotientLift φ hφ) ↔ Function.Surjective φ := by
  rw [← H.normalizerQuotientMk_surjective.of_comp_iff, ← MonoidHom.coe_comp,
    normalizerQuotientLift_comp_mk]

/-- Equal subgroups have canonically equivalent normalizer quotients, by transporting both the
normalizer and the distinguished subgroup inside it across the equality. -/
noncomputable abbrev normalizerQuotientCongr {H K : Subgroup G} (h : H = K) :
    H.normalizerQuotient ≃* K.normalizerQuotient :=
  QuotientGroup.congr
    (H.subgroupOf (normalizer (H : Set G)))
    (K.subgroupOf (normalizer (K : Set G)))
    (MulEquiv.subgroupCongr (by rw [h]))
    (by
      subst h
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨x, hx, rfl⟩)

/-- The equal-subgroup congruence on normalizer quotients sends representatives to the
corresponding representatives under the normalizer congruence. -/
@[simp]
lemma normalizerQuotientCongr_mk {H K : Subgroup G} (h : H = K)
    (g : normalizer (H : Set G)) :
    normalizerQuotientCongr h (H.normalizerQuotientMk g) =
      K.normalizerQuotientMk (MulEquiv.subgroupCongr (by rw [h]) g) :=
  rfl

/-- The inverse equal-subgroup congruence on normalizer quotients sends representatives to the
corresponding representatives under the inverse normalizer congruence. -/
lemma normalizerQuotientCongr_symm_mk {H K : Subgroup G} (h : H = K)
    (g : normalizer (K : Set G)) :
    (normalizerQuotientCongr h).symm (K.normalizerQuotientMk g) =
      H.normalizerQuotientMk (MulEquiv.subgroupCongr (by rw [h]) g) :=
  rfl

section Normal

variable (H : Subgroup G) [H.Normal]

/-- When `H` is normal in `G`, the normalizer quotient maps naturally to the ordinary quotient
`G / H` by forgetting that representatives lie in the normalizer. -/
abbrev normalizerQuotientToQuotientOfNormal :
    H.normalizerQuotient →* G ⧸ H :=
  QuotientGroup.map (H.subgroupOf (normalizer (H : Set G))) H
    (normalizer (H : Set G)).subtype
    (by
      intro g hg
      exact hg)

/-- The comparison map from `N(H) / H` to `G / H` sends a normalizer representative to its
ordinary quotient class. -/
@[simp]
lemma normalizerQuotientToQuotientOfNormal_mk (g : normalizer (H : Set G)) :
    H.normalizerQuotientToQuotientOfNormal (H.normalizerQuotientMk g) =
      QuotientGroup.mk' H (g : G) :=
  rfl

/-- The ordinary quotient map `G →* G / H`, factored through the normalizer under normality,
agrees with the comparison map from `N(H) / H`. -/
@[simp]
lemma normalizerQuotientToQuotientOfNormal_comp_mk :
    (H.normalizerQuotientToQuotientOfNormal).comp H.normalizerQuotientMk =
      (QuotientGroup.mk' H).comp (normalizer (H : Set G)).subtype :=
  rfl

end Normal

section MulAut

variable (H : Subgroup G) [IsMulCommutative H]

/-- **Conjugation of a commutative subgroup by its normalizer quotient.** `H` acts trivially on
itself by conjugation, so `Subgroup.normalizerMonoidHom` descends to `N(H) / H`. -/
def normalizerQuotientMulAut : H.normalizerQuotient →* MulAut H :=
  H.normalizerQuotientLift (normalizerMonoidHom H) fun g hg => by
    ext k
    have hcomm : (g : G) * k = k * g := congrArg Subtype.val (mul_comm' (⟨(g : G), hg⟩ : H) k)
    rw [normalizerMonoidHom_apply_apply_coe, MulAut.one_apply, hcomm, mul_inv_cancel_right]

/-- The class of `g ∈ N(H)` acts on `H` by conjugation by `g`. -/
@[simp]
lemma coe_normalizerQuotientMulAut_mk_apply (g : normalizer (H : Set G)) (k : H) :
    ((H.normalizerQuotientMulAut (g : H.normalizerQuotient) k : H) : G) = g * k * (g : G)⁻¹ := by
  simp only [normalizerQuotientMulAut, normalizerQuotientLift, QuotientGroup.lift_mk,
    normalizerMonoidHom_apply_apply_coe]

end MulAut

end Subgroup
