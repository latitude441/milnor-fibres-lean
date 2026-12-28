/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Group.NormalizerQuotient.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Group/NormalizerQuotient/Conjugation.lean). -/

public section

namespace Subgroup

variable {G K L : Type*} [Group G] [Group K] [Group L]

/-- A group isomorphism identifies the normalizer of a subgroup with the normalizer of its
image. -/
noncomputable abbrev normalizerEquivMap (H : Subgroup G) (e : G ≃* K) :
    normalizer (H : Set G) ≃*
      normalizer ((H.map (e : G →* K)) : Set K) :=
  (e.subgroupMap (normalizer (H : Set G))).trans
    (MulEquiv.subgroupCongr (map_equiv_normalizer_eq H e))

/-- On underlying group elements, `normalizerEquivMap` is the given group isomorphism. -/
lemma normalizerEquivMap_apply_coe (H : Subgroup G) (e : G ≃* K)
    (g : normalizer (H : Set G)) : (H.normalizerEquivMap e g : K) = e (g : G) :=
  rfl

/-- The copy of `H` inside its normalizer maps to the copy of `e(H)` inside the target
normalizer. -/
lemma subgroupOf_map_normalizerEquivMap (H : Subgroup G) (e : G ≃* K) :
    (H.subgroupOf (normalizer (H : Set G))).map ((H.normalizerEquivMap e :
          normalizer (H : Set G) ≃*
            normalizer ((H.map (e : G →* K)) : Set K)) :
          normalizer (H : Set G) →*
            normalizer ((H.map (e : G →* K)) : Set K)) =
      (H.map (e : G →* K)).subgroupOf
        (normalizer ((H.map (e : G →* K)) : Set K)) := by
  ext k
  constructor
  · rintro ⟨g, hg, hgk⟩
    exact ⟨(g : G), hg, by
      exact (H.normalizerEquivMap_apply_coe e g).trans (congrArg Subtype.val hgk)⟩
  · rintro ⟨g, hg, hgk⟩
    refine ⟨⟨g, le_normalizer hg⟩, hg, ?_⟩
    ext
    exact hgk

/-- A group isomorphism induces an isomorphism on normalizer quotients. -/
noncomputable abbrev normalizerQuotientEquivMap (H : Subgroup G) (e : G ≃* K) :
    H.normalizerQuotient ≃*
      (H.map (e : G →* K)).normalizerQuotient :=
  QuotientGroup.congr
    (H.subgroupOf (normalizer (H : Set G)))
    ((H.map (e : G →* K)).subgroupOf
      (normalizer ((H.map (e : G →* K)) : Set K)))
    (H.normalizerEquivMap e) (H.subgroupOf_map_normalizerEquivMap e)

/-- The induced equivalence on normalizer quotients sends a representative to the image
representative. -/
lemma normalizerQuotientEquivMap_mk (H : Subgroup G) (e : G ≃* K)
    (g : normalizer (H : Set G)) :
    H.normalizerQuotientEquivMap e (H.normalizerQuotientMk g) =
      (H.map (e : G →* K)).normalizerQuotientMk
        (H.normalizerEquivMap e g) :=
  rfl

/-- The inverse induced equivalence sends a target representative to the inverse-image
representative. -/
lemma normalizerQuotientEquivMap_symm_mk (H : Subgroup G) (e : G ≃* K)
    (k : normalizer ((H.map (e : G →* K)) : Set K)) :
    (H.normalizerQuotientEquivMap e).symm ((H.map (e : G →* K)).normalizerQuotientMk k) =
      H.normalizerQuotientMk ((H.normalizerEquivMap e).symm k) :=
  rfl

end Subgroup
