/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.CategoryTheory.Exact.Bicartesian
public import Library.ThirdParty.CategoryTheory.Exact.Stable.Connecting

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/Stable/Cone.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

namespace ExactStructure.IsFrobenius

variable {E : ExactStructure C} (hE : E.IsFrobenius) {X Y : C}

/-- The pushout defining the cone exists, by Quillen's axiom E2 for the inflation `X ⟶ I(X)`. -/
private theorem hasPushout_cone (f : X ⟶ Y) :
    HasPushout (hE.suspensionInflation X) (-f) :=
  E.inflations.hasPushout _ (hE.isInflation_suspensionInflation X)

/-- The **cone** of `f : X ⟶ Y`: the pushout of the chosen inflation `X ⟶ I(X)` along `-f`. -/
noncomputable def coneObj (f : X ⟶ Y) : C :=
  haveI := hE.hasPushout_cone f
  pushout (hE.suspensionInflation X) (-f)

/-- The map from the chosen injective object of `X` to the cone of `f : X ⟶ Y`. -/
noncomputable def coneInjectiveMap (f : X ⟶ Y) : hE.suspensionInjective X ⟶ hE.coneObj f :=
  haveI := hE.hasPushout_cone f
  pushout.inl _ _

/-- The map from the target of `f : X ⟶ Y` to its cone. -/
noncomputable def coneInclusion (f : X ⟶ Y) : Y ⟶ hE.coneObj f :=
  haveI := hE.hasPushout_cone f
  pushout.inr _ _

/-- The cone of `f` is the pushout of the chosen inflation `X ⟶ I(X)` along `-f`. This is the
universal property of the cone. -/
theorem isPushout_cone (f : X ⟶ Y) :
    IsPushout (hE.suspensionInflation X) (-f) (hE.coneInjectiveMap f) (hE.coneInclusion f) :=
  haveI := hE.hasPushout_cone f
  IsPushout.of_hasPushout _ _

/-- The defining square of the cone, with the sign moved onto the injective side. -/
@[reassoc]
theorem suspensionInflation_comp_coneInjectiveMap (f : X ⟶ Y) :
    hE.suspensionInflation X ≫ hE.coneInjectiveMap f = -(f ≫ hE.coneInclusion f) := by
  simpa using (hE.isPushout_cone f).w

/-- The inflation `(i(X), f) : X ⟶ I(X) ⊞ Y` of the cone conflation of `f`. -/
noncomputable abbrev coneInflation (f : X ⟶ Y) : X ⟶ hE.suspensionInjective X ⊞ Y :=
  biprod.lift (hE.suspensionInflation X) f

/-- The deflation `I(X) ⊞ Y ⟶ cone f` of the cone conflation of `f`. -/
noncomputable abbrev coneDeflation (f : X ⟶ Y) :
    hE.suspensionInjective X ⊞ Y ⟶ hE.coneObj f :=
  biprod.desc (hE.coneInjectiveMap f) (hE.coneInclusion f)

/-- The two maps of the cone conflation compose to zero. -/
@[reassoc]
theorem coneInflation_comp_coneDeflation (f : X ⟶ Y) :
    hE.coneInflation f ≫ hE.coneDeflation f = 0 := by
  simp [hE.suspensionInflation_comp_coneInjectiveMap f]

/-- **The cone conflation of `f : X ⟶ Y`**: the cone is the cokernel of the inflation
`(i(X), f) : X ⟶ I(X) ⊞ Y`. -/
theorem conflation_cone (f : X ⟶ Y) :
    E.Conflation (ShortComplex.mk (hE.coneInflation f) (hE.coneDeflation f)
      (hE.coneInflation_comp_coneDeflation f)) := by
  have h := E.conflation_shortComplex_of_isPushout_of_isInflation
    (hE.isInflation_suspensionInflation X) (hE.isPushout_cone f)
  simpa only [CommSq.shortComplex, neg_neg] using h

/-- The connecting map `cone f ⟶ ΣX` of the cone of `f : X ⟶ Y`, induced by the chosen
deflation `I(X) ⟶ ΣX` and the zero map on `Y`. -/
noncomputable def coneConnectingMap (f : X ⟶ Y) : hE.coneObj f ⟶ hE.suspensionObj X :=
  (hE.isPushout_cone f).desc (hE.suspensionDeflation X) 0
    (by simp [(hE.suspensionPresentation X).zero])

/-- The connecting map of the cone restricts on the injective object to the chosen suspension
deflation. -/
@[reassoc (attr := simp), simp]
theorem coneInjectiveMap_comp_coneConnectingMap (f : X ⟶ Y) :
    hE.coneInjectiveMap f ≫ hE.coneConnectingMap f = hE.suspensionDeflation X :=
  (hE.isPushout_cone f).inl_desc _ _ _

/-- The composite `Y ⟶ cone f ⟶ ΣX` of the cone sequence vanishes. -/
@[reassoc (attr := simp), simp]
theorem coneInclusion_comp_coneConnectingMap (f : X ⟶ Y) :
    hE.coneInclusion f ≫ hE.coneConnectingMap f = 0 :=
  (hE.isPushout_cone f).inr_desc _ _ _

/-- The cone sequence `Y ⟶ cone(f) ⟶ ΣX`. It is the cobase change of the chosen suspension
presentation of `X` along `-f`. -/
noncomputable abbrev coneSequence (f : X ⟶ Y) : ShortComplex C :=
  ShortComplex.mk (hE.coneInclusion f) (hE.coneConnectingMap f)
    (hE.coneInclusion_comp_coneConnectingMap f)

/-- The first object of the cone sequence is its codomain. -/
@[simp]
theorem coneSequence_X₁ (f : X ⟶ Y) : (hE.coneSequence f).X₁ = Y := rfl

/-- The middle object of the cone sequence is the cone. -/
@[simp]
theorem coneSequence_X₂ (f : X ⟶ Y) : (hE.coneSequence f).X₂ = hE.coneObj f := rfl

/-- The last object of the cone sequence is the chosen suspension. -/
@[simp]
theorem coneSequence_X₃ (f : X ⟶ Y) : (hE.coneSequence f).X₃ = hE.suspensionObj X := rfl

/-- The first map of the cone sequence is the cone inclusion. -/
@[simp]
theorem coneSequence_f (f : X ⟶ Y) : (hE.coneSequence f).f = hE.coneInclusion f := rfl

/-- The second map of the cone sequence is the cone connecting map. -/
@[simp]
theorem coneSequence_g (f : X ⟶ Y) : (hE.coneSequence f).g = hE.coneConnectingMap f := rfl

/-- The cone sequence is a conflation. -/
theorem conflation_coneSequence (f : X ⟶ Y) : E.Conflation (hE.coneSequence f) := by
  let S : ShortComplex C :=
    ShortComplex.mk (hE.suspensionInflation X) (hE.suspensionDeflation X)
      (hE.suspensionPresentation X).zero
  let sq := hE.isPushout_cone f
  have hπ : cobaseChangeπ S sq = hE.coneConnectingMap f := by
    apply sq.hom_ext
    · have h : hE.coneInjectiveMap f ≫ cobaseChangeπ S sq =
          hE.suspensionDeflation X := by
        simpa only [S] using inl_cobaseChangeπ S sq
      exact h.trans (hE.coneInjectiveMap_comp_coneConnectingMap f).symm
    · have h : hE.coneInclusion f ≫ cobaseChangeπ S sq = 0 := by
        simpa only [S] using inr_cobaseChangeπ S sq
      exact h.trans (hE.coneInclusion_comp_coneConnectingMap f).symm
  have hchange : cobaseChange S sq = hE.coneSequence f := by
    rw [cobaseChange_def]
    let Z := {g : hE.coneObj f ⟶ hE.suspensionObj X // hE.coneInclusion f ≫ g = 0}
    have hz :
        (⟨cobaseChangeπ S sq, inr_cobaseChangeπ S sq⟩ : Z) =
          ⟨hE.coneConnectingMap f, hE.coneInclusion_comp_coneConnectingMap f⟩ :=
      Subtype.ext hπ
    simpa only [S, coneSequence] using congrArg
      (fun z : Z => ShortComplex.mk (hE.coneInclusion f) z.1 z.2) hz
  rw [← hchange]
  exact E.conflation_cobaseChange (hE.suspensionPresentation X).conflation sq

section Stable

/-- In the projective stable category, the inflation of the cone conflation of `f` is `f`
followed by the isomorphism `Y ≅ I(X) ⊞ Y`. -/
@[simp]
theorem projectiveStableFunctor_map_coneInflation (f : X ⟶ Y) :
    E.projectiveStableFunctor.map (hE.coneInflation f) =
      E.projectiveStableFunctor.map f ≫
        (E.projectiveStableIsoBiprod (hE.isProjective_I (hE.suspensionPresentation X)) Y).hom := by
  have hsplit : hE.coneInflation f - f ≫ biprod.inr =
      hE.suspensionInflation X ≫ biprod.inl := by
    rw [coneInflation, biprod.lift_eq]
    abel
  rw [projectiveStableIsoBiprod_hom, ← Functor.map_comp, ← sub_eq_zero, ← Functor.map_sub,
    hsplit, E.projectiveStableFunctor_map_eq_zero_iff]
  exact ObjectProperty.factorsThrough_comp E.isProjective
    (hE.isProjective_I (hE.suspensionPresentation X)) _ _

/-- The composite `X ⟶ Y ⟶ cone f` of the cone sequence vanishes in the projective stable
category: it factors through the injective `I(X)`. -/
@[simp]
theorem projectiveStableFunctor_map_comp_coneInclusion (f : X ⟶ Y) :
    E.projectiveStableFunctor.map f ≫
      E.projectiveStableFunctor.map (hE.coneInclusion f) = 0 := by
  have hfac : f ≫ hE.coneInclusion f = -(hE.suspensionInflation X ≫ hE.coneInjectiveMap f) := by
    rw [hE.suspensionInflation_comp_coneInjectiveMap, neg_neg]
  rw [← Functor.map_comp, hfac, Functor.map_neg, neg_eq_zero,
    E.projectiveStableFunctor_map_eq_zero_iff]
  exact ObjectProperty.factorsThrough_comp E.isProjective
    (hE.isProjective_I (hE.suspensionPresentation X)) _ _

/-- The connecting morphism of the cone conflation is the connecting map of the cone. -/
@[simp]
theorem projectiveStableFunctor_map_connectingMap_cone (f : X ⟶ Y) :
    E.projectiveStableFunctor.map (hE.connectingMap (hE.conflation_cone f)) =
      E.projectiveStableFunctor.map (hE.coneConnectingMap f) :=
  hE.projectiveStableFunctor_map_connectingMap_eq (hE.conflation_cone f) biprod.fst
    (hE.coneConnectingMap f) (by simp) (by refine biprod.hom_ext' _ _ ?_ ?_ <;> simp)

/-- The composite `cone f ⟶ ΣX ⟶ ΣY` of the cone sequence vanishes in the projective stable
category: it factors through the injective `I(Y)`. -/
@[simp]
theorem projectiveStableFunctor_map_coneConnectingMap_comp_cokernelMap (f : X ⟶ Y) :
    E.projectiveStableFunctor.map (hE.coneConnectingMap f) ≫
        E.projectiveStableFunctor.map ((hE.suspensionPresentation X).cokernelMap
          (hE.suspensionPresentation Y) f) = 0 := by
  have hw : hE.suspensionInflation X ≫
      (hE.suspensionPresentation X).middleMap (hE.suspensionPresentation Y) f =
      (-f) ≫ (-(hE.suspensionInflation Y)) := by
    rw [InjectivePresentation.i_comp_middleMap, Preadditive.neg_comp, Preadditive.comp_neg,
      neg_neg]
  have hfac : hE.coneConnectingMap f ≫ (hE.suspensionPresentation X).cokernelMap
      (hE.suspensionPresentation Y) f =
      (hE.isPushout_cone f).desc
        ((hE.suspensionPresentation X).middleMap (hE.suspensionPresentation Y) f)
        (-(hE.suspensionInflation Y)) hw ≫ hE.suspensionDeflation Y := by
    refine (hE.isPushout_cone f).hom_ext ?_ ?_
    · simp [InjectivePresentation.p_comp_cokernelMap]
    · simp [(hE.suspensionPresentation Y).zero]
  rw [← Functor.map_comp, hfac, E.projectiveStableFunctor_map_eq_zero_iff]
  exact ObjectProperty.factorsThrough_comp E.isProjective
    (hE.isProjective_I (hE.suspensionPresentation Y)) _ _

end Stable

section Functoriality

variable {X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}

/-- The map of cones induced by a commutative square `f ≫ b = a ≫ f'`. -/
noncomputable def coneMap (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ f') :
    hE.coneObj f ⟶ hE.coneObj f' :=
  (hE.isPushout_cone f).desc
    ((hE.suspensionPresentation X).middleMap (hE.suspensionPresentation X') a ≫
      hE.coneInjectiveMap f')
    (b ≫ hE.coneInclusion f')
    (by
      rw [← Category.assoc, InjectivePresentation.i_comp_middleMap, Category.assoc,
        hE.suspensionInflation_comp_coneInjectiveMap, Preadditive.comp_neg, Preadditive.neg_comp,
        neg_inj, ← Category.assoc, ← w, Category.assoc])

/-- The cone map restricts on the injective objects to the map induced by `a` on the chosen
injective presentations. -/
@[reassoc (attr := simp), simp]
theorem coneInjectiveMap_comp_coneMap (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ f') :
    hE.coneInjectiveMap f ≫ hE.coneMap a b w =
      (hE.suspensionPresentation X).middleMap (hE.suspensionPresentation X') a ≫
        hE.coneInjectiveMap f' :=
  (hE.isPushout_cone f).inl_desc _ _ _

/-- The cone map commutes with the cone inclusions. -/
@[reassoc (attr := simp), simp]
theorem coneInclusion_comp_coneMap (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ f') :
    hE.coneInclusion f ≫ hE.coneMap a b w = b ≫ hE.coneInclusion f' :=
  (hE.isPushout_cone f).inr_desc _ _ _

/-- Cone maps preserve identities in the projective stable category. The equality need not hold
before passing to the stable category because the chosen maps between injective presentations need
not preserve identities strictly. -/
@[simp]
theorem projectiveStableFunctor_map_coneMap_id (f : X ⟶ Y) :
    E.projectiveStableFunctor.map
        (hE.coneMap (𝟙 X) (𝟙 Y) (by simp : f ≫ 𝟙 Y = 𝟙 X ≫ f)) =
      𝟙 (E.projectiveStableFunctor.obj (hE.coneObj f)) := by
  let d : hE.coneObj f ⟶ hE.suspensionInjective X :=
    (hE.isPushout_cone f).desc
      ((hE.suspensionPresentation X).middleMap (hE.suspensionPresentation X) (𝟙 X) - 𝟙 _)
      0 (by simp)
  have hdiff :
      hE.coneMap (𝟙 X) (𝟙 Y) (by simp : f ≫ 𝟙 Y = 𝟙 X ≫ f) - 𝟙 _ =
        d ≫ hE.coneInjectiveMap f := by
    refine (hE.isPushout_cone f).hom_ext ?_ ?_
    · simp [d, Preadditive.comp_sub]
    · simp [d, Preadditive.comp_sub]
  rw [← E.projectiveStableFunctor.map_id, ← sub_eq_zero, ← Functor.map_sub, hdiff,
    E.projectiveStableFunctor_map_eq_zero_iff]
  exact ObjectProperty.factorsThrough_comp E.isProjective
    (hE.isProjective_I (hE.suspensionPresentation X)) _ _

variable {X'' Y'' : C} {f'' : X'' ⟶ Y''}

end Functoriality

section Comparison

variable {S : ShortComplex C}

/-- The comparison from the cone of the first map of a short complex `X ⟶ Y ⟶ Z` to its third
term `Z`, induced by the zero map on `I(X)` and by the second map on `Y`. -/
noncomputable def coneComparison (S : ShortComplex C) : hE.coneObj S.f ⟶ S.X₃ :=
  (hE.isPushout_cone S.f).desc 0 S.g (by simp [S.zero])

/-- The comparison kills the injective object of the cone. -/
@[reassoc (attr := simp), simp]
theorem coneInjectiveMap_comp_coneComparison (S : ShortComplex C) :
    hE.coneInjectiveMap S.f ≫ hE.coneComparison S = 0 :=
  (hE.isPushout_cone S.f).inl_desc _ _ _

/-- The comparison carries the cone inclusion to the second map of the short complex. -/
@[reassoc (attr := simp), simp]
theorem coneInclusion_comp_coneComparison (S : ShortComplex C) :
    hE.coneInclusion S.f ≫ hE.coneComparison S = S.g :=
  (hE.isPushout_cone S.f).inr_desc _ _ _

/-- The third term of a kernel–cokernel pair is the cokernel of the injective object inside the
cone of its first map. -/
noncomputable def isColimitConeComparison (hkc : IsKernelCokernelPair S) :
    IsColimit (CokernelCofork.ofπ (hE.coneComparison S)
      (hE.coneInjectiveMap_comp_coneComparison S)) := by
  have := hkc.epi_g
  have hzero : ∀ (W : C) (u : hE.coneObj S.f ⟶ W), hE.coneInjectiveMap S.f ≫ u = 0 →
      S.f ≫ hE.coneInclusion S.f ≫ u = 0 := by
    intro W u hu
    have hfac : S.f ≫ hE.coneInclusion S.f =
        -(hE.suspensionInflation S.X₁ ≫ hE.coneInjectiveMap S.f) := by
      rw [hE.suspensionInflation_comp_coneInjectiveMap, neg_neg]
    rw [← Category.assoc, hfac, Preadditive.neg_comp, Category.assoc, hu, comp_zero, neg_zero]
  refine Cofork.IsColimit.mk _
    (fun c ↦ hkc.desc (hE.coneInclusion S.f ≫ Cofork.π c)
      (hzero _ _ (CokernelCofork.condition c))) (fun c ↦ ?_) (fun c m hm ↦ ?_)
  · refine (hE.isPushout_cone S.f).hom_ext ?_ ?_
    · simp [CokernelCofork.condition c]
    · simp [hkc.g_desc]
  · have hm' : hE.coneComparison S ≫ m = Cofork.π c := hm
    rw [← cancel_epi S.g, hkc.g_desc, ← hE.coneInclusion_comp_coneComparison S,
      Category.assoc, hm']

/-- **The cone of the inflation of a conflation differs from its third term by the chosen
injective object**: `I(X) ⟶ cone S.f ⟶ Z` is a conflation. -/
theorem conflation_coneComparison (hS : E.Conflation S) :
    E.Conflation (ShortComplex.mk (hE.coneInjectiveMap S.f) (hE.coneComparison S)
      (hE.coneInjectiveMap_comp_coneComparison S)) :=
  E.conflation_of_isColimit_of_isInflation
    (hE.isColimitConeComparison (E.isKernelCokernelPair S hS))
    (E.isStableUnderCobaseChange_inflations.of_isPushout (hE.isPushout_cone S.f)
      (E.isInflation_f hS).neg)

/-- **The cone of the inflation of a conflation represents its third term in the projective
stable category**, because it differs from it by a projective-injective summand. -/
theorem isIso_projectiveStableFunctor_map_coneComparison (hS : E.Conflation S) :
    IsIso (E.projectiveStableFunctor.map (hE.coneComparison S)) := by
  let sp := E.splittingOfInjective (hE.conflation_coneComparison hS)
    (hE.suspensionPresentation S.X₁).isInjective
  refine ⟨E.projectiveStableFunctor.map sp.s, ?_, ?_⟩
  · have hid : hE.coneComparison S ≫ sp.s = 𝟙 (hE.coneObj S.f) -
        sp.r ≫ hE.coneInjectiveMap S.f := sp.g_s
    rw [← Functor.map_comp, hid, Functor.map_sub, E.projectiveStableFunctor.map_id,
      sub_eq_self, E.projectiveStableFunctor_map_eq_zero_iff]
    exact ObjectProperty.factorsThrough_comp E.isProjective
      (hE.isProjective_I (hE.suspensionPresentation S.X₁)) _ _
  · rw [← Functor.map_comp, sp.s_g, E.projectiveStableFunctor.map_id]

end Comparison

end ExactStructure.IsFrobenius

end TauCeti
