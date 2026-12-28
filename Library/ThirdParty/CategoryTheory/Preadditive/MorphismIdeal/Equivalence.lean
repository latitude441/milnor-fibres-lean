/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.CategoryTheory.Preadditive.MorphismIdeal.Functor

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Preadditive/MorphismIdeal/Equivalence.lean). -/

public section

universe v u v' u'

namespace TauCeti

open CategoryTheory

namespace MorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

section lift

variable (I : MorphismIdeal C) (F : C ⥤ D) [F.Additive] (hF : I ≤ F.kerIdeal)

/-- A functor lifted from a quotient is faithful exactly when its kernel is the quotient ideal. -/
theorem faithful_lift_iff : (I.lift F hF).Faithful ↔ F.kerIdeal ≤ I := by
  constructor
  · intro _ X Y f hf
    rw [← sub_zero f, ← I.quotientFunctor_map_eq_iff]
    apply (I.lift F hF).map_injective
    simpa only [Quotient.lift_map_functor_map, F.map_zero] using
      (Functor.mem_kerIdeal_hom F).1 hf
  · intro h
    refine Functor.faithful_of_comp_essSurj _ I.quotientFunctor fun X Y f g hfg ↦ ?_
    obtain ⟨f, rfl⟩ := I.quotientFunctor.map_surjective f
    obtain ⟨g, rfl⟩ := I.quotientFunctor.map_surjective g
    rw [I.quotientFunctor_map_eq_iff]
    apply (le_def.1 h) _
    rw [Functor.mem_kerIdeal_hom, F.map_sub]
    simpa only [Quotient.lift_map_functor_map] using sub_eq_zero.mpr hfg

/-- The lift of a full functor is full. -/
instance full_lift [F.Full] : (I.lift F hF).Full := by
  have : (I.quotientFunctor ⋙ I.lift F hF).Full := by
    rw [Quotient.lift_spec]
    infer_instance
  exact Functor.full_of_comp_essSurj _ I.quotientFunctor fun X Y φ ↦
    ⟨I.quotientFunctor.map ((I.quotientFunctor ⋙ I.lift F hF).preimage φ),
      (I.quotientFunctor ⋙ I.lift F hF).map_preimage φ⟩

/-- The lift of an essentially surjective functor is essentially surjective. -/
instance essSurj_lift [F.EssSurj] : (I.lift F hF).EssSurj := by
  have : (I.quotientFunctor ⋙ I.lift F hF).EssSurj := by
    rw [Quotient.lift_spec]
    infer_instance
  exact ⟨fun Y ↦ Functor.essImage_comp_apply_of_essSurj.1
    (Functor.EssSurj.mem_essImage (I.quotientFunctor ⋙ I.lift F hF) Y)⟩

/-- A full, essentially surjective functor induces an equivalence after quotienting by its
kernel ideal. -/
theorem isEquivalence_lift [F.Full] [F.EssSurj] (h : F.kerIdeal ≤ I) :
    (I.lift F hF).IsEquivalence where
  faithful := (I.faithful_lift_iff F hF).2 h
  full := inferInstance
  essSurj := inferInstance

end lift

section map

variable (I : MorphismIdeal C) (J : MorphismIdeal D) (F : C ⥤ D) [F.Additive]
  (hF : I ≤ J.comap F)

/-- The induced functor on quotients is full when the composite with the target quotient functor
is full. In particular, this holds when `F` is full. -/
instance full_map [(F ⋙ J.quotientFunctor).Full] : (I.map J F hF).Full := by
  rw [map_eq_lift I J F hF]
  infer_instance

/-- The induced functor on quotients is essentially surjective when the composite with the target
quotient functor is essentially surjective. In particular, this holds when `F` is essentially
surjective. -/
instance essSurj_map [(F ⋙ J.quotientFunctor).EssSurj] : (I.map J F hF).EssSurj := by
  rw [map_eq_lift I J F hF]
  infer_instance

end map

section equivalence

variable (e : C ≌ D) [e.functor.Additive]

/-- Pulling an ideal back along an equivalence and then along its inverse recovers the ideal. -/
@[simp]
theorem comap_inverse_comap_functor (J : MorphismIdeal D) :
    (J.comap e.functor).comap e.inverse = J := by
  rw [← comap_comp, J.comap_eq_of_iso e.counitIso, comap_id]

/-- Pulling an ideal back along the inverse of an equivalence and then along the equivalence
recovers the ideal. -/
@[simp]
theorem comap_functor_comap_inverse (I : MorphismIdeal C) :
    (I.comap e.inverse).comap e.functor = I := by
  rw [← comap_comp, ← I.comap_eq_of_iso e.unitIso, comap_id]

variable (I : MorphismIdeal C) (J : MorphismIdeal D)

/-- If `e` carries `I` onto `J`, then its inverse carries `J` into `I`. -/
theorem le_comap_inverse (h : I = J.comap e.functor) : J ≤ I.comap e.inverse := by
  rw [h, comap_inverse_comap_functor]

/-- An equivalence `e : C ≌ D` carrying the ideal `I` onto the ideal `J` induces an equivalence
of the quotient categories `C/I ≌ D/J`. Its functor and inverse are the functors induced by
`e.functor` and `e.inverse`. -/
noncomputable def mapEquivalence (h : I = J.comap e.functor) : I.Quotient ≌ J.Quotient :=
  CategoryTheory.Equivalence.mk (I.map J e.functor h.le)
    (J.map I e.inverse (le_comap_inverse e I J h))
    (eqToIso (I.map_id).symm ≪≫ I.mapNatIso I (by simp)
        (I.le_comap_comp J I e.functor e.inverse h.le (le_comap_inverse e I J h)) e.unitIso ≪≫
      eqToIso (I.map_comp J I e.functor e.inverse h.le (le_comap_inverse e I J h)))
    (eqToIso (J.map_comp I J e.inverse e.functor (le_comap_inverse e I J h) h.le).symm ≪≫
      J.mapNatIso J (J.le_comap_comp I J e.inverse e.functor (le_comap_inverse e I J h) h.le)
        (by simp) e.counitIso ≪≫
      eqToIso J.map_id)

/-- The functor of the induced equivalence is the functor induced by `e.functor`. -/
@[simp]
theorem mapEquivalence_functor (h : I = J.comap e.functor) :
    (mapEquivalence e I J h).functor = I.map J e.functor h.le :=
  (rfl)

/-- The functor of the induced equivalence is additive. -/
instance mapEquivalence_functor_additive (h : I = J.comap e.functor) :
    (mapEquivalence e I J h).functor.Additive :=
  inferInstanceAs (I.map J e.functor h.le).Additive

/-- The inverse of the induced equivalence is the functor induced by `e.inverse`. -/
@[simp]
theorem mapEquivalence_inverse (h : I = J.comap e.functor) :
    (mapEquivalence e I J h).inverse = J.map I e.inverse (le_comap_inverse e I J h) :=
  (rfl)

end equivalence

end MorphismIdeal

end TauCeti
