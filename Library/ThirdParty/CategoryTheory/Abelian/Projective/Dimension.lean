/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Library.ThirdParty.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Abelian/Projective/Dimension.lean). -/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

/-- A subobject of a projective object is projective if its quotient has projective dimension
at most one. -/
theorem projective_of_mono_of_hasProjectiveDimensionLE_one {X Y : C} (f : X ⟶ Y)
    [Mono f] [Projective Y] [HasProjectiveDimensionLE (cokernel f) 1] : Projective X := by
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
  exact projective_iff_hasProjectiveDimensionLT_one.mpr
    (hS.hasProjectiveDimensionLT_X₁ 1 inferInstance inferInstance)

variable (C) [EnoughProjectives C]

variable {C} in
/-- The short complex `ker π ⟶ P ⟶ X` of the chosen projective presentation `π : P ⟶ X`. -/
noncomputable abbrev Projective.kernelShortComplex (X : C) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X) (kernel.condition _)

variable {C} in
/-- The chosen projective presentation `0 ⟶ ker π ⟶ P ⟶ X ⟶ 0` is short exact. -/
theorem Projective.kernelShortComplex_shortExact (X : C) :
    (Projective.kernelShortComplex X).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }

instance (X : C) : Projective (Projective.kernelShortComplex X).X₂ :=
  inferInstanceAs (Projective (Projective.over X))

section Coproducts

variable {C} {ι : Type*} [HasColimitsOfShape (Discrete ι) C]
  [HasExactColimitsOfShape (Discrete ι) C]

/-- When coproducts indexed by `ι` are exact, the point of a colimit cofan of objects of
projective dimension `< n` has projective dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_isColimit_cofan {X : ι → C} {c : Cofan X} (hc : IsColimit c)
    (n : ℕ) (h : ∀ i, HasProjectiveDimensionLT (X i) n) : HasProjectiveDimensionLT c.pt n := by
  induction n generalizing X c with
  | zero =>
    simp only [hasProjectiveDimensionLT_zero_iff_isZero] at h ⊢
    exact (IsZero.iff_id_eq_zero _).2 (Cofan.IsColimit.hom_ext hc _ _ fun i ↦ (h i).eq_of_src _ _)
  | succ n ih =>
    rcases n with _ | n
    · have (i : ι) : Projective (X i) := projective_iff_hasProjectiveDimensionLT_one.2 (h i)
      exact projective_iff_hasProjectiveDimensionLT_one.1 (Projective.of_isColimit_cofan hc)
    have hK (i : ι) := Projective.kernelShortComplex_shortExact (X i)
    let T : ShortComplex (Discrete ι ⥤ C) :=
      ShortComplex.mk (X₁ := Discrete.functor fun i ↦ kernel (Projective.π (X i)))
        (X₂ := Discrete.functor fun i ↦ Projective.over (X i)) (X₃ := Discrete.functor X)
        (Discrete.natTrans fun i ↦ kernel.ι (Projective.π (X i.as)))
        (Discrete.natTrans fun i ↦ Projective.π (X i.as)) (by ext; simp)
    have hT : T.ShortExact := by
      have hP : JointlyReflectIsomorphisms fun i : Discrete ι ↦ (evaluation _ C).obj i :=
        ⟨fun f h ↦ have : ∀ i, IsIso (f.app i) := h; NatIso.isIso_of_isIso_app f⟩
      exact (hP.shortExact_iff T).2 fun i ↦ hK i.as
    have h₁ : HasProjectiveDimensionLT (colimit T.X₁) (n + 1) :=
      ih (colimit.isColimit _) fun i ↦ (hK i).hasProjectiveDimensionLT_X₁ (n + 1)
        (hasProjectiveDimensionLT_of_ge _ 1 _ (by lia)) (h i)
    have : Projective (colimit T.X₂) := Projective.of_isColimit_cofan (colimit.isColimit
      (Discrete.functor fun i ↦ Projective.over (X i)))
    have : HasProjectiveDimensionLT (colimit (Discrete.functor X)) (n + 2) :=
      (hT.map_of_exact colim).hasProjectiveDimensionLT_X₃ (n + 1) h₁
        (hasProjectiveDimensionLT_of_ge (colimit T.X₂) 1 _ (by lia))
    exact hasProjectiveDimensionLT_of_iso (colimit.isoColimitCocone ⟨c, hc⟩) _

/-- When coproducts indexed by `ι` are exact, a coproduct of objects of projective dimension
`< n` has projective dimension `< n`. -/
instance (X : ι → C) (n : ℕ) [∀ i, HasProjectiveDimensionLT (X i) n] :
    HasProjectiveDimensionLT (∐ X) n :=
  hasProjectiveDimensionLT_of_isColimit_cofan (coproductIsCoproduct X) n inferInstance

end Coproducts

end CategoryTheory
