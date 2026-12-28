/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.CategoryTheory.Exact.Abelian
public import Library.ThirdParty.CategoryTheory.Exact.BaseChange
public import Library.ThirdParty.CategoryTheory.Exact.Functor
public import Library.ThirdParty.CategoryTheory.ObjectProperty
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Library.ThirdParty.CategoryTheory.Exact.Biproduct
public import Library.ThirdParty.CategoryTheory.Exact.Split
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/CategoryTheory/Exact/Projective.lean). -/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable {E : ExactStructure C}

/-- The objects that are **projective relative to the exact structure `E`**: those `Q` for which
every morphism out of `Q` factors through every deflation of `E`.
This depends on `E` and not only on `C`. For the split exact structure every object is
projective, by `TauCeti.ExactStructure.split_isProjective`; for the canonical exact structure of
an abelian category the notion is Mathlib's `CategoryTheory.Projective`, by
`TauCeti.ExactStructure.abelian_isProjective_iff`. -/
def isProjective (E : ExactStructure C) : ObjectProperty C := fun Q =>
  ∀ ⦃X Y : C⦄ {p : X ⟶ Y}, E.IsDeflation p → ∀ f : Q ⟶ Y, ∃ g : Q ⟶ X, g ≫ p = f

/-- The defining lifting property, as the characterisation of
`TauCeti.ExactStructure.isProjective` available to code that cannot unfold its body. -/
theorem isProjective_iff {Q : C} :
    E.isProjective Q ↔
      ∀ ⦃X Y : C⦄ {p : X ⟶ Y}, E.IsDeflation p → ∀ f : Q ⟶ Y, ∃ g : Q ⟶ X, g ≫ p = f :=
  Iff.rfl

namespace isProjective

/-- The chosen lift of `f : Q ⟶ Y` along a deflation `p : X ⟶ Y`, for `Q` projective. -/
noncomputable def factorThru {Q : C} (hQ : E.isProjective Q) {X Y : C} {p : X ⟶ Y}
    (hp : E.IsDeflation p) (f : Q ⟶ Y) : Q ⟶ X :=
  (hQ hp f).choose

@[reassoc (attr := simp)]
theorem factorThru_comp {Q : C} (hQ : E.isProjective Q) {X Y : C} {p : X ⟶ Y}
    (hp : E.IsDeflation p) (f : Q ⟶ Y) : hQ.factorThru hp f ≫ p = f :=
  (hQ hp f).choose_spec

end isProjective

/-- Relative projectives are closed under retracts. -/
instance : (E.isProjective).IsStableUnderRetracts where
  of_retract r hQ _ _ _ hp f :=
    ⟨r.i ≫ hQ.factorThru hp (r.r ≫ f), by simp⟩

/-- A zero object is projective: every morphism out of it is zero. -/
instance : (E.isProjective).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, by
    intro _ _ _ _ f
    exact ⟨0, (isZero_zero C).eq_of_src _ f⟩⟩

/-- A binary direct sum of projectives is projective: lift the two components separately. -/
theorem isProjective_biprod {Q₁ Q₂ : C} (h₁ : E.isProjective Q₁) (h₂ : E.isProjective Q₂) :
    E.isProjective (Q₁ ⊞ Q₂) := by
  intro X Y p hp f
  refine ⟨biprod.desc (h₁.factorThru hp (biprod.inl ≫ f)) (h₂.factorThru hp (biprod.inr ≫ f)),
    ?_⟩
  apply biprod.hom_ext' <;> simp

/-- The projectives are closed under binary products: in a preadditive category those are
biproducts. -/
instance : (E.isProjective).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod (E.isProjective)
    fun _ _ h₁ h₂ => isProjective_biprod h₁ h₂

/-- **A conflation with projective third term splits.** The section of its deflation is the lift
of the identity of that term.
This is the exact-structure analogue of Mathlib's
`CategoryTheory.ShortComplex.ShortExact.splittingOfProjective`, with the balancedness hypothesis
on the ambient category replaced by the kernel–cokernel pair carried by a conflation. -/
noncomputable def splittingOfProjective (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) (h₃ : E.isProjective S.X₃) : S.Splitting :=
  (E.isKernelCokernelPair S hS).splittingOfSection
    (h₃.factorThru (E.isDeflation_g hS) (𝟙 S.X₃)) (by simp)

@[simp] theorem splittingOfProjective_s (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) (h₃ : E.isProjective S.X₃) :
    (E.splittingOfProjective hS h₃).s = h₃.factorThru (E.isDeflation_g hS) (𝟙 S.X₃) :=
  (E.isKernelCokernelPair S hS).splittingOfSection_s _ _

@[simp] theorem splittingOfProjective_r (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) (h₃ : E.isProjective S.X₃) :
    (E.splittingOfProjective hS h₃).r = (E.isKernelCokernelPair S hS).lift
      (𝟙 S.X₂ - S.g ≫ h₃.factorThru (E.isDeflation_g hS) (𝟙 S.X₃)) (by simp) :=
  (E.isKernelCokernelPair S hS).splittingOfSection_r _ _

/-- **Every object is projective for the split exact structure.** Its deflations are split
epimorphisms, along which every morphism visibly lifts. -/
@[simp]
theorem split_isProjective (X : C) : (ExactStructure.split C).isProjective X := by
  intro Y Z p hp f
  have := isSplitEpi_of_split_isDeflation hp
  exact ⟨f ≫ section_ p, by simp⟩

/-- **For the canonical exact structure of an abelian category, relative projectivity is
Mathlib's `CategoryTheory.Projective`.** The deflations there are exactly the epimorphisms. -/
@[simp]
theorem abelian_isProjective_iff {A : Type u} [Category.{v} A] [Abelian A] (X : A) :
    (ExactStructure.abelian A).isProjective X ↔ Projective X := by
  constructor
  · exact fun h => ⟨fun f e he => h ((abelian_isDeflation_iff e).mpr he) f⟩
  · intro h Y Z p hp f
    have : Epi p := (abelian_isDeflation_iff p).mp hp
    exact h.factors f p

/-- A projective presentation of `X` relative to `E` is a conflation `K → P → X` whose
middle term is `E`-projective. -/
structure ProjectivePresentation (E : ExactStructure C) (X : C) where
  /-- The kernel term of the presentation. -/
  K : C
  /-- The relatively projective middle term. -/
  P : C
  /-- The inflation into the projective term. -/
  i : K ⟶ P
  /-- The deflation onto the presented object. -/
  p : P ⟶ X
  /-- The two presentation maps form a short complex. -/
  zero : i ≫ p = 0
  /-- The presentation is a conflation of `E`. -/
  conflation : E.Conflation (ShortComplex.mk i p zero)
  /-- The middle term is projective relative to `E`. -/
  isProjective : E.isProjective P

/-- An exact structure has enough projectives if every object admits a relative projective
presentation. -/
structure EnoughProjectives (E : ExactStructure C) : Prop where
  presentation : ∀ X : C, Nonempty (E.ProjectivePresentation X)

namespace ProjectivePresentation

section Functor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D]

variable {E' : ExactStructure D} {X : C} {F : C ⥤ D} [F.Additive]

/-- The image of a relative projective presentation under a conflation-exact functor that carries
relative projectives to relative projectives. -/
def map (P : E.ProjectivePresentation X) (hF : E.IsConflationExact E' F)
    (hPP' : E.isProjective ≤ E'.isProjective.inverseImage F) :
    E'.ProjectivePresentation (F.obj X) where
  K := F.obj P.K
  P := F.obj P.P
  i := F.map P.i
  p := F.map P.p
  zero := by rw [← F.map_comp, P.zero, F.map_zero]
  conflation := hF.map_conflation P.conflation
  isProjective := (E'.isProjective.prop_inverseImage_iff F _).mp (hPP' _ P.isProjective)

@[simp] theorem map_K (P : E.ProjectivePresentation X) (hF : E.IsConflationExact E' F)
    (hPP' : E.isProjective ≤ E'.isProjective.inverseImage F) :
    (P.map hF hPP').K = F.obj P.K := by
  simp [map]

@[simp] theorem map_P (P : E.ProjectivePresentation X) (hF : E.IsConflationExact E' F)
    (hPP' : E.isProjective ≤ E'.isProjective.inverseImage F) :
    (P.map hF hPP').P = F.obj P.P := by
  simp [map]

@[simp] theorem map_i (P : E.ProjectivePresentation X) (hF : E.IsConflationExact E' F)
    (hPP' : E.isProjective ≤ E'.isProjective.inverseImage F) :
    HEq (P.map hF hPP').i (F.map P.i) := by
  simp [map]

@[simp] theorem map_p (P : E.ProjectivePresentation X) (hF : E.IsConflationExact E' F)
    (hPP' : E.isProjective ≤ E'.isProjective.inverseImage F) :
    HEq (P.map hF hPP').p (F.map P.p) := by
  simp [map]

end Functor

/-- The tautological projective presentation in the split exact structure. -/
noncomputable def split (X : C) : (ExactStructure.split C).ProjectivePresentation X where
  K := 0
  P := X
  i := 0
  p := 𝟙 X
  zero := by simp
  conflation := (ExactStructure.split C).conflation_zero_id X
  isProjective := split_isProjective X

@[simp] theorem split_K (X : C) : (split X).K = 0 := (rfl)

@[simp] theorem split_P (X : C) : (split X).P = X := (rfl)

@[simp] theorem split_i (X : C) : HEq (split X).i (0 : (0 : C) ⟶ X) := (HEq.rfl)

@[simp] theorem split_p (X : C) : HEq (split X).p (𝟙 X) := (HEq.rfl)

/-- Mathlib's projective presentation gives a relative projective presentation for the canonical
exact structure of an abelian category. -/
noncomputable def abelian {A : Type u} [Category.{v} A] [Abelian A]
    [CategoryTheory.EnoughProjectives A] (X : A) :
    (ExactStructure.abelian A).ProjectivePresentation X where
  K := kernel (Projective.π X)
  P := Projective.over X
  i := kernel.ι (Projective.π X)
  p := Projective.π X
  zero := kernel.condition _
  conflation := abelian_conflation_of_epi _
  isProjective := (abelian_isProjective_iff _).mpr inferInstance

@[simp] theorem abelian_K {A : Type u} [Category.{v} A] [Abelian A]
    [CategoryTheory.EnoughProjectives A] (X : A) :
    (abelian X).K = kernel (Projective.π X) := (rfl)

@[simp] theorem abelian_P {A : Type u} [Category.{v} A] [Abelian A]
    [CategoryTheory.EnoughProjectives A] (X : A) :
    (abelian X).P = Projective.over X := (rfl)

@[simp] theorem abelian_i {A : Type u} [Category.{v} A] [Abelian A]
    [CategoryTheory.EnoughProjectives A] (X : A) :
    HEq (abelian X).i (kernel.ι (Projective.π X)) := (HEq.rfl)

@[simp] theorem abelian_p {A : Type u} [Category.{v} A] [Abelian A]
    [CategoryTheory.EnoughProjectives A] (X : A) :
    HEq (abelian X).p (Projective.π X) := (HEq.rfl)

section Comparison

variable {X Y : C}

/-- The lift of `f : X ⟶ Y` to the projective middle terms of relative projective
presentations `P` of `X` and `Q` of `Y`, chosen by relative projectivity of `P.P`. -/
noncomputable def middleMap (P : E.ProjectivePresentation X) (Q : E.ProjectivePresentation Y)
    (f : X ⟶ Y) : P.P ⟶ Q.P :=
  P.isProjective.factorThru (E.isDeflation_g Q.conflation) (P.p ≫ f)

/-- The chosen middle-term map lifts `f` across the two deflations. -/
@[reassoc (attr := simp)]
theorem middleMap_comp_p (P : E.ProjectivePresentation X) (Q : E.ProjectivePresentation Y)
    (f : X ⟶ Y) : P.middleMap Q f ≫ Q.p = P.p ≫ f :=
  P.isProjective.factorThru_comp (E.isDeflation_g Q.conflation) (P.p ≫ f)

/-- The morphism induced by `f : X ⟶ Y` on the kernel terms of relative projective
presentations, through the chosen lift `TauCeti.ExactStructure.ProjectivePresentation.middleMap`
of the projective middle terms. -/
noncomputable def kernelMap (P : E.ProjectivePresentation X) (Q : E.ProjectivePresentation Y)
    (f : X ⟶ Y) : P.K ⟶ Q.K :=
  (E.isKernelCokernelPair _ Q.conflation).lift (P.i ≫ P.middleMap Q f) (by
    rw [Category.assoc, P.middleMap_comp_p, ← Category.assoc, P.zero, zero_comp])

/-- The induced morphism on kernel terms makes the square on the two inflations commute. -/
@[reassoc (attr := simp)]
theorem kernelMap_comp_i (P : E.ProjectivePresentation X) (Q : E.ProjectivePresentation Y)
    (f : X ⟶ Y) : P.kernelMap Q f ≫ Q.i = P.i ≫ P.middleMap Q f :=
  (E.isKernelCokernelPair _ Q.conflation).lift_f _ _

end Comparison

end ProjectivePresentation

namespace EnoughProjectives

/-- Choose a relative projective presentation from enough relative projectives. -/
noncomputable def projectivePresentation (h : E.EnoughProjectives) (X : C) :
    E.ProjectivePresentation X :=
  (h.presentation X).some

end EnoughProjectives

section Resolutions

variable {P : ObjectProperty C}

/-- A property containing a zero object and closed under binary products is automatically
replete, by `CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_containsZero`; so the
results below need no separate repleteness hypothesis, even though the resolution API they call
does. -/
local instance [P.ContainsZero] [P.IsClosedUnderBinaryProducts] :
    P.IsClosedUnderIsomorphisms :=
  ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P

variable [P.ContainsZero] [P.IsClosedUnderBinaryProducts]

end Resolutions

end ExactStructure

end TauCeti
