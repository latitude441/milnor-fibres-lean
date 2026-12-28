/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import Library.ThirdParty.Algebra.Homology.HomologySequenceBiprod

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/SimplicialSet/Homology/MayerVietoris.lean). -/

public section

noncomputable section

open CategoryTheory Limits

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- **The Mayer–Vietoris short exact sequence of chain complexes.** For a pushout square of
simplicial sets whose top map is a monomorphism, the Mayer–Vietoris short complex is short
exact. -/
lemma shortExact_mayerVietorisShortComplex (sq : IsPushout t l r b) [Mono t] :
    (sq.map ((chainComplexFunctor C).obj R)).shortComplex.ShortExact where
  exact := (sq.map ((chainComplexFunctor C).obj R)).exact_shortComplex
  mono_f := by
    change Mono (biprod.lift (chainComplexMap t R) (-chainComplexMap l R))
    have : Mono (chainComplexMap t R) := inferInstance
    exact mono_of_mono_fac (biprod.lift_fst (chainComplexMap t R) (-chainComplexMap l R))
  epi_g := (sq.map ((chainComplexFunctor C).obj R)).epi_shortComplex_g

/-- The first map `Hₙ(X₁) ⟶ Hₙ(X₂) ⊞ Hₙ(X₃)` of the Mayer–Vietoris sequence, with components
`t_*` and `-l_*`. -/
def mayerVietorisToBiprod (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (n : ℕ) :
    X₁.homology R n ⟶ X₂.homology R n ⊞ X₃.homology R n :=
  biprod.lift (SSet.homologyMap t R n) (-SSet.homologyMap l R n)

@[reassoc (attr := simp)]
lemma mayerVietorisToBiprod_fst (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (n : ℕ) :
    mayerVietorisToBiprod R t l n ≫ biprod.fst = SSet.homologyMap t R n :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
lemma mayerVietorisToBiprod_snd (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (n : ℕ) :
    mayerVietorisToBiprod R t l n ≫ biprod.snd = -SSet.homologyMap l R n :=
  biprod.lift_snd _ _

/-- The second map `Hₙ(X₂) ⊞ Hₙ(X₃) ⟶ Hₙ(X₄)` of the Mayer–Vietoris sequence, the sum of `r_*`
and `b_*`. -/
def mayerVietorisFromBiprod (r : X₂ ⟶ X₄) (b : X₃ ⟶ X₄) (n : ℕ) :
    X₂.homology R n ⊞ X₃.homology R n ⟶ X₄.homology R n :=
  biprod.desc (SSet.homologyMap r R n) (SSet.homologyMap b R n)

@[reassoc (attr := simp)]
lemma inl_mayerVietorisFromBiprod (r : X₂ ⟶ X₄) (b : X₃ ⟶ X₄) (n : ℕ) :
    biprod.inl ≫ mayerVietorisFromBiprod R r b n = SSet.homologyMap r R n :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_mayerVietorisFromBiprod (r : X₂ ⟶ X₄) (b : X₃ ⟶ X₄) (n : ℕ) :
    biprod.inr ≫ mayerVietorisFromBiprod R r b n = SSet.homologyMap b R n :=
  biprod.inr_desc _ _

variable {Y₁ Y₂ Y₃ Y₄ : SSet.{w}} {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
  (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄)

variable {φ₁ φ₂ φ₃ φ₄} in
/-- The map of Mayer–Vietoris short complexes of chain complexes induced by a map of pushout
squares: `C(φ₁)`, `C(φ₂) ⊞ C(φ₃)` and `C(φ₄)` on the three terms. -/
def mayerVietorisShortComplexMap (sq : IsPushout t l r b) (sq' : IsPushout t' l' r' b')
    (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l') (hr : r ≫ φ₄ = φ₂ ≫ r')
    (hb : b ≫ φ₄ = φ₃ ≫ b') :
    (sq.map ((chainComplexFunctor C).obj R)).shortComplex ⟶
      (sq'.map ((chainComplexFunctor C).obj R)).shortComplex where
  τ₁ := chainComplexMap φ₁ R
  τ₂ := biprod.map (chainComplexMap φ₂ R) (chainComplexMap φ₃ R)
  τ₃ := chainComplexMap φ₄ R
  comm₁₂ := by
    change chainComplexMap φ₁ R ≫
        biprod.lift (chainComplexMap t' R) (-chainComplexMap l' R) =
      biprod.lift (chainComplexMap t R) (-chainComplexMap l R) ≫
        biprod.map (chainComplexMap φ₂ R) (chainComplexMap φ₃ R)
    apply biprod.hom_ext <;> simp [← Functor.map_comp, ht, hl]
  comm₂₃ := by
    change biprod.map (chainComplexMap φ₂ R) (chainComplexMap φ₃ R) ≫
        biprod.desc (chainComplexMap r' R) (chainComplexMap b' R) =
      biprod.desc (chainComplexMap r R) (chainComplexMap b R) ≫ chainComplexMap φ₄ R
    apply biprod.hom_ext' <;> simp [← Functor.map_comp, hr, hb]

section

variable {φ₁ φ₂ φ₃ φ₄} (sq : IsPushout t l r b) (sq' : IsPushout t' l' r' b')
  (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l') (hr : r ≫ φ₄ = φ₂ ≫ r')
  (hb : b ≫ φ₄ = φ₃ ≫ b')

@[simp]
lemma mayerVietorisShortComplexMap_τ₁ :
    (mayerVietorisShortComplexMap R sq sq' ht hl hr hb).τ₁ = chainComplexMap φ₁ R := (rfl)

@[simp]
lemma mayerVietorisShortComplexMap_τ₂ :
    (mayerVietorisShortComplexMap R sq sq' ht hl hr hb).τ₂ =
      biprod.map (chainComplexMap φ₂ R) (chainComplexMap φ₃ R) := (rfl)

@[simp]
lemma mayerVietorisShortComplexMap_τ₃ :
    (mayerVietorisShortComplexMap R sq sq' ht hl hr hb).τ₃ = chainComplexMap φ₄ R := (rfl)

end

private lemma mayerVietorisToBiprod_eq (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (n : ℕ) :
    mayerVietorisToBiprod R t l n =
      biprod.lift (SSet.homologyMap t R n)
        (HomologicalComplex.homologyMap (-chainComplexMap l R) n) := by
  rw [mayerVietorisToBiprod, HomologicalComplex.homologyMap_neg]

/-- In each degree, the first map `C(X₁) ⟶ C(X₂) ⊞ C(X₃)` of the Mayer–Vietoris sequence is a split
monomorphism when `t` is a monomorphism. -/
instance isSplitMono_biprod_lift_chainComplexMap_f [Mono t] (i : ℕ) :
    IsSplitMono ((biprod.lift (chainComplexMap t R) (-chainComplexMap l R)).f i) := by
  have : IsSplitMono ((chainComplexMap t R).f i) :=
    inferInstanceAs (IsSplitMono ((chainComplexMap (SSetPair.of t).hom R).f i))
  exact IsSplitMono.mk'
    { retraction := (biprod.fst : X₂.chainComplex R ⊞ X₃.chainComplex R ⟶ _).f i ≫
        retraction ((chainComplexMap t R).f i)
      id := by rw [← Category.assoc, ← HomologicalComplex.comp_f, biprod.lift_fst,
        IsSplitMono.id] }

variable (sq : IsPushout t l r b) [Mono t]

/-- The Mayer–Vietoris short exact sequence, written with its middle term `C(X₂) ⊞ C(X₃)`. -/
lemma shortExact_mayerVietoris :
    (ShortComplex.mk (biprod.lift (chainComplexMap t R) (-chainComplexMap l R))
      (biprod.desc (chainComplexMap r R) (chainComplexMap b R))
      (sq.map ((chainComplexFunctor C).obj R)).shortComplex.zero).ShortExact :=
  shortExact_mayerVietorisShortComplex R sq

/-- The Mayer–Vietoris connecting morphism `Hₙ(X₄) ⟶ Hₘ(X₁)`, where `m + 1 = n`: the connecting
morphism of the Mayer–Vietoris short exact sequence of chain complexes. -/
def mayerVietorisδ (n m : ℕ) (h : m + 1 = n := by lia) : X₄.homology R n ⟶ X₁.homology R m :=
  (shortExact_mayerVietorisShortComplex R sq).δ n m h

@[reassoc (attr := simp)]
lemma mayerVietorisδ_toBiprod (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisδ R sq n m h ≫ mayerVietorisToBiprod R t l m = 0 := by
  rw [mayerVietorisToBiprod_eq]
  exact (shortExact_mayerVietoris R sq).δ_comp_biprod_lift_homologyMap n m h

@[reassoc (attr := simp)]
lemma mayerVietorisFromBiprod_δ (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisFromBiprod R r b n ≫ mayerVietorisδ R sq n m h = 0 :=
  (shortExact_mayerVietoris R sq).biprod_desc_homologyMap_comp_δ n m h

/-- **Exactness of the Mayer–Vietoris sequence at `Hₘ(X₁)`.** -/
lemma mayerVietoris_exact₁ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (mayerVietorisδ_toBiprod R sq n m h)).Exact := by
  convert (shortExact_mayerVietoris R sq).biprod_homology_exact₁ n m h using 2
  exacts [rfl, mayerVietorisToBiprod_eq R t l m]

/-- **Exactness of the Mayer–Vietoris sequence at `Hₙ(X₄)`.** -/
lemma mayerVietoris_exact₃ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (mayerVietorisFromBiprod_δ R sq n m h)).Exact :=
  (shortExact_mayerVietoris R sq).biprod_homology_exact₃ n m h

end SSet
