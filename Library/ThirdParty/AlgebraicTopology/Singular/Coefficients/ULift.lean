/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Library.ThirdParty.Algebra.Category.ModuleCat.ULift
public import Library.ThirdParty.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Reduced

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Coefficients/ULift.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v

namespace TopCat

/-- **Singular homology with `ULift.{u} R` as an `R`-module agrees with singular homology over the
ring `ULift.{u} R`**: the former is isomorphic in `ModuleCat.{max v u} R` to the restriction of
scalars of the latter along `ULift.up : R →+* ULift.{u} R`. -/
def singularHomologyUliftIso (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X ≅
      (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
        (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{max v u} R) n).mapIso
      (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{max v u}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
        (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).app X).symm

/-- Explicit formula for the forward morphism of `TopCat.singularHomologyUliftIso`. -/
theorem singularHomologyUliftIso_hom (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    (X.singularHomologyUliftIso R n).hom =
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).map
          (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).inv).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{max v u}
            ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
            (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).inv.app X :=
  (rfl)

/-- `TopCat.singularHomologyUliftIso` is natural in the space `X`. -/
@[reassoc]
theorem singularHomologyUliftIso_hom_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f ≫ (Y.singularHomologyUliftIso R n).hom =
      (X.singularHomologyUliftIso R n).hom ≫
        (ModuleCat.restrictScalars
          ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
          (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
            (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).map f) := by
  rw [singularHomologyUliftIso_hom, singularHomologyUliftIso_hom, NatTrans.naturality_assoc]
  exact congrArg _ ((Functor.singularHomologyFunctorObjCompIso _ _ n).inv.naturality f)

/-- Naturality of the inverse of `TopCat.singularHomologyUliftIso`. -/
@[reassoc]
theorem singularHomologyUliftIso_inv_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ) :
    (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
        (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).map f) ≫
      (Y.singularHomologyUliftIso R n).inv =
    (X.singularHomologyUliftIso R n).inv ≫
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (singularHomologyUliftIso_hom_naturality R f n).symm

/-- **Additive equivalence between `R`-module homology with `ULift.{u} R` coefficients and
singular chain homology over `ULift.{u} R`**, obtained by passing to underlying abelian groups in
`TopCat.singularHomologyUliftIso`. -/
def singularHomologyUliftAddEquiv (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X) ≃+
      (((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :=
  (X.singularHomologyUliftIso R n).toLinearEquiv.toAddEquiv

/-- `TopCat.singularHomologyUliftAddEquiv` intertwines the `R`-action with the lifted
`ULift.{u} R`-action. -/
@[simp]
theorem singularHomologyUliftAddEquiv_smul (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ)
    (r : R)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    X.singularHomologyUliftAddEquiv R n (r • c) =
      (ULift.up r : ULift.{u} R) • X.singularHomologyUliftAddEquiv R n c :=
  (X.singularHomologyUliftIso R n).hom.hom.map_smul r c

/-- The inverse of `TopCat.singularHomologyUliftAddEquiv` intertwines the `ULift.{u} R`-action with
the `R`-action. -/
@[simp]
theorem singularHomologyUliftAddEquiv_symm_smul (R : Type v) [Ring R] (X : TopCat.{max v u})
    (n : ℕ) (r : R) (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (X.singularHomologyUliftAddEquiv R n).symm ((ULift.up r : ULift.{u} R) • c) =
      r • (X.singularHomologyUliftAddEquiv R n).symm c :=
  (X.singularHomologyUliftIso R n).inv.hom.map_smul r c

/-- The inverse of `TopCat.singularHomologyUliftAddEquiv` is natural in `X`. -/
theorem singularHomologyUliftAddEquiv_symm_naturality (R : Type v) [Ring R]
    {X Y : TopCat.{max v u}} (f : X ⟶ Y) (n : ℕ)
    (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (Y.singularHomologyUliftAddEquiv R n).symm
        (HomologicalComplex.homologyMap ((TauCeti.singularChains (ULift.{u} R)).map f) n c) =
      (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f).hom
          ((X.singularHomologyUliftAddEquiv R n).symm c) :=
  ConcreteCategory.congr_hom (singularHomologyUliftIso_inv_naturality R f n) c

end TopCat

namespace TauCeti

/-- The integers and their lift to a universe, as isomorphic `ℤ`-modules. -/
def uliftIntIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  ULift.moduleEquiv.toModuleIso

/-- The isomorphism `ULift ℤ ≅ ℤ` forgets the lift. -/
@[simp]
theorem uliftIntIso_hom_apply (x : ULift.{0} ℤ) : uliftIntIso.hom.hom x = x.down :=
  (rfl)

/-- The inverse of the isomorphism `ULift ℤ ≅ ℤ` lifts an integer. -/
@[simp]
theorem uliftIntIso_inv_apply (x : ℤ) : uliftIntIso.inv.hom x = ULift.up x :=
  (rfl)

end TauCeti

end
