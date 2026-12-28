/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Library.ThirdParty.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Library.ThirdParty.CategoryTheory.ObjectProperty
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.LinearAlgebra.Dual.Defs
public import Library.ThirdParty.LinearAlgebra.Dual.FiniteProjective
public import Library.ThirdParty.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Library.ThirdParty.LinearAlgebra.FreeModule.PID
public import Library.ThirdParty.Algebra.Homology.UniversalCoefficient.Basic
public import Library.ThirdParty.AlgebraicTopology.Cohomology.Kronecker
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Reduced

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Cohomology/UniversalCoefficient.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Abelian

universe w

namespace TopCat

section ProjectiveHomologyBelow

variable {k : Type w} [CommRing k] (X : TopCat.{w}) {R : ModuleCat.{w} k} [Module.Projective k R]

/-- **The universal coefficient theorem below the first non-projective homology**, over any
commutative ring `k`: for a projective coefficient module `R`, if the singular homology modules
`Hⱼ(X; R)` are projective for `j < n`, the Kronecker map `Hⁿ(X; R, M) →ₗ[k] (Hₙ(X; R) ⟶ M)` is
bijective, for every module `M`. For `n = 1` the hypothesis is that `H₀(X; R)` is projective, which
holds for free `R` (`ModuleCat.free_singularHomology_zero`). -/
theorem singularKronecker_bijective_of_projective_homology_lt (M : ModuleCat.{w} k) (n : ℕ)
    (h : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)) :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k n) := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

end ProjectiveHomologyBelow

section ProjectiveHomology

variable {k : Type w} [CommRing k] (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]
  [hX : ∀ n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]

/-- **The universal coefficient theorem with projective homology**, over any commutative ring `k`:
for a projective coefficient module `R`, if the singular homology modules `Hₙ(X; R)` are all
projective, the Kronecker map `Hⁿ(X; R, M) →ₗ[k] (Hₙ(X; R) ⟶ M)` is bijective in every degree,
for every module `M`.  The singular chain modules are projective, so the cycles split off and the
`Ext¹` term of the universal coefficient sequence vanishes. -/
theorem singularKronecker_bijective_of_projective_homology (n : ℕ) :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k n) :=
  X.singularKronecker_bijective_of_projective_homology_lt M n fun j _ ↦ hX j

/-- **The universal coefficient isomorphism with projective homology**: over any commutative ring,
for a projective coefficient module `R` such that every `Hₙ(X; R)` is projective, the Kronecker
map is a `k`-linear equivalence `Hⁿ(X; R, M) ≃ₗ[k] (Hₙ(X; R) ⟶ M)`.  This applies to `R = k`
whenever every `Hₙ(X; k)` is a free `k`-module, as for spheres. -/
def singularKroneckerEquivOfProjectiveHomology (n : ℕ) :
    X.singularCohomology R k M n ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) :=
  LinearEquiv.ofBijective _ (X.singularKronecker_bijective_of_projective_homology R M n)

/-- The equivalence `TopCat.singularKroneckerEquivOfProjectiveHomology` is the Kronecker map. -/
@[simp]
lemma singularKroneckerEquivOfProjectiveHomology_apply (n : ℕ)
    (α : X.singularCohomology R k M n) :
    X.singularKroneckerEquivOfProjectiveHomology R M n α = X.singularKronecker k n α :=
  (rfl)

end ProjectiveHomology

section Hereditary

variable {k : Type w} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- **The `Ext` term of the universal coefficient sequence** of singular cohomology over a
hereditary commutative ring, the `k`-linear map `Ext¹(Hₙ(X; R), M) →ₗ[k] Hⁿ⁺¹(X; R, M)`.  It is the
algebraic map `TauCeti.ChainComplex.extToHomology` of the singular chain complex: an extension
class represented by a morphism `β : Bₙ ⟶ M` out of the singular boundaries goes to the class of
the cocycle `Cₙ₊₁(X; R) ⟶ Bₙ ⟶ M`. -/
def singularExtToCohomology (n : ℕ) :
    Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) M 1 →ₗ[k]
      X.singularCohomology R k M (n + 1) :=
  TauCeti.ChainComplex.extToHomology k ((toSSet.obj X).chainComplex R) M (n + 1) n

/-- **Injectivity in the universal coefficient sequence**: over a hereditary commutative ring,
the map
`Ext¹(Hₙ(X; R), M) →ₗ[k] Hⁿ⁺¹(X; R, M)` is injective. -/
theorem singularExtToCohomology_injective (n : ℕ) :
    Function.Injective (X.singularExtToCohomology R M n) :=
  TauCeti.ChainComplex.extToHomology_injective rfl

/-- **Exactness in the middle of the universal coefficient sequence**: over a hereditary commutative
ring, a class in `Hⁿ⁺¹(X; R, M)` evaluates to zero on `Hₙ₊₁(X; R)` exactly when it comes from
`Ext¹(Hₙ(X; R), M)`. -/
theorem exact_singularExtToCohomology_singularKronecker (n : ℕ) :
    Function.Exact (X.singularExtToCohomology R M n)
      (X.singularKronecker (R := R) (M := M) k (n + 1)) := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.exact_extToHomology_kronecker rfl

/-- **The splitting of the universal coefficient sequence** of singular cohomology over a
hereditary commutative ring: a `k`-linear right inverse `Hom(Hₙ(X; R), M) →ₗ[k] Hⁿ(X; R, M)` of the
Kronecker map.  It sends `g` to the class of the cocycle `Cₙ(X; R) ⟶ Zₙ ⟶ Hₙ(X; R) ⟶ M`, through
a chosen retraction of the inclusion of the singular cycles, and need not be natural in `X`. -/
def singularKroneckerSection (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) →ₗ[k]
      X.singularCohomology R k M n :=
  TauCeti.ChainComplex.kroneckerSection k ((toSSet.obj X).chainComplex R) M n

/-- `TopCat.singularKroneckerSection` is a right inverse of the Kronecker map. -/
@[simp]
lemma singularKronecker_singularKroneckerSection (n : ℕ)
    (g : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) :
    X.singularKronecker k n (X.singularKroneckerSection R M n g) = g := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_kroneckerSection (X := (toSSet.obj X).chainComplex R) n g

/-- **The splitting of the universal coefficient sequence** of singular cohomology over a
hereditary commutative ring: a `k`-linear equivalence
`Hⁿ⁺¹(X; R, M) ≃ₗ[k] Ext¹(Hₙ(X; R), M) × Hom(Hₙ₊₁(X; R), M)` whose second component is the
Kronecker map (`TopCat.singularUniversalCoefficientEquiv_apply_snd`) and whose inverse restricts
to `TopCat.singularExtToCohomology` on the first factor
(`TopCat.singularUniversalCoefficientEquiv_symm_inl`).  It is built from the section
`TopCat.singularKroneckerSection` and is not natural in `X`. -/
def singularUniversalCoefficientEquiv (n : ℕ) :
    X.singularCohomology R k M (n + 1) ≃ₗ[k]
      Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) M 1 ×
        (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj R).obj X ⟶ M) :=
  ((X.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
    (X.singularExtToCohomology_injective R M n)
    ⟨X.singularKroneckerSection R M (n + 1),
      LinearMap.ext (X.singularKronecker_singularKroneckerSection R M (n + 1))⟩).1

/-- The inverse of the splitting `TopCat.singularUniversalCoefficientEquiv` restricts to the
inclusion `TopCat.singularExtToCohomology` of the `Ext` term on the first factor. -/
@[simp]
lemma singularUniversalCoefficientEquiv_symm_inl (n : ℕ)
    (e : Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) M 1) :
    (X.singularUniversalCoefficientEquiv R M n).symm (e, 0) = X.singularExtToCohomology R M n e :=
  (LinearMap.congr_fun
    ((X.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
      (X.singularExtToCohomology_injective R M n) _).property.left e).symm

/-- The second component of the splitting `TopCat.singularUniversalCoefficientEquiv` is the
Kronecker map. -/
@[simp]
lemma singularUniversalCoefficientEquiv_apply_snd (n : ℕ)
    (x : X.singularCohomology R k M (n + 1)) :
    (X.singularUniversalCoefficientEquiv R M n x).2 = X.singularKronecker k (n + 1) x :=
  (LinearMap.congr_fun
    ((X.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
      (X.singularExtToCohomology_injective R M n) _).property.right x).symm

end Hereditary

section HereditarySingleDegree

variable {k : Type*} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- **The universal coefficient theorem above a projective homology module**, over a hereditary
commutative ring `k` (in any universe, including `ℤ`): for a projective coefficient module `R`, if
`Hₙ(X; R)` is projective, the Kronecker map `Hⁿ⁺¹(X; R, M) →ₗ[k] (Hₙ₊₁(X; R) ⟶ M)` is bijective,
for every module `M`. -/
theorem singularKronecker_bijective_succ_of_projective_homology (n : ℕ)
    [hX : Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)] :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k (n + 1)) := by
  have : Projective (((toSSet.obj X).chainComplex R).homology n) := hX
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology n

/-- **The universal coefficient isomorphism above a projective homology module**, over a hereditary
commutative ring `k` (in any universe, including `ℤ`): if `Hₙ(X; R)` is projective, the Kronecker
map is a `k`-linear equivalence `Hⁿ⁺¹(X; R, M) ≃ₗ[k] (Hₙ₊₁(X; R) ⟶ M)`. -/
def singularKroneckerEquivSuccOfProjectiveHomology (n : ℕ)
    [Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)] :
    X.singularCohomology R k M (n + 1) ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj R).obj X ⟶ M) :=
  LinearEquiv.ofBijective _ (X.singularKronecker_bijective_succ_of_projective_homology R M n)

/-- The equivalence `TopCat.singularKroneckerEquivSuccOfProjectiveHomology` is the Kronecker map. -/
@[simp]
lemma singularKroneckerEquivSuccOfProjectiveHomology_apply (n : ℕ)
    [Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    (α : X.singularCohomology R k M (n + 1)) :
    X.singularKroneckerEquivSuccOfProjectiveHomology R M n α = X.singularKronecker k (n + 1) α :=
  (rfl)

end HereditarySingleDegree

end TopCat

namespace TopPair

section ArbitraryCommRing

variable {k : Type*} [CommRing k] (P : TopPair.{w}) (R M : ModuleCat.{w} k)
  [Module.Projective k R]

/-- **The relative universal coefficient theorem below the first non-projective homology**, over
any commutative ring `k`: for a projective coefficient module `R`, if the relative singular
homology modules `Hⱼ(X, A; R)` of a pair are projective for `j < n`, for instance zero, the
relative Kronecker map `Hⁿ(X, A; R, M) →ₗ[k] (Hₙ(X, A; R) ⟶ M)` is bijective, for every module
`M`. -/
theorem singularKronecker_bijective_of_projective_homology_lt
    [Linear k (ModuleCat.{w} k)] (n : ℕ) (h : ∀ j < n, Projective (P.singularHomology R j)) :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k n) := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

variable [hP : ∀ n, Projective (P.singularHomology R n)]

/-- **The relative universal coefficient theorem with projective homology**, over any commutative
ring `k`: for a projective coefficient module `R`, if the relative singular homology modules
`Hₙ(X, A; R)` of a pair are all projective, the relative Kronecker map
`Hⁿ(X, A; R, M) →ₗ[k] (Hₙ(X, A; R) ⟶ M)` is bijective in every degree, for every module `M`. -/
theorem singularKronecker_bijective_of_projective_homology
    [Linear k (ModuleCat.{w} k)] (n : ℕ) :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k n) :=
  P.singularKronecker_bijective_of_projective_homology_lt R M n fun j _ ↦ hP j

/-- **The relative universal coefficient isomorphism with projective homology**: over any
commutative ring, for a projective coefficient module `R` such that every relative homology module
`Hₙ(X, A; R)` is projective, the relative Kronecker map is a `k`-linear equivalence
`Hⁿ(X, A; R, M) ≃ₗ[k] (Hₙ(X, A; R) ⟶ M)`. -/
def singularKroneckerEquivOfProjectiveHomology (n : ℕ) :
    P.singularCohomology R k M n ≃ₗ[k] (P.singularHomology R n ⟶ M) :=
  LinearEquiv.ofBijective _ (P.singularKronecker_bijective_of_projective_homology R M n)

/-- The equivalence `TopPair.singularKroneckerEquivOfProjectiveHomology` is the relative Kronecker
map. -/
@[simp]
lemma singularKroneckerEquivOfProjectiveHomology_apply (n : ℕ)
    (α : P.singularCohomology R k M n) :
    P.singularKroneckerEquivOfProjectiveHomology R M n α = P.singularKronecker k n α :=
  (rfl)

end ArbitraryCommRing

section HereditarySingleDegree

variable {k : Type*} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (P : TopPair.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- **The relative universal coefficient theorem above a projective homology module**, over a
hereditary commutative ring `k` (in any universe, including `ℤ`): for a projective coefficient
module `R`, if `Hₙ(X, A; R)` is projective, the relative Kronecker map
`Hⁿ⁺¹(X, A; R, M) →ₗ[k] (Hₙ₊₁(X, A; R) ⟶ M)` is bijective, for every module `M`. Nothing is
assumed about the relative homology in the other degrees. -/
theorem singularKronecker_bijective_succ_of_projective_homology (n : ℕ)
    [hP : Projective (P.singularHomology R n)] :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k (n + 1)) := by
  have : Projective ((P.singularChainComplex R).homology n) := hP
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology n

/-- **The relative universal coefficient isomorphism above a projective homology module**, over a
hereditary commutative ring `k` (in any universe, including `ℤ`): if `Hₙ(X, A; R)` is projective,
the relative Kronecker map is a `k`-linear equivalence
`Hⁿ⁺¹(X, A; R, M) ≃ₗ[k] (Hₙ₊₁(X, A; R) ⟶ M)`. -/
def singularKroneckerEquivSuccOfProjectiveHomology (n : ℕ)
    [Projective (P.singularHomology R n)] :
    P.singularCohomology R k M (n + 1) ≃ₗ[k] (P.singularHomology R (n + 1) ⟶ M) :=
  LinearEquiv.ofBijective _ (P.singularKronecker_bijective_succ_of_projective_homology R M n)

/-- The equivalence `TopPair.singularKroneckerEquivSuccOfProjectiveHomology` is the relative
Kronecker map. -/
@[simp]
lemma singularKroneckerEquivSuccOfProjectiveHomology_apply (n : ℕ)
    [Projective (P.singularHomology R n)]
    (α : P.singularCohomology R k M (n + 1)) :
    P.singularKroneckerEquivSuccOfProjectiveHomology R M n α = P.singularKronecker k (n + 1) α :=
  (rfl)

end HereditarySingleDegree

end TopPair
