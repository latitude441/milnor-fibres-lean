/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Homology.Kronecker
public import Library.ThirdParty.AlgebraicTopology.Cohomology.Basic
public import Library.ThirdParty.AlgebraicTopology.Cohomology.Relative
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Zero
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Cohomology/Kronecker.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R M : C}

/-- **The Kronecker map of singular cohomology** `Hⁿ(X; R, M) →ₗ[k] (Hₙ(X; R) ⟶ M)`: it sends the
class of a singular cocycle `φ` to the morphism which on the class of a singular cycle is `φ`
evaluated on that cycle (`TopCat.singularKronecker_homologyπ`). -/
def singularKronecker (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    X.singularCohomology R k M n →ₗ[k] (((singularHomologyFunctor C n).obj R).obj X ⟶ M) :=
  TauCeti.ChainComplex.kronecker k ((toSSet.obj X).chainComplex R) M n

/-- The Kronecker map of singular cohomology is the Kronecker map of the singular chain complex. -/
lemma singularKronecker_def (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    X.singularKronecker (R := R) (M := M) k n =
      TauCeti.ChainComplex.kronecker k ((toSSet.obj X).chainComplex R) M n :=
  (rfl)

/-- The Kronecker map on the classes of a singular cocycle and a singular cycle is the cocycle
evaluated on the cycle. -/
@[simp, reassoc]
lemma singularKronecker_homologyπ (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ)
    (φ : (X.singularCochainComplex R k M).cycles n) :
    ((toSSet.obj X).chainComplex R).homologyπ n ≫
        X.singularKronecker k n ((X.singularCochainComplex R k M).homologyπ n φ) =
      ((toSSet.obj X).chainComplex R).iCycles n ≫
        (X.singularCochainComplex R k M).iCycles n φ :=
  TauCeti.ChainComplex.kronecker_homologyπ n φ

/-- **The universal coefficient theorem for injective coefficients**: for an injective object
`M`, the Kronecker map of singular cohomology is a `k`-linear equivalence
`Hⁿ(X; R, M) ≃ₗ[k] (Hₙ(X; R) ⟶ M)`. -/
def singularKroneckerEquiv (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] [Injective M]
    (n : ℕ) :
    X.singularCohomology R k M n ≃ₗ[k] (((singularHomologyFunctor C n).obj R).obj X ⟶ M) :=
  TauCeti.ChainComplex.kroneckerEquiv k ((toSSet.obj X).chainComplex R) M n

/-- The equivalence `TopCat.singularKroneckerEquiv` is the Kronecker map. -/
@[simp]
lemma singularKroneckerEquiv_apply (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    [Injective M] (n : ℕ) (α : X.singularCohomology R k M n) :
    X.singularKroneckerEquiv k n α = X.singularKronecker k n α :=
  TauCeti.ChainComplex.kroneckerEquiv_apply n α

/-- **The Kronecker pairing of a constant `0`-cocycle**: evaluating the class of the constant
`0`-cocycle with value `e : R ⟶ M` on zeroth homology is the augmentation followed by `e`. For `e`
the identity, the unit class of `H⁰(X; R)` pairs with zeroth homology as the augmentation. -/
@[simp, reassoc]
lemma singularKronecker_constSingularCocycle (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (e : R ⟶ M) :
    X.singularKronecker k 0
        ((X.singularCochainComplex R k M).homologyπ 0 (X.constSingularCocycle k e)) =
      X.singularHomology₀ε R ≫ e :=
  SSet.homology₀_hom_ext R fun x ↦ by
    rw [SSet.ιHomology₀_def]
    refine (Category.assoc _ _ _).trans ?_
    simp only [singularKronecker_homologyπ, HomologicalComplex.liftCycles_i_assoc,
      iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
    exact ((Category.assoc _ _ _).trans
      (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε_assoc (X := toSSet.obj X) R x e)).symm

end TopCat

namespace TopPair

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R M : C}

/-- **The Kronecker map of relative singular cohomology** `Hⁿ(X, A; R, M) →ₗ[k] (Hₙ(X, A; R) ⟶ M)`
of a topological pair: it sends the class of a relative singular cocycle `φ` to the morphism
which on the class of a relative singular cycle is `φ` evaluated on that cycle
(`TopPair.singularKronecker_homologyπ`). -/
def singularKronecker (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    P.singularCohomology R k M n →ₗ[k] (P.singularHomology R n ⟶ M) :=
  TauCeti.ChainComplex.kronecker k (P.singularChainComplex R) M n

/-- The Kronecker map of relative singular cohomology is the Kronecker map of the relative singular
chain complex. -/
lemma singularKronecker_def (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    P.singularKronecker (R := R) (M := M) k n =
      TauCeti.ChainComplex.kronecker k (P.singularChainComplex R) M n :=
  (rfl)

/-- The relative Kronecker map on the classes of a relative singular cocycle and a relative
singular cycle is the cocycle evaluated on the cycle. -/
@[simp, reassoc]
lemma singularKronecker_homologyπ (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ)
    (φ : (P.singularCochainComplex R k M).cycles n) :
    (P.singularChainComplex R).homologyπ n ≫
        P.singularKronecker k n ((P.singularCochainComplex R k M).homologyπ n φ) =
      (P.singularChainComplex R).iCycles n ≫ (P.singularCochainComplex R k M).iCycles n φ :=
  TauCeti.ChainComplex.kronecker_homologyπ n φ

end TopPair
